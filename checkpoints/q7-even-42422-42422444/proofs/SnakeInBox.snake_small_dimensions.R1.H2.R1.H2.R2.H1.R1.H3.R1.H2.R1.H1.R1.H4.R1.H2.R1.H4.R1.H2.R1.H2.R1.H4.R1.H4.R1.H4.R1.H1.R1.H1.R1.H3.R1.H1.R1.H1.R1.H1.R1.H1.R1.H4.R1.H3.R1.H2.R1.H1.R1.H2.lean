import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s23516 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080962874132316212) (lf 57349) (lf 57349)) (node (lf 1369155862660497452) (lf 828753600028393480) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 4353854988144777773078) (lf 891817184522125348) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3260687)) (node (node (lf 1206988890263601156) (lf 136354072559706) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 14161584323) (lf 5682263784414951669772) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 7969849217236121141290) (lf 7181475939) (lf 7181475939)) (lf 116558702665812)) (node (node (lf 954862087049461892) (lf 1080980466318360660) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 44535120437257) (lf 765693303332306964) (lf 44535120437257) (lf 44535120437257)) (node (lf 60480320978986) (lf 7305793463174249873470) (lf 60480320978986) (lf 60480320978986)) (lf 126453166162006)) (node (node (lf 15503581351) (lf 5534653800828964536328) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 8191147084731138834454) (lf 7449731143) (lf 7449731143)) (lf 1728691) (lf 1144034162589548634))) (node (node (node (lf 1204359) (lf 116560715481146) (lf 1204359) (lf 1204359)) (node (lf 12148170915) (lf 7010555456314998652936) (lf 12148170915) (lf 12148170915)) (node (lf 729161) (lf 118754235842596) (lf 729161) (lf 729161)) (lf 3326247)) (node (node (lf 1216014783430606854) (lf 8633995070778330677320) (lf 1216014783430606854) (lf 1216014783430606854)) (node (lf 97926681079912863791333380) (lf 6272568601973985820684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57181383442500) (lf 1071957878195994672) (lf 57181383442500) (lf 57181383442500)) (lf 1116991672695062580)) (node (node (lf 5972860937) (lf 9371999948313946046548) (lf 5972860937) (lf 5972860937)) (node (lf 119310502109321) (lf 891813891221798932) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438324327) (lf 7969930293024530235454) (lf 69826438324327) (lf 69826438324327)) (lf 1117018061242564708)) (node (node (lf 90068884478223274941366282) (lf 6272559592575707807752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436448841) (lf 7674737329858134196246) (lf 5436448841) (lf 5436448841)) (lf 139654621749478) (lf 112161729380396))) (node (node (node (lf 4630618117) (lf 9372062984415078187066) (lf 4630618117) (lf 4630618117)) (node (lf 16711622837) (lf 7305766411889671651336) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066955) (lf 999900283486847014) (lf 122610245066955) (lf 122610245066955)) (lf 3342661)) (node (node (lf 9731940489) (lf 8855464086054305038408) (lf 9731940489) (lf 9731940489)) (node (lf 8412670170696942895236) (lf 7453277316283856453644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 4353927054535982596134) (lf 7969930285327948841008) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 14228185172)) (node (node (lf 86322065875085) (lf 1144040757645852758) (lf 86322065875085) (lf 86322065875085)) (node (lf 129207314768067) (lf 891794097059708948) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773485231) (lf 7969930296323065118788) (lf 140203773485231) (lf 140203773485231)) (lf 981883685282988084)) (node (node (lf 26941055131661) (lf 7231799291609604079624) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 1071939182069088278) (lf 5839167571) (lf 5839167571)) (lf 69826907979838) (lf 8855464070661142249516))) (node (node (node (lf 1630343) (lf 139651667968076) (lf 1630343) (lf 1630343)) (node (lf 1432213954964701230) (lf 7969885227341442498568) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 69825364451415) (lf 8781559997477323096102) (lf 69825364451415) (lf 69825364451415)) (lf 3318163)) (node (node (lf 14161207443) (lf 9150539935839179931724) (lf 14161207443) (lf 14161207443)) (node (lf 1035937878814244998) (lf 891789699013197836) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273498697) (lf 909835988728627270) (lf 57731273498697) (lf 57731273498697)) (lf 1080973871060746312)) (node (node (lf 2886000675) (lf 8855473108646722584676) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082829) (lf 909809593067274262) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175186128) (lf 999907975907491910) (lf 16175186128) (lf 16175186128)) (lf 1080973872201597000)) (node (node (lf 7449468971) (lf 7453178234893030866952) (lf 7449468971) (lf 7449468971)) (node (lf 48384216432660) (lf 936833391868379162) (lf 48384216432660) (lf 48384216432660)) (lf 3326211) (lf 131953475846196)))) (node (node (node (node (lf 548869) (lf 9150566944242804670516) (lf 548869) (lf 548869)) (node (lf 132503030849709) (lf 7453232278088559411208) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973401685) (lf 999903577189629988) (lf 5973401685) (lf 5973401685)) (lf 3244315)) (node (node (lf 95117487743109) (lf 131956697071716) (lf 95117487743109) (lf 95117487743109)) (node (lf 15235342531) (lf 6493920523659648335884) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 7305793452179133595690) (lf 15369789635) (lf 15369789635)) (lf 136349911965816)) (node (node (lf 86871553228934) (lf 8634058127770183745620) (lf 86871553228934) (lf 86871553228934)) (node (lf 57730333810761) (lf 81370840072212) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411765419) (lf 882809987549134910) (lf 131407411765419) (lf 131407411765419)) (lf 139647305891926)) (node (node (lf 12416508041) (lf 6493884492663606050824) (lf 12416508041) (lf 12416508041)) (node (lf 14966989007) (lf 891813891356016662) (lf 14966989007) (lf 14966989007)) (lf 8121147495) (lf 1080990364876013670))) (node (node (node (lf 1597579) (lf 136351925076026) (lf 1597579) (lf 1597579)) (node (lf 837768498751226002) (lf 7969786148149640167432) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136354006204616) (lf 7453250308979743342630) (lf 136354006204616) (lf 136354006204616)) (lf 3260715)) (node (node (lf 1433745) (lf 8043735289215570313288) (lf 1433745) (lf 1433745)) (node (lf 125907571876035) (lf 7674521151578461880332) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876194) (lf 7453367408067613327408) (lf 1876194) (lf 1876194)) (lf 900822189384204346)) (node (node (lf 1270064574753816586) (lf 1026940568519524438) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 972888033719779464) (lf 7453340371076686266388) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140203907735787) (lf 8191327250706466537534) (lf 140203907735787) (lf 140203907735787)) (lf 1117019159478976519)) (node (node (lf 102815948431523) (lf 7453151213295266594824) (lf 102815948431523) (lf 102815948431523)) (node (lf 132505178595533) (lf 8781541974282720559126) (lf 132505178595533) (lf 132505178595533)) (lf 8121139288) (lf 128654404042796))) (node (node (node (lf 10000343173) (lf 119860189937736) (lf 10000343173) (lf 10000343173)) (node (lf 32439015923739) (lf 8191210127429340741640) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794261) (lf 7453340380972290916390) (lf 1794261) (lf 1794261)) (lf 3260743)) (node (node (lf 14026940553) (lf 8855473093253559795784) (lf 14026940553) (lf 14026940553)) (node (lf 56630687899719) (lf 1071957875780075532) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 8781623053369664536624) (lf 135805726941383) (lf 135805726941383)) (lf 1138774)) (node (node (lf 10671579287) (lf 1144046255204073558) (lf 10671579287) (lf 10671579287)) (node (lf 8634058123378647646346) (lf 909808495569223700) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8855513644349823500462) (lf 972885278631592004) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 12483526714)) (node (node (lf 11812577450) (lf 7969669054559328321544) (lf 11812577450) (lf 11812577450)) (node (lf 14698586323) (lf 7453232287984164061210) (lf 14698586323) (lf 14698586323)) (lf 140203773386943) (lf 9150666019036560490540))) (node (node (node (lf 13490069641) (lf 126458065109076) (lf 13490069641) (lf 13490069641)) (node (lf 139650796044462) (lf 7674755336560062316552) (lf 139650796044462) (lf 139650796044462)) (node (lf 122610177917086) (lf 999890383721447462) (lf 122610177917086) (lf 122610177917086)) (lf 3342697)) (node (node (lf 1220629) (lf 8486529206778466173004) (lf 1220629) (lf 1220629)) (node (lf 44535120453701) (lf 675621310382129172) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642341) (lf 1071965575314260038) (lf 66528037642341) (lf 66528037642341)) (lf 1035940073810214988)) (node (node (lf 12013887651) (lf 9150639028225121796196) (lf 12013887651) (lf 12013887651)) (node (lf 114912724033677) (lf 828753600967917590) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 936859780147445834) (lf 974947) (lf 974947)) (lf 1144026466008154188)) (node (node (lf 11879702699) (lf 747672307484622856) (lf 11879702699) (lf 11879702699)) (node (lf 14564368581) (lf 936839987327189028) (lf 14564368581) (lf 14564368581)) (lf 3227913) (lf 8855337974269622157364)))) (node (node (node (node (lf 548899) (lf 8855464075059188760628) (lf 548899) (lf 548899)) (node (lf 132503030833297) (lf 6494019600652427411464) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120901719) (lf 936856480001851428) (lf 8120901719) (lf 8120901719)) (lf 3178789)) (node (node (lf 6346382602072256233604) (lf 136354877866086) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1613893) (lf 7305577262904345001996) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 891806191687614506) (lf 15504007331) (lf 15504007331)) (lf 1116987273641295879)) (node (node (lf 188437) (lf 8855464092651374805076) (lf 188437) (lf 188437)) (node (lf 114912455614661) (lf 6494019607249497178132) (lf 114912455614661) (lf 114912455614661)) (node (lf 129207784521898) (lf 7969885257028256448574) (lf 129207784521898) (lf 129207784521898)) (lf 1117012563415990362)) (node (node (lf 11812520072) (lf 7453115184498247565320) (lf 11812520072) (lf 11812520072)) (node (lf 16040714443) (lf 999900282413105174) (lf 16040714443) (lf 16040714443)) (lf 8523800663) (lf 1144042958682570858))) (node (node (node (lf 7158066364012550996100) (lf 9150485882748046737466) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716973740181) (lf 882806691161735176) (lf 101716973740181) (lf 101716973740181)) (node (lf 136354006204616) (lf 7453277330577507614758) (lf 136354006204616) (lf 136354006204616)) (lf 3211569)) (node (node (lf 1695883) (lf 1026930672914841672) (lf 1695883) (lf 1695883)) (node (lf 125908377215173) (lf 909804095509135372) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 7453376415266868084784) (lf 1892455) (lf 1892455)) (lf 1026922978950807610)) (node (node (lf 102814874558611) (lf 1117012562409111638) (lf 102814874558611) (lf 102814874558611)) (node (lf 58829979623499) (lf 7453367392674450538516) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192058063) (lf 8781650082664010203198) (lf 132507192058063) (lf 132507192058063)) (lf 1117021359777448042)) (node (node (lf 129205167022243) (lf 666607518621007880) (lf 129205167022243) (lf 129205167022243)) (node (lf 132505178546321) (lf 909809595080851478) (lf 132505178546321) (lf 132505178546321)) (lf 16712122552) (lf 900814489246040108))) (node (node (node (lf 13221666949) (lf 136352864600136) (lf 13221666949) (lf 13221666949)) (node (lf 102816351084699) (lf 7453367386077380771848) (lf 102816351084699) (lf 102816351084699)) (node (lf 1745053) (lf 7453367402570055188518) (lf 1745053) (lf 1745053)) (lf 3342667)) (node (node (lf 1812111379) (lf 9150639012831959007304) (lf 1812111379) (lf 1812111379)) (node (lf 98531217821732469624815622) (lf 7969849200743446724620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720846534) (lf 936853188446388286) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 15436177510)) (node (node (lf 14966579351) (lf 9150621008329054142554) (lf 14966579351) (lf 14966579351)) (node (lf 44535388921869) (lf 8781587009179482718228) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 8191264204709729747014) (lf 1974385) (lf 1974385)) (lf 14631010394)) (node (node (lf 11812577420) (lf 693629111821877256) (lf 11812577420) (lf 11812577420)) (node (lf 14698569875) (lf 909828290133966874) (lf 14698569875) (lf 14698569875)) (lf 140203706269886) (lf 109963242962996))) (node (node (node (lf 221195) (lf 14630469718) (lf 221195) (lf 221195)) (node (lf 1144019321196232862) (lf 7969930263337716285448) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1144036915530023070) (lf 7969786166841337839658) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3342703)) (node (node (lf 99516339626131) (lf 8855473095452583051340) (lf 99516339626131) (lf 99516339626131)) (node (lf 48933703852103) (lf 7305586274501646270484) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282196226605860044900) (lf 972891881070067792) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 1035944471588290644)) (node (node (lf 55528894341157) (lf 9150639029324633423974) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465227) (lf 7969741119849947774998) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 8191327260602071187536) (lf 811059) (lf 811059)) (lf 1053958871507091540)) (node (node (lf 11745452199) (lf 891787497707962376) (lf 11745452199) (lf 11745452199)) (node (lf 972894631594852500) (lf 972870983906312228) (lf 972894631594852500) (lf 972894631594852500)) (lf 3195149) (lf 9150503893848021368884)))) (node (node (node (node (lf 1204357) (lf 9150639001836842729524) (lf 1204357) (lf 1204357)) (node (lf 434227) (lf 7453250292487068925960) (lf 434227) (lf 434227)) (node (lf 8120901717) (lf 108858631045156) (lf 8120901717) (lf 8120901717)) (lf 3162407)) (node (node (lf 7527046286980775231620) (lf 136355548954736) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 55531042054213) (lf 8191020978444014092300) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 909820590197129258) (lf 1876069) (lf 1876069)) (lf 918833289358835764)) (node (node (lf 729111) (lf 9150621005030519259220) (lf 729111) (lf 729111)) (node (lf 114912455614601) (lf 7453277320681902964756) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574827) (lf 7674755366246876266558) (lf 69826572574827) (lf 69826572574827)) (lf 1035953267949748324)) (node (node (lf 1400875) (lf 8781280757807751200776) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 7453367393773962166294) (lf 1712209) (lf 1712209)) (lf 974935) (lf 9150395803058917769260))) (node (node (node (lf 2483101701) (lf 8855464078357723643962) (lf 2483101701) (lf 2483101701)) (node (lf 12349513876) (lf 972878683709308936) (lf 12349513876) (lf 12349513876)) (node (lf 51683154083866) (lf 891813892429758502) (lf 51683154083866) (lf 51683154083866)) (lf 3277119)) (node (node (lf 1433759) (lf 1144024264971305032) (lf 1433759) (lf 1433759)) (node (lf 125908377182341) (lf 7453232280287582666764) (lf 125908377182341) (lf 125908377182341)) (node (lf 65427989127239) (lf 7674755358550294872112) (lf 65427989127239) (lf 65427989127239)) (lf 13422878792)) (node (node (lf 120409073868947) (lf 1117018059967332438) (lf 120409073868947) (lf 120409073868947)) (node (lf 99740291233317385855918090) (lf 7453376399873705295892) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203773485287) (lf 8191246189211708604484) (lf 140203773485287) (lf 140203773485287)) (lf 1144050654123114616)) (node (node (lf 8633913990596238000266) (lf 6272568599774962565128) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1080978823360118928) (lf 936831192845123606) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2089087) (lf 8043735273822407524396))) (node (node (node (lf 581639) (lf 119860458373196) (lf 581639) (lf 581639)) (node (lf 102816283967642) (lf 882780300735184904) (lf 102816283967642) (lf 102816283967642)) (node (lf 6376087639) (lf 891803992664358950) (lf 6376087639) (lf 6376087639)) (lf 3342673)) (node (node (lf 12013707411) (lf 9372062992111659581512) (lf 12013707411) (lf 12013707411)) (node (lf 127007083520195) (lf 7674728317161321299980) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720617126) (lf 1071961177267748926) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 17046757502)) (node (node (lf 2617548835) (lf 9150666044325327929434) (lf 2617548835) (lf 2617548835)) (node (lf 42336164282380) (lf 1071938082557460500) (lf 42336164282380) (lf 42336164282380)) (node (lf 62129454063665) (lf 8191291226307494019142) (lf 62129454063665) (lf 62129454063665)) (lf 16107405424)) (node (node (lf 4228259887) (lf 828747002958528520) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 882790196339834906) (lf 48933972254741) (lf 48933972254741)) (lf 3195139) (lf 119858847760436))) (node (node (node (lf 1269899) (lf 17046683734) (lf 1269899) (lf 1269899)) (node (lf 6644359235) (lf 972852293282758664) (lf 6644359235) (lf 6644359235)) (node (lf 729169) (lf 1071957877793341482) (lf 729169) (lf 729169)) (lf 94568470110252)) (node (node (lf 117110136283269) (lf 9372062994310682837068) (lf 117110136283269) (lf 117110136283269)) (node (lf 48933166964745) (lf 8191029990041315360788) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196226605860028488) (lf 999917876880851032) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 119855827861590)) (node (node (lf 1368103) (lf 9150666053121420951658) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 7453250300183650320406) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 999917871512141912) (lf 2023635) (lf 2023635)) (lf 128653330301014)) (node (node (lf 16040452263) (lf 999873890375467016) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 96764002959396) (lf 52232641470535) (lf 52232641470535)) (lf 3326221) (lf 9150539922645040398388))))) (node (node (node (node (node (lf 90117) (lf 1116991671688151092) (lf 90117) (lf 90117)) (node (lf 1369155862660497452) (lf 7010510420318724866056) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 4353827965996922093590) (lf 909831583300042788) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3293455)) (node (node (lf 1207006482449645572) (lf 139652607492186) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 15235326147) (lf 666609713080860684) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 8191210146121038413866) (lf 7181492323) (lf 7181492323)) (lf 10470121558)) (node (node (lf 954862087519248516) (lf 1117009263874195540) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 57730333745221) (lf 792714901499183124) (lf 57730333745221) (lf 57730333745221)) (node (lf 58830449360938) (lf 7674728344649111994430) (lf 58830449360938) (lf 58830449360938)) (lf 136348502523990)) (node (node (lf 1035923583015338118) (lf 630578717038575624) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 792716004769005590) (lf 7449862223) (lf 7449862223)) (lf 135255098540210) (lf 1035953269090599012))) (node (node (node (lf 1597575) (lf 12482953274) (lf 1597575) (lf 1597575)) (node (lf 12148170899) (lf 7231916385199915925512) (lf 12148170899) (lf 12148170899)) (node (lf 991321) (lf 1071975465952673828) (lf 991321) (lf 991321)) (lf 3162411)) (node (node (lf 1187979) (lf 8855355999663247949896) (lf 1187979) (lf 1187979)) (node (lf 97926681115941660810297348) (lf 6493929530858903093260) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57181383442468) (lf 7453340386469849055280) (lf 57181383442468) (lf 57181383442468)) (lf 1116991672963498036)) (node (node (lf 729097) (lf 9150666041026793046100) (lf 729097) (lf 729097)) (node (lf 119311039013001) (lf 909828289731313684) (lf 119311039013001) (lf 119311039013001)) (node (lf 110620845065368920025317422) (lf 8191291221909447508030) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1144039659006836836)) (node (node (lf 90068884532267569981440010) (lf 828743704423596040) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7583965261) (lf 7969885235038023893014) (lf 7583965261) (lf 7583965261)) (lf 2039929) (lf 116559775957036))) (node (node (node (lf 2483200005) (lf 112163608428616) (lf 2483200005) (lf 2483200005)) (node (lf 16644513972) (lf 7453340364479616499720) (lf 16644513972) (lf 16644513972)) (node (lf 122610245066907) (lf 101166210678822) (lf 122610245066907) (lf 122610245066907)) (lf 3162439)) (node (node (lf 11879456909) (lf 9150611991234194735176) (lf 11879456909) (lf 11879456909)) (node (lf 8412670172895966150788) (lf 7969786150348663422988) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526599) (lf 936845486496284720) (lf 131407143526599) (lf 131407143526599)) (lf 14227767307)) (node (node (lf 10537361557) (lf 1117021358502264918) (lf 10537361557) (lf 10537361557)) (node (lf 8043708269824413548682) (lf 7674755343157132083220) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203773452495) (lf 8191291225207982391364) (lf 140203773452495) (lf 140203773452495)) (lf 1035926880811532340)) (node (node (lf 24741897609229) (lf 7305586267904576503816) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 909811792090529818) (lf 6107603027) (lf 6107603027)) (lf 69826371108926) (lf 9150611975841031946284))) (node (node (node (lf 1122313) (lf 14227783764) (lf 1122313) (lf 1122313)) (node (lf 140200551866543) (lf 8191246156226359771144) (lf 140200551866543) (lf 140200551866543)) (node (lf 12913288357382577635406) (lf 8191291208715307974694) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3342687)) (node (node (lf 12013756563) (lf 1117004865827684428) (lf 12013756563) (lf 12013756563)) (node (lf 1035941177416278150) (lf 936825695286984716) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66528037642343) (lf 936857586492899398) (lf 66528037642343) (lf 66528037642343)) (lf 1117002668079775816)) (node (node (lf 11476983971) (lf 9150621013826612281444) (lf 11476983971) (lf 11476983971)) (node (lf 13758980293) (lf 972859988789985302) (lf 13758980293) (lf 13758980293)) (node (lf 16175186096) (lf 8781650087062056714310) (lf 16175186096) (lf 16175186096)) (lf 1117002669220626504)) (node (node (lf 4228243495) (lf 7674539163777948139528) (lf 4228243495) (lf 4228243495)) (node (lf 14564368595) (lf 101166210138148) (lf 14564368595) (lf 14564368595)) (lf 3350935) (lf 136351522422836)))) (node (node (node (node (lf 286731) (lf 9371927873127721943092) (lf 286731) (lf 286731)) (node (lf 16174686383) (lf 7674593206973476683784) (lf 16174686383) (lf 16174686383)) (node (lf 66526426882133) (lf 104460584468516) (lf 66526426882133) (lf 66526426882133)) (lf 3277083)) (node (node (lf 95118293082253) (lf 136354743648356) (lf 95118293082253) (lf 95118293082253)) (node (lf 14161633475) (lf 828743704692031500) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 7453367404769078444074) (lf 15369789603) (lf 15369789603)) (lf 11543863340)) (node (node (lf 86871553228934) (lf 9150566961834990714964) (lf 86871553228934) (lf 86871553228934)) (node (lf 48933703852041) (lf 828753600833699860) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857656139978) (lf 8781532989073698357310) (lf 130857656139978) (lf 130857656139978)) (lf 1026940571136852058)) (node (node (lf 12416589961) (lf 7010393326728413020168) (lf 12416589961) (lf 12416589961)) (node (lf 16040730831) (lf 909828289865531414) (lf 16040730831) (lf 16040730831)) (lf 8121147479) (lf 1117019161895043174))) (node (node (node (lf 1335443) (lf 139650460008506) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 8191147077034557440008) (lf 1482805) (lf 1482805)) (node (lf 14564360392) (lf 8191120071929467584550) (lf 14564360392) (lf 14564360392)) (lf 3309867)) (node (node (lf 1695889) (lf 8855392028460266979400) (lf 1695889) (lf 1695889)) (node (lf 125908377182403) (lf 7969669056758351577100) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369781444) (lf 7674728336952530599984) (lf 15369781444) (lf 15369781444)) (lf 954865384912748602)) (node (node (lf 1270064576834265098) (lf 1035947767908483158) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 972891882211819656) (lf 7674701299961603538964) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 132507192090831) (lf 972881980096708670) (lf 132507192090831) (lf 132507192090831)) (lf 1117019160485757030)) (node (node (lf 129204227498147) (lf 7674512142180183867400) (lf 129204227498147) (lf 129204227498147)) (node (lf 132505178595529) (lf 7674755344256643710998) (lf 132505178595529) (lf 132505178595529)) (lf 8121024600) (lf 136350985551916))) (node (node (node (lf 13221568645) (lf 125357748158536) (lf 13221568645) (lf 13221568645)) (node (lf 34088820293674) (lf 855758702970912776) (lf 34088820293674) (lf 34088820293674)) (node (lf 1794253) (lf 7969849215037097885734) (lf 1794253) (lf 1794253)) (lf 3293511)) (node (node (lf 14027202705) (lf 9150620998433449492552) (lf 14027202705) (lf 14027202705)) (node (lf 56630151012419) (lf 7231979437793722482700) (lf 56630151012419) (lf 56630151012419)) (node (lf 135805726941351) (lf 882809992917844030) (lf 135805726941351) (lf 135805726941351)) (lf 14630469643)) (node (node (lf 12819095707) (lf 1144050653250650198) (lf 12819095707) (lf 12819095707)) (node (lf 8634058124478159274122) (lf 7969930269934786052116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9372026984762365821102) (lf 8781623064364780814404) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 13423050824)) (node (node (lf 96768634470540) (lf 8191029983444245594120) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916739) (lf 7453250302382673575962) (lf 14295916739) (lf 14295916739)) (lf 140204243271902) (lf 9372062976718496792620))) (node (node (node (lf 900799099506311300) (lf 128657088397396) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 139650796044446) (lf 8191264170624869285896) (lf 139650796044446) (lf 139650796044446)) (node (lf 139652943790238) (lf 8781650069469870669862) (lf 139652943790238) (lf 139652943790238)) (lf 3244399)) (node (node (lf 46732801122323) (lf 8634103159368411021388) (lf 46732801122323) (lf 46732801122323)) (node (lf 48933166964805) (lf 6124994653782087483412) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129454227529) (lf 936859785516154954) (lf 62129454227529) (lf 62129454227529)) (lf 1080976070084001868)) (node (node (lf 15235113123) (lf 9150666049822886068324) (lf 15235113123) (lf 15235113123)) (node (lf 14027432077) (lf 7231871356900223533078) (lf 14027432077) (lf 14027432077)) (node (lf 974931) (lf 8191327257303536304202) (lf 974931) (lf 974931)) (lf 116558702231636)) (node (node (lf 11879702695) (lf 765686706262540296) (lf 11879702695) (lf 11879702695)) (node (lf 14564368533) (lf 891806189405683748) (lf 14564368533) (lf 14564368533)) (lf 3293449) (lf 9371846808334429126708)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150611980239078457396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174686353) (lf 828755799051681800) (lf 16174686353) (lf 16174686353)) (node (lf 729175) (lf 107759119400996) (lf 729175) (lf 729175)) (lf 3195173)) (node (node (lf 7526974222789667537028) (lf 139653412798566) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 46734412128323) (lf 7453151215494289850380) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772442819) (lf 7674755355251759988778) (lf 15772442819) (lf 15772442819)) (lf 1116987274916986924)) (node (node (lf 1543675913) (lf 9150611997831264501844) (lf 1543675913) (lf 1543675913)) (node (lf 119310502125765) (lf 7453250299084138692628) (lf 119310502125765) (lf 119310502125765)) (node (lf 1071985919098699946) (lf 8191246185913173721150) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1117012563684425818)) (node (node (lf 12349390984) (lf 7674476113383164837896) (lf 12349390984) (lf 12349390984)) (node (lf 14966972615) (lf 101165136936982) (lf 14966972615) (lf 14966972615)) (lf 1040503) (lf 1117024659453182064))) (node (node (node (lf 1089541) (lf 9150539925943575281722) (lf 1089541) (lf 1089541)) (node (lf 12349513906) (lf 891813890416492552) (lf 12349513906) (lf 12349513906)) (node (lf 1794139) (lf 8191147093527231856678) (lf 1794139) (lf 1794139)) (lf 3244337)) (node (node (lf 1302663) (lf 1053952271081717832) (lf 1302663) (lf 1302663)) (node (lf 117111478853765) (lf 972854491231846412) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273482279) (lf 7674737344151785357360) (lf 57731273482279) (lf 57731273482279)) (lf 1080966174479351866)) (node (node (lf 102815008776339) (lf 1144034160575987798) (lf 102815008776339) (lf 102815008776339)) (node (lf 58829979639883) (lf 7674728321559367811092) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192058031) (lf 1071961172301643838) (lf 132507192058031) (lf 132507192058031)) (lf 1117024658312331376)) (node (node (lf 6862972516324592599178) (lf 5682272789415183171592) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1080978823360118984) (lf 8781559988681230073878) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 136905708208312) (lf 9150485875051465343020))) (node (node (node (lf 73735) (lf 139651399532616) (lf 73735) (lf 73735)) (node (lf 104466155454634) (lf 7674728314962298044424) (lf 104466155454634) (lf 104466155454634)) (node (lf 1679517) (lf 8191237165519779430438) (lf 1679517) (lf 1679517)) (lf 3178833)) (node (node (lf 1812127763) (lf 9371999941716876279880) (lf 1812127763) (lf 1812127763)) (node (lf 98531217821735768226848774) (lf 8191210129628363997196) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846502) (lf 972881985465417790) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 16107233392)) (node (node (lf 14966841503) (lf 9371981937213971415130) (lf 14966841503) (lf 14966841503)) (node (lf 42336231399437) (lf 8191327227616722354196) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913489) (lf 909835983359918150) (lf 62129856913489) (lf 62129856913489)) (lf 15302099044)) (node (node (lf 1433647) (lf 6125012661583527231496) (lf 1433647) (lf 1433647)) (node (lf 981901281160872082) (lf 936849887898239002) (lf 981901281160872082) (lf 981901281160872082)) (lf 1148553160883421374) (lf 112162266251316))) (node (node (node (lf 352267) (lf 15301640278) (lf 352267) (lf 352267)) (node (lf 1597507) (lf 8191291192222633558024) (lf 1597507) (lf 1597507)) (node (lf 6376071249) (lf 8191147095726255112234) (lf 6376071249) (lf 6376071249)) (lf 3252619)) (node (node (lf 117110136283283) (lf 9150621000632472748108) (lf 117110136283283) (lf 117110136283283)) (node (lf 57729796874311) (lf 7453160227091591118868) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960349040712) (lf 999913478834339920) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 1117009264881107028)) (node (node (lf 10773132750418740527108) (lf 9150666050922397696102) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436465223) (lf 8191102048734865047574) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 972891875701358672) (lf 679987) (lf 679987)) (lf 1117009266290393172)) (node (node (lf 12819226795) (lf 909801896485879816) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 93465468026916) (lf 52232775721031) (lf 52232775721031)) (lf 3244301) (lf 954862082821095476)))) (node (node (node (node (lf 1335429) (lf 9150666023434607001652) (lf 1335429) (lf 1335429)) (node (lf 3959857203) (lf 7674611221371986198536) (lf 3959857203) (lf 3959857203)) (node (lf 729173) (lf 999910174259494948) (lf 729173) (lf 729173)) (lf 3211559)) (node (node (lf 385035) (lf 139654083887216) (lf 385035) (lf 385035)) (node (lf 55531042086981) (lf 666609717644263436) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139264581) (lf 8781559999676346351658) (lf 57731139264581) (lf 57731139264581)) (lf 98965106901044)) (node (node (lf 5972877321) (lf 9371981933915436531796) (lf 5972877321) (lf 5972877321)) (node (lf 119310502125705) (lf 7674638249566820237332) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826572574823) (lf 7969903271426765963326) (lf 69826572574823) (lf 69826572574823)) (lf 1053967666459263076)) (node (node (lf 58827831877675) (lf 5534689829625983565832) (lf 58827831877675) (lf 58827831877675)) (node (lf 62127843434573) (lf 7674728322658879438870) (lf 62127843434573) (lf 62127843434573)) (lf 17114800375) (lf 102266124582956))) (node (node (node (lf 4630585349) (lf 9150611983537613340730) (lf 4630585349) (lf 4630585349)) (node (lf 4228276263) (lf 999900281473581064) (lf 4228276263) (lf 4228276263)) (node (lf 51683154018330) (lf 909828290939273254) (lf 51683154018330) (lf 51683154018330)) (lf 3350935)) (node (node (lf 1695903) (lf 8412697192288196706376) (lf 1695903) (lf 1695903)) (node (lf 8412670172896167502018) (lf 7453250294686092181516) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 65427989127207) (lf 8191264192615101841456) (lf 65427989127207) (lf 65427989127207)) (lf 13422362635)) (node (node (lf 8043492070650799079562) (lf 1144039658134208598) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 99740291233317385788735498) (lf 7674737328758622568468) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994831) (lf 891820485338775620) (lf 131407411994831) (lf 131407411994831)) (lf 11544002604)) (node (node (lf 8633913991695749628042) (lf 6493929528659879837704) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1080978823360086160) (lf 8191327228716233981974) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 69826438225983) (lf 9150539918246993887276))) (node (node (node (lf 1122439) (lf 125358016593996) (lf 1122439) (lf 1122439)) (node (lf 855786745484361882) (lf 8781532959386884407304) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6376087631) (lf 7674755353052736733222) (lf 6376087631) (lf 6376087631)) (lf 3211615)) (node (node (lf 14161191059) (lf 954875276960628812) (lf 14161191059) (lf 14161191059)) (node (lf 127007486189767) (lf 882782499758440460) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870067985174806694) (lf 891820490707484740) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 17046790270)) (node (node (lf 2885984291) (lf 9372026973210245202010) (lf 2885984291) (lf 2885984291)) (node (lf 43985633050636) (lf 7453178242589612261398) (lf 43985633050636) (lf 43985633050636)) (node (lf 62129789796432) (lf 936857581124190278) (lf 62129789796432) (lf 62129789796432)) (lf 16644276344)) (node (node (lf 7449485359) (lf 7010456377123196321800) (lf 7449485359) (lf 7449485359)) (node (lf 48384216547396) (lf 7453376403172240179226) (lf 48384216547396) (lf 48384216547396)) (lf 3227907) (lf 125356405981236))) (node (node (node (lf 1400971) (lf 125358956118106) (lf 1400971) (lf 1400971)) (node (lf 5570650179) (lf 999873891047030792) (lf 5570650179) (lf 5570650179)) (node (lf 6308954192) (lf 7231979454286396899370) (lf 6308954192) (lf 6308954192)) (lf 98966516621364)) (node (node (lf 810733704834072708) (lf 1026937269984608340) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 57729259986953) (lf 675621314945531924) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 118759604682840) (lf 1925227) (lf 1925227)) (lf 119856096297046)) (node (node (lf 10847144907794593103878) (lf 9372063010803357253738) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989323) (lf 7305703369191469744150) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 8781650096957661364312) (lf 2023603) (lf 2023603)) (lf 136349911810134)) (node (node (lf 16040583343) (lf 1071931485487136776) (lf 16040583343) (lf 16040583343)) (node (lf 47834326425623) (lf 111063023042596) (lf 47834326425623) (lf 47834326425623)) (lf 3162383) (lf 981883680853770292))))) (node (node (node (node (node (lf 155653) (lf 1144013269855027252) (lf 155653) (lf 155653)) (node (lf 167133284016174) (lf 7231871349203642138632) (lf 167133284016174) (lf 167133284016174)) (node (lf 4353854988144777674774) (lf 936853181466918948) (lf 4353854988144777674774) (lf 4353854988144777674774)) (lf 3326223)) (node (node (lf 9887797121270128132100) (lf 126459138850916) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 13624729795) (lf 6124985642184786214924) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 855777394668585002) (lf 15504023779) (lf 15504023779)) (lf 125354795688036)) (node (node (lf 712727) (lf 1144030862041071700) (lf 712727) (lf 712727)) (node (lf 48933166948361) (lf 909808493555646484) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411962059) (lf 7969876249829001691198) (lf 131407411962059) (lf 131407411962059)) (lf 136348770959446)) (node (node (lf 12416589991) (lf 6124949611188743929864) (lf 12416589991) (lf 12416589991)) (node (lf 14027448523) (lf 855785094336987158) (lf 14027448523) (lf 14027448523)) (lf 2023543) (lf 1080989265364385892))) (node (node (node (lf 1204363) (lf 125356808634426) (lf 1204363) (lf 1204363)) (node (lf 12550824099) (lf 7305703361494888349704) (lf 12550824099) (lf 12550824099)) (node (lf 8120901705) (lf 6494019617145101828134) (lf 8120901705) (lf 8120901705)) (lf 3195179)) (node (node (lf 1187975) (lf 9150503904843137646664) (lf 1187975) (lf 1187975)) (node (lf 112713432342723) (lf 7231799293808627335180) (lf 112713432342723) (lf 112713432342723)) (node (lf 55531914428452) (lf 7969849220534656024624) (lf 55531914428452) (lf 55531914428452)) (lf 1144013270459334708)) (node (node (lf 1269787) (lf 9372026969911710318676) (lf 1269787) (lf 1269787)) (node (lf 972891882211819716) (lf 936849887495585812) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 110621361574202983892762670) (lf 936853183077679166) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1053968765970890854)) (node (node (lf 102816082665643) (lf 7010429355525432049672) (lf 102816082665643) (lf 102816082665643)) (node (lf 7583965257) (lf 8191246163922941165590) (lf 7583965257) (lf 7583965257)) (lf 66528373178456) (lf 119858310889516))) (node (node (node (lf 4630814725) (lf 116561655005256) (lf 4630814725) (lf 4630814725)) (node (lf 1531963) (lf 7674701293364533772296) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 1071957877524906022) (lf 122610245001371) (lf 122610245001371)) (lf 3211591)) (node (node (lf 14026940557) (lf 9371972920119112007752) (lf 14026940557) (lf 14026940557)) (node (lf 8412670172896167501956) (lf 792710507210866700) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143526567) (lf 8191327243009885143088) (lf 131407143526567) (lf 131407143526567)) (lf 14228217940)) (node (node (lf 10537312397) (lf 1144042956669141078) (lf 10537312397) (lf 10537312397)) (node (lf 8634004080183119200394) (lf 7969903248337021779988) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9372026984762366017742) (lf 936856481612562500) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 1053941279321047092)) (node (node (lf 26941055082509) (lf 7453160220494521352200) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 6494001596149522546714) (lf 5704933395) (lf 5704933395)) (lf 140204310388959) (lf 9150620983040286703660))) (node (node (node (lf 1188989884648439812) (lf 119860995244116) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 140200551866527) (lf 891787499989942280) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699612319) (lf 8191327237512327004198) (lf 140202699612319) (lf 140202699612319)) (lf 3228009)) (node (node (lf 14161240211) (lf 1144026463994560588) (lf 14161240211) (lf 14161240211)) (node (lf 1035941177349128326) (lf 8191327223218675843084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454243913) (lf 999907981276201030) (lf 62129454243913) (lf 62129454243913)) (lf 1144024265575612488)) (node (node (lf 12013854883) (lf 9371981942711529554020) (lf 12013854883) (lf 12013854883)) (node (lf 112713566560397) (lf 6272640665065582018582) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124760752) (lf 7969930299621600002122) (lf 132507124760752) (lf 132507124760752)) (lf 1080976071224852556)) (node (node (lf 7449468967) (lf 8191047997842755108872) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 891803990382395428) (lf 119311307530389) (lf 119311307530389)) (lf 3178761) (lf 139650057355316)))) (node (node (node (node (lf 548875) (lf 8486529193584326639668) (lf 548875) (lf 548875)) (node (lf 11879686289) (lf 8191102041038283653128) (lf 11879686289) (lf 11879686289)) (node (lf 5973401685) (lf 1071961172301299748) (lf 5973401685) (lf 5973401685)) (lf 3293467)) (node (node (lf 112711552868493) (lf 139653278580836) (lf 112711552868493) (lf 112711552868493)) (node (lf 15235375299) (lf 7010429357724455305228) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 882798992432857130) (lf 15772475619) (lf 15772475619)) (lf 94567328825388)) (node (node (lf 10134634630) (lf 9371927890719907987540) (lf 10134634630) (lf 10134634630)) (node (lf 57729796874249) (lf 7453232284685629177876) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857656139946) (lf 7453376422963449479230) (lf 130857656139946) (lf 130857656139946)) (lf 1035947770391609434)) (node (node (lf 101166882275464) (lf 7231754255613330292744) (lf 101166882275464) (lf 101166882275464)) (node (lf 13893198023) (lf 936849887629803542) (lf 13893198023) (lf 13893198023)) (lf 991351) (lf 1144040759659315302))) (node (node (node (lf 1597587) (lf 7527172404258653405242) (lf 1597587) (lf 1597587)) (node (lf 3557179428) (lf 8781442887394336833544) (lf 3557179428) (lf 3557179428)) (node (lf 16644776148) (lf 828759099599880230) (lf 16644776148) (lf 16644776148)) (lf 3326251)) (node (node (lf 1302667) (lf 9150539933640156676168) (lf 1302667) (lf 1302667)) (node (lf 117111747322053) (lf 7453178237092054122508) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369781444) (lf 8191237171017337569328) (lf 15369781444) (lf 15369781444)) (lf 102263910219834)) (node (node (lf 10404369013426299748362) (lf 1053962166686400598) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 972891882211803272) (lf 7969849205141493235732) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 132507192090799) (lf 8781623061066245931070) (lf 132507192090799) (lf 132507192090799)) (lf 1144040758518464614)) (node (node (lf 129205167038635) (lf 7969660047360073564168) (lf 129205167038635) (lf 129205167038635)) (node (lf 132505178579145) (lf 7969903249436533407766) (lf 132505178579145) (lf 132505178579145)) (lf 136905775325369) (lf 139649520484396))) (node (node (node (lf 10000375941) (lf 126457259802696) (lf 10000375941) (lf 10000375941)) (node (lf 105015911276715) (lf 8781505937789120135176) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794205) (lf 8191210143922015158310) (lf 1794205) (lf 1794205)) (lf 3342663)) (node (node (lf 936845489248239752) (lf 9371981927318366765128) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 98530627489893313900199942) (lf 7305766414088694906892) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 891817192172601406) (lf 131407143297191) (lf 131407143297191)) (lf 15301927012)) (node (node (lf 14966579355) (lf 9150612001129799385178) (lf 14966579355) (lf 14966579355)) (node (lf 1679437) (lf 8191291198819703324692) (lf 1679437) (lf 1679437)) (node (lf 9372026984762097385646) (lf 999906876395864132) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 14228357204)) (node (node (lf 96768634470540) (lf 675614717875765256) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916691) (lf 7453277323980437848090) (lf 14295916691) (lf 14295916691)) (lf 140204243271870) (lf 102266661453876))) (node (node (node (lf 1138699) (lf 136353669906516) (lf 1138699) (lf 1138699)) (node (lf 1144019321196232862) (lf 909801898499457032) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1144036915530023070) (lf 7010555475006696325162) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3285391)) (node (node (lf 5704687637) (lf 8855464088253328293964) (lf 5704687637) (lf 5704687637)) (node (lf 57729259987013) (lf 828744804740546580) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 972888582535184458) (lf 66527500738633) (lf 66527500738633)) (lf 1117004867103031372)) (node (node (lf 1017911383730471075) (lf 9372026978707803340900) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 936861435992506508) (lf 7305658333195195957270) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974899) (lf 8781650089261079969866) (lf 974899) (lf 974899)) (lf 981901277469032532)) (node (node (lf 12819243183) (lf 792708304429416456) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 909820588183601188) (lf 119311307415701) (lf 119311307415701)) (lf 3326217) (lf 7822338320538517733428)))) (node (node (node (node (lf 1106053) (lf 8855473082258443518004) (lf 1106053) (lf 1106053)) (node (lf 1080961229026328720) (lf 7010528434717234380808) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8120901719) (lf 936857579513495588) (lf 8120901719) (lf 8120901719)) (lf 3227941)) (node (node (lf 7527046280383705464964) (lf 136355146301546) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 46734412161093) (lf 7674512144379207122956) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442787) (lf 7969903260431649685546) (lf 15772442787) (lf 15772442787)) (lf 12080701492)) (node (node (lf 5972877333) (lf 8634112170965712289876) (lf 5972877333) (lf 5972877333)) (node (lf 110514274869385) (lf 7674611227969055965204) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 891817186803892286) (lf 1957999) (lf 1957999)) (lf 1144034161180262490)) (node (node (lf 101166882275464) (lf 7969624018563054534664) (lf 101166882275464) (lf 101166882275464)) (node (lf 16040714439) (lf 7453340372176197894166) (lf 16040714439) (lf 16040714439)) (lf 7986798679) (lf 1144050655263965304))) (node (node (node (lf 872488965) (lf 1116994970223034426) (lf 872488965) (lf 872488965)) (node (lf 101167217918100) (lf 909828288926007304) (lf 101167217918100) (lf 101167217918100)) (node (lf 52232909840411) (lf 855785095410728998) (lf 52232909840411) (lf 52232909840411)) (lf 3309873)) (node (node (lf 1433735) (lf 1080973869248593992) (lf 1433735) (lf 1433735)) (node (lf 125907571875973) (lf 76972793561100) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616135) (lf 8191246178216592326704) (lf 61029942616135) (lf 61029942616135)) (lf 1116994971498381370)) (node (node (lf 120407194820755) (lf 1053967664244621398) (lf 120407194820755) (lf 120407194820755)) (node (lf 99739700883462732043010058) (lf 7969876226739257507860) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203907735759) (lf 7674737355146901635140) (lf 140203907735759) (lf 140203907735759)) (lf 1144046256076603504)) (node (node (lf 8633859947400709554314) (lf 675614713312362504) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 941365585509941392) (lf 7969930271034297679894) (lf 941365585509941392) (lf 941365585509941392)) (lf 136905708208312) (lf 9150503889449974857772))) (node (node (node (lf 188423) (lf 116561923440716) (lf 188423) (lf 188423)) (node (lf 104466155454618) (lf 7969876220142187741192) (lf 104466155454618) (lf 104466155454618)) (node (lf 119860996178076) (lf 7453376409769309945894) (lf 119860996178076) (lf 119860996178076)) (lf 3211601)) (node (node (lf 10134659219) (lf 9150666034429723279432) (lf 10134659219) (lf 10134659219)) (node (lf 98531217821735768159698950) (lf 855760901994168332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071983720075411622) (lf 999903583229689918) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 16644104312)) (node (node (lf 999903581552459926) (lf 9150639022727563657306) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535388872717) (lf 972858890352525332) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913457) (lf 8781560015069509140550) (lf 62129856913457) (lf 62129856913457)) (lf 15436316774)) (node (node (lf 3288719403) (lf 6272586614173472079880) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 7453340374375221149722) (lf 1744981) (lf 1744981)) (lf 3162371) (lf 116560312827956))) (node (node (node (lf 614411) (lf 15704342614) (lf 614411) (lf 614411)) (node (lf 4765294659) (lf 936823496263729160) (lf 4765294659) (lf 4765294659)) (node (lf 778329) (lf 792726999885283370) (lf 778329) (lf 778329)) (lf 3187075)) (node (node (lf 99516339626117) (lf 9150639015030982262860) (lf 99516339626117) (lf 99516339626117)) (node (lf 44535120453641) (lf 7674521155976508391444) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196222757368004680) (lf 114361558171728) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 1117009265149542484)) (node (node (lf 10773348923200854310916) (lf 9372026979807314968678) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6376005711) (lf 747680008495218710) (lf 6376005711) (lf 6376005711)) (node (lf 64877763379250) (lf 8781623070961850581072) (lf 64877763379250) (lf 64877763379250)) (lf 119857237147734)) (node (node (lf 16040452267) (lf 936823494652755976) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 909823886718533668) (lf 52232775720983) (lf 52232775720983)) (lf 3260685) (lf 8043735278220454035508)))) (node (node (node (node (lf 1597573) (lf 9372062981116543303732) (lf 1597573) (lf 1597573)) (node (lf 483379) (lf 8191120055436793167880) (lf 483379) (lf 483379)) (node (lf 8120901717) (lf 114356189265956) (lf 8120901717) (lf 8120901717)) (lf 3227943)) (node (node (lf 385031) (lf 139654620758136) (lf 385031) (lf 385031)) (node (lf 46734412128261) (lf 8781316788803793485836) (lf 46734412128261) (lf 46734412128261)) (node (lf 57731139264549) (lf 972870984980430890) (lf 57731139264549) (lf 57731139264549)) (lf 1035926879670681652)) (node (node (lf 172041) (lf 8855491114249139077204) (lf 172041) (lf 172041)) (node (lf 119311039013061) (lf 855785094202769428) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129856897071) (lf 8191264200311683235902) (lf 62129856897071) (lf 62129856897071)) (lf 1080989264223535204)) (node (node (lf 58827026554915) (lf 5682263782215928414216) (lf 58827026554915) (lf 58827026554915)) (node (lf 62127843434569) (lf 882787997316579350) (lf 62127843434569) (lf 62127843434569)) (lf 16712130791) (lf 9150422824656682041388))) (node (node (node (lf 1409392645) (lf 9150620990736868098106) (lf 1409392645) (lf 1409392645)) (node (lf 4228177943) (lf 101164197412872) (lf 4228177943) (lf 4228177943)) (node (lf 50033282596890) (lf 936849888703545382) (lf 50033282596890) (lf 50033282596890)) (lf 3178821)) (node (node (lf 1695919) (lf 9371927884122838220872) (lf 1695919) (lf 1695919)) (node (lf 7822338331541218279556) (lf 7969759128750899150860) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273252903) (lf 909823888732012592) (lf 57731273252903) (lf 57731273252903)) (lf 13422911560)) (node (node (lf 8043618171440365453450) (lf 1080990361923141718) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129206375243971) (lf 7969885233938512265236) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994799) (lf 7674755369545411149892) (lf 131407411994799) (lf 131407411994799)) (lf 1116987276057837612)) (node (node (lf 1417261) (lf 828744803935240200) (lf 1417261) (lf 1417261)) (node (lf 1080978823225868432) (lf 972859989864153110) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 69826908110942) (lf 1116987273641639980))) (node (node (node (lf 1237127) (lf 128656551526476) (lf 1237127) (lf 1237127)) (node (lf 1564735) (lf 7453376393276635529224) (lf 1564735) (lf 1564735)) (node (lf 8523604059) (lf 8191264187117543702566) (lf 8523604059) (lf 8523604059)) (lf 3244383)) (node (node (lf 10403111059) (lf 8043735291414593568844) (lf 10403111059) (lf 10403111059)) (node (lf 927851487757353094) (lf 7674737324360576057356) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129454243941) (lf 936856486981271620) (lf 62129454243941) (lf 62129454243941)) (lf 109960223178824)) (node (node (lf 3422855203) (lf 9372063002007264231514) (lf 3422855203) (lf 3422855203)) (node (lf 114912724082885) (lf 765694402843934742) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129789796400) (lf 8191327255104513048646) (lf 62129789796400) (lf 62129789796400)) (lf 17046929534)) (node (node (lf 3154468903) (lf 7231817306008113594376) (lf 3154468903) (lf 3154468903)) (node (lf 48384216547348) (lf 7674755346455666966554) (lf 48384216547348) (lf 48384216547348)) (lf 3252619) (lf 126455917625396))) (node (node (node (lf 1663115) (lf 126458467762266) (lf 1663115) (lf 1663115)) (node (lf 13356277955) (lf 1071931485487693832) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 7305766430581369323562) (lf 1859683) (lf 1859683)) (lf 1277963)) (node (node (lf 954848892909928580) (lf 1035944469373567060) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 48933703852101) (lf 7453178241490100633620) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 122058139566174) (lf 61030076604459) (lf 61030076604459)) (lf 125353654517846)) (node (node (lf 11745419427) (lf 9372063014101892137072) (lf 11745419427) (lf 11745419427)) (node (lf 7449731147) (lf 7453277321781414592534) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 1071975465952804952) (lf 1859795) (lf 1859795)) (lf 139648446742614)) (node (node (lf 1450033) (lf 6272640657369000624136) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 122058139484196) (lf 52232641372183) (lf 52232641372183)) (lf 3211535) (lf 1026919677798563892))))) (node (node (node (node (node (lf 286725) (lf 8412697181293080428596) (lf 286725) (lf 286725)) (node (lf 11879702701) (lf 7305658325498614562824) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 972881979022753828) (lf 1777753) (lf 1777753)) (lf 3195163)) (node (node (lf 1207006484530044938) (lf 128658162139236) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 14161600707) (lf 6272559594774731063308) (lf 14161600707) (lf 14161600707)) (node (lf 15772459235) (lf 8781505956480817807402) (lf 15772459235) (lf 15772459235)) (lf 136349911933048)) (node (node (lf 5838659603) (lf 8412697198885266473044) (lf 5838659603) (lf 5838659603)) (node (lf 57729259970569) (lf 936830091722522644) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411962027) (lf 8191237178713918963774) (lf 131407411962027) (lf 131407411962027)) (lf 139647037456470)) (node (node (lf 11879637129) (lf 6272523563778688778248) (lf 11879637129) (lf 11879637129)) (node (lf 14027448519) (lf 882806692101259286) (lf 14027448519) (lf 14027448519)) (lf 8523817079) (lf 1117018062383415396))) (node (node (node (lf 1335435) (lf 126456320278586) (lf 1335435) (lf 1335435)) (node (lf 12550824083) (lf 7453277314084833198088) (lf 12550824083) (lf 12550824083)) (node (lf 136903762026697) (lf 828755801064947750) (lf 136903762026697) (lf 136903762026697)) (lf 3244331)) (node (node (lf 1302673) (lf 954873077937373256) (lf 1302673) (lf 1302673)) (node (lf 117111478853827) (lf 7453160222693544607756) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369781444) (lf 7305793455477668479024) (lf 15369781444) (lf 15369781444)) (lf 12483387450)) (node (node (lf 1270046982567772170) (lf 9372062998708729348180) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 936859236700815496) (lf 101165002719252) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507192090855) (lf 8781587032269226901566) (lf 132507192090855) (lf 132507192090855)) (lf 1080990363735162982)) (node (node (lf 129204361732267) (lf 7305577260705321746440) (lf 129204361732267) (lf 129204361732267)) (node (lf 12396716465226540220488) (lf 891795196571336726) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 8121139304) (lf 125355869110316))) (node (node (node (lf 9463472261) (lf 13422477384) (lf 9463472261) (lf 9463472261)) (node (lf 34638576050203) (lf 7969849198544423469064) (lf 34638576050203) (lf 34638576050203)) (node (lf 999919527894007962) (lf 7305766428382346068006) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227975)) (node (node (lf 11879456905) (lf 8634112164368642523208) (lf 11879456905) (lf 11879456905)) (node (lf 1630279) (lf 909828289194442764) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 972874283515314224) (lf 127008828350631) (lf 127008828350631)) (lf 1106006)) (node (node (lf 86321998758028) (lf 1117024657037197398) (lf 86321998758028) (lf 86321998758028)) (node (lf 8634058124478226456714) (lf 8191264177221939052564) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9372026984762366017710) (lf 8191327254005001420868) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 1116991674104348724)) (node (node (lf 97318390292621) (lf 7674521149379438624776) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 828753601236353050) (lf 6107619411) (lf 6107619411)) (lf 140204310257855) (lf 9150638997438796218412))) (node (node (node (lf 13490004101) (lf 125358553464916) (lf 13490004101) (lf 13490004101)) (node (lf 105015844126878) (lf 8781541966586139164680) (lf 105015844126878) (lf 105015844126878)) (node (lf 139652943790286) (lf 972868785957175334) (lf 139652943790286) (lf 139652943790286)) (lf 3309929)) (node (node (lf 7748434236364146507923) (lf 9150566957436944203852) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1646665) (lf 972854492306014220) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 108864000032838) (lf 66527500755017) (lf 66527500755017)) (lf 1026932874555457612)) (node (node (lf 15235080355) (lf 8855491123045232099428) (lf 15235080355) (lf 15235080355)) (node (lf 14027432133) (lf 6494001593950499291158) (lf 14027432133) (lf 14027432133)) (node (lf 16174940336) (lf 8191291228506517274698) (lf 16174940336) (lf 16174940336)) (lf 1117004868243882060)) (node (node (lf 7449600047) (lf 693629116385280008) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 909818389160312868) (lf 117112149942421) (lf 117112149942421)) (lf 3211529) (lf 7527172400960118521908)))) (node (node (node (node (lf 286739) (lf 8634103146174271488052) (lf 286739) (lf 286739)) (node (lf 16174686381) (lf 8781397851398063046664) (lf 16174686381) (lf 16174686381)) (node (lf 5973401673) (lf 891820483057057828) (lf 5973401673) (lf 5973401673)) (lf 3326235)) (node (node (lf 95118293049477) (lf 131956831289446) (lf 95118293049477) (lf 95118293049477)) (node (lf 8338874188302428700867) (lf 7231790286609372577804) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 7453376411968333201450) (lf 15504007363) (lf 15504007363)) (lf 1080958477897957420)) (node (node (lf 10604437638) (lf 8634103163766457532500) (lf 10604437638) (lf 10604437638)) (node (lf 57730333745161) (lf 7674593213570546450452) (lf 57730333745161) (lf 57730333745161)) (node (lf 130857655943338) (lf 7674737351848366751806) (lf 130857655943338) (lf 130857655943338)) (lf 1080983766665396314)) (node (node (lf 12349472934) (lf 7305541231908302716936) (lf 12349472934) (lf 12349472934)) (node (lf 14966972619) (lf 972878684648833046) (lf 14966972619) (lf 14966972619)) (lf 8523800679) (lf 1117021360918298730))) (node (node (node (lf 1597603) (lf 8043681238323460374586) (lf 1597603) (lf 1597603)) (node (lf 3557179412) (lf 855785093397463048) (lf 3557179412) (lf 3557179412)) (node (lf 16644776136) (lf 7010555472807673069606) (lf 16644776136) (lf 16644776136)) (lf 3178801)) (node (node (lf 1433739) (lf 981894675970048072) (lf 1433739) (lf 1433739)) (node (lf 125907840344261) (lf 891789696731217932) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876164) (lf 882802290967740464) (lf 1876164) (lf 1876164)) (lf 981886982677020730)) (node (node (lf 102815008792731) (lf 1080983764853276758) (lf 102815008792731) (lf 102815008792731)) (node (lf 1663051) (lf 7305793440084505690132) (lf 1663051) (lf 1663051)) (node (lf 140203907735783) (lf 999903577860980798) (lf 140203907735783) (lf 140203907735783)) (lf 1080992562758418538)) (node (node (lf 129204361715875) (lf 8191020976244990836744) (lf 129204361715875) (lf 129204361715875)) (node (lf 132505178579089) (lf 8191264178321450680342) (lf 132505178579089) (lf 132505178579089)) (lf 16712122584) (lf 7527172396562072010796))) (node (node (node (lf 13221601413) (lf 128656283091016) (lf 13221601413) (lf 13221601413)) (node (lf 105015911211163) (lf 7305793433487435923464) (lf 105015911211163) (lf 105015911211163)) (node (lf 1745101) (lf 855775195645329446) (lf 1745101) (lf 1745101)) (lf 3195211)) (node (node (lf 1204243) (lf 8855491107652069310536) (lf 1204243) (lf 1204243)) (node (lf 98531217785703672605851654) (lf 7453340366678639755276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 909831590682116158) (lf 135805189808295) (lf 135805189808295)) (lf 15436144742)) (node (node (lf 12819095703) (lf 9371972930014716657754) (lf 12819095703) (lf 12819095703)) (node (lf 44535388921925) (lf 936830093333495828) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372022478413690945710) (lf 7674755370644922777670) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 1278038)) (node (node (lf 11611226252) (lf 8781325793804024987656) (lf 11611226252) (lf 11611226252)) (node (lf 14698569923) (lf 8191147086930162090010) (lf 14698569923) (lf 14698569923)) (lf 140204243140798) (lf 9150422829054728552500))) (node (node (node (lf 106507) (lf 139652204838996) (lf 106507) (lf 106507)) (node (lf 139650795946142) (lf 8781559980984648679432) (lf 139650795946142) (lf 139650795946142)) (node (lf 139652943691934) (lf 7453277332776530870314) (lf 139652943691934) (lf 139652943691934)) (lf 3309935)) (node (node (lf 46732801122309) (lf 9150611993433217990732) (lf 46732801122309) (lf 46732801122309)) (node (lf 40136939708425) (lf 7231799298206673846292) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 111063023288394) (lf 66528037642313) (lf 66528037642313)) (lf 116557292945492)) (node (node (lf 29140078338083) (lf 9372063007504822370404) (lf 29140078338083) (lf 29140078338083)) (node (lf 1695823) (lf 7453232285785140805654) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 1071967769371410506) (lf 811091) (lf 811091)) (lf 1035944472997576788)) (node (node (lf 16040468655) (lf 855758700152127496) (lf 16040468655) (lf 16040468655)) (node (lf 14295802005) (lf 936842186350477348) (lf 14295802005) (lf 14295802005)) (lf 3178765) (lf 8043699249423435006004)))) (node (node (node (node (lf 1138821) (lf 9150620987438333214772) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 7305676339897124077576) (lf 1466419) (lf 1466419)) (node (lf 5973385289) (lf 999907975236206628) (lf 5973385289) (lf 5973385289)) (lf 3326245)) (node (node (lf 7527046286980976582794) (lf 139653681234026) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 55530505183301) (lf 7969660049559096819724) (lf 55530505183301) (lf 55530505183301)) (node (lf 8634112179769926238370) (lf 8191264189316566958122) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 12080734260)) (node (node (lf 188425) (lf 8855473099850629562452) (lf 188425) (lf 188425)) (node (lf 119311039013063) (lf 765693307493105684) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129856929895) (lf 8781541996272953114686) (lf 62129856929895) (lf 62129856929895)) (lf 1035953267681312868)) (node (node (lf 12349472904) (lf 8190984947447971807240) (lf 12349472904) (lf 12349472904)) (node (lf 16040845519) (lf 7969849206241004863510) (lf 16040845519) (lf 16040845519)) (lf 974951) (lf 98967589650476))) (node (node (node (lf 1409359877) (lf 8486529196882861523002) (lf 1409359877) (lf 1409359877)) (node (lf 12148162708) (lf 936849886690279432) (lf 12148162708) (lf 12148162708)) (node (lf 51683154083914) (lf 882806693175001126) (lf 51683154083914) (lf 51683154083914)) (lf 3211583)) (node (node (lf 1695879) (lf 1117002666804428872) (lf 1695879) (lf 1695879)) (node (lf 125908377247941) (lf 828753600296828940) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 891809490222497840) (lf 61029942616103) (lf 61029942616103)) (lf 1144016569262653498)) (node (node (lf 120409073901723) (lf 1080989262411497558) (lf 120409073901723) (lf 120409073901723)) (node (lf 99740291179273090748661770) (lf 882786897804951572) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203907735727) (lf 7969885260326791331908) (lf 140203907735727) (lf 140203907735727)) (lf 1144050653854679160)) (node (node (lf 8633913991695816810634) (lf 6124994647185017716744) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8855378520966094717072) (lf 8191291199919214952470) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16711876792) (lf 954857684774584364))) (node (node (node (lf 319495) (lf 13690912844) (lf 319495) (lf 319495)) (node (lf 104466155389082) (lf 8191237149027105013768) (lf 104466155389082) (lf 104466155389082)) (node (lf 1826911) (lf 8191246172719034187814) (lf 1826911) (lf 1826911)) (lf 3244369)) (node (node (lf 10403094675) (lf 9372026963314640552008) (lf 10403094675) (lf 10403094675)) (node (lf 113812943986883) (lf 7305793435686459179020) (lf 113812943986883) (lf 113812943986883)) (node (lf 1108012517094375590) (lf 104465953521726) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 16644137080)) (node (node (lf 1335331) (lf 9371999951612480929882) (lf 1335331) (lf 1335331)) (node (lf 43985633099844) (lf 999880488116797460) (lf 43985633099844) (lf 43985633099844)) (node (lf 62129856716849) (lf 7969930297422576746566) (lf 62129856716849) (lf 62129856716849)) (lf 15704752234)) (node (node (lf 3288719399) (lf 6493947543058389352456) (lf 3288719399) (lf 3288719399)) (node (lf 48933972369429) (lf 7674728324857902694426) (lf 48933972369429) (lf 48933972369429)) (lf 3187075) (lf 12080300084))) (node (node (node (lf 1155211) (lf 16643981398) (lf 1155211) (lf 1155211)) (node (lf 5033746499) (lf 8191327221019652587528) (lf 5033746499) (lf 5033746499)) (node (lf 778321) (lf 909828291207708714) (lf 778321) (lf 778321)) (lf 3219847)) (node (node (lf 117110136348821) (lf 9150666036628746534988) (lf 117110136348821) (lf 117110136348821)) (node (lf 57730333745223) (lf 7969669061156398088212) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196226605860044872) (lf 1071971072872398928) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 1144030862645379156)) (node (node (lf 10773348927598900822020) (lf 9372063008604333998182) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7449747535) (lf 6494019608349008805910) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 999913473465630800) (lf 2023651) (lf 2023651)) (lf 126454307012694)) (node (node (lf 12819226791) (lf 972852292208590856) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 972874282441244708) (lf 48934106488855) (lf 48934106488855)) (lf 3293453) (lf 8634031088580233429044)))) (node (node (node (node (lf 1138823) (lf 109963645616186) (lf 1138823) (lf 1138823)) (node (lf 12550840499) (lf 8781415865796572561416) (lf 12550840499) (lf 12550840499)) (node (lf 8120901705) (lf 999917870841004068) (lf 8120901705) (lf 8120901705)) (lf 3309863)) (node (node (lf 647215) (lf 8043699260418551283784) (lf 647215) (lf 647215)) (node (lf 97926090784102505085681668) (lf 675616912335618060) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 855785096081817648) (lf 57731139018789) (lf 57731139018789)) (lf 1080962875944468532)) (node (node (lf 729109) (lf 9150639019429028773972) (lf 729109) (lf 729109)) (node (lf 114912455598217) (lf 882806691967041556) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826572574799) (lf 909831585313407038) (lf 69826572574799) (lf 69826572574799)) (lf 1117018060974129252)) (node (node (lf 90067113590792198824411146) (lf 6124985639985762959368) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7583965263) (lf 7453376400973216923670) (lf 7583965263) (lf 7583965263)) (lf 17114783975) (lf 109962706092076))) (node (node (node (lf 2483134469) (lf 9150639005135377612858) (lf 2483134469) (lf 2483134469)) (node (lf 64875347197974) (lf 1071957875511640072) (lf 64875347197974) (lf 64875347197974)) (node (lf 14698504347) (lf 972878685722574886) (lf 14698504347) (lf 14698504347)) (lf 3195205)) (node (node (lf 7600842271574581133446) (lf 8486529204579442917448) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8412634141899923931268) (lf 765688909446594572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808136231) (lf 8781560002974881234992) (lf 61029808136231) (lf 61029808136231)) (lf 13690830855)) (node (node (lf 8043618172539877081226) (lf 1117019159478976598) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 129206509461699) (lf 8191246162823429537812) (lf 129206509461699) (lf 129206509461699)) (node (lf 140203773485263) (lf 909834883848290372) (lf 140203773485263) (lf 140203773485263)) (lf 12080873524)) (node (node (lf 26941055131685) (lf 7010438362724686807048) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 999881587628425238) (lf 1728595) (lf 1728595)) (lf 69826908110910) (lf 8486529189186280128556))) (node (node (node (lf 1368199) (lf 136353133035596) (lf 1368199) (lf 1368199)) (node (lf 8523341883) (lf 7674737322161552801800) (lf 8523341883) (lf 8523341883)) (node (lf 8523604055) (lf 909818391173873702) (lf 8523604055) (lf 8523604055)) (lf 3277151)) (node (node (lf 12013723795) (lf 8855392030659290234956) (lf 12013723795) (lf 12013723795)) (node (lf 8486430125394151096454) (lf 8191246158425383026700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 107764488405060) (lf 66527500755045) (lf 66527500755045)) (lf 1026930672914726923)) (node (node (lf 6644080675) (lf 8634112179761805312100) (lf 6644080675) (lf 6644080675)) (node (lf 14027432139) (lf 792716001010810902) (lf 14027432139) (lf 14027432139)) (node (lf 132507191877809) (lf 972886378143219782) (lf 132507191877809) (lf 132507191877809)) (lf 1035937875927810120)) (node (node (lf 4228243499) (lf 7305604282303086018568) (lf 4228243499) (lf 4228243499)) (node (lf 46734747664404) (lf 909811794104107034) (lf 46734747664404) (lf 46734747664404)) (lf 3318163) (lf 128654940913716))) (node (node (node (lf 1155085) (lf 128657491050586) (lf 1155085) (lf 1155085)) (node (lf 13624713411) (lf 5534689831825006821388) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 7453340383171314171946) (lf 6913040483) (lf 6913040483)) (lf 1278091)) (node (node (lf 954862087519248530) (lf 1053958868151484500) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 57729796874309) (lf 693635713455046676) (lf 57729796874309) (lf 57729796874309)) (node (lf 60480320979018) (lf 130854232637544) (lf 60480320979018) (lf 60480320979018)) (lf 126452897726550)) (node (node (lf 15503515811) (lf 5460866824533992112136) (lf 15503515811) (lf 15503515811)) (node (lf 6375989319) (lf 7969786155846221561878) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 1071978764487688286) (lf 1859763) (lf 1859763)) (lf 1117012564825276506)) (node (node (lf 167129056133164) (lf 6494001586253917896712) (lf 167129056133164) (lf 167129056133164)) (node (lf 4353854988144777773126) (lf 882809985133166628) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3244303) (lf 1035926877187522612))))))
set_option maxRecDepth 524288 in
private def p23516 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x147c0ec85e908b62f2c038817b1576042401982ca82132aec5e5807100ae01742ef80d50212029c0a8806b192e2fb40ff8e608bbf2aec589803d179601c4165ce03038a2fb20bdc1d9008e03045e5807100ae01740358bed193205640bd80d50212054464b81ff1bda12f4647831b08ea32520ffc37506fe324c18c8c8e82f7011c02e8bed02b23264060806b00ee2f2c0388b1301a2010c0bd81bd0bbe114c04a417b80ae07fc6f486330ce6176c30a861d002605d40bd82cb093e323c18a8c8a9cd7015c3138e6b0c4939be0678b94983701cc12381a30c5619842fb8b95000a020222dc12b02c201cc0ec8bc3037e39bc0d0412b82c201cc0ec8247034618ac330860d172a04ac06786250cee17f4039805703b201747378109037e054422d8c1a9cdf189433b8631180707640ff4b9580e6091c73981268bd330a45e4824703b201cc5f3815b037e39ba28fc51f0bd231246518bd518fe2e540eb807102c239c4567cacf0382068431586610bee020401f8c029ce339ec02380c103ae016c70a811900d6346c18d8e711a3d39ee0df8c029ce312f468645e98bd230c411e8b7c9c87316c18c8c548bd317a4721823d16f1390e738816100e6076412381a30c4a19dc31881d9047a390c5b0460b818207242ef45e997922dbc0698c29048e01cc0ec81270c1619b431485e88a3f147c5218e79822e2e5273ac0711ce9147e28f8a090c6f045c5b745e98346056c5f3451f80ae078c11e8b5b16fa27145bc8071048e05840d186270c4a18ac33986770cc217a430e85fd0c6218dc306817b014212c41b78e79086639ec5d7820504c2154428f85b91766153405c846c9cf7028472e837f17562e7c2358b99007601941838bb09cf301c40954e778aee1442172c06105c939d60968e739c56068a738c23d16b538ae715860a9cdf188c0d146518c761942736c06f038a00fc0404e6b8ce619dc30a861d0c6205d40bd8e6989ba0802733c02d0585399603c814d1cb138461798e109c3b38740d14d9180f636426cec04b1b39398e0fa854e9cc307146f44e5f80ae05ea72ec3750141180630080a09cb7032c1c380be9cb3032c1c480be8c3318640424e57841602fa72ac557074d394e32185e49ca3181c3224e4984ee3922727c0cb1c9d193e33b864e9c9f01ec0f480be868f01f41a345fb80a602842fd86750bca01940038dec8423084405f434b80fa0d2a726c5990ae9194e32983a68c0b18140504e4b814217ec33a85e500c9392627e833a9c8f385c32b4e4585f6177602985dc9c8706fc0ff47ad8bf602823cdc79b04be1eb26f6cded02f5390670b86328c7319b431c4df7802602846fb85d89c7f19843154e3d81aa38e271dc1ef0a9d38e602e8151021538de06a8e208c9b18ec32646198c32028271ac5fd014138ce0f785609c63385c2f9419f848e067a717c3c708b210e2716c073033d116e22d80a09c5719b43144e298c5619842fb47458e8a1dc607687708c07180c0504dbb843608ba311c6231b7607fa713c59108be1702712c38b017d388e06085de9c4301740a781089c3f068470ec0a11bee189270dc6750c453866339861c9c2f19cc2f44dff8c4a37fc10045f18cee17c26f3cde704013856039805702c2382c0d0861b1c2719dc312464780ae382a30fc0a1010618662fd86750bdd178e0e282008bbf01dc02380908baf193405085e30c09002630c861f0bae177c2f2864b001117fe2ff80a08bbb02842fd85ff0bae17742f28647001300240324e1181420b3c2ff8e0f8ce6191a706c61f0cc2192a705c16102f538260a78e0780ba043a702c27707fa0b52701c08103fe38062f88dff8cee18c26fec07d070a02fa31ac5df0c69002600482ce9bf719b43054df39be618626fcc6750c31181e33b86068c8719d43214df78cee17f26fac0d5021137ce33a85e49bd701ec6f54df18bbe187a6f7c48109fd37b630f80a10bbe180a6f5c1f3036d37a60ff8de7814218bc33a85fa9bcb0fb40804de38b1e16fa09fc079027d09ae2c385a684d309ac05c82689bc314bc2e64ba982ca059c2c14b6d97522db425b8ba69bbf109c2d74ddd8b0e17026edc3c107b937662ca82c907fd375e05e846e9bab164c2e04dd3873215826e8c3c11b89373e082823e9b9b166c2e64dcb84aa095c11281b49b9300ac01684969b8f05ac0fa81b49b8b16642098dc3820a10026e0c1f303650ef60f881b487670ecc05583bc9b430f041ed48ed850a3682474c8e911da137427488f291db23dc26f88f091d323bc47684e311d136fe6df8a7105e629826dfcdb714ea0bdc52f4001800e00040eb817b1b7b080430c8dbb8cea18ba6dcc0a7015611a26dbc30905e2299216ec06105b936d610f82329b6702c405b80309b6301841c682dc9b5f166c2334dad8ac2159c0f78dab872e02fa6d4c0db07a516d62ce85b49b4f035407e4da587120eea6d1c1ef0a99368603e838d0685366e03e827f1b3511ae1c38061062209f416f446788d602ec2334d99870e36626cfc05b070e0c6416f4d9d80b6032418f806a9b370d741c283429b330c641dd4d978b1a365621185a89b270cc421b4d9183ea06da6c7c16303653636198843c9b1713346c14d898b1610542d44d8781ca04ea480c411083224026c2c58d0b510f361e583cd0061360e0b181f10305360622c83c7086d) (q (ReplayFast.packedGroup 6 0x45c5bc4249818a05141b58092821307fc0198bcd05a202840198109049238dc08b8bb11c6e01340628dc102c207540d0866f1b06189c25884bd09ca385c5cf806508d600ec5cc42d183fe00cc5e682d1014200cc1ce810896c309f416e439d82c2015c5ed8e37022e2eac1ce8b6097bb00bc15f4bdb814e047408b8e0715e50b460ff803305a22f364f0811d15fa38dc08b8b5a85a30284019810905a200640268e211573047408b8af2873b075403981bf007206846c186271c26385c71a839d00c90b461248e3705a2045c5d842d19c6e058402b81d500e601dc08b8bab061a15646c181bd012a0d34329836f06e60ddc1ba8b9f17662ae45d74249823a045c7048af283ff07fc1248c3118de077402380c100d636741738319195232f45fa8cb1093e011425e82750cde191c0de861b012a184c1a682a0849307fc02380c1049230a40eb82d09793075c25b85551b7a397a168c06b1b3a0b9c1918319191632645f68c95191e011424f8159097a09d472f861b0c42184c326866705460b4420584f4849307fc02380c10142390c035831917be2f0c5ed81bf097a19ba0ffc03303fe30c465c807700b603045e48bcd00e231bc0ee8161197a2e54124815308ee32ea5e4c3751792054c65d4bc986de0ddc05f81fb197d092625b84bd197e362c65841ff806609246148c93179601c40eb8057008e030402d807700d60b9c64c8bed0ab22f240de8095069a194c0ff8bdd02a6325a329c6690ca52f761b78377017e07ec64d4bc982b2075c10086330c2a386472f84bd191e0c546458045093e05d2124ce4317922f740b08bdf178615641244e4380c604226e3c1fb0a9929be3018e3f1c15182e5378dc6821300cc05081090c1606426e3c6031c7e06846e0c1bd028a0242537c36f06ea0dcc1bb8a6b14ba29bc55cc15300c22ae2305c1450c1535961ba837f1756353c08c831b1ac909260df8d828213042405380c1135204446e0410982c2075408481a1037e092231bcdc704cd042608489a9022238244e2410984ba011c035810904932c140888e0916c104260ea86271c32191c0b085970c5237ec0df8d830c6e04440848249047d317662e80909c5709f41724e1582c2386c705c1a3048a099a702c5c908e1380e0938e2b034537fe70b80649beb0e5413e82de9bdb33bc3374dc783f6172a677ccef097a33826e0ce07138904565918cef17160454676831b19c212f46dbc373172936c613a82ce9b330e1c1724d8f817a099a6c5c1fb072a02fa6c3c3ad0acd360e0ea8dff03413176229809498b717242374be78b9207ec1374ab983f602fa31bcb490ab212f45a183191671028601980a1141204745868e370c6d02860ea803301422ae40e08be718a300fc0ad8631810238a40d040a1808e03040358c5101422c3222dc073037e056c22d40a1818201dc0ea80731c6e2f9c62f8b6f037e056c02a81a11c2618c471a8201014215640a98c5b18ba0c641bf8c5498a307545f38c5f037e056c02181a10c4e384c30a863102ea080424f855918a10a0e14182810b0531466288d9d18b5306e01f81c51835347617382e29a330b9c2174ca381a21eb2624ce0d059d116e0ea845a983701bc701461980de18625cac0571bd9002602c80088f5b077c5ca419f80e6067a33bc1d9040919d603a8e488ce70dec702467180c2396a337c1dd1c2919b61858db680cb014c032412780e2049a042c06f0109068603981a0825301c4094412d80e204b2168c05905a10b3e02c82ce810301bc040433780ea0cda166c05905990b5602c82d485a70164169433580ea0cd219cc0750671020e0378082810f01bc04341a380e6068a19dc0750675176e33985da8ccb19cc33246158ce61852334c6750f59175633a85d48c7718ec33846678c7619a2331c63b0cc5196631d86588c8318ec32046618cc219ba32fc6610ccd18fe336865e8bb319dc2ec46138cee18fa2f0c6770c25004e2f080128bb7176c00945d98bb2004a2eac5d500252f562ce8dde959f01ec6e343bd80f60ef2315c07b1b8118960648d98868701f41a1409980ee026204ac0770129188e02f8d8a868b01f41a2434980fa0d220c1c05f030506ee03d81ba836701ec0d941b580f606d20dbc07b036d187603d8d8e837301ec0dc42df80c20b7a035c05b00d5024e03b8092812301dc048409780ee025a085c05d021517f603c8d86827701e409d413d80f204f2170c06105c10b8e03082e28bd316742d745df850a36c228fc05f1b05028602d836f017e07ec63083770702390a019c51f006631246518bd518fe075c0388161159e0284521811d021e2ca222dc6230341028602380c119462f5463f816100e2075c02b805d00d6381c0a88d1d014217f433b86251cf60682050c0a11cba0dfc68c83191a190b2e2cb857482f701746fa40338a3e00cc5e68c3118de01c412381e302c2068c31586610c1a04240878b18821301c40688126806700cc28f8109143204740878b128257124c018410f81aa043602e810c821300cc28f805d021e04ac4f0811d02122bf2087c05d14120474586810981aa0432019c51f00662f346188c6f03c605840848ac11836070c5fa410998de078c0388161048e068c31286770bfa189c339861d008e030402b805d00d6382c65e84bd19620c6465c80a106ea32ec0a8810e8067) (ReplayFast.packedGroup 6 0x38b270ac0ab015217242a54e0383aa056c0df81a09be70e0425a82ce9bdb052406e810a858b0e341624dc18296093c0f982669b7b140412e819904a536de0cd8519190d359e1cb8da29acb0d3c23d4d4f88fe128a68ec3c108120f72081c241046903fe081801901fd33be28c85be99630abc2534ca383e609ba64dc0c507710b1614282de85770aec00e82c4992f031404a4c778b5e31be2bb84a897f7086411644ad8afe12b25e8c21f04b12f0e0fc854e976706b412c4baf890e142a5d6c2b1094d2dbe22e843a96b7161c2d44b4787ba15ac2d44211891612240184209841208425a2c537017d2ce607b8236965306b42864b23890e12a258cc5290ac12c4e2c285a8961b12042814afd878610f255cc0570c96383c6f885ff0016397a537c27d06260b724d4c04f012519c613b82fb0c530b3c72980648bfb00ec1838064876f123428541a3808e024a08ac4430bf9028605580a91b8e021e246854a806700cc0438c771432047408b8b13021e2de2043c0870142047457e8117021e2d6a050c087161a00cc08a80a1034618a471b81dd02c201cc1db80bb0246045c5d68baf176226a45ca84bd096e19c24d4c38306fe19c65d98b9f062e032c31cc55f07750ede0f680cb03ba048c08b8bad175e385453785ef06de0e0c1bf8bb3076e2e7a314ce3d02a607b40918117175a29bc12485c917660e045cf831704c30fac21541a380662c3404380a1022a09840d1810f02a9189e01c8064834705ec06581dd02c2015c73c82471b7a068c1b78e3f0bee048c08b8bad175e0e0c1bf8bb3173e07bc1dbc55f0ce20c5c03b83b7154e0d3401a808284c300cc58680870142045413081510c4e39e222dc54d08b6152a313c11702a2048c5d6816103ba091c0d186271c320e245d88647096212f46708b9e82571254095426182f607740b08e79048e068c3148639049216e4130439d886611a2124c38908dd028612480a1029e054c08b8bab08ee2eba050c249022a0e740bd81ed022e0284537439d822a38f4124839d03da29ba1cec1ed022e0e742e4826e8493045408782488f5b1eb41ba837f1a9d1eb66b383731aa1092608a8249017607740b080571cf2091c6de81a30c4e385c70c811717560dcc5cf86470f5a12c401d82e504fa2e623d6c1dd0c8e01942588d1c8c1700b406c80db05ca130e26184c90b0509260bd816100ae39e46de860b1cf207740b08057048e36f40d1836f0c5218e413085b908dd045655c81151c122ae40ee816100ae26a40a8811d02c207743d682470346189c70c80571b7a0dbc1248123168a191c18b84b105c526a608e87ad1b7a0dbc1238ab902462d144d48249062e2c624d4ce3908d2033c2198e74822b015c0b081dd157238243d68dbd023a2ae408a8e6f1c71045608a8b428f5b0474594460b847a02821cecbab06ee2eca124cb29168e2ce41bf8dbc822b0dd45a340a197560dd45d74087961a07740b08033010e278405089e1022a07743d682490739045653481151486077430580c30739182e0ee87ad073a07740b0805700e601dc30547ad809a0e7664d8990822b058402b8dbd06ea29ac11e8e3d138902864d48111192e328a043cb0d0066021c59180c7014201240c5806b06320e74063818b02290e760ee816119de333c32382471b6e186a050c1dd03161eb40f680a1018e011c03583191bda06f404a83ad0429021e0198b0d03162dbc019808716190456024806b03ba0e72043c087028a021c0c5811516df07740504115818e01240c58c6e810f031c591818b010e1eb40a381ed00ee011c03581dd02c201cc67581151962053c1b78a6e810f031c0ee818b0f5a07b405087ad03ba058402b8073008e388c03581bd0342384c0438bd11c6a053c0a98d65175d2b1e0f6821481432b1c0508bfa961b2f0c504811d022e2c340878b6e850f0a2414385829b7b01cc0ef82471c3936de70981a29b5737cc72f4d8b870e0b7a676c4510201338618b82e29947290c65189a8997f14d42e54cbd878610da65cc31b00d531de0c58c76996301740a780be995314fc2e54c97938a38dc64b89a9048a03447014c9b814227ca64cc487094d325e0a781ed04cd3256294850e94df07740b0807300ae29ba5e8c05b00e601dc71180bf037a0dbc70f4b2383162f423d6cccf02c21eb40688b22992702f41da4c8f82a6099a5e1cbc31875322e0f681531cb12aee0a98aba98df024c2278c5181fa040c06c823297bf15342a58bdb891a14425e6c27505992f2e29580be9787062c0194b8b86fe2e5258cc10b005a0b72560c39305c92aee0fd8daa955b0e4c1714631890e144222dc48d09ad0e760438e371715021e0b08073023233b418d832319de33846db8cea806700cc0438c6f158230c40ee8bf50143070c6284087806602840438bcb02c2075c55681c103422f0c01f8e6b17bd04261c38b60810f021c55d8109007e2fb21cdc355010504260eb8c9917da05640e280810be617dc30a8e190c6a05d47348e5e810f04240b0807103ae015c1ce81c1008206847098e35038205840eb81a11c7e17dc0438d8307360d5a084c1d702c204241cec45b156107fe05480a704cd04260e08630814302846144033806607fc084839d144d19be1c382dc873b047408b8b191c6e2df2168c387076904260ff80330212286408e8b131c6e))) (q (ReplayFast.packedGroup 6 0x357c38fc3eb08611c5e17380b505de0bec17c8717085e352238bc2f905f6136436082e7016a02dc05289bd0de235ca26cc6c105ce02dc05284d905de0bec5a78b370de30d9c1da44d98d820b9c05a80b7016602940308b3b167e2d041dd83b5061e0c1c59e8b2f0de2136435c846e8de30b9c27084e70e3e0adc21844d98e5613b438b82b7168e1bc226ac4d90aee1352720c0b5083d346608b8b868d833464186830b0d820b9c05a8061085e357a6b1c5730ada0ffa68cc0b51a32107e20f840f0e05346603086c100b6298417380b5085d31ae0ac8ed88d8302d436049bd87da10c2360c05b05e60bd41788d1914f11ae62cf8eea8c53004c32682d4800f00440038628816b02d44de840718d61ae436384270d820f042cc840098d7041436340b5816a2ede5db86c7020a018402e805b139a0bcc4e14bb780c2017418682f5174f045c5d34ba385ea0bcc53d4b63820a2eea57cc0ed07c126f65b180b515f226f4030805b14ee0bd46ae49bd937a16ba5b9c06100ba0bd408b8ba295f302d41cc8af90d712d8e05a839915e22be6030805b06552bce20484170db92bbe7208200816b2bbc4de80b50b5d27de5b1811713ed2bc620984210db926f605b80b313792bbe05a8af100ba2eec363811715dd2bc605a86c702462bbe030805d00b629dc4e583f714c5021e26b808709b12bb663283f716e528e62c7851b0b7926f62cd846e8bcf28e408c89bc816b02dc05985e708de02d2575c11113791bfe08b811d15d91b4e4e38111135502d605a8aeb0dfe0fac36946ff822e1bfa575c0b508551bfe030805d177e2e9417d86b88da7017402d86cd8da6272a05ac5e7084e02d436646d3822226ba05ac0b3016e11bc57780b500ba008400a826f0da6045c08e8af115f11b4e02e805b139608f452446cd95d602cc2f380b708de2bbc030805f00b63a8c37f86cd0da6157c0ca46ff816602dc237805d0dfd2bae05985e7016e11bc02e8aeb15e63a8c37fce9f0dfd2bce2f380b3016e11bc213805b014a0174010801515e6272c5db83b9023a2be4631c45301f92bce2f38427022e02cc05b846f00b6008400a8111135e2bc6120810095df017c02e805b141a045c5b94aeb816e02d4030805f096215343698c6918ae12d463546d38da6358425b8d628da712f425f8d7e8d9b018402f8d771ab212f463145e79d4a179c120805f00b6008400a86950d9a1b3c57581010d821b4c7714aeb80c2017402d84270d8e1ae40828ee48da7018402d8021002a040436080ed134e12f44d846cd9d4a09042cd86950bce018402f805b0042005426c8edf1dd61b3436981010d8203b44d7899f0b922baa369c6d3016e029402e84270d8e1ae41dd810509d62ee2575c05d00b6008400a81010d8203b44cd823d1349179e7778021002a3a941208ee9020202942cd80b700c2017435c8aeb0d9e3bac08b811d1dda2bc457d831d07722bbc1a6803b0ce2019457985e706c217c40418a7e95d7018402f805d022e04745758af1097a2bea777cee905ce10aa776c117023a2bd2774c0a5016e109c774844f07693bae030805f0a5e1362774ceeb1dd21ae2775c05d022e2ee2774c06100ba0bec773c11717413b9616489c29dc703b44cf4ee1895a08ca76fc06100be3b7624284d69db703b468e4ed983ae2e52004c0091cbd3b5e2be858102d93b560ac8ed383ca397a768c10108a203ea6ffcdff0cad3b3e02380c100d538fe00e8023005200bc1e683f08c771234289460d8a76123426845f5815602a42e4854e86cb0d9413f8342800b091c0e085f5024e0014007863a8beb18346fd8e3f0bea067c00380809d9b10d4096463b83aa18ea765c0550c053b2614685829d8f03840854ec58722141414683449d87166c2d74ec18a5e167c2e54ebf8b1216926ccc3291b320cb275ec48109413aee14b84ed09413ae6758856f09fd3ade2c385a49d6b12142534eb3844603cc11b4eb188ba10da757c2a9056a00c2733c0191ccd3ab6027809897b701f403d8bda9d57138c2d34dab9b56019273bc07d00f639da754c597090615d26f0c59f1bc13a9e12e85cc9553087412f8e788e1311fc2ba46fb8df611743844aa59d4e2aa41a78aa49d4f0d441a98b9a9d4b166c2d84ea38b3a16c2750c2771bed3a7e0828b909d3b0e8c23d4e9b8536128274cc3311b013a5e14884aa9d2b03b4117468d820a1a32749c219045d30965bb823d18493a4656a81c318153a3e24084a2968f10645a34e8d866213fa6e7c41b1cf91a0633d80ed0d0131fe2cc8dce9853009400b80fc96f3066c1988c7f16f208f46144e8b8786106c07683dc99db01dc012801700f233b40a34e8980ee01ec0e746db84be1b6a338c3790ce13a1e03e807b19293a162c6823e9d07117421c4e81804a02b40854e7f8832361273ec3c307b91abe22e86ae9cf7013c04a4e798336092a0b4c16902d6160a73ac58302d60962739c0cb077139c603a837b0cd139be23a847914e539ae06181c7012939a61ca82e29cc313b427488c89183138c27384df118139761e184389cb712042524e439c8602fc03c82589cb30d441a78a8e9c5b2a5c08d8a7e9c5306fc716463b838238a2316c63b0c5938a60408e291c59394e26681829c9337ec2fa80829c8f391c1d34e319c620202721c07b03e602fa70fc9cf09fa271270ec15b0386) (q (ReplayFast.packedGroup 6 0x3d6e14d82991141374e2de8dd308f5126e24d85749eb314842c785bc9eaf0a5420b8a229277116449d43df85360f7a7aac1b504a53d4e2bd857f09a13d4632f864a9e9f117c2de4e339c66159a71dc5611c76159a3d8c4090f613d3610980be9caf084c72b4f4b875a15827a4c59b0b953d1e1eb822e89ff166c2e5851509fd3d160b88bfa86b30a6c586835903862e72764c28b1d913d0e241852109fd3d060c285628c2b18540b941f183e206d279fc1fd03913afe26f8ebe9e7b083c0e44dd38a2a374a79dc28d092d3ce61c885609e6f3abc2574f3583460742799cf1f06893cc61c283448ee31dc47494f2f87823cb614d83da9c8339042e74f2b878e15d2794c8831b0221e2793c0bb04dd3c9622f89289e47083c0e84f21805a00740804f1f851a3c720f8c1e903e13c6e10b8f1a9d2f3a5c1ed4f1d84fe129a2d5c4e90b550be623f82f89e37049412a4f1988fe1374250491d88fe0b2e10c82ca922b245448e4f17885616da78ac59d09a13c4e0c581d0922b146c48a48c98a3214844644f118a32148440a4a7d8b3632fa336ca7d0cd9246e1e18eb0919f145c48d48c7918e233a205c40b0e3d22ce20b840911653c3e71389389e1b389c4a14f0b8a36378a784c4e904d53c1e28a85629e0b10244a14f0387820be20f8c1f50ac5058e0b181f103753c062cd85ce8833105c20c8409116d3bfe10785669dfb08340e84efb83ea152a77cc3c11d5100160ec80048c170e543054ef38afe09525b9c39916e5021601f808489b3015c26c4a5b85f6296a59bcef3166d3ae628c8eb89cc3137c730419f83be067a33ac3790ce919ce02c867295e705345794ef7807a020a6a7c4dd1a9d394e0fc8e5297cf054c5f34115829a0452567c507159d18760f8861c9dd706d40fa81e90ac93b960c585649da70e4c5374e6f805e060a720c57b04a538162c885bc9bef15e42d74dbf8afe135a6d3c21f04a9300e0628096976f06fc6014009872207d42848548800f001c0044ba1872e054c7024b9d8536396a5cdc4eb09ca13bc4b14b7385ea1b3a466c8c7119a145c46948c78a3614644634a7d94fa36fa336ca7d14ea19b453c4a7d9dd629f2465c919053623ca460c4dd09d613a446548bf9186230445f41a38182068a5a3c0491b4d2cfe2488030967b096413843bd82c60ef2150c04505fe127c1504af3871e11142364af189260cf42854547829e09ba2a2c545017a151a378c1ad03911b0603880d31bed107e20c84110ddd0be610c8574814b12fc769402380ba1b0420f8023014a0be417d8bbc814b017402d89c905ee2732011c41f0d82008c17782f505f6029402e86f106ce2e72378c05d1771029617382fb05ea017405b80a5076a2ee2011c41f0d820b9c05b80a50046005457983b50de22bc2579c41f00ba016c3608bb7138e0d9c5794af180ba2cfc17782f51735288e1e183da937b186c72f471787a6160a20fc111083d1b3e59e8301060e356a360c6c1023a107a360c41f00b6018402e85d98222270a26cc07302c2176220fc2e7016e0294030805b083e13643608af1168e0ed43678717134d1b3e17380b7014a0eec02f805d00b60dfc5b98a05138229641fe8ba11446157c36789bc974312f40eb8ab905aa00340088ed896e70b9c05b80a5076a016c176871713612d1e3608af100c2016c5b98b47149d2dce52d8a5905d229d25a3ca5f05fe299259ac1d716692cfe02e805b13820ba44e34a5b85e6296a59ac1dd14212bce4e082ed13992bc659f82e7166a0c1c57884d900c22bcc5a04b3f966a0c1c1808af100c2356a042c1c501092cd657886c100c22cd459ecb471a692cd603086c115e2136459782e715e702dc05283b50e2f0fac38b4af185f60bbc360805d022e2e72360c4d90d820b9c01180150de30fa415e46c189b2390437886c115e20bec1b38b4e95e3016c1b389aa8de31b0402d82f505e626c2360c06100b61bc45788b3b0d82269a578c4d905ce0fb459f46f185ce02dc05286f08e3f162c2d444d989b20b9c05b80a5076a0d9c38f8af100c2016c4d68b3d05de2cd238fc2e70e3e136620f806109b23b947378af316e6355a579c2e700c201745798305061634d45d083ef07ea1bba77ac2f70606293a26cc06109b23bd459e830b16753bd617c82f516951366030805b09b2269a772c06100b63bac7724b37966e34dc1878d3a966f0c1459b4ef385de0bec17c8d489cdf115c030805b1cde2982778c16117293bbe0ee8e1c9dd70be417d82f51ae53ba625b8ed48c8f07743234ee59b7e29e4030805b1b7e0bc453a4ee394ca0bac52c4edf94c229541768a789d3f099c5204e4187da1c5a631ca6906a6264a5a3c30d1a752cfe01180150e2e0af259bc3071abd29f653e830b061a357a53ecd57061e356a360c30d168113664d682f11355107e17380b7014a016c36084d9016a390420f89ab135a0ed42278428883f390405a84d905ce018402d841f085e2982367c51500c2017c25a84d50d9d296e1768a52937b29f41768a5a883f136420f472b890a12a220fc2e7083e1c7e05b80a5076a113c38bc021002a318a20fc6c1016a016c38b841f14e11c5e02d86c105ce02d44de8a5305da29d230fc0710c3d136626c86c105ce02dc05280610e2e1cac18783070e3e34dc3788d568e3f02d438f472b85ce02d420f8061016a) (ReplayFast.packedGroup 6 0x221a44fc0ab08e1225e132812f04a9221e14c88a490ff0a6c43f488384c614dc2e6487f8532227a43ec90b1db624c243dc3c31ec5218626e851710c10f2e2be83cb1ed121d62478b3e887304942b984388fe7104420d87f281d71144075484984de07ec0fb84d482070cc45b740eb820603ac4248e7f1b1223ea081c84901d6040c44548698a5e3b042b18c8b0ac12186747855d037e1fea42ec52f1e95216e10983b10ac92126226810308a6216c6cb884890b7040c42ccd9710d9212644088b310bd1f9e14d829911451ea62138ec28f4b3c043f784688adf05c46a7443d86622c321acc4091e5d040e0758359089a114c0818887111a216c7c3887a8207114c1ac844d020615bc483843d0f4a3e1c3d447a59f0e1f7c43a81711c4e38bc12e81251efe095221ec45d10ba215c2408591078e170421e857504ba3c6a2b7c10308a60d6422687d91106216443f87a502e221247ac8b9d10fa21942b78bd50fcd1fd607b82348207040c229844d06b2218422e87f51f0621d23fac10306b211342298861112e0cc44598f43043e113422887f510d204942ce8956912f215c1e3845d1b892186430889706623ca2081c44d06b2220c424887102063744432490790c221e44418e99112d22ce20d8dd2915309042d9487388ba117c497486b9d9e0642424c45d1f01201e73a8d348ffb05c47474103843e03dc08147fb890214023facca310c91fbe6e683971e011ee610a819086b3114c1ac47b1871e11a23d1c02f07a511ce0b8822c86b303ac1ac888706b203ac42d8473089a21ea239c3311b0221ca1accd8d06b21f7c7a287a886b30d646c684730f621ee42b7c2971cb605c422887a288e711cc6c683590ade114422688a88fcf1134424456f8ade1ec43dc83a1052e1f5619883568f733d143d047b188a21f522b7c45110890d666c6847301d611341ac856f10b63d5c425435986b215be43587d886b30f0c2b7829b06b222cc1ed435985363d5c19883590f62288a2b7c3c30836373c1ed80ed05321f9a239c56f08e636340758ec3084e11343fa87b91e8a241a2b7c4731b1a03ac7618407089a0f543f7856f0ff63b6c49447fb85362be23f7c8070ff63cbc3f744739b1a03ac3fe8ec3084e11cc43387d510c61204407c219078e39323fecec3080e364c3fe880f14460a6c76d8934901f374c40747fd9d86364c20383c31d16288c14d8f910ff9374e14d8a229b27215c76d87d29b1b09047524ca39c5e218a4abcd3504b200ac4ab4bfb850e0b924abc02f07a605a24aac29b1d79229e2108413114d03ae226845301d524261e08870920b02ec1da40eb81d624143ef87d90fa60cc46c087d6920b365c482890911012516070810c925b02ec1dc4905925a087c228890510d924b610f823701d2373a484c21f120b090411948ff814e182246ec0f5046d03ae11580ea8e53164422f8dd281d71134075450388ae097478044739f0a23fa075c72901d6140c228847311b72194435cedb10e11fde2158ec28adf237427fc2191d2911ce239812508a638bc27f8e8b11b513fe1988d8d087615bc22b84fe8e53114439489091db624b2394c45108e604947178e8b11fd140e226872b08a61ca42288473024a140c3fb8953121a24cc24185971e051fde71788e51f4a2412281c50310ca086443e8ef910e11fb62bd85b08a07140c741833110a91ca62288473024a1ca44ab8e2f12891ca64358e8310fd182612c8ca304a911ce7d084a887b307a41294293815611ba075c44d01d5049e4be8e27128d03be1c7834481d703ac077880908a21fd420587fa81df114407580ef0ff2114c3f883c310323e6c6c940ef88a603ac22880ef1cfe1fb41988f6081df114473f87f681d711442298d9701d6242c077812682df3d1c754412788a203ac4aa890b1eba08641ed8ea905223ad44a840ef881224c2075cbfb078603ac782840911c60cc46c9847306ae0f6474940eb97f60f0c51183dd01d603bc7b581270f6a0cc46c087bc824f0f0c1488219048a3aa47d48d8d052601c409386091d6a1ca40b74fa99d6a23ca7b5cbfb0786288c1488219095611f424285750b2e25c25fdc451123e23841988f6a8bb7115c2e7416f8bb605bc5fd4fa7852212ba7d2c3c31b193a0e1e18e829f47164c2df4fa18afe122c69a4f9f9f26094a20cc4190846104c48145898b0e16227cec38f07223d227cdc459100520167cd880b08b220127cdc45f08ba1fea6b6c45d0a420cc46b64f9984aa095c03d8f929f2f01e403d825688eb11d423c8d229f2b348423b8d289f2708941138030887b38bc21e8857066221d27c8c4591b253e3e0f481b49f1b0e5c2e64f8b817a11a27c4c253159e160a7c3c3310a053ae61988eb89f0b11647c1c3c71b8936f624185211b7a378a702c45f1c093e0622f88709eff085c1164f6989ae134c2b5c39505b9140e22e8b6f1d6204942b7856b0a0617040cc8f689efb11842de4f7b88be11ea7bcc27f06913d3e2c7851b1e9d3dde22e85c09eeb0e147994f2588ba3c927b9c04d0186024269ac25904aa07cc0da458b880e16a22c4c5890b16250217bc30906060bdc69a4f71891612a27b7c5df09a93db613782529ed736044814f6984ba095a7b3c42316b53d9620888fc9ec70f1c4814f619b021fca7afc3c31ebb0f04498466187220d1a325c6610c95)))) (q (q (ReplayFast.packedGroup 6 0x12342864f898a5215847d085629e673e74799411584a204547c44fcb891a14e42864fc98a7212342cf84d29d4f14547534fc78a7213425eec01b17b93f1602680989f87090c0c74abd829a2af27e0c05300aa01644e14fbf84b208c411381009837076460d4fa19e92322c6e64047808e3e82125c25f043a092a706c5190a0131c62468c709adf149c1db4ccd999a12f461a493f927e103448c489383ae12f4006482f9c1a191a413c89304be209a416c19b105a0cc44174d5583860d4c3d04d538a8a15241cb85ce98c307d40dd4c5f870e0b8a201c297094108fe11f857308052dfe5bf8c5f1aa612fc6b74b7f96fe315425a8c6096ff12f425b8d548bcf179c0918117171d28a65148123022e2dfa514c9bb023228a27cac029057d3b560b481b2947710d451d4e8594c610d452e4afb822e2bea725c433027537a60b4862a800f12f40034ddd83c619a264dc27706f20b3a4dec01913792d4e0a88e069573077426c4ab1820a1ef24dec02d057d24d611e8a84914700bc016822905051ede0888a8a8f1301cc0ea81bf1bd11d7e32085f88e6f1d7c27587888e3f11d47ca471180920402383ce07021a029c00c806a8e070e3414282e48df312dc76a86210cce13ca006cab9059e003437bc01117291bbe22f874e89b313644de46e595de0192200c371074d02de2cd823f016e100236ec2410db31fb411946c7871e0d0a352c7b712691a8628f818e8c530dd46f4436186c2326a06ec19903862ac202ec05d1f320374018409d897e12dc673409b813e027404d86288d37014c7254695869e0a820dbc1b7036605ac28546878a123bea204c4870a1902ce2948562804714a42864015816600546cb8702802b02cc34d80230dba005421384ff0ddd00567618014816700540598ec30826041420445db987e08f4669440980ba02cc1218b8e816700540598695020a1b6405a84570b9e09742cc8219047d017e02f805b032502ce0598d890d4102de12e85da816710b43438219002a10b408286d9016e02cc742825d083e173a00ac4091b1200522c3c48d1651005600a84090e0e161c2c544098d8e102435086a508be02d2204c0150046102405a845f0dca109c76d86f68813005420387370812164422488a30e21005600a8423002a104c00a8703016a1be4224841b0ddd005600a805d00b626b200ac6d9002a1c1c209871f0b5e1cda38fc71f0e0d00560108015020202dc059846f08921be405a8fbf0e0637742118b529f7f112437c80b7016611bc02e841316c51b6636c8fbf08463efc20987029f7f2c4c36a86d9816a166c36c845f0d8d3ef66c486c698930e040ac8c489f772e4408b8a3a9f6f0cbc2854b5380be0174632823d17751bce284834488133edc05b80b308de1c0c20486f300420054080842d01da2d4a38ac2ef1a891be638a845f08ba1be27dcc0230dcb1b7422f86e48d0f11443434fb78e6e117c381441f889211a2204c41f08121bca7b0c4571ec1312625f8c4901493ed610781969f67166c2e581fb1e013ec6024806a968b14d45a24faf815202ac2a54bf7817202ec2a544db8a1a187426d42bd857a12a42bf823701ee114c5fb42bd88a60af276fcb371dbd3eb66bc8d5d05f629da7d5c07900ee051a7d4c18b0cd93e962bc857b01cd3e860608094894f122415584a69f370ae425742bd88a20af42574f91815a11ba5fac4cb0b052bde1c283b4857b0af4591872b15ed0af67c88bf505793e46105801b00961cac0c182430325308e59180ea8b77301c2dd8c229f0f149c29981ba9f0701440804f81876a15927bfc03102623e626a5c21704692bae1e088028dff1bfc57589a298e3149c2864bf79efe2fd624484a897e318747b74bed80f201ec12c4ab195622fd40e08bec9587352c68249c980fa272255ec15304a92ace5598c711586070c5fb4ab3956606fc0e28abc95672acc0e08bf095cb307c57281c5198916ee2dd8c1e9eff12a4257857f11ba0af26a5cd470b76352a0f4c1e9036d3dae0f481ef0a193d8e0f481b2920b029c4824af79c9a24c673a8562873701041cd413f829604fa484c9311212250a4e4c27f006126b64e489ad022e2bda4e4c111023a27227b0c37b0f59206640c879885170a2c1a1489f814e227a7aec1fb0a9d3d6653c811717793c1678287ca9e8f21ec7ae890a9c9b159c72685629a9f353c5964f2984fa3a0a78ecca5180e06fc6404f1b81c2160a40cc7cf03362062782c97b03362102781cd61174635da75ec2f3061a28ca74ac5110a5a06ca747c4a90afe122424582371d1703c40184e838442088c0184e7f8b1216a273ac0a90156153a72dcd7d1a5616ec6bc4e4d87160ed26e9c389076937160fc81829b87097c4144d939d6608dc1108030907f20fc290883c961b03dc11c47158e2a11643834957961a255a6a7cd4f172d2c76517811d1639353e0898a46914f106c4534ca38b42160a410c25f10412e7622e888081b7036406d8582882f0e8420b47cd84be1f3220bc295082e350259fc44d08a606b424385110a1a0e4478e834292af255c4364b0d883a10544314af9924610344a34957881a21da3dbc41d082a1eda49ac7bb081a1ef240ac4df09d22052137c0a9014e09ba497c27d05c124a6270897292130cc447148a388c2228a483c1ed04dd22ce1e1890891470f1c6e148878536) (q (ReplayFast.packedGroup 6 0x143c392406d815e009c0c1807d00f616e403682bf13fa282431f8a0f06f209dc25a81e10a4a1c64392866b192a383c39384eb059d0afe2dc80ad00fa009403d84bd0e320afc0858335020a26e44e289cf03ba0de413b84fd0a4a192c6f9433580fa01ec27587271d0e1c940828e1f13710afe25e870080db01b425e87190e0212f40578027030602b403e802500f6042c15f8105137227141bc8277105e0b3a15fc2f309d61c9c08289c70abe0642036c025015a02bc013818300da042c4db406d815e009c0c1807d14120de403c89d300f627f42dc8059016202b403680d3057e28342e48a0303be091c2348433025a37ec30042bf80f2274c03e8a0904ee0de4014801707fa10d4231865d0cb6383c32782cd066a0b9c176834d057e2812322c07d00f6144231fc9fd09fa283a06ec0b1015e021a002c0dd000a02b442444d99bbe0b0a06ec0050962007c02c807d00ee01b4014801700f601e436b8e8101ba067c26c89b3130226e44e589c5086a077c1bf82770c7e271c322867506760cd44e784fb069a0d4c7f089c1063a0afa322c1df0ca2181231fc0591c21136674080dd096201dc03d807909b2265c4f28a1d048e077c31f86451c2638744fc463f80fa29ac13b837900f2279403b899700b200a400b82d5059e0fdc17382ed1f5a295c15f82c1069a0fb44d7803d0c3d1366258807d0052005c03d807906fe0ff426c89e11432091c0ef863f05aa0b4c13a82e714a20b0422486fa8c7f01f403d8a1900ee26443228e131c3a27ca26cc4b109b219cc324863f07fa0dfc03d807913aa034c21a898704be118a26cc4b10ce6383c1bf805900da077c2ff40dd896201f403c8a4313b6067c4df80dd1491067e0588f9081bb034c21a86730c8a181c094400f839e0852002c01f001e037436b8f011d4a378403d807904ae02b4012810b045612c403e806d00f600140c2819f09b2286450a89fd13d60de40ac81e31729136603e807700f21aa44c58a4313b626fc50189ef04ee034c0ee8161007e1362354c079048e274c11e89b2833f1ac435984eb0d522f543568edb0d5500160568025021612c402c807d00da067c0028a21144e26ec0ef837904ee17fc70782ad820a0b52002c4b1033e009403b801700f21b041568bd50202051c340899d12fe00144d242ad8dc2156415646c185ce0bcc156c0b1014601dc03c83bb148a264c00289e2833f0164051807d00da01ec50c8a1514220de413b81d90bfe383c16782e705e6369450d40dd8dae3a941208696801f1a340078ea50e6201f403d8a13146a037427e8a3e81bb003c03e8a3500f2276475287210b9214bc39984eb0dc6067c51d8712813701ec03c8bd0801f007c06e82ad0d1a167c25880af015a01dc012807b00f2026c13386c1048a06140e5810b001e172478a857d0afe201a007c00f00f2261c0ad89d113f21c144da498780f601e44ea89b9143a1c163398e511d991b062cf89c281370ab413b837900b202b403b802500f601e438289d5130e026c2e484d5143e27ac0c2803f021628444dc81db0d81026e03d82ad0e0a01e44ea8077130e09dc1bc84b100b202b40128a1d13d600fc08589b901a60ff404d86c08e0b0ab413b83790b3e12c438289c389ae15fc05780ad00f601e412c82668e0b01640568077004a01ec03c81850216072c38289d7131227b44dd803f01a61b04082809a8e0b01dc34581c1037e260a156c07d00ee01ec4c88a19055a27cc0c281c303961a2a156c07b00fa2864258806d141213540ee81610b922e2c53540dd8d1a1c8439880dd0a5e1ccc275868d0e6203742e482ad0dc5037603b807b09aa06140e5869301ba1c1427e8999930e27ac0e28a108e0b266451681c513f5037603e807700f6264406e8a188d1b167c2468fc6855b3b0439980b1014601f45ed8731033e1c4c156844f07721bb41d1833114d10ab615684530d110ab637a872100fa00a400b86ed05860a6c1988a50833f02c40518029002e112422583b905860c9a00fc07d00f601e452e8a1713be0ab40cf872117b6007c39884fd0e0a299c2e48e850e261124225868d0de91bf61238a40803f01e44ef807b142e007c014801714823e6412386b48d1b1bb47f68fea833f16742d8868d096201ec50b8a070c8e186c70989f100f6285c0b0807913be01dc4c780af015a070c777819f048a3a7a346c0ad004a042c4e1807b142e01dc0c28a25039627c40df868c855b02b40128fe5055a3fa437e82410216270c0128017022204644d38de514c11bf652786fd093e27c237ec0ad004a042c7f186fc855b01dc4c7807d14ba1c8427084dd0dc61ccc3828e870e620ab4527832706a60eb437642ad85223fb415683ad0dea0cac225840714461c4a7f6c029002e1bb4161833108921c4a382c739016202b423787049fd70a6c527470594c6117c3824fe99d4a16c405880af004e39dc2a781831fcf299c25b8a069fcb02b4012810b0e023f8e08289c29fc302c40578ec30bd2153a7efc02f005a08a27eec03102723e62318c07b00fa18c27edc1cf102b030c04948119fb61fe2406c815101a138c4084fdb85361fc27ecc57104593f5e0ac81d71cbd26a6194832b1f9a0da61b489a89fab00a41724fd38b1a169a7e8c77301da1d1a48bc5370ac5244648884df122d3f3e1d885669f9b0314060832a9f3b) (ReplayFast.packedGroup 6 0x18cc3178e171ce217f40328a93151e0b9c1ae890480132a5c397897f017602e408c8a7f151605240c4818b15022a1454d8a89150601c402b81e302b21c145ca87891c6a184431784b1097612cc11d8a870c9e19dc2a8855909ba08bc2a480090aea05dc27d8a9304f601141ad833687072a2c091897f02922a04038815115320e0c54d818903162a145448a83096e31aa397c123152d0426397810915351cbe1c189631532054471641098e5e2a140f2810900051cbe0298063100e1cbc53f81490e6b2a040388669151618bc39a496387020ddc1be8a91152a2a4c417c3170bbd042617382fb060e0c345488a8f02122a52412c71d12fd201e38e876f822e25fa3a1ca89030a2a2a39ac18515121554102472f92fe079c396ca8d0e4f053c38c4725952e29bc5474723872a0b92390c3950a910786547827503c11c760c48a8a801702e40fd8a8d047a002a38dc23d15191c6608b8a7e8e1f042c06f8f1a8e1b054c62d470b80b6031c05f470583b219a2380c1d703ba2a247278a868dfb0bcc54d46a9897a2a6a316ca890a47062c54544f3897a397a0f0c4b5151e03741768df31ea213ca0d0c1e1034218b4291407380e63bc2001c4b700061aa2005ce0714fd000e001800b1b551bee11e8a7e8dd7177c54946e9821629fa050c37307022a5454e8abb0b923b141d780a08dcf087473c46e384be2092370cdc311391b4636881c3037e2a8a368ca9f03822d7a367c4cd072a07e473782e48d93346451846c59cb22cca360c6c116860d4c54a46c186aa0d3c54946b39bfe1002358c02f02ce12a416146ad84ea37ca355c8cb12c510061a784008d5307942fd4137826e369a353c2590296094a34cc76f01da1d0a237c67f016a11bc34c85ae8d3f03247d8469d9ed614b42b1446f871236bc237844b120902d634c85af0b0a02d42b0851508ae19fc2de88528d3319fc233868b889210aa342c0c705df012c03540b58ac2159c2938aad0d0a02d41f485610a4e2ab42b3842b0d0902d62b08527155a02d43458a5b0d2e35141778a748d2f0bd41748a588d17159c2b08527155a02d40c5868b19ea0ba466f468b85da0bcc66e46859f5216da05ac685016a15842958e330ace1a2c53286cf0d321a5c7a64699802e00a4318860105811a5e342868b14ca05445d3468b8d0a159c0c58ce68d0b159c34586848d1f0bfc6ab468b818e01ac0c5804b19b60bfc67146858cfe19b43458a5f05fe293c1f4868508cd1a2e2b0852b0cfe1b3c18683e90d0a11b40a88ee68d0b112c59182ba8d0729cc17d8d58816b19fc7dc80b48cff3a1c2948f891e92115c05a467989063a32002cd97000a19e4389807700f219ec0a386888cf711240128017089a03f233cc0050d1219d603b8079028e11440748dcf0de9001600280b100520b9400280b100520b743358bd50c8b191434b467383860704581464b841e158a002c64b0ce6001403186d7015e009c0c18241032519ce32586d70cd70904751463b80fa01ec31d465d806a13e403286670bd9196e08b8b848c9733b433f464985f61b3a322c6c91db61b12300c0b1015a107a15fc3791d41007e25e8a66800b0014395801f000a02bc03b807b004e060c30082bf0da2192c322864903861a2a324c9f1097a27a2322ca17097a27f215fc005003e180431880b1015e02b403d80790952083c2bf85770a92096413385cd057e1b42300c18b095215dc2d886d6803f001400f86450c92149404d8601015e009c0c18fc28c97263c25e89848c9302bc013864503060642322c72b000918fe4cc863f130606fc4c4463f8382070c4f6401f800a18fc05780270e56060c3688f970d4e191425e801f14050afe05780050c6202c42a7802703060afc7f3464580f601e450b86fd13bd0afe25e82be801f003c0c8463f8dae1806051801700d631dc19084ae801f1cac0c14005800a003c36b4525815e02b413342478af636fa007c6dd001d01b62bd8232801f003c00b80a300d602c40368ea50b6216dc2ce8e77064638ea036c02500da3eac228871080db01ec0c580770396003c00b80a300d6009407d806d0d02109c6ef85791cee0fc47f0831f1dc901b600b802501f602b408586850cf619e43418171020a2ba2007c0a300fa01dc012801700f601e40078ec31d4a01ac0c58241084e0c8c19081cb0e220db40a38681048e01b47498698848f01dc03c814700fa2c14598849f0d0901b603b8e5900d90376541849f151d01b603e807706da01ec123400f816202b423780dd00f601dc00785b7031609040e5807d0af201e42238e770b3a0094036844f0e221b44292871d0d3e3d14347452580ee01e40a384dd0d09003e05780270b3a060c2d680af014601dc03d800f031d01b62a2806c81bb16c42d780b1015e028c03b8025002e01ec03c818b048206240e5806b01ba116c213832306421c440a386810a4a3a4c34e452580fa01dc1b6807b16fe149472c8247960e2c5454a8d55166501b603682470a4b1b9c26e86ea848f01f412387350e5e35b4387424789ba1c8c38d8eb90e1501b639387250e5a1c3475c86e8803f01ec03c89fd048e274a002c005003e01b415f84bd0da10cd612f85c0857f02bc0138183016202b403d807913fa274c15f854f0c8a15fc59e8a0304b6091c35342bf815e009c0c1807d141201ec31f8a0f096a))) (q (ReplayFast.packedGroup 6 0x160c2e28af28043008454280a1151a000c54886a900422a140058a81013e01cc6e08a86814305dc53f8935004305dc4038a7e801b1424630400b80062a440bb8a7f00aa027c038800d150a0524258800b15320ff41bf86050c9a08ea005c2ad151a00940108149001a05dc0928fa500062a4400583791526028426b400b814a2a741568a8d0b9200940058021001207ac05f817714fe01c402a809f019e38d43038271048a04b4219889e855b003454281770df507ae0528a9d02ee29fc03880031522015404f836f07220e5c1c5860515262a6454a864d03d505260528a9d02ee29fc03880031522015404f82ad0c0a19340a48391072e0e2c5498a99152a07ae13b83fd0dfa0b320a4c17714fe027c0388055055a18143318e351c260034542823d151a002c0528a9d024a00b400c8021004a00243868a9902922a1c0f5800d150a05840018a9102ee29fc1fe809f005a00242dc8463086610d4549834b09f6382a0a4c003152205dc53f8009014a2a74005800d150a08f4546870d15320ff40128021017e027c0388055055a18143318e350c0e033c01681490b72118c2198435152614241a54149801239d41388509048a0522156c17714fe0034542823d151a002c0528a9d024a000c548802d00320084012800906de0dfc1bc80bf15322a4c2e485f50a1207ae1388f931679002e0528a9d001a002c54240a580062a441c0800d150a12fc0bb8a7f00e2015404f86030c0a37c432680a500220ab20f2c1eb0305003600681e500e2000c548809f05be2a745458189153625fc25a8e4485bf00340158dc483cb000c548802b0702371454e400d953604940018a9102ee29fc0108025001200340fc82df06de0dcc0f280be85bf12c403880031522027c54581891c8a25fa006cfa51ea613442be80e6800705dc53f8055013e000c00682df150a133454e8a9b0e6a038c07280e085bf05dc53f823d151a027c00184b1001a01cc5438dc1150201c45ca815915050b5638e8a84801b0b7c4bf8003096205dc53f801905aa04643db806b152e062c0c480c912c62a245428a83152a003454e42df82ee1c62001c02d05ca05dc016802b017a0dbc1ca8183153a2a141708a7f05ce0b54001897e85ab0c6c1ad400380062a6a162c34b08960d1211dc6f705a905de0048e0681c3131c2678582813f00ac0e9809f02ee2a740c1823b14fe037c07081088477201c04f41e5952a03243b74177813e076c3a141499d9a2a4a084c4c517e9027e0e98021004a00ac0048a8503ca078c0eb81dd153a2a345448a8702122a540a480bf013e06d41048e1502ed027e54281e3151a05240f28a9d013e1c3454c409f950a077454381e5153a142454984fb03c62a3411d824f150209140eb8a89001200940e981490e1625fc0108109152a027c06784351d9a183c328833b067209dc72c8a9114de1cba11dca850012074c0f182671519052654281e5153a0e5c54c8021021211dc54a410983ca2a74004838b0e0103762e585770a1500360eb81591cbe186c6f88613001a2a641ba8ecb00ea1baa006c3950bbe3b4c16e8a93151e09cc34a8a9a801300344bf800905ce03740a48a90801b00240068a9501ba2a4405d830b06021c92004c00d152a00241ba8a9902120d744bf4109801a2a540048371152603745488109152e0c6c2ef4109801a2a5400483751532054408c8a7e80130b1416f897f00122a340a7810914fd052605d80a7096504260a4823b150a1edc0c58a8318d62a22004c2df12fe037454880bb014e042453f8009063612ce16e8383803a01aa004c009152d0d6e08c8a96829308ec5428071150205240a584b285bf0b7c0388a8102921c6216fc2c504762a1439385fa858b12c406e8a91001a2a54162897f05be0c6c23c8a9685bf037454880bb05c50b1625880dd152202ec25d835b05be0b1413e8a93151e01d41c144bb84761c9c542435b89621cbc06e8a9106262a3c01d869b00ea0d6a1c1c03b0d3508161748bcc81bb003454a80dd14fe05440bbc4771531002600483831539037611d8a8501ba0ff454c81530e3503760068a9506e608ec542805702122a340a58a8100e205dc06e85ff1c1e1bf416940dd84762a140eb8a89022e03720bbc23b0d522a12084c23b126900360068a8902120376291897e801b2a6c084897f04762a140eb80dd05ce0c6454884bd0976003206ec0bb014e0eec084897f04762a140eb8a9b00ae029c2a88a8302ee05646ce806b01ba12bc00e86df040a18cc3178e190cd2397c25d84b11b3e2a42102c23b150a075c10241778aa204244bf8d9d1536037411d8a85150605640fe818f021225fc0eb8a9b014e2a3c02282ed152201ac00e8d9f0962397c30d86210bc2199c0bb84f1045617762d1824282132a6c2ee823b150a042454884bd05f60034393c1e30e59042611d8a85104a042454e8727151a08f453f856b105f00b40864825862e1cba001c1e500051e260b481ba8c47123428484d28bbb0d7454c837f15220dec549882f0e5d12ee11d8a8506fe2a640a8815309671c6c53f435d82a21c621adc703152508ee11d882484f70c5c62f423b822e29fc5458a83007205245408071030a2a240a78a8d03b22a6c0a88a9902122a7405d80a708ee2a5411d8bb70cee2a1c2a8851f0c460eec2588a9105ce0dfc2ee423b80a6) (q (ReplayFast.packedGroup 6 0x3e824e3c0151f3d271600a8b448673005419c49c3802a3dfa4e0c0151d1d26fe00a89c8936f005474149b5802a3e4a4d9c0151f31269600a8eae933b00547214209802a08224cdc0151915266600a8e64932f00546d640bf802a02fa018c01500610f3600a83cc83d714a459481ad0afe15dc64a825903d6172a2d5c5ab10891fde27f87d08b571fdc2d5499582562ca22d5c4191096214420588b70b5622d24c3c8d5114a261c4ca41f383e60d6a4cac3a31a81264e2bd857f04420d6c3158022931f06ec63081f30b99136e24684da8cc705c43314955913e13541c985fa8517087475441b783e606dc1458de88d8f3254363802281bb0054294856101663a1c06e850b191615dc1ad435786620a6c4aa8def0aa60d5a4c6ce9b0ad2169a3d1c02b0f450a2e2bc828b071e32a24c5c29b1e3126266a68d3f086a2f624c3c8ad110e230a095c015025526162ef83b68d8f124c36348af882622ba4c1c01501ea3a2a303c60713192606228842c92ff10cc1a14715848210b22edc095028d126e24d83da80bf176c5c74015802a017a36ac42f0bcd00567de86d504820052128c58304a23b5234bc69714ea1c546ad496b8dd634ca4b1c50b0a2207d476a469796e61a5c532450396a6382478044058a0610124b0c5af0aee12aa4aec5771759256e6998d1f09fa32124a4cb93022e28f249ac5530ab23322347c2ed0d1d24ae6a48d5f05d235ca1c7c441071e0a2a136c0ad013609b21fac3f707ea32d2494c2d91ea5245e1e38864879f0f441e780308c0b2a943028aa706aa2eaa238c5cd08e11cbe1f680fe80cb0194397803700051bce1c886f289e70564279400183ae000437248df95de17f21ddc0a701760eea45cc45d08b222e2460c05500ae2dd2339c673000522fe6ba8555198122f64bb897d09ba25ba37bc41b124d1bae37b86ea915f108c21088b6913f15ec2bf84d2835706ac0b6440f881e0f1c22c8dd890d3163c7bb482585320f6a042c0851c02178a2d2c4ed0b49201e00b8f948fdb175430881748fcf083c257856706d207423e4c11913351ede3a4825f0eb91ec617380648f23334464f855719b1102628f818303f21022371c6e311191dbe2bd85810f111da62bf857b0b0205a40b18c6109a5038e071813c87ff0f1c23083fe8ebf2e744ae47439f2e372a20ec45108391a5e17986968e830ddc72a46b98d72378239ac30d0c4d18e60658638840b0dcc10240a181960282397c03500c90d861c283608d0f0e44343472d86461a7a1b4c0c506d11ae635c8868888b22bc22f88bc83d711140f54727889203fa392c3190d3d1c760eb84f28b4b16942b48eba8e370f0c5118d65086d1c660828bb4866b117c19a470d865a38ac195470184be389a30ac21d18fd17ce30a85f28807138423f84028dfb07dc28f8252816b02d471d46fb98f22b240e08ca08def1bdc4b9852112f11bde28c851b12e11bae4bb897d0a2e25ea32dc65b145d18e61c586388dd314e41db44638482118a368c5110a1607d42a6460387da180a2ffc5ff0da22a8236fcfdf050d1ace0d8816c8d5b2da408b8a0083ef07dc0c146a982c22ae234dc47f1d351a561b983a6853f010414f875f0105198e7ec84a2872f01641cb4411882222e2328c12b0a21191e19082ba8c6f13ac27488d88c5b1f9c455829711bd184e08b81191329183e2268ba0855f0abc257406180c23ca2303ca5306a22942302caa51731180e0288f21058117fe03f86d116ba07145bb45fb850e0b722fac01b005603f22ebc0f501e221d2291c6370b9d13c612f885289cf0e141a144d183c61a6a15fc075057d12ee7318f5d04a512ce06b813a895b013404944638fda08d221dc28705c110763c8844f0ed211243c083311b021df20d0c1a1095a08da1b2c511039e0e441b2409f813e2e6c20e84ed09ce258220ecb9b12d612645cd8928872f1ab41c085d6825301047248128870f054c6f04375835a073a1aec3a30ab50d6e29485cc8677082c48b43399ee23cda16fc52d17950b567418236859b00b400e80fa85731db40768740855b1f241d187b4837f10747b240a5814a2b1455a81bf157d09c622c8948848b117c495423b90e6256a0f5c14d0f61078603781d50382379a0e9c331087501ce0ee807283430aac15c83ef1b2505de11180f1046d052620a8b5a825b06b42884091818a0242072cb9d0b79033e0248cb8814b029463a81c317f102960e281c117e502860f7855f0429027e45f8e6111822352001c17714fe000c3b7405b843e08da010c4fd0341002601d83010d65000e3168a9b00062a74002805b00422a540648009013e0e1c05f8a8305aa2a6c2aa81d3096e056472f8bc91c3206fc3198a870cee07cc54640039536001402d8021152a0324004809f070e02fc00181f903f62a14546823d0dd1027e0108a9501922a6c002805b00122a4404f80a1153a0e2c05f81f903ea07ec5428a87151a191c70c8633176e2a0a050ca9100422a5454d85551b3a078204fc0c91536001402d8009097a12d45428a9d03f23892010c2d5001211dc54c802100ea01c45498a81071e1114234402188f22a5c23b8a9915360024541815900422a441c9831b083e10aa010c373097a3b62005c37305d236c2001c02d00062a440058a8101c60394010836f07020dfc1bc8a9d15322a4c222834b0a0a) (ReplayFast.packedGroup 6 0x209c3cd875d0a361bea54fc23b154129e604c83b31b6a09a443f8aa70bbe234c0c38a7917fa111411d8a9f180a302c1798c0094f309a453c8a9f19ae1d4c275849f088a341a54fc6e309e21e6c27580a494f309a411d87b719a9234e7dd88d3088929c654e893b8472112408784670bce3eec217823b0cd624ec4a44a599ebe0f7252ac3eb065125462bf8951136d25d62c98cef1e1925964ba84e309d225924c3c93b0475254e40f84d48f971ef471387ca92a30cf428848f5930e23d2305c3250c16155a434c97312b221a44be494192a239f448c436786ce0b0a49dc24509ba3c9449d4245848a254c22c89408ebf2e743af84591295294e6ae8c651892307a4c3c91f12e2262c4b4496d8e0609fc19f83b90649259e1c58e72921f251c6c0895891cb1164472433780d6012411c4033866e00ca41ccdf50cd91f0641c87c091d7243c14a88ea907325b441c896680c3201c030430f886a29b2184c11d15f50c1618288d5061e0c0c1848a528d8b3b7c59b8ef5153d1b061d982bb130d0c2e36086c516610c1646a830b060a0bf453a430b94b20c2c6a248b788a210aa38cc3b30e31184e3098aaa8e3322dc4528718930f23541ff83b3130d235652a88d505fe0c0453c48d594e20c1c6b948a591aa0e8c4524abb88a2114c15d4ab98222273226dc52709b524de08285fe829325b40a48936954f123414780e1099e2a9c10f8ed50a25231e2ef8e69175d1a5e34b88c6941f061c123401f803e281c25a8a0e882f0e9447b841712452a962b08aa50a15276670489d883eb07d40d9450f8a1a143c03e812a94ab35246a0830d14a92ad60288a02858301441604aa7899a39a2552c35f15ed007e25b801e95470d7c7984aa199aa2e4411e8c40919b00b400e80fc9173314411c4873843e016c69a8051116120de04980a90f11111645c8444806b00dc01a80028d2f233443946498c921a5a3dfc4e509d61efc4b28aa9106d2a7e59b8ee2953b01ac07c8238917f0adc1d94557917e35f466385571ae52a6e3368a99889e0eca54bc57f051d235e5568e691e912326082890290e7232446b427183361eea11dc87304e208ea54ac1ef0a912a2e22f8dd0929f33a462284bd19fd234e4a78a8a83433b841f681a0918f231c46947eb879e1faa4aacec10a5e255248bc1f90b990b2e1e382ca916722cc48b49e5841e2792549c19904952a4608686fe951b2a344354a279d12289a547cb55023a29e22edce071bda043c05385da951b1f9c0bbce8902ee0ce204bcc03012d04ce012813287ff168c31b424f8b220ffa08ac24f02290d961b2850c89a300e426842bf80b20afa003c2fb000d1ac600d86b093973e5c4e5405d9f2e01720d0ce890341271e7cb89c69517337c67382e919e92a260288328811b023477e4a87851e15e426b4a8582fe05b2541c6a71ed92a060e881cf040e06ea437c05105852086410886e84db02bc136499d80a208e211fc105047d24d613282631339245e48b8862917f24d445f498d82fe263253fc5191c0925d64b684df12e924f6205893709be24f24c6c1a902d919064c683cc8547004c32082a2931b06a44c6411b970a046c5174a67856212ba530c1d70dc9036e2d080da86fb09a40aa402186fa008252dc4df104d293e2be857f0aee039c521c151029e173a51fc08f1e4528f6195832d05b20b0a50ac20f1e7a147c50a4133805a00644e389b3034a04cc05f43d1844e0994099825a826b0f442328135088d28ee4ab85a8938300144e04a3591ba2702122c45d048920ae2bf8221044627e2159c2b3054e26da30ac8790c2a20aa518c233047203d44db4a2d85b2260a2d5c2210b55289e4e084a90afe2372435cf3d041e147c43581d0944b0cec0c142ab8556088445a46498c92296c52782ff14bd253e75e8a3705f6338a49dc93b129d20e65548838943f21d42694a1d8156085250acf350321284e3918ac10b9528160f781949407036c07e4901890a3b7413e8f68837f06fc271890093f7084c7e749f9934a12aa1d7c7230ac10ea61d783a9017d27ce6e480da812f3ab4023809701320c9c42d801d0e450e261c4856093e327440c849ef841e1bc200ac015088d0a4e053829293db112423343c98792160a4f5c3ab076202fa4f2c1a9039127864cd8560916b03e445a49df971a045c51b48d185b61352462c0d70279126e1e0849a9003362440048b581e600c2458c0d701f91ece4688aa90f65104620883cf11b220c42c98335116d10467b3858d079e10442d44637918a18dc45884e9029222d2458c8c50c6e052445848c584d63f4c31bc3cf118a18dc46b481f8a7614f405f460d8ab23482278c4f1103d0e3629d860d071a0eda4edc169037127666f68da6836f14a40db835a8d8f11a429141b7836e1b1a4ebcd530b990f3e1e7874a93ab054c7c582669323081c10680be8a73167c29c85d28c0f181c631834f06aa2642461c8c3082a22c24c6c17f1dad21fe0c9887f031d22ee0c986858d0a063a43fc0c700d50f3e22883ce8fef3f7c2fd46bd90fe22ea2d5c5f5046d0f3e42287f71b1a214442585ab079e210c229874a879f1af44c684df0d72213200ac015079d274600a8e568ca3005432841a1802a068216ac01505a921d600a88748baf00542eb42df802a0b7a4e7c0151bf9272e00a8fdc8423005410849c9802a))))) (q (q (q (ReplayFast.packedGroup 6 0x208468e825e85d7119c134804708c603a4411823b130e344c6918d071a622b4c25a855306aa23c211dc4671a6634546928d0915aa34bc02c838100de0e6c122823b0bde147433442d7805e07920f0c09908a2229c0068493032e3c5404c827f08a20ecc64c826904da078416b85a51a020bfc68742d79a2a16cc69241e183c203a423141e1877e21120cbc27f19320cfc04c819703c22444192419788a20ecc208842905d5017e22884ab0852017a006c09908a60264006828504d20b5c518802700f6005c0128e811ca6113474485b51b2e065c33587310e261bb43498b790d6916d603d80af072a2f7c6b7872285af02640068285072a00bc1448e5305ae16d42ed85b70b6215ec2ce82351cea153c0678a048bb700bc6308f3d1b2e09a4370844d117916d63d3820f031d0b5e006802f1ca6026416b83950b6a0b646d18195063616da2dac39505c611b6228842b0b690b5e04c800d08a209a416b8d970a8a1b8416c844d08d90b5e00682890bb60b6416b45db801a00bc729801d10fd0a1603e828514610d4641d896f11721f0a006c00d051f114c04c4197946236cc057854e801b1b64006411b81d2208a02fc3b315761ada006c00d0466088402f820f1e7a3e1c350405f81320784228800d0466255c11c857f095221e402f811b027b05140e8411b941e359c22685e680bf0cac4b38196801b046c04c81e1118209a4006813d051e0c7c023806708a20d440c385db00bd0a3e08d804701320784460800d027a0c94050828e8d7b124c3d3448f891e2a1a147c4510466063c2c0857f0c3a0a3c4ab8d9714622acc349411b813207844608269027a0ca44ce8d970dc2176c08d413d88a2106415e86bd05761b1409e82ea9183078400688791182011c0348831063e1e841a8c09908a2255c1a8818f0c3a2aca3d0c1ef04290d46134879b1a36348456883510f4120c6418832491830cac050819690f302640f0845108320ecc35e82eb0cda0aec19b8b231f5d20c61c589108ceb19d438941e193020262006c1e1013201f4518802f001a3cf411c8687028a073a0f0c1e10465208e4108ddb04bf097c43c46b7864a0bac20846af8dc216fa0f0c09900fa28c4017882304fe114400e839104d215ec35b85db106222a44158957119e325c05089110aa2113423383470a5a149c0c181e10d5e334a0f0cd791182357c5738cc7193a0dfc0f04911877201a419448cf813201f4518827f064920c604c807d14621adc13f84510722229c35e82eb076a032436248238a1206e235ec26914e11ade2bd809908a21ada12fc25f10451a3e49288cf12411a0e341830d1746298a17bc3e110d90bae34782f705d635141788d3a8d1f1a3c49543bf89260f741f08e7d077e0a3c1a086bc8d1f1a3c6a082f31a6d0bae17e82eb1ab51b465258d2505ea345216bc28505ae1b42348c2851ea518467ed81c8893b027c4b5446d88521064233875f1a510a56418829512250f166038d05093e34aa0b9cd971e0a01bc3708269045608cc5ff8217093a00fc0e1815b08da1a440b985930c2215d41e285d491df244449141e5832e07940c9426d84da13c246cc467093e261c68348c59b2e224245ec75f08ce320c6ea8f0483eb14440fa850a852b0a5414c88ee90630a5c14c88e08f6723643d9883091732aa44b4446d88da1eea42acebf104d196e3ca87930b2633bc3c741a19b2e15140d0444792ca22f208dc11b19a50b162238aa31e720b122f3ccfb130e33e202fc95700bd026632d8099047208cc2f388b886fb043c462846706f91b6e78589408bcf019c08785e70af61ade2d8842c8d5f1b8c52d86e08cf7124c4a98ca2870b0a3c1c283410772029c155465b9b6a0264119857f14f22eb42bd88a904d2196c224846704d2365c370875f19ae341c604849f0f0d196e159800519ae3f4c37045b385d234222d2c2f305da340a26dc105128d11b648f8e791065100e6828a47060e34aa136c6e3104e254423f84a108060a6442a41a18dd6336204cc0990146026c1368337034219ec74080b1015a11b432d8fbb0db61abc35b41a19d021bfa04ccd97046615ec10f8099034216cc4ed41a18856026604c82330af62a741108239116a06842d984da8343026454e8fb5034224ea04ccdb5013216946cb85b713b710641348cd31b861d722d2c099085504f60648336813336d404c8d97047208cc07c85810af608844ed8a79027a0cdc06380a90b4a3b3c2da88af15661eaa50ec0a903051b5605e8a1c8133026411c8a9d0daa10ac09e46d5813208cc2bd8a9d044629e408685b30da92a7619b8ecf018e074253cc3eb047129c62788cd292a3209c27086e291a731c46b7852717e11e9e74a850a8f23029c37dc4490555136e016810d0da90cf605c80a704290aae09d8608831b37b471b8254813308e4119857b0132314402485b1086204f608785e6813308cc11c80990556326204cc233047203646da8221116a112409e80f90afe15ec2c0809912c60cfc19e88ed09b6043c233837d13a21694054852d153a143430e818c8b4b060c43f4099846608e406c8db5044203e42bd858114e202a405380ab0366042c4a880f9013236d40d986fb0bce1c2c2d98411115e2acc3d0873d0b4a1e9a37dcdb5036603e404c83b304d222d4224846d07da29e40c1854d05c6234c3858a9f0f22) (q (ReplayFast.packedGroup 6 0x186106809b001a08c4246804b04820a9410a819102fe0184194842d01e60f9445a844f070901861528215031a026c24682d9062e133c45a8957140601346c28060854b026c2468327065a0b6421683e5116a038435941ab891a05fc0d5421581962b1c1ec8214852b02f40368f5484fb17fc089863e84e305fc359420d843e026c24686f1165206b410686a7103d08ee11a81fb83f6064211ac48d02fe187426589bf0a2507ee05084d4828704144a5409f97ee0aaa030c9f70c2628a40e2873c809700341208061013e09f4767818b0312012c0a184510861050e1158451083230845738cc718ce00fc73681c502b217ca025c42f04e208d40a18ecf03f608dc75985810af615fc11083f1009626fc0e8896283f709c41348143013e1a7c227823b0dc234ac0fd8d2484e3050c10f805b1d6601243c8806a847718dc04f84251d6e1d720a1c2a5043e016c024806b116223fa030c00d048209f40c5818900c211440a1841104d23b3c20c843104e208dc123862508a60aec14a82eb047630846638ae703a207143cd42718862106420882691d9e1a7c22982bb052a0bac11d8c21198e306c5734061801a090413e818902860a941388237048e10bc2c083f1089e012c03042718286104413480490d3e01ac21788af052609c4370871e84e309a4175858d04e234aa152c41104d2106421887b71a561d4c17582a48287087c02d804900d6029c304814301ae029c09d8449116109f616b845104f90c261848ab913610bae27784ed111109f60068241085e09f2152c4eb0f2509f6006824105d60b5c22782a517ba201c4de8411115e2a6c13e810d116a26b2175c2d708a20034120842f05ae0034120844f054a2f7419b827d13b22a6c1754337813622d402d42eb915e0ffc38c42a587660c1415242d7801a090420c84310d820b5c22984190862104413487b70806291c136811d16590b5e0068241083210c4360845300b6233413682a50d8a19bc46a42c189661822152c3ff0ec50a5620b82951a810a667348c5f0ac10a3e25e86a8851b3a44642428986420792138c5a90dc108d62a28d9704d208d2136c8cd0581046e6cb80af0162046a11dc431083234aa11ac6e1093907ee21088a483c31eac49b88768343079443f8a1d066d065e7d787a082e71b84410840b04bd058e6c286e08237152c08d400d9b6a003204cc4930a1501b605e8f2680bf371c0fd8f26801b0264006805f146201ec00b8025000a3a042878d9700da058c2b081730b6e0c8c4a44173800a01f403d82690e621b844ad4163801a017c04c8a311d1201ec00b80250a1e365c36e811b80f609a439886930d6a1ce439986e11b6d01b604c805f146201ec00b8025001a143c6cb8e8908a611342288f170e261bb437a8f570f65017e006805f00da065c08d820f1e7a058c0c7411b80da05cc36c811a82e70aa4257411b84d20034036805f032e00bc0dc811b0476365c42d835102e60a4413f827d054a39ec0f081a104da11fc25084a5096a343463e8acd09fa070c3e341e184d234cc6438d171e0a0a2425c85be82e70264006805f00da065c6cb8451023600bc0dc823b10b609cc00e845304d20d4404a823503420784136847f10be0a6c2508c7b02e62b2a11acd0b190e232c6f18f04823702646cb84510dc216dc2d884070af6046c11a4197803a00b4017850f032e08cc10781a71252060c0c741979ec6158a036c05f001a065c03682331e7a1da4435406d8132017c13882bd001a065c55d806c851309b441e42859a66345c17d8a4c84e316c478b857b0fe901b601781b91b2e09a422884af1e2e10443708351083210a4682806d1901065e24981970a1608cc348886a84db1f144b88aa912ed078648f89190a42249a036c29900d9068641f8840832f0074016802f15e21af4287833f03663d8c0548f8080db247c138883280bf0a3c017800d04d2026402f828504fa0a24255819703c2142c13681a100da0c6c0f2426d81321144410825f081a209c12f859508a220841e086e310461c240748d4a83c3065c02f828904fa12ac04c8451050a00bc00681e104da0b5c13481b905d6113414642eb85d60d3c3e084e50f7e257a1a7c3b309d61384478862d0742340a175cd091a66256c4758f5b122a1a3a0f0c05f05120264142800d0a15065e02f828904fa12ac04c845104d20b641d98d9703c2104420c8429032d078616c846c832f1b8420b8d2080bf0bac04c800d032e017c1a781e1077e01b603688a8877f00b401782eb0052017c4d28099069e114432381e483c300bc2288d9704d21b8437581e5064207821a7c2eb001a08ea1a0c4b7096a311a175c2690132065c6cb800d0682114436e86e10dd60baa1a0cf530465017e02f82330b022a5a146c26907661a5c1468d271a16321c422884b1eb60d3c41687ae85d710c420c8d2c80bf1b7402f42d7953a0792146c4f104d21a5c422884b1bde342c14d88a080bf026413f8451051a0cbc0cb8d97001a09a4370805f095608ec3758d0b1a661aac2238c0d1e86127c4b4423b925208ca0f0c9571a59065e00684930a16124c00681971e2a078416b806912da02640068493032e3c540f082d70682119c173827f1932114400e802d04d2101c19182eb047203a4287851f031e071c1df823b130e348c6988c09189a154c46c86f8877f) (ReplayFast.packedGroup 6 0xf82027c00d0482013c0aa8089809e0034120821f13b2022459c844d1b2e10b44ab84670ebe114c60f8d791776222c24f8d471ef235ac08289088113022410f811b001a016c04d804f0096038475988b50582023416c84d503122952070c00d00b6087c02782410096044c216875d01c2097412a88b100ce2a2208dc4911319044e044805b001a044c0c284cf098e280c02681d082270034120842d009e012c16d800d0112026c10f805b02263bec0d2824112ae1d4c3ae80e104ba0954458806700a2064419689990b76396c24f8ac281c3365c07081268227096435388b11322038a070cd9712e90226006824102c62604044409f9b2e2272044c163001a09040278d9701121b84134845101c206141de8113046e088c04f411381e2027e0868957013d0386006824102c611440278d9701121b8408d82690132012c089823701e204340b6819112ae03820b6c2370bae07a40cb816d145a13520b9cd970eb5058e0278089001a09040aacd970dc2365c32d4113913e091c7d782d90f4226dc071c067032103861e28d2b172e32946ce860d09b5027e78e8ab1172d022602780eb011102666cb888a8113013c10f8061001a016c120804b0112097412a81250132365c227885f08921d7c44081d311290226025804f043e018402d809907d6022204cc5f51a6a22c403381911f1e0634129408d97ee1bea044c04b009e003410f80610112026c02d80f301f202342c28d97048211243af85c10f29023643a83c9013e287a044c05b043e17d44398d351162019c1968215032101860c083bd1505013e030800d009e09044c04061801a013c046820d048211440b9800d009e018404682370446012c0868bdb041a09a42bd8453071a1144246808905aa0b6426b81850312074451e8fcd07710226120806712ae353a027c061009602345ed820d046e09a42bd8223071a013c159844f021a11244f680e302aa26440e881c90346069c05f80c501120c9c16c82d4809f013c38a800c809f0234025800d009e02640c28189099a26a40e84099801a023403082370446012c0868241044208345ed824705b200c4033895704d205cc6a7404f801a02340308237044608842bd8bdb091a012c26983b7125206140c4803103a2013c1b0832c811b00341208061011a038404c851504760b5a070c6e104de361204cc48d0132227c11b40998c3a1432046c06100b501a6185860702261812030c00d0482018407b842d00c201a4006808d031604f2046c04b00c201a45ed800d046206ac4c182d901ea058c07b848d147a0ca4140827f0a1614ec0848e73032101a6034800d0482018407b842c80d3058c030800d0462012c12080690132062c0c480e101ea03dc04682c3062a09fc01784d50a7a14ec0d98bde811b0b9c19282d901ee0234261844d1b5102364ab82690aae05cc046409981e203d407b8a3d013205fc0fa8329058608d414141f585b2394c31d8982813306440fd80a101960b6431d82eb130501a60b1806101ea03dc00682310096026c138898305b211340348189147a0ca46cd828102120262034c04b00c2026c006823104e2260c16c80f5091a058c07b824109aa135c2bc81f503f601a418f867b091e04bc3438fbe83eb0b6424684d70af2113451e80690316011c33d8abd12ae2c4c3af8ae5055a35c20b1c45300c102366968d2b180e312c1e286f880c302341f5800d00960184046844f0312058c070c725063e03820b1c04b001a08c40308189011a090422781f50316058c153826f84de1b82153c44904d20a9a16bcfa311390a9e2338474847716342df861482c709a40d1823b062a058c2588d111a422b446038ca518960dcc0378c6a8477112419288ed05ad07d604d827105820cdc16c80e190621352046c00d00c206240c5804b00d2019c118848d048217d450180fd1162161404681a303a20a9c070872509aa145429e823b0366255c559879b03e908ee12a823b04ba108c7d18794854f101c06784d50a2a08ec3db81f48477095412e81f58b5216fc3ca40e192ae399c6c2860b0f250236025806100ce003407e802511622d1c0c4818b00d20904225808d0e4a0c8c4a9895708ce0df40aa820d18ba09743ae8b5b173a2b943e5408d801a1234025806100ce280c2c28241011a0a4407489570b520bda046c00d091a012c03080671406161407e818b0482255c216860b0b521e4a030c00d046212340258061011a038407980f9089e0c5c0fa82a707ce0c442c1823b17b606ac45a431787d603820fac32905b20b6c0fa42eb891a05fc0b681af0f710b5e1348d850dc2217c6828d1b06a62b420face7307720644051817f116903860068241085a0034120806101d2255c1348d850dc20384695408d811a0fbc0fa426f882a097a0fac08d00960fac196408d80c20034246804b048223341378051058603f4225802503ea02341b281a7085a0cac16d837d017d07d603088cd00a20b0c24685f506c607d2137c00d0482012c216832c81c309bc44e4061801a08c4025809b00c2014413882c1119a0d9c07042c1854e22d2138c48d04e1038603080510522083400680e9091a012c12088cd156a0b0c2c2844b01c20cac20385a9054b0f843b9426f8b2609bc2b9886d1116126c43b426f87ba1dca0c6c26f158d038600682311b5203840c8833d0581))) (q (ReplayFast.packedGroup 6 0x163c357405f801a09043ad804d001a0904208805f084613b40268051001a09041348855085e34aa02fc0891b090146025804d0a4e3d2c469404d8096017c0288a8d00a2058c6cb805f00963cf428f820f03a2016c0b6800d043e026c120804d089a2ce44c1814104e6182412a80bb157a3d7403082e703221594396831912ae1d7c5298d7a809b0144025805f142a113c026406180a2012c02f886a809b014402d804b041e0744026816d02c6017c0068241119a03f424b80da80a30144228800d0482255c030806681c339f41f0829b11cd019e02d8051089a003412080e914b221b2030c05f1cfd014602f806100ce2c8c0284067843e12ec05d829500561bec2d5405180ce0142044c4251185019e070805a80a3016c00688cd01d20224120821f009601842968a83036214ac28a805f0136038c43680511f8a1d9c3a9879505360a9449f858f0b7e039412e813713960b7c4f589d100ce0332028c00d0482038c074804b0112018410f852d1506141c2848515075a159c7b9836d0522014455a88b10b0a095417b825d0b7e1bda071c05f0225022602d800d04821064030821f009614b4541850900be147c074826d0112038c4368753110e0a92071c4191cfd022604481910c723dcc1b640899c461a7c1b6406180c202242578b2314ce16ac439408980be087c00682410112365c0a4879481130034025805b01c202240c5856281c3017c0068241089203ca044c05b01d2003402580610482017c07084071e9639fc3b9875301121d9a070c05b119a01840258f4b10de018402f805b119a3662030c05f043e026c025800d01c201845918f7101c50186006824100c2012c070805f043e026c07185ab01f206441058a8302d600ac00d81090b420f22084cd9702ed03e628f811a81c71bf414a817d13e10186006804b00c20386772869f00b50186006824100be087c04d805b00c23acc07c850f025606c428588b50b423b22030c05b001a090402f826d119a106421882e10d8a39fc3b1405f801a087c02f804b0482365c03080e1041e113459c805b03a2050412a842d12ae119c3af825d177637540a140e180c20384075406180961cac070800d04820424030820f1e7a016c0e8819901c614546cb888b0ff61d5a071c85b0aca0eb425640618212012c39580e1043e0034120806102fe14cc2988a830332038c2278d9702aa222a0bfc72b001a09040708d970212012c10f806109aa222c16d82d90136016c0718eb3116a03e443a8a850332113c0aac4491b2e225442f843d1101038e02d821f013616ac69a817d1162274407141098096087c04d815502fe083c0e8805b1d9e01340c884cb021213143208a0282ff087c0708061009605542998a83036a00bc567800d0b563da42c2851504821d742248d9701c90556025864b02a905f605c81b50d4d05560aa800d0482365c10f805b1d6603e42248177885e22bc02f82ab08ce1d7c0538bbb00d6045c53b4155843e038403084d5043e016c2d588cd052a0b72070c00d01c205dc120875a81c300340258d6f0a4e038402d821f04822ce40aa842d05b209fc26a8189065105de025852701c216340068c710362026c02d8177058222d416c84d50312162c19441778b1a00341208a3a81c3003402585271ade3d047b7404b801a09046cb804b1131013e1578177095e12a47b882b50afa15dc54088370c21012e0068241009e012c6cb86e101c2027a0b6c1a902f9038678588c4809f013c6cb800d048222540258891090622742c98519043e16fc12e825303323832025c72b0095013e591804b801a0904027804b1b2e1bac07086e102da25cc6f1897c82db013c0258d97001a090437580e104d21b842a28099118a137469940e1801a0904027804b01c205f40cc8d970dd605b44bd87fb12dd05b60068241009e012c10f816c82fb087c5418207039105b66cb8149912a36f444840e19b2e023644c80991b2e224444a88610f55012e027800d0482012c070804f0b120034120817d011a05b40a484df04d505f60068241009e05b42c48eaa82db05f40b6888e82fb1624046416d9e122212070c89d0dc2224478588988097058c025845102da0034120804f1116038444884dd1131055610f809b01ea03c44c1812b02a90386006824102da21b4006824102c6012c0b6888b009e114c070416d809e16240068241011a0034120804f04d605b4274893d11dd05b6433888509c624f20b1c21f035a1bc41038a8280970034027824100961124079805a82ab1acc0d8811b82fa2a0a089c5891b2903ce10f809b01e603e4155812b0d4e06c4089404b8096016a046c4470b4d017e6f68609029e0952025c75d001a0904074821f009e012c08d87731116017c0c58215031a0cf412a88b109660144225832d080e0232044c29b0549017e0068241009e03a408d888b0ee6087c2fa86fd0096064403388b10c12095455e825d00be022422580e111d20a6c0938af90549049e26e88908113022457c893f09ba146c5ce8d7e823716242d481bf0b4d044e1e68ca281c303844b9869b11ed0386448898b10bd02361f0829b10bd022636d8868809f00341208089009e11446cb86e104d210b44ab8d2b180e0384087808d02862e5a070c237165a088c0868111172d02364ab842d1b2e1b8413480e9021e2e5c4648f0f093e) (q (ReplayFast.packedGroup 6 0x377c2bb8221075609f419484490ac6366c2888bc284fb11ac17282cd042908862b286cf065506de00681b701122074401822104870e642098f7a844300340db8803011220740c285650a2a38120fbc1b7001a1f8c0c281f7044200343f087dd09ca1f42110c00d044212a4257856709160adc106818283ef00340fb82218fba0884270800d0fb5088600687d083ef12a42bb842b0b5d022600682430112166c0d9cf7102350226006808902cf1f6c3ee84dd0fc105960d988128113061400680891b0e0f3c3ee84e10fb502260b381f702ca00ac28f800d030a0624135859b1c4208d411080890fb508862cd8ba91d8622dc213844d0f450226761802b003603ec11084270d620c9c1d88093039602243cb4221879e13843aa4167801a061405987df036e059c78088130fe2200c74c880908921fe440881b11b41059e0068005048616e40c4800d1d86166c6e6811b03f205940b38ba90d9e08843f584270d621e8c193846513d50886173842b17ba0f241108648836f00342ee408984fa06dc044428b8aa60e9a143c43308cd0a0e47988f7147223e2140c281050613fc455428388a21d82140c00d0fd109ce2468d6f0bbe3c52138c48d130a3c520dfc3f307fa2ef202dc01700b503be03e82711e3e03bc1a48343015602ec0df40ef887e12a478f857d090e03bc162427196463dd2137c37f0481012e2cd8b5300963c02136c3af064d09ae006824284970c146c586c4829f1fdc16e404b829e012a120c1d7000d08fe17d84f484770ba434a4239998a0fd45c083f316f508de4d6811f02461f2211ac287142508ce18682f3148108c627080a48447157c4e442219b72374a10fc0a9014e099c3d242159bee0fc2106c0a9192507ee0f68dcc83eb36e46d241f385c60b840558382811b02347a441a188ba06820f4c2cd1c7d0786241850083a71a0c78141bf85be15820dcc47b0dde1d720dbc0030ce60714588412b826204ac04783748367206c26e88168363106c3fc41ab9e221f7a0d4c0b90176153a0d2c1a51385069e68a84bf189d06960d889c6834714a47a541a188be1dd20cdc25d1eed065e0b884a2831b25746ef41818b3208fa0bfc00d1f8505de176839682db0cc43ef416b9fbe3b220b4c5151f6d058e15a82a91385055612f84f10592209a0a4c0a71259050e3248327079d04f63d18ba88227150c46840fd8a8214fc05f40f9833603de73c8ea70a0103d60b4898e81e303c43b583c70ed903c61e183c10ee9011e2948c950a1615dc023409b81960ed2006c00d0cd6026a071c45102e5026e0b984531b2e217c0b9845112ae21b4006844d1ebe0f6c79682911d6a222a027c0050611003636e800d08a605ca023c10903e6026a006c047009e0032046cfb30a91016e051806a809f02346cb804700b62c344ab804f1116217c43b8f2f10d9013e02380e1046620ac02740e19b2e1b5a027c05b008e08e407a804f0465036e4818919059222b202dc04700b6003204dc52901b60d6a046c0471d49017e7a489d51b99016e6c68172809f08840d0404b96a6148a023c2411b2e017c02380e90462043c07b804f0226012c071844d00b6255c046809b11ee25644bc8331121d026e47a80e101f9012e025805f008e08c40278897013603c407a80eb025603e405980dd0a521a7410989cf0ac103e6027805f008e365c120811301ee03e2089cb23144e03aa07ec90b1192238448c833109ba145c5d88661178102364898d1d1271013e02f804701ee09046cb804f144e03e402dc20f0279013e02f844d0482017c02380f71b2e012c046805b009e03e2046c2411b2e017c33a8047046228d202dc891105222cc1458894808f012c023805b046e02341078f3d01660cec3b7408d9b2e090402f8047046e088c2288957144e10b4086889902262ef40888b54808f017c22682411b2e017c025805b046e0884111810d08a2255c216808d132606e4023408d9b2e090402f82370afe12a40468241046e088c228842d12ae0434110857b00b6012c6cb80fd008f26b40c5804703c104de77686d2824f062c79a411b830607dc48b40f981f22262089c127111503ce71c80f2821336446f585cc81fb06cc31580b9017a150423885d281f3222c448885f131621b2079ce210b9d03960a685ce81c72ecc0a0837481b7323c2e540898ce62c02033c5291d0e0d6c2e58561133602ca030cf630165014623f84c0809f14a4026c04d0aee008c2858529016615847b1802f09cd013629481b70b95012e030805100962c8c395804d009e21aa030c00d048201340288b231b2e1b84254857f1ee209a40dc8061146a23744e08077051a1a4a030c00d00bf09040b94051801a090402680511b2e012c44a889d1052017c3d58a931e79017e37086e7105101460068241009a365c02580511e7a066444e824b10510146006824100a2013444e8593113a20a419a887680a30144006824100be11444ab405f9cfe017c028804d009631c46b785270c3a135422688ec80bf114c028c00d0482013402580510eb6044c6b7852718e2187426a88ed0c4616142d4844912ad0146225800d0482014402f844f00ce01343db889100c21bdc2c78b9d0b810186006824100a2012c2278891075a0134044842d04d21d740308515096e15940c28c4a811309a42168d2a80cf014408940619122) (ReplayFast.packedGroup 6 0xb3606281d0858b158c2e689e10b950b0655e84688013002451740af8c6202ba15dcedb05590ace00687ff09fe1ddc22888fc834f0d040d342ad90c61d347c2844d10c905060c48140816f166408280b68557365c0dc82ad1f4e0aaa156c00f10b10aae5918d97056631bc15580eb05760ab46d08942857736843de42b3801a365c57583da855b120c6d080f910690aae10c877b1df21e3a0f6c2a9017e27142b181ed0b9904d60a6825a819b0ce409a80be801f299c0668567089e393406485630a6e12a4245800e819b299c06642118abe17342e58153083d033622880cc8187030c73d84ae819b112410882ab1646113c2538c6f05520d1404d8d9701990aae108826a855314d41c48cbe854f04dc184830d05e617644d3421198de16bc1f484ae83fb08441e889c480e301c40fe404580e20112152c07109a105de0388176854701c431442a180e2194a009c07100250a7e0388de6853b3e740dc428b9d4606141454295870e3b02146c14b029a3c02145c59b12a906ee3c487a3037509f61da8dd314f906062cc8105080a0602139c27304ea220207cc21b01f109d600687d91bbe236a139c00d0aee166c5d6887d10110946486800d10163b6c499407599fa12f467240718cfa01c422686ca80e301c403a845115fa1b0a11dcbb3035a089c12b826501f908ce1918566819b03343b18767074233aa101cf590232080a110c5c91e9507be22f81ee840b25140b285828407048c4e641fd80ae37720fdc66d125e0c120fcc4dd09c20a020f7c4590f01077e27481b883b707bc0fd41d98b361b1a0e0cfd9094906c62258466832b07540ad8e28831f11742e14141890a05020b2c0df0219057e400881a82bb3dc43258b2318c23cf20a3c3e9057505062ce8901095504a609487370f0504a627084e50f0901967188064820f1e6407687ba81fb03f44ca40fb88a2109c3bf8f85084e11443bd40d98a4e09ca067c44d0fcd03363c7877f06621d9a057c0af0162153a063c1df185d03067678fb1028d027636882331a1e0bec5224083901a0592040c41b11f501fe005809d129d01be6668cd680ab02b40a681ab0061011633b87050c5d01062198d9a807b1fcc0d8400b8082280403f8b690232044461f8b0b00de1cb461b8c3d007a2adc1aa800a807b01fc5b48111161601045008049007a046461f806f186e1cb461e80cf187209d4174800d01022f1c069807100aa020c005c07f16d2044458580411402012401e8119187e01bc61b872d187a033c61c827505d200340408bc701a601c4621805517c60114150863d0c861754102800b02ba057c2ca83fb0ae9020e621803d069a02540de818f1cd6020c5f18c2705360a740ad87ec810739ac5f18c27008a127c0ad82a28103035c07d810102820f5455b8355053d01fe0208a01021e2c2c08f8c3f16a600f4086801900d60c8c154406f86421a1202cc00d01fd0106031811d1616043c356403d855600f403f857f0af6029c3a7870f020a2da201ec03d186e0a541468c3d00b22f1c0fc80c7018230b455b804106aa0e6c22985f90cb21d04622860f186a076435f88430c3e11e41b98c3f063630e202cc1f9007a30dc03f857f0af60a541468c3d014e031c0608c2d156e01041aa839b01b217dc2fc86350cb21d04622860f186a0764101839f0e1e0a9430c403d80fe0a541468c3d0252280406380c1185a2adc0378083187e3b4c1908c3900b20dcc0ca80cd1616051c01e80d9010217bc0838669186a076c3078c44832b04a45008083187e0c8414a874a8253018c0fc40d980fe15fc2bd8581015206f40e08251184d033600680d902cd01fe03f8c3f01070a3423c8c3c80ff0a3461e807f1872033455b81f9018e30b40948c3706aa01046218559047619542f88082825307e419080c7185a0a541468c3d188615642b38280819b0aac06080cc820f1aec38240cd84fa280203fc07f032a2ada03fc0ab0556310c7698c37052a0a3461e8355019a30b40638a010442041c622807f0e062fec61d85c5080215446d1410786ee0a2a03fcc37051a30f41aa807f0556029c26181fd06da0a4c6dc8ea50866110c6cb8bc711c63b1c094810716d1088632a85f1054e08820fec4411b710336155828d187a01fc0558c43052a07f42ac82ad06360332156caad0bf60a04264856485570a34154cc3d08ee31020fcc0a703f1065606180c103290a9e03180a702f61ab214ac28d187a02ac1738295187e0bf41788c3716c230e2152c05516d10a561468c3d01560a5462182ff14de30da14ac28d187a30e41798c42851b0324065819484fb1ab408e8e3d1615088677b8b0a83f32804356811d02f62c2a0fbc59b1e92323c2e641b98f16114448c800d09fe205a0b4c45d123605a42de41b790720c120d5c57d0afe039a0b3c3ed1f0502260db8089001a059a044c089001a1f9400687dd0b1e00340db8b23035607dc00281b90b7e00343e641b99ee21bf42bf822713f106de0db845103ee06240c28d8704fa02240db80050ac60eac28f81f90306153c00d802b005e194422684e6836f07dc0c28d870112062411081b7080e09f41cc81b884fb15940fc86cf03061ac419341b7801a06dc11081f7030a361c0c485af0aee12a407f827d1b3220bc11b427d81fe399c0868236844306dc28f81f7030a02240c4800d084e)))) (q (q (ReplayFast.packedGroup 6 0x67e6cb881c8303365c3cc416d9b2e1d1a0b5c4e100a104b66cb821908e604b20b1cd970f1e11346cb80db1f0a250a0aec24b00a104f609e873a81ef087407b41558892036a096c7871272003440984511db6244a095c12b025904f60ae813d05fe0ba45708c19038a32da09ec13d02aa0bcc56d81c5182505760ae816305da32ac60881c515b1058e6618c1d038a2b8a0aecadd1966071460a4155981e071456b415193ba10d45284129825201420a5c64900a104f665782f3194d04e62cd800d029d04c600d8019003a03e4114871681fb04c407e82ac8263003427f87d6820b113406d40fd88a21d3a07cc01b003a125a077c44b01b503a629485ca81cf3dc420440db801a1d4443887d91db6033622882ac817f139402840b7967e033a057c5150a360a72042c1d70109015e26e81de80a3014405b8853108e117c2c980af00ae0a042de85150a3209c44274057815e17a4203872880a3213402b8051016e12c406682810d2e3c2c12e84f1017e06640f08051109d02fe05f80b700a212c434b828104a615fc254884b03f23cfc2ae40cd80a202fc05b84b1041e3bfc325838b1cc60722028c05100af02dc429405181b6039c0fc82810a36163c05f81bd00a2015c06640e79646212a06dc58f017e02dc32589ef0a2a13c42df40cd8a36163c2df855b0b7a01442ae81e3054502fe3cf80bf109600347a287d0817f02bc00a8281016e214c28d858f0b7e13c42548b230afe36f442740b7817e02bc1e78015050200343e88219089e3b0c4218407108e3a740c083f9016d02fe00687d1016b13fc15640af9b2e214204ec48301f1023e00687710fbd022e0d681cf00ee022c047823b026204bc07e40138cb2004a04ac09d012a2c4a04ec59b013a02bc2268772815f02bc04e859b089a1dea04ec09d0b36167c0dc80951e8e02d405f890304320f6c4718291053624e464c8ea9128502fe2c2859b0b3e06e404e8f4705f2166c2bb80af0952244a05ac59b0b3e06e405a8c6f017e030e23f848312d102fe04e859b1e8e08642c28574816b2c8c05a859b017e251c7c28958817f02fc2cd8f47012a15dc0d18529079e142c19780c3104a24e2061cd81104a253205fc0b50b36167c0dc89031246242c0d1840f079d02d62cd8f47013a167c0dc80950b0a15dc05a8219017e1c2448940bf9206242c22c8551196210a445680db118e0e946ae81f51aad02d62cd80af08a61dea057cedb013b166c00688030ff2027440983590fe2114c0068746813b166c00687f910060f0404a85771d2d02562cd895680ab04f408d401f8722007a018cf8d0b9d007e006816b06950056006801508ae168c00f867f001e00c40568465029a0274157827309520ce452782ad01d23a4c65e816d0fa500c600f800f0b360aa419d809d13f6191405f401f802a007c0cf82930492265a00fc01f002a05440568f71031a0ce42338019005a113407f80550951007e00a80bb0e5606c400a80b508de0ed404d8930802b07bc63b820b1ee204e42d184990aa21cac0c1801500620b9c15780c3095212bc1898321063a15840578ec51ec2025400f806d019a34545328c59054a306204ac031012a3c02066c0cd08ee297a066c4f90cce17b432e8627155d00c663b868b006102be0e98d6114c6197456f4031813a1cac14c80151ee207bc105818318ee084c09c842b1f3601ac01880a1015e381c2278904815f02bc1228b6d095e0fb41848117050902be5318117174900c60f7821318ee10ac7cd806b013a1cac14c80150ac22c8c25781a907da381c1538847088a04145d2401598ee00540f78095013a241c0a580ad04d2082c2a38f71015e3e6c25383cd136a00c41f580e6815f005404a842a813b08dc76140958e5607bc10582131ee2003409c818d055e382404a8ea50b3629f4761867f0b9612a40c5840703e23ccc2578291056a0ab404e8525019a288c13a409d8cfe3b0c09c81fd01d600143978308812b01b463b801f964612bc18e8e3a802b3dc40f7872b0426003409c85a30932154478081a70952062c5918c77095e122400f82e7055e109c18e82b5012a03bc2b08e3b0a2a02bc6d9809d089a0054393815d0e5615840d48e0702a9027678081a91c0e02bc28a82e7001a11f42d18499013a06ac77980e902ba3a4c402415d82ba097c70282bb0fc9027615782e71e02168c24c812501ae02740b1815502ba208412f8e051cba094204ec309013a055623b8136813b168c04e80030cba26ba04ec00d05721d1474682ad01da1f4a00fc1391ee207bc0d38b2303e212a42bf84af18ee062c78082c704161cac0c182130b4612642a8842b1f360fb415b8095089202740aa845104b637b43a582a70142007c16a8bbf047a31a216ac2c705f60a1200fc2c7048a0c2417d801e850b007c12286cc813b0b1c04e41a798de16c204ec2d9013a028414281a7048a0b5216cc44502b90b5e0b38a9085ab292417d8d2e83df1cac0f784ae8583113c72641ef964631dc2b3831d0ac60e2c0f7820d0a9e08de007842a83df31dc2b3831d056e10aa0d0c1ef03421df2104ce07046d05765698a490cba34ba09cc15d1646033e06784a8802b04e400a40cf8fce15fc0678bed09123dc451f89c2819f033c0368485019e15fc25d864a819f033c254857f0aee2fb415482c10b9e099449a82090ace) (q (ReplayFast.packedGroup 6 0x58c04a8b7f000f112406d833103e90016744800501c2166c2d7832300b5001603d8e87000a01f400b800d01d606440508007001e3d24300868118522c5c5ac8b4909fa1d5a007c005118a058c04c81b104e6120c0cb4007802a09c2000c017001a154400780150b36013406d80670046087c02a813100be14dc29a801f03b20a3452181bb0b5e00440de801319c2157c01982e706460eb418e8fc1006a054c000800713fe281c4fe8a0903aa00da003cfc1166a001c5088a17143200de1bc829e800f3f0400389bb047a2882003c161053e08046c1863306663864536871d14b9000601b800103ba05840038a61053e360c01d8333022e2e62003c11717062dec5be8379000d00060008c2518d9000653080010076323425e8c88806f00dc03080650dca00ec08b8b6a80cb045c5b3406183aa031a01bc11716c900d601a804b14c628ac5068a6b14f60de44494035837a154401a8061006e012c6398cad170232ec5e781dd02c200ec06982be80c301846198bc5086a30c2030c04b18a630ac63481d511bd00de5308001007612f44c44035837a00342a88035039a0514030803b006e2cba030c04b18ae298465a404b88b203f201ac0ff012600d40328adf008711643a74033801e166c2d780670855004e77f80118146003c2cd85af002e005402680670046042402a8551032210ac02581db05ce07dc29a801f01420764030828d01a2284c13680431f82399c1a68073022604b4009801105420e9c32a864f006606744dc8111134101ce0078015009a019c00b859b0b5e10ac02a819103b607dc050806101a2284c13680431cce0a44025807281a3003c2cd800d0dbe228c1934043801e01342cd8067002e01540068015004606440ed81f70a6a076414685af08560284030801f05ce012c0848551142609b41e982910086160c114801b02ae0b0c1a6801300e704dc1a6800f0b3616bc0258fc1009a019c00b8055004606440ed81f70a6a0764146842b0142018400f82e702121544039837301d20e9c13c86570caa383c32782cf090600ca039c34d05ce15440398c5917ca315439a83711c8d01ce1a682e70aa201cc1b880f680e70a841d381dd0cae32445f58e170e69004e7e080128087003c2cd85af0096005c5098fc100ce10ac0268055002a008c0c881db03ee0284136853503b20a34030801f05ce04242a880f9092e0b0c0ab834d0202004e089812d0026285c50381dd0541004e0098a6d1432282425e8072802709dc09e89d313d2267c068804300260e9a09ec13d097a0c2209ecc9b1c1e195c1d3412d9436282c53489e3135627d453a8a5f04ee0344021828e8227044c534837914bd044e1b9837114b904062a8800f002a01340338023002e166c2d7842b00aa06440ed81f701420184509826d01f20b0c1a6847d0522007c173804b021203a409b837306e2315407bcb9f0f5a08f41108d0c81d303a407b83a70cae199418484a504b503de60e8bef17d230540ee800681d3189c2f68659074e04da051c00f0b3616c42d780670856062c119409d8ea61d54118873a80cf003c2cd85b101460fa400780170b36377c026809d0f4a0a347808db911ae019c0288eff0c92062c76780c10279028e761800e813b003c2cd85af07d2003c33f81ff002e166c6ef88d700a2013404e818b1d9e01ac00d8019131e072c09f80c1089e09f409e409d801e07fc00b859b1bbe235c00a814300cf113c13e40618cfe166c00a8017001a27cc0b38f2104d90136007859b009a377c006844d055a03f476d873e809b003c2cd868b0b5d011e5d4811a804719fc007c00f02c6028c02380230aee019a011c02300c20274026835a813b008c0d785290a16112c04e85c7071e3b5204ec0e9009b112404a40478146003c0b18529009a003c0b18b190146003c0b1835f008d003e010800f014604b40dc4021801a07ba007c1010146005c462848309f6003400780950042060414e80f68043003c00b88c50906003410d8597013a0084155409d802e231404a809c8043073c01083d70ae90406051800d002e23140f081a704323d1404c800f055605bc0d140a3841e028c0bf40b1802e147c0118577092a046a051c00d004a026400b851f1e7a07bc7a281b880ef36640ae4025802e3dc45124017802e0aba010ce930301005e00b80b11d46028c14a89d1030a044a00bc52f014602c42cf8ddf096200342a8807b002e009403b807d000a04047d5868116122d245ac8b170006070c0ad80208163038435c40a38d720a2c29780a301620ed42b0428b8d720abc42e828b01c10abe297856285470a8c79e42a787420142152c22d033d0a8e10782a283db099404a81ec854706b40b180cf013212040cc81631e0e140211bc23709fe082a057cd97015d030e6cb80c281f7365c07d41079b2e041a141cd9705050a766cb8818847f365c11f42939b2e1cf2142cd9710210a066cb8fd084eb365c43d42739b2e1a8a138cd970d1109a66cb84f484b7365c27c42519b2e240a125cd97128d09166cb88288477365c44c42379b2e238210ecd970f69082e6cb87f083fb365c47141f99b2e23da0facd970ecd07c66cb879283df365c3f141e19b2e1f3a0efcd970ff1074e6cb84f6839f365c3dd41b99b2e1eaa0d8cd970d2506ae6cb88f88353365c49341a79b2e1e720d1cd971065) (ReplayFast.packedGroup 6 0xe74018828680af1164159404f82fa392a025cbe11aee10d46b4403d93562d3c0278b3a805329a421a8a72803f041400f80cd0052106c38d402988a200342298236803f012c08240138026308c2288013001a041400f80eb0116026401e807900ae12940b8802880af15c402b809a80f300f40068453013201e4142409b833e05c41524095872225fa045c01308a6087422881cf01d62c8c04c829b020a0f0c35283da80f3004c11583d5020a0f0c7a2821d020e0f7a02bc47d0ad205a201ec013039e00340ef801f035204140758b230132117401e843908e500f60098105003e073c0d48473042e15b40cd82548053004c0758b23013200340ef81050786114c105800d03be00f4796401f820a004c0758057065e114413a802900f214542298b23003d01e64628001001a2ebc04c81b9047615bc0f740579b0203f200fc8c5001a026448e801e8053114404a801301d63f2c374832f020a09d421b8457005214e41268ec88053004c228810501d61ba404a8453071a25fa009c453002600a400681ef0002015c03c810501321204407824b03fa0d5c128407980ae02640148481001a07bc0aa880f01f900a6009808b02c5004e082809f00f2004c0d68bb304ae15fc12e8b290a2a063a009c2a302c6114c009809f03f20cc402b8099090200a42b98eb08027114c04f809b02c63ae40fe8eb90aa2004a04dc09f00f206b412b80af04ba063a014c029049501e604d812500f2027c5b78103065e04ac0b1409b8546114c00981fc805f0e440174057816e041459f800d02c607bc229872b118a120c02b82cb03f9020e0418cea80af0cc433c851700ad025e5a48b57086a2bfa048cb2701222c7c4978b21009e01844d18b2501920bba048c04d00922c9462f8b20811f29ec18789e6811b04dc184805500c21762042c1111719020e679843517a5009e78087ef004e02e41ce407d8ea600cc3ac401781c6005c2ce83e90b5d015e6c0824a802f020c02b807d010a01f400b817280af020c14882b100ae2314006809908fe1144252816d02e20a4a02bc0830562026402b845106d2074410781f0810703f41218451010600043ae40839532020c227831d1d8605241248e07113603f4209845f16c5021615888be8107154404183b3056e114c0944083863a0ac404184dd08a21d52041cec3111a22147a780fc80fb23140b5809880f70b9c134407385ce096a033c2e705a5019617381d280a30ba4028406185e6014202fc2f500a1016e180805080ab0c34028404f85f60142026c2ff00a101261768050808f0c1c028403b874a014201bc30300a100d61648050806713ac028402f88660d1a014c5911e55009e00089d6804b00040464023897a08fa00fc20b0002057c041835c802f000415e401383f206ac22f8e0514fe0a0c28a858702c5001e0648001000e157c0c581870b6216dc2bb8323089e1c1c04d8449154a374c03680db083a118455040078192001c19182c0800f367400680010b5e16dc10a84490af60624392869f0092043c768844f08a2025c1d5802d01ae0d0c003825d04aa1eda003c00108ce15440d082390026001c6a88c1718ae34e456f83530109004e713878c800f001c25e81bf177e0fdc6bc400795da0ff41f98b70800b0a5c02840018002001c0028efe8023112407d400f83f60142003c007000a2c642cd80eb02e5001e0028b19002e003444180130afe089477582a90ace00440c585b10952003c003870a8023007c00282a90ac2005c008401f802e004c2c08047032609ac0068005163203ac011872f0026089c0798567042615841128eeb003e17247cb80071389007e027801e8047004c00285670afe12a410982a91632005c10b80eb0286008c7ea801e8047050c58c8561002e2ab421382e500522714232808f0eaa03c47544013800a2c640098eeb0552159c5f6821313a2007c132813480273dc40028567000a2c640758017042608d40098023031616c40b94023805600340a18bdd00460cac13582d68027009c00f8005163203ac227856103da004a011c02f003613645ee401f8b96173c13289c4802700bc00d8253022a26ca008c70d036e0142002c011000a005c05880eb0026220c08d8225003e09940728254803f005c08d8027058a157c00d8091004a147c4f5809d00a1004e00280b1002e147c2bd8011012a03ac19d81830056001c12c8449027500460028017002215ec4f286fc80233a240028017058a157c28f81c8800b0014132801103d6033c0098453112e04bc482857b04ae17340cc85150abe008c00f8162804716bc1918190803f1fec04c40138022001413280bb003e113c48280230abe004c108402384ca07ac06780170ac6072428a819900663c0401140338a2a005c2e28ddf004723140b180c30a01007e0028265002202542e685cf0abe119422a836b03a100460028265015a00442af82c5002717442bd8abc8023001413280b9016605fc1468742800f099405c8743029a3902002c005017a14dc4418263012a107c2e84005800a27ac1d48011000e004c1668e4c8027088c15140118166037406589ce800f0044002800704460642003c011000e032c0c8400782c600141d480eb002e23144f589c5139e374c1688b7f0b96001c04a401181d600141d489eb002e03244e289cf1ba60b4413e85cb118a))) (q (ReplayFast.packedGroup 6 0x11a004c05b0012002c02b81050ea9002e0048041021a00b400c8e070176029c0568e0916a6004402d800119aa209c3aa8133034a03aa004c041021a00ac02d8e070172060c0058009017600b41728b5300ea00ec22c810480770044000804116a6381c086802d001200ac02d80b9030602ec172800b00ea117c3ae400980f200ec0208e070022016c086802d005602e40c180191c120004159800900ba097a01dc05b00821c1c025810c803f00c403d40118082043406f802d0056381c05d80b91c12043c0328ded0022007c01981830a9a0b9412a807f104e2c72008c04100f2003438380110646016402484530075012602d807900821c1c008800d011604340158e07017602e418d81830a9a01fc15982ad0d323472020c04100b601347b884af03ca012445d404d8082016c03c8f71051212ba024c18301520bba020c04100e603f454582ac8083016c03c8011008207cc026872d00a236740408b8700922e4a040c07900820134396805b00220444048405181022e22026c05b00f2004402081f300b20144673804d0105014603c801100c201445c98cdf02220fb4048408380f22e2466d83ed010304445904041801a01e400886ff0c061b240208059009a2522020c00d00f2004437f86030d92016c13d8041129101ce03980fc80f7000407783b280e7022c3ae8f85020900ee01d83a3016a1f4a01dc0b50fc1009629180bb0049009e153803b0ec9004e013801280e304e40094015802a004a037c28d002501b606c8012804b0094009406791ae004a032c5030025014e3f78012808f3d2400940459d86004a01fcbd5002500f62d78012807316b400940338b3a004a011c59b0025007e2d8801280072d3c009801f1676008c0018315160e0c6c10a8b3312c2127c5a584130101008e00f8b3b1356008c02380728047004c4d58053003e2cec0118b1b006600e4761870d06de0e540368b5116561554022403980462c6c4d5801f16760c4c59985fd0bca17ac70d865f007a2c3c01c8084807b008c0bc8190806726ac00f8b3b096200cc1898b330bfa17ac32f807b0073127c58340338bd2004a00fc02316360b1c00f806f0079007e00982c700462c6c02c818900062c3c58381d7097a13cc310864d0cce01ec032849f0aa215545998b5106423b0c5a580330566019c2ce836f06fe116c00f8b4c80670fdc1f98af516a62d32001c05903122c3c583815900462c6c0eb8b4f1d9e000c0e28bc916a200cc7eb871d096239a459d4033807e071430d8e190bc218cc0ba80330bc5008e0098059030a2c3c5838b4f007217946fc8ee916a205640c589ab011204345a98e0900562d34595807103c6020c1bd8e5f0b5a008c1028b430962141479d408980b2062c09b403980b2062c4d58b0700722d3c3d885fd007a01ce5998b610176381c09b406f969e0c9c59d89ab00de2c3c1378241169a0e045a98b5115ea2f9c11e8b2a80df2d3c59d8073160e00e43d885e51c36021403784b100ca19c42aa8b4316a209fc0448b1506c61bca044cdef1c0501be02c806f160d021602c8b07169e01ec258806f8112147c6dd81951629008e009801500b212645a785ad135601bc59d803d00e601ec01184b1096a2c3c5a880e703661512039c6670bda1ec401c8b0680df26ac5a7806f008e2ccc395892e80df004c00a806f163612645a789ab0626326459985fd0bd6197c03d8073096215545a885450a0604da041c123169501be3958499169e01640418085135606145878b07164600e404786d5152a2d4425b806f00f5023e02c8185161e2c1c0ac8039037a081c0ba86170cce01ec01184b716761c845a8408583160162041c0590316023a031c1410025016602c8063146d0166009800d013602740428b25013e109c18d80590e223c8467180d7002633d4752810508a616c4143859d19e6020c02b8095096a33da04fc09b013a02141308b24813b004c006809b013a2c9404f870706420c6c7528cf519ba338c15680fd01da1f947138e0503ce05da04fc0130136109c383409d80260354388842702f6029c7d8409b99e2046408f809b1719018e031811d13be026e0878b2481331ea400940978026109c003408f807a2d3c4d5892f008e2cca045cea5002501de1c9839c80df199c2f687b080b73a8c009404b80560792014c04b009e016c03780470052278a037cd3d086a2f5a02dc055009a0542027c04f00aa013452b404f94e6011c6a1404b811e262402d804a801312c42a8806f0e060c4c13d831b199e332c0048cd0808301240238a32801f013c69a4007802611440aa85af1d8616142ce800701fa1d643aa875d0a360102003c0130b6e001c2b380770316003a03bc013000e159c2db818b012d01067be875c800f004c0aa8ec3050e001c1f78040800f004c006808b0b5e167422881e900ee001c07e408b8026114404585b6812f004c2d7859d0ac20cac1ca870c8063148c0188d8f0739022e045801307de05542278ec3050e0264020cd9d0082005c1018a8f1bda025c090808e8133004c2d7859d024e003c38680bb0411022e0098451089e003403c81e90b5e1674093807680f316dc00940378026063400a83b2801f004c2d7859d001d00860b88663038208b401b8d62803f02e46eb401381c6004c010821b001a007c140822e8027091400981728063) (q (ReplayFast.packedGroup 5 0xc019803d007e0044005815507d23ad400b802100823b3c02880290b061244246800f003201ac05481b5004900a6001804d048d00962288003007e01f402b4021800600cc01e803f004a11447678051058e0fa475a80290e9e1d4c00380210e7500a60aa8451008500960aa8077000600fc2ef8033007a0fa400a8005002611440148ded004e04da00bc003006600f41f48155000a004c228803f009601042ef801700ee011c0148ded1c96006440a8059004701a401d4017800600fc0028033007a0fa402085df02aa11442b58395005a0e747258028802b00142288003006600f401f800b002a0004036844f02aa051c2b38561050e00bc0258531005201042fd82271c9500162288003007e002c00b8001089e08340028c03018a0ed41688e4d0716071c7a98a82800b000c01f844f002e0004036841d006e05541cc845100460b1c01280050ea500960018033007a101c1278856800b11440018033007a101c01f80050faa093c3bc4023800600fc227820d002e0004036800b02aa11443a788490046049471740239e461d0a009c00300660fac01e400788a2003439f4003800e012c00380971d9e000c17184510e9e1d5401a802318322b8465b81c50025008e05f816b0eb200543a9401383a21cea001c09708a2001c05580bb00d60bbc7d884af0032113c025810b05820ecc0138129000604445dc40078016055404b80070072004c21d8c5f0bbe24bc55682e3044e00a405d84511c95004e0038013003f0fa402040138026005e04b8a988027025c14c815500020a1c2288015012e1d3c3aa875308b200d40b58d60802315e41f1803c8017002c009805b008a0194011800d002e002c533814f00aa004475a40139646004a008c3ed0021005e05e80bb04ce014a008c02b002e0c22005c05b00160fa4022400b80b6000402e801f0022002c54c81428017016c0058070803f004402d805d0046012c767804d1f920f2c22880f5003e072c02b401f80b60174000845100f90046228844f00b601141f5815500ba016c00083b30022019403380230062029c00f82ef0055007e00083b3004e04a46a2401180b60174033800100460a4400f814b089e055401880a700de030401381291ab600443a7401382aa016c01180250062054c009401f80b6000401183bb003d017604c805a806f113c01b405b81fa11443a487010eb90166027830880570234015813680af029439d4009824e002202ac063001101467898008809b0624004403980720022025c18b00110126019808680830c9c0a5403b88ba2392015c02b00c201544d3402b9362017c5a04011806a1d52005c5430726) (ReplayFast.packedGroup 3 0x2000c07e8d1d0559000e002800d0006041439f4005800203b415640039f0a03f2000c003006600fc00980050176002400585fb089e0594482800f000600fc00280bb00160b745b0844f120a11442538155001200040368eff050e004402780070ea61d5c3fe873a802300140538013000600fc05d800b16c2113c22882dd003a024c01989050bf605940aa85df0012008a007c00f026d002e0048005000600cc01e803f089e241400f4009800a02ec05380b908a2000c01f800b009601ac227801b003a0b04004804d05ba0124123868d02f900162278004801f1144001803f004d001600a800508a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23516 : (runProg 6 (evenMask 217) (s23516,get4 s23516 0) p23516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h27 h28 h30 h46 h48 h54 h58 h61 h64 h76 h82 h84 h91 h96 h107 h110 h112 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u15 := (R u48 (R u16 (R u12 Z765 12) 16) 48)
  have u14 := (R u48 (R u16 (R u12 Z771 12) 16) 48)
  have u8 := (R u48 (R u16 (R u12 Z776 12) 16) 48)
  have u32 := (R u48 (R u16 (R u12 Z777 12) 16) 48)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s23516 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5387 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1205 u8 8) u20 20),(R Z6808 u28 28),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨(R Z2212 u171 171),(R Z7532 u82 82),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3386⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z5630 u32 32) u96 96),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u65 Z1694 65),Z6885,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),Z7656,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4084 u14 14)⟩,⟨⟨(R Z490 u76 76),(R Z5758 u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1831,(R Z7083 u82 82),Z1831,Z1831⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7769,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4604 u107 107)⟩,⟨⟨(R u84 Z950 84),Z6714,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1996 7),Z7245,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2963 121),(R Z5035 u14 14)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5511 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1270 121),Z6830,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 (R u12 Z2260 12) 48),(R (R Z7562 u82 82) u116 116),(R u48 (R u12 Z2260 12) 48),(R u48 (R u12 Z2260 12) 48)⟩,Z3506⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u15 15),Z5659,(R (R (R u7 Z317 7) u8 8) u15 15),(R (R (R u7 Z317 7) u8 8) u15 15)⟩,⟨Z1735,Z6905,Z1735,Z1735⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7696 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4306⟩,⟨⟨(R u12 Z561 12),Z5785,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1859,(R Z7130 u28 28),Z1859,Z1859⟩,⟨Z2836,Z7787,Z2836,Z2836⟩,Z4688⟩,⟨⟨Z1046,Z6736,Z1046,Z1046⟩,⟨(R u48 Z2041 48),Z7273,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R Z3069 u91 91) u107 107),(R (R Z5236 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5586,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1435 84),Z6849,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2332,(R Z7594 u28 28),Z2332,Z2332⟩,Z3641⟩,⟨⟨(R u71 Z361 71),Z5695,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1762,Z6986,Z1762,Z1762⟩,⟨(R Z2635 u179 179),Z7723,(R Z2635 u179 179),(R Z2635 u179 179)⟩,(R (R Z4430 u32 32) u96 96)⟩,⟨⟨Z683,(R Z5810 u107 107),Z683,Z683⟩,⟨Z1914,(R Z7156 u116 116),Z1914,Z1914⟩,⟨Z2866,Z7808,Z2866,Z2866⟩,(R Z4944 u14 14)⟩,⟨⟨Z1079,Z6756,Z1079,Z1079⟩,⟨(R u57 Z2086 57),(R Z7292 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191),Z5300⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5607 u32 32) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1577 u15 15) u32 32),Z6865,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2413,Z7622,Z2413,Z2413⟩,Z3756⟩,⟨⟨(R u65 Z428 65),Z5715,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1815 u107 107),(R Z7020 u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2669,(R Z7748 u28 28),Z2669,Z2669⟩,Z4504⟩,⟨⟨(R u1 Z823 1),Z5854,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1954,(R Z7209 u82 82),Z1954,Z1954⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z7830 u116 116),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,(R Z4999 u14 14)⟩,⟨⟨(R u7 Z1145 7),Z6773,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7390 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3327,(R (R Z5349 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5395,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1212,Z6812,Z1212,Z1212⟩,⟨(R u48 Z2243 48),(R Z7536 u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3445⟩,⟨⟨Z285,(R (R Z5640 u32 32) u96 96),Z285,Z285⟩,⟨(R u65 Z1701 65),Z6890,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z7660,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4116 u14 14)⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5764,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1835,(R (R Z7093 u82 82) u116 116),Z1835,Z1835⟩,⟨Z2761,(R Z7774 u116 116),Z2761,Z2761⟩,(R Z4620 u107 107)⟩,⟨⟨(R u84 Z1004 84),Z6720,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2012 71),(R Z7250 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3020 57),(R Z5048 u14 14)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5519 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1282 u91 91),Z6835,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2289 u107 107) u112 112),Z7572,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3522⟩,⟨⟨(R u71 Z321 71),Z5664,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1741,Z6912,Z1741,Z1741⟩,⟨(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),Z7706,(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122)⟩,Z4376⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5790 u107 107),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1868 u116 116),Z7139,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2853,Z7791,Z2853,Z2853⟩,Z4701⟩,⟨⟨Z1054,Z6742,Z1054,Z1054⟩,⟨Z2059,Z7277,Z2059,Z2059⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z5243 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5590 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1464,Z6853,Z1464,Z1464⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7599,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3647⟩,⟨⟨(R u71 Z367 71),Z5699,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1773,(R Z7000 u28 28),Z1773,Z1773⟩,⟨Z2656,Z7729,Z2656,Z2656⟩,(R (R (R Z4436 u32 32) u96 96) u107 107)⟩,⟨⟨(R u71 Z742 71),(R Z5815 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1922,(R Z7161 u116 116),Z1922,Z1922⟩,⟨Z2874,(R Z7813 u116 116),Z2874,Z2874⟩,(R (R (R Z4966 u14 14) u32 32) u96 96)⟩,⟨⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z6760,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R u121 Z2115 121),Z7326,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3257,Z5310⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5612 u32 32) u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6869,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7630 u116 116),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3800⟩,⟨⟨Z440,Z5738,Z440,Z440⟩,⟨Z1819,(R Z7039 u82 82),Z1819,Z1819⟩,⟨Z2677,(R Z7753 u28 28),Z2677,Z2677⟩,Z4536⟩,⟨⟨(R u65 Z854 65),Z5858,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1963,(R Z7217 u28 28),Z1963,Z1963⟩,⟨(R u57 Z2939 57),(R Z7835 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z5011 u14 14)⟩,⟨⟨(R u71 Z1158 71),(R Z6793 u82 82),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u110 Z2173 110),(R Z7496 u82 82),(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3353,Z5360⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5405,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1224,Z6818,Z1224,Z1224⟩,⟨(R u48 Z2248 48),(R Z7541 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3488⟩,⟨⟨Z294,(R (R Z5645 u32 32) u96 96),Z294,Z294⟩,⟨Z1712,Z6894,Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R Z7671 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4245⟩,⟨⟨(R u16 (R u12 Z547 12) 16),Z5776,(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1845,Z7107,Z1845,Z1845⟩,⟨(R (R Z2770 u118 118) u125 125),Z7778,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4642⟩,⟨⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),Z6725,(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨(R u71 Z2019 71),(R Z7254 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3030 57),(R Z5053 u14 14)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5530,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1317,(R Z6840 u28 28),Z1317,Z1317⟩,⟨(R (R Z2294 u76 76) u112 112),Z7582,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3546⟩,⟨⟨(R u71 Z326 71),(R Z5674 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1752,(R Z6953 u82 82),Z1752,Z1752⟩,⟨Z2613,Z7712,Z2613,Z2613⟩,Z4400⟩,⟨⟨Z631,(R Z5794 u107 107),Z631,Z631⟩,⟨Z1879,Z7146,Z1879,Z1879⟩,⟨Z2857,Z7795,Z2857,Z2857⟩,Z4716⟩,⟨⟨Z1067,(R Z6746 u116 116),Z1067,Z1067⟩,⟨Z2075,(R Z7281 u116 116),Z2075,Z2075⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z5249 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5596 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1490,Z6857,Z1490,Z1490⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7606,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3670⟩,⟨⟨(R u1 Z392 1),Z5703,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1789,Z7005,Z1789,Z1789⟩,⟨(R Z2660 u116 116),(R Z7736 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4452 u32 32) u96 96)⟩,⟨⟨(R u71 Z749 71),Z5830,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1928,Z7166,Z1928,Z1928⟩,⟨Z2878,Z7820,Z2878,Z2878⟩,(R (R (R Z4983 u14 14) u32 32) u96 96)⟩,⟨⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R Z6765 u82 82),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R u121 Z2128 121),(R Z7356 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3261 u125 125) u128 128),(R (R Z5340 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5617 u32 32) u96 96) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1605 u91 91),Z6874,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2453 u107 107),Z7639,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3825⟩,⟨⟨Z472,Z5744,Z472,Z472⟩,⟨Z1823,Z7046,Z1823,Z1823⟩,⟨(R Z2688 u20 20),(R Z7759 u28 28),(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z4570⟩,⟨⟨Z882,Z5864,Z882,Z882⟩,⟨(R u7 Z1981 7),Z7223,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),Z7843,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z5017 u14 14)⟩,⟨⟨(R u71 Z1167 71),(R Z6799 u82 82),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2186 u122 122),(R Z7508 u82 82),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3373,Z5371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5413,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6823,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u48 Z2254 48),(R (R Z7550 u82 82) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3498⟩,⟨⟨Z298,(R (R Z5650 u32 32) u96 96),Z298,Z298⟩,⟨Z1726,Z6898,Z1726,Z1726⟩,⟨Z2560,(R Z7676 u116 116),Z2560,Z2560⟩,Z4272⟩,⟨⟨(R u16 (R u12 Z553 12) 16),Z5781,(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨Z1851,Z7122,Z1851,Z1851⟩,⟨Z2827,Z7782,Z2827,Z2827⟩,Z4676⟩,⟨⟨Z1023,Z6730,Z1023,Z1023⟩,⟨Z2030,Z7266,Z2030,Z2030⟩,(R u57 (R u27 Z3034 27) 57),Z5206⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5574,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R Z6844 u28 28),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7590 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3610⟩,⟨⟨(R u71 Z330 71),(R Z5679 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1758,Z6965,Z1758,Z1758⟩,⟨Z2621,Z7718,Z2621,Z2621⟩,(R (R Z4422 u32 32) u96 96)⟩,⟨⟨Z644,(R Z5805 u107 107),Z644,Z644⟩,⟨Z1895,Z7152,Z1895,Z1895⟩,⟨Z2862,Z7800,Z2862,Z2862⟩,Z4732⟩,⟨⟨Z1074,Z6752,Z1074,Z1074⟩,⟨(R Z2080 u112 112),(R Z7285 u116 116),(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3211,Z5269⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5600 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6861 u116 116),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u48 Z2402 48),(R Z7616 u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3696⟩,⟨⟨(R u65 Z421 65),Z5707,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1794,Z7011,Z1794,Z1794⟩,⟨(R Z2664 u116 116),(R Z7740 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4466 u32 32) u96 96)⟩,⟨⟨(R u1 Z814 1),Z5835,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7172 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2897,Z7824,Z2897,Z2897⟩,(R (R (R Z4988 u14 14) u32 32) u96 96)⟩,⟨⟨(R u7 Z1137 7),(R Z6769 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,(R Z7375 u116 116),Z2151,Z2151⟩,Z3319,(R (R Z5344 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5624 u32 32) u96 96) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u1 Z1675 1),(R Z6879 u116 116),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u48 (R u16 Z2472 16) 48),(R Z7651 u28 28),(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,(R Z4056 u14 14)⟩,⟨⟨Z486,Z5752,Z486,Z486⟩,⟨Z1827,Z7050,Z1827,Z1827⟩,⟨(R Z2692 u20 20),(R Z7763 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R Z4590 u107 107)⟩,⟨⟨Z917,Z5869,Z917,Z917⟩,⟨(R u7 Z1990 7),Z7232,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R Z7849 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z5025 u14 14) u107 107)⟩,⟨⟨(R u71 Z1174 71),(R Z6803 u82 82),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2200,(R (R Z7520 u82 82) u116 116),Z2200,Z2200⟩,Z3380,Z5380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5388 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1206 u8 8) u32 32),Z6809,(R (R Z1206 u8 8) u32 32),(R (R Z1206 u8 8) u32 32)⟩,⟨(R Z2213 u171 171),(R Z7533 u82 82),(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3388⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z5631 u32 32) u96 96),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u65 Z1695 65),(R Z6887 u82 82),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z7657,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4088 u14 14) u107 107)⟩,⟨⟨(R Z492 u76 76),(R Z5759 u107 107),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1832,(R Z7084 u82 82),Z1832,Z1832⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7771,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4614 u107 107)⟩,⟨⟨(R Z969 u91 91),(R Z6717 u82 82),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1997 7),(R Z7246 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5042 u14 14)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5512 u32 32) u96 96) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1271 121),Z6831,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 (R u12 Z2261 12) 48),(R Z7563 u82 82),(R u48 (R u12 Z2261 12) 48),(R u48 (R u12 Z2261 12) 48)⟩,Z3517⟩,⟨⟨(R u71 Z318 71),Z5660,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1736,Z6906,Z1736,Z1736⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7699,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4308⟩,⟨⟨(R u16 (R u12 Z564 12) 16),Z5786,(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨Z1862,(R Z7131 u28 28),Z1862,Z1862⟩,⟨Z2848,Z7788,Z2848,Z2848⟩,Z4692⟩,⟨⟨Z1049,(R Z6738 u28 28),Z1049,Z1049⟩,⟨(R u48 Z2044 48),Z7274,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3071,(R (R Z5237 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5587 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z6850,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨Z2334,(R (R Z7595 u28 28) u116 116),Z2334,Z2334⟩,Z3642⟩,⟨⟨(R u71 Z363 71),Z5696,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1763,Z6988,Z1763,Z1763⟩,⟨Z2651,(R Z7725 u116 116),Z2651,Z2651⟩,(R (R Z4431 u32 32) u96 96)⟩,⟨⟨(R u110 Z685 110),(R Z5812 u107 107),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1919,Z7158,Z1919,Z1919⟩,⟨Z2868,Z7809,Z2868,Z2868⟩,(R Z4947 u14 14)⟩,⟨⟨Z1082,Z6757,Z1082,Z1082⟩,⟨(R u57 Z2089 57),(R Z7314 u82 82),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191),Z5301⟩⟩,⟨⟨⟨Z141,(R (R (R Z5608 u32 32) u96 96) u107 107),Z141,Z141⟩,⟨Z1594,Z6866,Z1594,Z1594⟩,⟨(R Z2427 u15 15),Z7624,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3757⟩,⟨⟨(R u65 Z430 65),(R Z5723 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1816 u107 107),(R Z7029 u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2671,(R Z7749 u28 28),Z2671,Z2671⟩,Z4508⟩,⟨⟨(R u65 Z849 65),Z5855,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u110 Z1955 110),(R Z7211 u82 82),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7831,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,(R Z5000 u14 14)⟩,⟨⟨(R u7 Z1146 7),Z6774,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u110 Z2163 110),(R (R Z7491 u28 28) u82 82),(R u110 Z2163 110),(R u110 Z2163 110)⟩,Z3328,(R (R Z5350 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5396,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1215 84),Z6813,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2245,(R (R Z7537 u82 82) u116 116),Z2245,Z2245⟩,Z3446⟩,⟨⟨Z287,(R (R Z5641 u32 32) u96 96),Z287,Z287⟩,⟨(R u65 Z1703 65),(R Z6891 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z7661,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5766,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1836,(R Z7097 u28 28),Z1836,Z1836⟩,⟨(R (R Z2766 u118 118) u125 125),Z7775,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4628⟩,⟨⟨(R u84 Z1013 84),Z6722,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2013 71),(R Z7251 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3021 57),(R Z5049 u14 14)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5520 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1288,Z6836,Z1288,Z1288⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z7575,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3524⟩,⟨⟨(R u71 Z322 71),Z5669,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1746,Z6913,Z1746,Z1746⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),Z7707,(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,Z4384⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5791 u107 107),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1869 u116 116),Z7140,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2854,(R Z7792 u116 116),Z2854,Z2854⟩,Z4702⟩,⟨⟨Z1056,Z6743,Z1056,Z1056⟩,⟨Z2062,Z7278,Z2062,Z2062⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z5245 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5592 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6854 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7601,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3649⟩,⟨⟨(R u71 Z370 71),Z5700,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1777,Z7001,Z1777,Z1777⟩,⟨Z2657,(R Z7733 u28 28),Z2657,Z2657⟩,(R (R Z4439 u32 32) u96 96)⟩,⟨⟨(R u71 Z745 71),(R Z5816 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1923,Z7163,Z1923,Z1923⟩,⟨Z2875,Z7814,Z2875,Z2875⟩,(R (R (R Z4979 u14 14) u32 32) u96 96)⟩,⟨⟨(R (R Z1125 u82 82) u118 118),Z6761,(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R u121 Z2117 121),Z7337,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3258 u125 125) u128 128),Z5312⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5613 u32 32) u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6871,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R Z2450 u107 107) u112 112),Z7631,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,Z3821⟩,⟨⟨Z450,Z5739,Z450,Z450⟩,⟨Z1820,Z7040,Z1820,Z1820⟩,⟨Z2678,(R Z7754 u28 28),Z2678,Z2678⟩,Z4544⟩,⟨⟨(R u65 Z856 65),Z5860,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u110 Z1965 110),Z7219,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2940 57),Z7837,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z5012 u14 14) u107 107)⟩,⟨⟨(R u71 Z1161 71),(R Z6794 u82 82),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u110 Z2175 110),(R Z7505 u82 82),(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3357,Z5362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5406,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1227 84),(R Z6819 u28 28),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u48 (R u12 Z2249 12) 48),(R (R Z7544 u82 82) u116 116),(R u48 (R u12 Z2249 12) 48),(R u48 (R u12 Z2249 12) 48)⟩,Z3489⟩,⟨⟨Z295,(R (R Z5646 u32 32) u96 96),Z295,Z295⟩,⟨Z1717,Z6895,Z1717,Z1717⟩,⟨(R u121 Z2550 121),Z7673,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4248⟩,⟨⟨(R u12 Z548 12),Z5777,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1846,Z7112,Z1846,Z1846⟩,⟨(R Z2771 u125 125),Z7779,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4644⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),Z6726,(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨(R u71 Z2021 71),(R (R Z7255 u28 28) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 (R u27 Z3031 27) 57),(R Z5054 u14 14)⟩⟩,⟨⟨⟨Z35,Z5549,Z35,Z35⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R Z6841 u28 28),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨Z2295,Z7585,Z2295,Z2295⟩,Z3547⟩,⟨⟨(R u71 Z327 71),(R Z5676 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1753,(R Z6955 u82 82),Z1753,Z1753⟩,⟨Z2617,Z7713,Z2617,Z2617⟩,Z4412⟩,⟨⟨Z637,(R Z5795 u107 107),Z637,Z637⟩,⟨Z1885,Z7147,Z1885,Z1885⟩,⟨Z2858,(R Z7796 u116 116),Z2858,Z2858⟩,Z4724⟩,⟨⟨Z1070,Z6748,Z1070,Z1070⟩,⟨(R Z2077 u112 112),Z7282,(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R (R Z3120 u122 122) u128 128),Z5256⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5597 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6858,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7609,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3689⟩,⟨⟨(R u1 Z398 1),Z5704,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1790,Z7006,Z1790,Z1790⟩,⟨(R Z2661 u116 116),(R Z7737 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4458 u32 32) u96 96)⟩,⟨⟨(R u71 Z751 71),Z5831,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1931,Z7167,Z1931,Z1931⟩,⟨Z2884,(R Z7821 u116 116),Z2884,Z2884⟩,(R (R (R Z4985 u14 14) u32 32) u96 96)⟩,⟨⟨Z1129,Z6766,Z1129,Z1129⟩,⟨(R Z2131 u107 107),(R Z7357 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R Z3263 u125 125),(R (R Z5341 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5619 u32 32) u96 96) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1659,Z6875,Z1659,Z1659⟩,⟨(R u48 Z2459 48),Z7640,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3854⟩,⟨⟨Z476,Z5745,Z476,Z476⟩,⟨Z1824,Z7047,Z1824,Z1824⟩,⟨(R Z2689 u20 20),(R Z7760 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z4582⟩,⟨⟨(R Z885 u20 20),Z5866,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1984 7),Z7224,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),(R Z7844 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z5019 u14 14)⟩,⟨⟨(R u71 Z1169 71),(R Z6800 u82 82),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,(R (R Z7510 u82 82) u116 116),Z2194,Z2194⟩,Z3375,(R Z5373 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5415,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1242 57),Z6824,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 (R u12 Z2255 12) 48),(R Z7554 u82 82),(R u48 (R u12 Z2255 12) 48),(R u48 (R u12 Z2255 12) 48)⟩,Z3500⟩,⟨⟨(R u7 Z309 7),(R (R Z5651 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1729,(R Z6899 u116 116),Z1729,Z1729⟩,⟨Z2563,Z7677,Z2563,Z2563⟩,(R Z4278 u107 107)⟩,⟨⟨(R u12 Z555 12),Z5782,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1853,Z7123,Z1853,Z1853⟩,⟨Z2830,Z7783,Z2830,Z2830⟩,Z4680⟩,⟨⟨Z1032,Z6731,Z1032,Z1032⟩,⟨Z2033,Z7267,Z2033,Z2033⟩,(R u121 Z3045 121),(R (R Z5222 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z1352 27),(R Z6845 u28 28),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7591 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3613⟩,⟨⟨(R u71 Z331 71),Z5681,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1759,Z6976,Z1759,Z1759⟩,⟨Z2622,Z7720,Z2622,Z2622⟩,(R (R Z4423 u32 32) u96 96)⟩,⟨⟨Z647,(R Z5806 u107 107),Z647,Z647⟩,⟨Z1897,Z7153,Z1897,Z1897⟩,⟨Z2863,(R Z7801 u116 116),Z2863,Z2863⟩,(R (R (R Z4924 u14 14) u32 32) u96 96)⟩,⟨⟨Z1075,Z6753,Z1075,Z1075⟩,⟨(R Z2081 u112 112),Z7287,(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3231,Z5275⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5602 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1499 u125 125),Z6862,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u48 Z2403 48),Z7618,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3752⟩,⟨⟨(R u65 Z422 65),(R Z5708 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1797,(R Z7014 u116 116),Z1797,Z1797⟩,⟨Z2665,(R Z7741 u28 28),Z2665,Z2665⟩,(R (R Z4468 u32 32) u96 96)⟩,⟨⟨(R u1 Z817 1),Z5836,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7182,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7825 u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,(R (R (R Z4989 u14 14) u32 32) u96 96)⟩,⟨⟨(R u7 Z1139 7),Z6770,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7377,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3321,(R (R Z5346 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5626 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u1 Z1677 1),(R Z6881 u116 116),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),Z7652,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,(R Z4060 u14 14)⟩,⟨⟨(R Z487 u76 76),(R Z5755 u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1828,(R Z7051 u116 116),Z1828,Z1828⟩,⟨Z2719,(R (R Z7764 u28 28) u116 116),Z2719,Z2719⟩,(R Z4592 u107 107)⟩,⟨⟨(R Z940 u20 20),Z5871,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1992 7),Z7241,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z7850,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z5027 u14 14) u107 107)⟩,⟨⟨(R u71 Z1175 71),(R Z6805 u82 82),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2204,(R (R Z7525 u28 28) u82 82),Z2204,Z2204⟩,Z3382,(R Z5382 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5389 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u32 32),Z6810,(R (R (R Z1207 u8 8) u20 20) u32 32),(R (R (R Z1207 u8 8) u20 20) u32 32)⟩,⟨(R Z2214 u171 171),(R Z7534 u82 82),(R Z2214 u171 171),(R Z2214 u171 171)⟩,Z3390⟩,⟨⟨(R Z270 u8 8),(R (R Z5638 u32 32) u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u65 Z1698 65),Z6888,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),(R Z7658 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4100 u14 14)⟩,⟨⟨(R u27 (R u12 Z503 12) 27),(R Z5760 u107 107),(R u27 (R u12 Z503 12) 27),(R u27 (R u12 Z503 12) 27)⟩,⟨Z1833,(R Z7089 u82 82),Z1833,Z1833⟩,⟨Z2757,Z7772,Z2757,Z2757⟩,(R Z4616 u107 107)⟩,⟨⟨(R u84 Z1001 84),Z6718,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2007 71),(R Z7248 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3018,(R Z5044 u14 14)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5515 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1279 121),Z6832,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u12 Z2262 12),Z7567,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3519⟩,⟨⟨(R u71 Z319 71),Z5661,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1739,Z6909,Z1739,Z1739⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7701,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4310⟩,⟨⟨Z599,Z5787,Z599,Z599⟩,⟨(R Z1865 u116 116),(R Z7132 u28 28),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2851,(R Z7789 u116 116),Z2851,Z2851⟩,Z4696⟩,⟨⟨Z1051,Z6739,Z1051,Z1051⟩,⟨(R u48 Z2047 48),Z7275,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z5239 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5588 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1447,Z6851,Z1447,Z1447⟩,⟨Z2336,(R Z7596 u28 28),Z2336,Z2336⟩,Z3644⟩,⟨⟨(R u71 Z364 71),Z5697,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1764,(R Z6990 u116 116),Z1764,Z1764⟩,⟨Z2652,Z7727,Z2652,Z2652⟩,(R (R Z4432 u32 32) u96 96)⟩,⟨⟨(R u110 Z696 110),(R Z5813 u107 107),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1920,Z7159,Z1920,Z1920⟩,⟨Z2872,(R Z7810 u116 116),Z2872,Z2872⟩,(R Z4948 u14 14)⟩,⟨⟨Z1088,Z6758,Z1088,Z1088⟩,⟨(R u57 Z2093 57),Z7321,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3254,Z5305⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z5609 u32 32) u96 96),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1595,(R Z6867 u116 116),Z1595,Z1595⟩,⟨Z2443,Z7627,Z2443,Z2443⟩,Z3795⟩,⟨⟨(R u65 Z431 65),(R Z5724 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1817 u107 107),Z7031,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2672,(R Z7751 u28 28),Z2672,Z2672⟩,Z4510⟩,⟨⟨(R u65 Z851 65),Z5856,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1957,Z7215,Z1957,Z1957⟩,⟨(R (R Z2929 u116 116) u128 128),Z7833,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,(R Z5009 u14 14)⟩,⟨⟨(R u7 Z1148 7),Z6776,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2166,(R Z7494 u82 82),Z2166,Z2166⟩,Z3351,(R (R Z5351 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5403,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1220 84),Z6815,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u12 Z2246 12),(R Z7538 u82 82),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3447⟩,⟨⟨Z289,(R (R Z5642 u32 32) u96 96),Z289,Z289⟩,⟨(R u65 Z1704 65),Z6892,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),(R Z7665 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4220 u107 107)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5767,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1837,Z7101,Z1837,Z1837⟩,⟨(R (R Z2767 u118 118) u125 125),Z7776,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4632⟩,⟨⟨(R u84 (R Z1017 u82 82) 84),Z6723,(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨(R u71 Z2016 71),(R Z7252 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 (R u27 Z3022 27) 57),(R Z5050 u14 14)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5521,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6838,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z7578 u28 28),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3525⟩,⟨⟨(R u71 Z324 71),Z5670,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1749,Z6926,Z1749,Z1749⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),Z7709,(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,(R Z4388 u107 107)⟩,⟨⟨(R Z625 u15 15),(R Z5792 u107 107),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1870 u116 116),Z7141,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2855,Z7793,Z2855,Z2855⟩,Z4708⟩,⟨⟨Z1058,Z6744,Z1058,Z1058⟩,⟨Z2068,Z7279,Z2068,Z2068⟩,Z3107,(R (R Z5246 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5593 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1484,Z6855,Z1484,Z1484⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7602,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3651⟩,⟨⟨(R Z386 u80 80),Z5701,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1787,Z7002,Z1787,Z1787⟩,⟨Z2658,(R Z7734 u28 28),Z2658,Z2658⟩,(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R u71 Z746 71),Z5826,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1924,Z7164,Z1924,Z1924⟩,⟨Z2876,(R Z7815 u116 116),Z2876,Z2876⟩,(R (R (R Z4981 u14 14) u32 32) u96 96)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z6762 u116 116),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),Z7347,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3259 u125 125) u128 128),(R (R Z5327 u32 32) u96 96)⟩⟩,⟨⟨⟨Z194,(R (R Z5615 u32 32) u96 96),Z194,Z194⟩,⟨(R Z1603 u96 96),(R Z6872 u116 116),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2451 u112 112),Z7634,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3823⟩,⟨⟨(R u12 Z456 12),Z5740,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1821,(R Z7043 u28 28),Z1821,Z1821⟩,⟨Z2680,(R Z7755 u28 28),Z2680,Z2680⟩,Z4548⟩,⟨⟨(R Z859 u82 82),Z5861,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1973 u118 118),Z7220,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2941 57),Z7841,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z5013 u14 14)⟩,⟨⟨(R u71 Z1163 71),(R Z6795 u82 82),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,(R Z7506 u82 82),Z2177,Z2177⟩,Z3359,Z5363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5409,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1232 u96 96),Z6820,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u12 Z2252 12),(R Z7547 u82 82),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3491⟩,⟨⟨Z296,(R (R Z5648 u32 32) u96 96),Z296,Z296⟩,⟨Z1723,Z6896,Z1723,Z1723⟩,⟨(R u121 Z2551 121),Z7674,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R Z4262 u32 32) u96 96)⟩,⟨⟨(R u12 Z550 12),Z5779,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1848,Z7113,Z1848,Z1848⟩,⟨Z2825,(R Z7780 u116 116),Z2825,Z2825⟩,Z4646⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z6727,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2022 71),Z7259,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3032 57),(R Z5056 u14 14)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5557 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z6842 u28 28),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2310,(R Z7588 u28 28),Z2310,Z2310⟩,Z3550⟩,⟨⟨(R u71 Z328 71),(R Z5677 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1754,(R (R Z6957 u82 82) u116 116),Z1754,Z1754⟩,⟨Z2619,Z7715,Z2619,Z2619⟩,Z4416⟩,⟨⟨Z638,(R Z5803 u107 107),Z638,Z638⟩,⟨Z1893,Z7148,Z1893,Z1893⟩,⟨Z2859,Z7798,Z2859,Z2859⟩,Z4728⟩,⟨⟨Z1072,(R Z6750 u82 82),Z1072,Z1072⟩,⟨(R Z2078 u112 112),Z7283,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R (R Z3121 u116 116) u122 122),Z5266⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5598 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6859,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R u110 Z2396 110) u112 112),Z7612,(R (R u110 Z2396 110) u112 112),(R (R u110 Z2396 110) u112 112)⟩,Z3690⟩,⟨⟨(R u65 Z415 65),Z5705,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1791,(R Z7007 u116 116),Z1791,Z1791⟩,⟨(R Z2662 u116 116),(R Z7738 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4462 u32 32) u96 96)⟩,⟨⟨(R Z754 u80 80),Z5833,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1937,(R Z7168 u116 116),Z1937,Z1937⟩,⟨Z2885,Z7822,Z2885,Z2885⟩,(R (R (R Z4986 u14 14) u32 32) u96 96)⟩,⟨⟨(R u7 Z1132 7),Z6767,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z7364,Z2136,Z2136⟩,Z3317,(R (R Z5342 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5621 u32 32) u96 96) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z1663 1),(R Z6876 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 (R u16 Z2461 16) 48),(R Z7641 u116 116),(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,Z3866⟩,⟨⟨Z483,Z5748,Z483,Z483⟩,⟨Z1825,Z7048,Z1825,Z1825⟩,⟨(R Z2690 u20 20),(R (R Z7761 u28 28) u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z4584⟩,⟨⟨(R Z887 u20 20),Z5867,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1986 7),(R Z7225 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7845,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R (R Z5021 u14 14) u107 107)⟩,⟨⟨(R u71 Z1171 71),(R Z6801 u82 82),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,(R Z7516 u82 82),Z2196,Z2196⟩,Z3376,Z5374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5417,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6826,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u12 Z2258 12),(R (R Z7559 u82 82) u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3501⟩,⟨⟨(R u7 Z312 7),(R (R Z5652 u32 32) u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1730,Z6900,Z1730,Z1730⟩,⟨Z2564,(R Z7683 u116 116),Z2564,Z2564⟩,Z4296⟩,⟨⟨(R u16 (R u12 Z557 12) 16),Z5783,(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨Z1855,(R Z7128 u28 28),Z1855,Z1855⟩,⟨Z2832,Z7784,Z2832,Z2832⟩,Z4684⟩,⟨⟨Z1036,Z6732,Z1036,Z1036⟩,⟨Z2036,(R Z7270 u116 116),Z2036,Z2036⟩,(R u121 Z3046 121),Z5233⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5579,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z1358 27),(R (R Z6846 u28 28) u116 116),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7592 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3632⟩,⟨⟨(R u71 Z332 71),Z5686,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1760,Z6978,Z1760,Z1760⟩,⟨Z2623,(R Z7721 u116 116),Z2623,Z2623⟩,(R (R Z4424 u32 32) u96 96)⟩,⟨⟨Z650,(R Z5808 u107 107),Z650,Z650⟩,⟨Z1903,Z7154,Z1903,Z1903⟩,⟨Z2864,Z7803,Z2864,Z2864⟩,(R Z4935 u14 14)⟩,⟨⟨Z1076,(R Z6754 u28 28),Z1076,Z1076⟩,⟨(R Z2082 u112 112),(R Z7288 u116 116),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z5283 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5604 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1553,Z6863,Z1553,Z1553⟩,⟨(R u48 Z2404 48),Z7620,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3753⟩,⟨⟨(R u65 Z424 65),Z5709,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1813 u107 107),Z7017,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2667,(R Z7743 u28 28),Z2667,Z2667⟩,(R Z4478 u107 107)⟩,⟨⟨(R u1 Z819 1),Z5837,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1951,(R Z7203 u82 82),Z1951,Z1951⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7827,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R (R (R Z4990 u14 14) u32 32) u96 96)⟩,⟨⟨(R u7 Z1141 7),Z6771,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7383,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3322,(R (R Z5347 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5627 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z1689 65),(R Z6883 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,Z7653,Z2507,Z2507⟩,(R (R (R Z4071 u14 14) u32 32) u96 96)⟩,⟨⟨(R Z488 u76 76),(R Z5756 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1829,Z7062,Z1829,Z1829⟩,⟨Z2735,(R (R Z7766 u28 28) u116 116),Z2735,Z2735⟩,(R Z4600 u107 107)⟩,⟨⟨(R u84 Z944 84),Z5872,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1993 7),Z7242,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z7851 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z5028 u14 14) u107 107)⟩,⟨⟨Z1182,Z6806,Z1182,Z1182⟩,⟨Z2207,(R (R Z7528 u28 28) u82 82),Z2207,Z2207⟩,Z3384,(R Z5384 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5391,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1209 84),Z6811,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2242,(R Z7535 u82 82),Z2242,Z2242⟩,Z3443⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z5639 u32 32) u96 96),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u65 Z1700 65),Z6889,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2538 121),Z7659,(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4114 u14 14)⟩,⟨⟨(R u27 Z509 27),Z5762,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨Z1834,(R Z7090 u82 82),Z1834,Z1834⟩,⟨Z2758,Z7773,Z2758,Z2758⟩,(R Z4618 u107 107)⟩,⟨⟨(R u84 Z1002 84),Z6719,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2010 71),(R Z7249 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3019 57),(R Z5045 u14 14)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5516 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1280 121),Z6833,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2282,(R Z7568 u28 28),Z2282,Z2282⟩,Z3521⟩,⟨⟨(R u71 Z320 71),(R Z5663 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1740,Z6911,Z1740,Z1740⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7705,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,(R (R Z4372 u32 32) u96 96)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5788,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1867 u116 116),(R (R Z7135 u28 28) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2852,Z7790,Z2852,Z2852⟩,Z4700⟩,⟨⟨Z1053,Z6741,Z1053,Z1053⟩,⟨(R Z2053 u8 8),(R Z7276 u116 116),(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z5241 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5589 u32 32) u96 96) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1461,Z6852,Z1461,Z1461⟩,⟨(R Z2347 u125 125),Z7598,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3645⟩,⟨⟨(R u71 Z366 71),Z5698,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1765,(R Z6995 u28 28),Z1765,Z1765⟩,⟨Z2655,(R Z7728 u116 116),Z2655,Z2655⟩,(R (R (R Z4434 u32 32) u96 96) u107 107)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5814 u107 107),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1921,Z7160,Z1921,Z1921⟩,⟨Z2873,Z7812,Z2873,Z2873⟩,(R Z4950 u14 14)⟩,⟨⟨Z1105,Z6759,Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R Z7322 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3256,Z5308⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5611 u32 32) u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6868,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z7628 u116 116),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,Z3799⟩,⟨⟨Z436,Z5730,Z436,Z436⟩,⟨Z1818,(R Z7032 u116 116),Z1818,Z1818⟩,⟨Z2674,(R (R Z7752 u28 28) u116 116),Z2674,Z2674⟩,Z4532⟩,⟨⟨(R u65 Z853 65),Z5857,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u110 Z1961 110),Z7216,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7834,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,(R Z5010 u14 14)⟩,⟨⟨(R u7 Z1149 7),(R Z6777 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,(R Z7495 u82 82),Z2171,Z2171⟩,Z3352,Z5352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5404,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1221 84),Z6817,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u48 Z2247 48),(R Z7539 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3449⟩,⟨⟨Z290,(R (R Z5644 u32 32) u96 96),Z290,Z290⟩,⟨Z1706,Z6893,Z1706,Z1706⟩,⟨(R u121 Z2547 121),Z7667,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4244⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5775,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1838,Z7102,Z1838,Z1838⟩,⟨(R (R Z2769 u118 118) u125 125),Z7777,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4640⟩,⟨⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),Z6724,(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨(R u71 Z2018 71),(R Z7253 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3029 57),(R Z5052 u14 14)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5524,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6839 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z7579,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3545⟩,⟨⟨(R u71 Z325 71),(R Z5672 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1750,(R Z6952 u82 82),Z1750,Z1750⟩,⟨(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R Z7710 u116 116),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122)⟩,Z4392⟩,⟨⟨Z628,(R Z5793 u107 107),Z628,Z628⟩,⟨Z1871,Z7145,Z1871,Z1871⟩,⟨Z2856,(R Z7794 u116 116),Z2856,Z2856⟩,Z4712⟩,⟨⟨Z1062,Z6745,Z1062,Z1062⟩,⟨Z2072,Z7280,Z2072,Z2072⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),Z5247⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5594 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1487,Z6856,Z1487,Z1487⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z7603 u116 116),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3663⟩,⟨⟨Z387,Z5702,Z387,Z387⟩,⟨Z1788,Z7003,Z1788,Z1788⟩,⟨Z2659,(R Z7735 u28 28),Z2659,Z2659⟩,(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R u71 Z748 71),Z5827,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1925,(R Z7165 u116 116),Z1925,Z1925⟩,⟨Z2877,Z7818,Z2877,Z2877⟩,(R (R (R (R Z4982 u14 14) u32 32) u96 96) u107 107)⟩,⟨⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z6763,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u121 Z2126 121),Z7350,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3260 u125 125) u128 128),Z5338⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5616 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6873,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R (R Z2452 u107 107) u112 112),Z7637,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3824⟩,⟨⟨Z460,Z5741,Z460,Z460⟩,⟨Z1822,Z7045,Z1822,Z1822⟩,⟨Z2683,(R (R Z7757 u28 28) u116 116),Z2683,Z2683⟩,(R Z4554 u107 107)⟩,⟨⟨Z869,Z5862,Z869,Z869⟩,⟨Z1977,Z7221,Z1977,Z1977⟩,⟨(R u57 Z2945 57),(R Z7842 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z5016 u14 14)⟩,⟨⟨(R u71 Z1165 71),(R Z6797 u82 82),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u110 Z2180 110),(R Z7507 u82 82),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3372,Z5365⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5410,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1235,Z6822,Z1235,Z1235⟩,⟨(R u48 Z2253 48),(R Z7549 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3496⟩,⟨⟨Z297,(R (R Z5649 u32 32) u96 96),Z297,Z297⟩,⟨Z1724,Z6897,Z1724,Z1724⟩,⟨Z2556,Z7675,Z2556,Z2556⟩,(R (R Z4264 u32 32) u96 96)⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z5780,(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1849,(R Z7116 u116 116),Z1849,Z1849⟩,⟨Z2826,Z7781,Z2826,Z2826⟩,Z4674⟩,⟨⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),Z6728,(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨(R u71 Z2023 71),Z7261,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 (R u27 Z3033 27) 57),(R (R Z5195 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z6843 u28 28),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7589 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3608⟩,⟨⟨(R u71 Z329 71),(R Z5678 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1755,(R Z6961 u28 28),Z1755,Z1755⟩,⟨Z2620,(R Z7716 u116 116),Z2620,Z2620⟩,Z4420⟩,⟨⟨Z641,(R Z5804 u107 107),Z641,Z641⟩,⟨Z1894,(R Z7150 u116 116),Z1894,Z1894⟩,⟨Z2860,Z7799,Z2860,Z2860⟩,Z4730⟩,⟨⟨Z1073,Z6751,Z1073,Z1073⟩,⟨Z2079,Z7284,Z2079,Z2079⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5599 u32 32) u96 96) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6860,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2401,Z7615,Z2401,Z2401⟩,Z3691⟩,⟨⟨(R u65 Z418 65),Z5706,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1792,Z7009,Z1792,Z1792⟩,⟨(R Z2663 u116 116),(R (R Z7739 u28 28) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4464 u32 32) u96 96)⟩,⟨⟨Z811,Z5834,Z811,Z811⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7170 u116 116),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2888,Z7823,Z2888,Z2888⟩,(R (R (R Z4987 u14 14) u32 32) u96 96)⟩,⟨⟨(R u7 Z1135 7),Z6768,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2140,Z7372,Z2140,Z2140⟩,Z3318,(R (R (R Z5343 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5623 u32 32) u96 96) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u1 Z1672 1),Z6878,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u48 (R u16 Z2463 16) 48),(R Z7646 u28 28),(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,Z3868⟩,⟨⟨Z485,Z5750,Z485,Z485⟩,⟨Z1826,Z7049,Z1826,Z1826⟩,⟨(R Z2691 u20 20),(R Z7762 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z4586⟩,⟨⟨(R Z888 u20 20),Z5868,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u7 Z1987 7),Z7227,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),(R Z7846 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z5024 u14 14) u107 107)⟩,⟨⟨(R u71 Z1172 71),(R Z6802 u82 82),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,(R Z7518 u82 82),Z2198,Z2198⟩,Z3378,Z5378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5509 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 Z1268 121),Z6828,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u48 Z2259 48),(R Z7561 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3505⟩,⟨⟨(R u7 Z316 7),Z5655,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1734,(R Z6903 u82 82),Z1734,Z1734⟩,⟨Z2576,(R Z7688 u28 28),Z2576,Z2576⟩,Z4304⟩,⟨⟨(R u16 (R u12 Z559 12) 16),Z5784,(R u16 (R u12 Z559 12) 16),(R u16 (R u12 Z559 12) 16)⟩,⟨Z1857,(R Z7129 u28 28),Z1857,Z1857⟩,⟨Z2833,(R Z7785 u116 116),Z2833,Z2833⟩,Z4686⟩,⟨⟨Z1044,Z6735,Z1044,Z1044⟩,⟨(R u48 Z2038 48),Z7272,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u121 Z3055 121),(R (R Z5235 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5582,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u155 155),(R Z6847 u28 28),(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R (R u27 Z1364 27) u28 28) u155 155)⟩,⟨(R u110 Z2330 110),(R Z7593 u28 28),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3633⟩,⟨⟨(R u71 Z333 71),Z5693,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1761,(R Z6980 u116 116),Z1761,Z1761⟩,⟨Z2632,Z7722,Z2632,Z2632⟩,(R (R Z4425 u32 32) u96 96)⟩,⟨⟨Z651,(R Z5809 u107 107),Z651,Z651⟩,⟨Z1909,Z7155,Z1909,Z1909⟩,⟨Z2865,(R Z7806 u116 116),Z2865,Z2865⟩,(R (R (R Z4939 u14 14) u32 32) u96 96)⟩,⟨⟨Z1077,Z6755,Z1077,Z1077⟩,⟨Z2083,(R Z7290 u116 116),Z2083,Z2083⟩,(R (R (R Z3233 u61 61) u64 64) u191 191),Z5298⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5606 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z1566 27),Z6864,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u48 Z2407 48),(R Z7621 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3754⟩,⟨⟨(R u65 Z427 65),Z5714,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1814,Z7019,Z1814,Z1814⟩,⟨Z2668,(R (R Z7746 u28 28) u116 116),Z2668,Z2668⟩,Z4491⟩,⟨⟨(R u1 Z821 1),Z5853,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u110 Z1952 110),(R Z7204 u82 82),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2914,(R Z7828 u116 116),Z2914,Z2914⟩,(R Z4997 u14 14)⟩,⟨⟨(R u7 Z1143 7),Z6772,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7386 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3326,(R (R Z5348 u32 32) u96 96)⟩⟩,⟨⟨⟨Z247,(R (R Z5628 u32 32) u96 96),Z247,Z247⟩,⟨(R u65 Z1692 65),Z6884,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),Z7654,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R (R Z4072 u14 14) u32 32) u96 96)⟩,⟨⟨(R Z489 u76 76),(R Z5757 u107 107),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1830,(R Z7066 u116 116),Z1830,Z1830⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7768 u28 28) u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4602 u107 107)⟩,⟨⟨(R u84 Z947 84),Z6713,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1995 7),Z7244,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),(R Z7852 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z5034 u14 14)⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u32 32),Z6807,(R (R (R Z1203 u8 8) u20 20) u32 32),(R (R (R Z1203 u8 8) u20 20) u32 32)⟩,⟨(R Z2210 u171 171),(R Z7531 u82 82),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3385,(R Z5385 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23516 ok23516)
