import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s35468 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14228185172) (lf 90117) (lf 90117)) (node (lf 10671579287) (lf 1035922479409578028) (lf 10671579287) (lf 10671579287)) (node (lf 11953940561512599404548) (lf 1130534357481406472) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449960527) (lf 6272631650169745866760) (lf 7449960527) (lf 7449960527))) (node (node (lf 1155085) (lf 125353386131556) (lf 1155085) (lf 1155085)) (node (lf 12416589989) (lf 9150666023434607001652) (lf 12416589989) (lf 12416589989)) (node (lf 130856783569098) (lf 134702523662358) (lf 130856783569098) (lf 130856783569098)) (node (lf 66528373178456) (lf 909831587729227788) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 14161191059) (lf 8265096191712208519192) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 9150539925943575281722) (lf 16040452267) (lf 16040452267)) (node (lf 2040025) (lf 134701180829732) (lf 2040025) (lf 2040025)) (node (lf 3178773) (lf 13557497888) (lf 3178773) (lf 3178773))) (node (node (lf 101715094462601) (lf 9150539909450900865052) (lf 101715094462601) (lf 101715094462601)) (node (lf 1116998273120764056) (lf 8412724220483030745172) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 140752589668568) (lf 134706147819630) (lf 140752589668568) (lf 140752589668568)) (node (lf 3252619) (lf 972874282441506864) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204359) (lf 1080966172666970123) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 136351522422836) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 134702523580428) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856716849) (lf 6272559594774731063308) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 774704907479523460) (lf 7526974227183351070744) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90067113590792198824411146) (lf 12885770304) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1794259) (lf 137999044313114) (lf 1794259) (lf 1794259)) (node (lf 2105589) (lf 792714901499150356) (lf 2105589) (lf 2105589))) (node (node (lf 46732801122309) (lf 1026904285038542872) (lf 46732801122309) (lf 46732801122309)) (node (lf 132503030849709) (lf 8043699256020504772672) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610379350219) (lf 137999849930790) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326241) (lf 828753601907441700) (lf 3326241) (lf 3326241))) (node (node (lf 50031738740763) (lf 9150666010240467468316) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227823600260169882) (lf 8486511200076538052698) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 55531914428452) (lf 1130525565414785092) (lf 55531914428452) (lf 55531914428452)) (node (lf 1026904286984699928) (lf 130855441203310) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 4630683653) (lf 1026932871938015243) (lf 4630683653) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 8265060178308352278580) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 120410416439491) (lf 137998641659924) (lf 120410416439491) (lf 120410416439491)) (node (lf 811091) (lf 7010456379322219577356) (lf 811091) (lf 811091))) (node (node (lf 1302673) (lf 9150359763266782461976) (lf 1302673) (lf 1302673)) (node (lf 26391299309604) (lf 123159932829786) (lf 26391299309604) (lf 26391299309604)) (node (lf 9003002018649834406084) (lf 134701180551200) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249018049) (lf 6494019607249497178132) (lf 17249018049) (lf 17249018049))) (node (node (lf 117110136283269) (lf 7084360458003596869660) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959857203) (lf 1008911876761583680) (lf 3959857203) (lf 3959857203)) (node (lf 15101305045) (lf 134701583564842) (lf 15101305045) (lf 15101305045)) (node (lf 3260721) (lf 828755801064947750) (lf 3260721) (lf 3260721))) (node (node (lf 981871590655615122) (lf 11543593004) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1581121) (lf 9150612004428334268512) (lf 1581121) (lf 1581121)) (node (lf 131407143526567) (lf 16845979752) (lf 131407143526567) (lf 131407143526567)) (node (lf 1026906483658555403) (lf 13556842566) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 1122439) (lf 1008926169741606923) (lf 1122439) (lf 1122439)) (node (lf 125905692565637) (lf 8855419039062914973748) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062970472097464516) (lf 137998642053140) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1859795) (lf 828755799320117260) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 125354526933016) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 131956831289446) (lf 3288719403) (lf 3288719403)) (node (lf 135254830104726) (lf 16442327072) (lf 135254830104726) (lf 135254830104726)) (node (lf 3227913) (lf 855785094336987158) (lf 3227913) (lf 3227913))) (node (node (lf 711652314142883974) (lf 131951865233436) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716973740197) (lf 8412697194487219961932) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967070927) (lf 1130525564072607792) (lf 14967070927) (lf 14967070927)) (node (lf 3211601) (lf 792726999885283370) (lf 3211601) (lf 3211601))) (node (node (lf 86321998758028) (lf 954857686116761644) (lf 86321998758028) (lf 86321998758028)) (node (lf 5570601027) (lf 1103464381204840456) (lf 5570601027) (lf 5570601027)) (node (lf 7382851626) (lf 6272523563778688778248) (lf 7382851626) (lf 7382851626)) (lf 954862086109429812)))) (node (node (node (node (lf 155655) (lf 15301640199) (lf 155655) (lf 155655)) (node (lf 14966579351) (lf 1116987273641803820) (lf 14966579351) (lf 14966579351)) (node (lf 15369543875) (lf 1130485979237498892) (lf 15369543875) (lf 15369543875)) (node (lf 110620845065368920025317422) (lf 909820592344350728) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81000833945388945089052676) (lf 1117018060974129252) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 828759099600830600) (lf 123157785346106) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12396644407632502292496) (lf 1103489670912180246) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 141303956299961) (lf 972888579582394380) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12013756563) (lf 8855392002071987912728) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 981886980462428218) (lf 1450033) (lf 1450033)) (node (lf 123709622493337) (lf 137999715794980) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162391) (lf 12348882976) (lf 3162391) (lf 3162391))) (node (node (lf 119307280490633) (lf 8486511165991677591580) (lf 119307280490633) (lf 119307280490633)) (node (lf 34088820293674) (lf 9150593983432754987092) (lf 34088820293674) (lf 34088820293674)) (node (lf 7181475939) (lf 138002266832958) (lf 7181475939) (lf 7181475939)) (node (lf 9060565003) (lf 104465953243198) (lf 9060565003) (lf 9060565003)))) (node (node (node (lf 1597587) (lf 1008911876090232843) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 8855274923874838855732) (lf 11208532131) (lf 11208532131)) (node (lf 1468229558850871302) (lf 1130511268005314572) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 62129789599792) (lf 7231790286609372577804) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 918828892453707908) (lf 8486204919017992585240) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102815948431523) (lf 123158993305676) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569875) (lf 1130500273828397082) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 81369229426708) (lf 2007261) (lf 2007261))) (node (node (lf 117108257235091) (lf 8855473066865280729112) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460909) (lf 8043735284817523802176) (lf 12953460909) (lf 12953460909)) (node (lf 122610245066907) (lf 1130525563401519142) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 792723701350400036) (lf 3162407) (lf 3162407))) (node (node (lf 85232590957989897477251082) (lf 8043591158634331406380) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592303) (lf 1026940568922259546) (lf 4362592303) (lf 4362592303)) (node (lf 1099008066820260004) (lf 16442327110) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1116976279532273688) (lf 130854232637544) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 11074084997) (lf 981901276059746388) (lf 11074084997) (lf 11074084997)) (node (lf 15369281699) (lf 9150503893848021368884) (lf 15369281699) (lf 15369281699)) (node (lf 119860459299010) (lf 1130496974890811412) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023669) (lf 8191048000041778364428) (lf 2023669) (lf 2023669))) (node (node (lf 1433735) (lf 8264952076524132401176) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 131956025983066) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834291348) (lf 138000118136864) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1157561459784024256) (lf 855785094202769428) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 7822230218758660702340) (lf 8486313007608072929308) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550840499) (lf 1035933474525855808) (lf 12550840499) (lf 12550840499)) (node (lf 14832803997) (lf 138000118644778) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 101166210400294) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 7527136367765052981292) (lf 1286173) (lf 1286173)) (node (lf 35738289045536) (lf 1080987063388291168) (lf 35738289045536) (lf 35738289045536)) (node (lf 130857387704486) (lf 16845176912) (lf 130857387704486) (lf 130857387704486)) (node (lf 810742499986800684) (lf 1071975465952673872) (lf 810742499986800684) (lf 810742499986800684)))) (node (node (node (lf 9739988966106397196292) (lf 1080983764853276683) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 1008905279691817012) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854107422429315212) (lf 134700107366420) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2040053) (lf 909820592612786188) (lf 2040053) (lf 2040053))) (node (node (lf 5436219409) (lf 136349643374616) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 136355548954736) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865689) (lf 138003608223776) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178765) (lf 101165136936982) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346069) (lf 837755299711893532) (lf 48929945346069) (lf 48929945346069)) (node (lf 1098979476296319124) (lf 8486511192379956658252) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332690018385) (lf 1130534360165761072) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227993) (lf 101166479114282) (lf 3227993) (lf 3227993))) (node (node (lf 120956816359564) (lf 8412697176895033917484) (lf 120956816359564) (lf 120956816359564)) (node (lf 15235326147) (lf 1103478674856214536) (lf 15235326147) (lf 15235326147)) (node (lf 16175177901) (lf 5534689829625983565832) (lf 16175177901) (lf 16175177901)) (lf 1026919680147488820)))) (node (node (node (node (lf 286739) (lf 15436144742) (lf 286739) (lf 286739)) (node (lf 35736342732825) (lf 112162266251316) (lf 35736342732825) (lf 35736342732825)) (node (lf 14295867589) (lf 1103472078054785036) (lf 14295867589) (lf 14295867589)) (node (lf 131957436235950) (lf 999900281473581064) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 112709673787525) (lf 1117019160485757030) (lf 112709673787525) (lf 112709673787525)) (node (lf 101166882275464) (lf 131953878499386) (lf 101166882275464) (lf 101166882275464)) (node (lf 12396716473473078755344) (lf 138002266505238) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 9445854497302812229816) (lf 76972793921548) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 46731190509587) (lf 981868288764755992) (lf 46731190509587) (lf 46731190509587)) (node (lf 62126769446957) (lf 1026922976736215098) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711950553) (lf 1130496976098770982) (lf 16711950553) (lf 16711950553)) (node (lf 3195163) (lf 972885277557686304) (lf 3195163) (lf 3195163))) (node (node (lf 972861642219094152) (lf 1026906484061798428) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911276715) (lf 9150611997831264501844) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369789603) (lf 1130525565012131902) (lf 15369789603) (lf 15369789603)) (node (lf 10201653272) (lf 999903583229689918) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 872488965) (lf 105562176831552) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 8043645206227906461748) (lf 11476983971) (lf 11476983971)) (node (lf 14497120392) (lf 137998105182220) (lf 14497120392) (lf 14497120392)) (node (lf 1153054011731837104) (lf 7969660049559096819724) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 647185) (lf 94568200896536) (lf 647185) (lf 647185)) (node (lf 102266259734699) (lf 136353133035596) (lf 102266259734699) (lf 102266259734699)) (node (lf 48933972254741) (lf 1130511268944838682) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986864191) (lf 6272631656766815633428) (lf 7986864191) (lf 7986864191))) (node (node (lf 86321931657349) (lf 9150666008041444212760) (lf 86321931657349) (lf 86321931657349)) (node (lf 132504104607917) (lf 9150539929242110165056) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224371956933029675162) (lf 1130534359494672422) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309863) (lf 1071957877390688292) (lf 3309863) (lf 3309863))) (node (node (lf 102814874558611) (lf 9150395803058917769260) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 8855473103149164445786) (lf 106115691405487) (lf 106115691405487)) (node (lf 1892455) (lf 16442523718) (lf 1892455) (lf 1892455)) (node (lf 810733698323546123) (lf 104460584534078) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 13221601413) (lf 1026937272333533268) (lf 13221601413) (lf 13221601413)) (node (lf 12148121765) (lf 8486457135990288580660) (lf 12148121765) (lf 12148121765)) (node (lf 5369339972) (lf 1103486372243030036) (lf 5369339972) (lf 5369339972)) (node (lf 2007219) (lf 855760899175350284) (lf 2007219) (lf 2007219))) (node (node (lf 1695919) (lf 8855247886883911794712) (lf 1695919) (lf 1695919)) (node (lf 130304007577741) (lf 15033253984) (lf 130304007577741) (lf 130304007577741)) (node (lf 16577667223) (lf 16845832224) (lf 16577667223) (lf 16577667223)) (node (lf 3227907) (lf 101165002719252) (lf 3227907) (lf 3227907))) (node (node (lf 10256524826167014998022) (lf 102265050841116) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550824083) (lf 1116998268758081600) (lf 12550824083) (lf 12550824083)) (node (lf 6510338127) (lf 1103489672657010736) (lf 6510338127) (lf 6510338127)) (node (lf 3342661) (lf 999900283486847014) (lf 3342661) (lf 3342661))) (node (node (lf 18143888187405) (lf 864785693569187884) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197695665) (lf 9150621013826612281444) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129454243941) (lf 134704670769240) (lf 62129454243941) (lf 62129454243941)) (lf 1035922481355735084))) (node (node (node (lf 1188963496839159814) (lf 1026943867054456843) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15503581351) (lf 1026919678201331764) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 1130488178931875862) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 828759097855049740) (lf 2023543) (lf 2023543))) (node (node (lf 96766755176584) (lf 8412580072309605793816) (lf 96766755176584) (lf 96766755176584)) (node (lf 7449468967) (lf 864793390150582330) (lf 7449468967) (lf 7449468967)) (node (lf 12691900407449987481624) (lf 138004682096672) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3293453) (lf 828753601236353050) (lf 3293453) (lf 3293453))) (node (node (lf 18143619751945) (lf 9150449837458353291292) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526453) (lf 1026932872340865100) (lf 12953526453) (lf 12953526453)) (node (lf 53332622901328) (lf 16443179078) (lf 53332622901328) (lf 53332622901328)) (node (lf 3342687) (lf 999910179359932458) (lf 3342687) (lf 3342687))) (node (node (lf 4228128799) (lf 8412724198492798189612) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 1103489669972656136) (lf 1613893) (lf 1613893)) (node (lf 1080994217999302828) (lf 675614713043927048) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 98963160465419)))) (node (node (node (node (lf 1106053) (lf 864793387331960843) (lf 1106053) (lf 1106053)) (node (lf 87045020344130017658339344) (lf 125356405981236) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14295801989) (lf 1103475376589717516) (lf 14295801989) (lf 14295801989)) (node (lf 131407076245678) (lf 5682263784414951669772) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293049477) (lf 136347495776267) (lf 95118293049477) (lf 95118293049477)) (node (lf 58827026571307) (lf 119859653066816) (lf 58827026571307) (lf 58827026571307)) (node (lf 1745107) (lf 134700241584150) (lf 1745107) (lf 1745107)) (node (lf 2056379) (lf 7969669061156398088212) (lf 2056379) (lf 2056379))) (node (node (lf 46732801155093) (lf 1008889886529028120) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124835161333678096) (lf 8855473085556978401338) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6308978770) (lf 138001058676774) (lf 6308978770) (lf 6308978770)) (node (lf 3178785) (lf 122052099571744) (lf 3178785) (lf 3178785))) (node (node (lf 972878684850651272) (lf 8855473069064303984668) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1126004372998078634) (lf 1080980466318524500) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876069) (lf 134703328313412) (lf 1876069) (lf 1876069)) (node (lf 954846692946640920) (lf 12348686406) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 1409392645) (lf 1116998269764829248) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 8855301945472603127860) (lf 1351717) (lf 1351717)) (node (lf 14497120392) (lf 1103464382010146836) (lf 14497120392) (lf 14497120392)) (node (lf 140753663525040) (lf 909809597496344588) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 647199) (lf 8412490000317058220056) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 126458065109076) (lf 26941055131685) (lf 26941055131685)) (node (lf 48384216432660) (lf 137999044706330) (lf 48384216432660) (lf 48384216432660)) (node (lf 7919616062) (lf 738671707447132180) (lf 7919616062) (lf 7919616062))) (node (node (lf 117110136316053) (lf 8412490002516081475612) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686353) (lf 8855419045659984740416) (lf 16174686353) (lf 16174686353)) (node (lf 15101305051) (lf 1130507971483648042) (lf 15101305051) (lf 15101305051)) (node (lf 3309867) (lf 882795691616272420) (lf 3309867) (lf 3309867))) (node (node (lf 120407194820755) (lf 119858310889516) (lf 120407194820755) (lf 120407194820755)) (node (lf 105565935583390) (lf 9150666044325327929434) (lf 105565935583390) (lf 105565935583390)) (node (lf 57731273252903) (lf 16443326544) (lf 57731273252903) (lf 57731273252903)) (node (lf 954848891969896476) (lf 999906875724660804) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 73735) (lf 116555346771979) (lf 73735) (lf 73735)) (node (lf 15369412773) (lf 8265123228703135580212) (lf 15369412773) (lf 15369412773)) (node (lf 112713566560397) (lf 134700107087892) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 8191093036038052151308) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 112160387203096) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907596) (lf 15301689444) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122060287918230) (lf 138001863180320) (lf 122060287918230) (lf 122060287918230)) (node (lf 3326211) (lf 855766396733489174) (lf 3326211) (lf 3326211))) (node (node (lf 1252017190627065862) (lf 123155772080156) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 3557179428) (lf 8486457149184428113996) (lf 3557179428) (lf 3557179428)) (node (lf 15101321435) (lf 138002266718256) (lf 15101321435) (lf 15101321435)) (node (lf 3260743) (lf 855775195645329446) (lf 3260743) (lf 3260743))) (node (node (lf 17594132365324) (lf 8043735273822407524396) (lf 17594132365324) (lf 17594132365324)) (node (lf 140750441922736) (lf 1117019159479009382) (lf 140750441922736) (lf 140750441922736)) (node (lf 1621357445551800420) (lf 134706147213416) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 1116987273641295883))) (node (node (node (lf 1253513) (lf 1080987063388209163) (lf 1253513) (lf 1253513)) (node (lf 11208532105) (lf 8855473082258443518004) (lf 11208532105) (lf 11208532105)) (node (lf 7449862223) (lf 1130494776001740822) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 111063023583244) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 7822338305145354944536) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 8265096210403906191418) (lf 12819243183) (lf 12819243183)) (node (lf 14564368537) (lf 1103478676735262756) (lf 14564368537) (lf 14564368537)) (node (lf 3244303) (lf 101166210138144) (lf 3244303) (lf 3244303))) (node (node (lf 396330512580509704) (lf 9150503880653881835548) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 12953526425) (lf 8265123246295321624660) (lf 12953526425) (lf 12953526425)) (node (lf 1153045214564942040) (lf 16845832272) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309929) (lf 101166881570864) (lf 3309929) (lf 3309929))) (node (node (lf 6375596059) (lf 9150593961442522431532) (lf 6375596059) (lf 6375596059)) (node (lf 46734412128261) (lf 137997836746760) (lf 46734412128261) (lf 46734412128261)) (node (lf 7584211047) (lf 6272586614173472079880) (lf 7584211047) (lf 7584211047)) (lf 1116991671687872523))))) (node (node (node (node (node (lf 155653) (lf 14227767307) (lf 155653) (lf 155653)) (node (lf 12819095707) (lf 8855473077860397006892) (lf 12819095707) (lf 12819095707)) (node (lf 11953940565910645915652) (lf 1103463281961631756) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960495) (lf 6493992579054663139336) (lf 7449960495) (lf 7449960495))) (node (node (lf 42333143932933) (lf 125351439925259) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879620745) (lf 105565599039546) (lf 11879620745) (lf 11879620745)) (node (lf 53331750412365) (lf 138001058545686) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121139304) (lf 909834886264160268) (lf 8121139304) (lf 8121139304))) (node (node (lf 10403111059) (lf 8412670144302153367576) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 8265123232001670463546) (lf 12819226791) (lf 12819226791)) (node (lf 1777817) (lf 137999715713060) (lf 1777817) (lf 1777817)) (node (lf 3195157) (lf 12348686368) (lf 3195157) (lf 3195157))) (node (node (lf 119307280507017) (lf 8412697168098940895260) (lf 119307280507017) (lf 119307280507017)) (node (lf 1531963) (lf 8486511196778003169364) (lf 1531963) (lf 1531963)) (node (lf 140752589652184) (lf 138004682702958) (lf 140752589652184) (lf 140752589652184)) (node (lf 3187075) (lf 96764003221552) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 1116994970222805003) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 8264979113515059462196) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 138001058463756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454063665) (lf 6493920523659648335884) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 918820095555379332) (lf 7822122132363240767512) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 90068884478223274941366282) (lf 136352327729216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728707) (lf 1130493676758532122) (lf 1728707) (lf 1728707)) (node (lf 2105581) (lf 101165002129428) (lf 2105581) (lf 2105581))) (node (node (lf 83417800140907063963435012) (lf 8855464059666025971736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953460911) (lf 8412634137495366893632) (lf 12953460911) (lf 12953460911)) (node (lf 122610379350171) (lf 138002266636326) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178789) (lf 7010510435711887654948) (lf 3178789) (lf 3178789))) (node (node (lf 50031738707987) (lf 98967589650476) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564735) (lf 1008926170412744794) (lf 1564735) (lf 1564735)) (node (lf 57181383196708) (lf 134703328591940) (lf 57181383196708) (lf 57181383196708)) (node (lf 1035911486239457304) (lf 122058139484240) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 4630814725) (lf 112157300195339) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 8412634130898297126964) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 981897982156300482) (lf 1103472078591655956) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 811059) (lf 693631313126834188) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 98966247473176) (lf 1433745) (lf 1433745)) (node (lf 26391299309580) (lf 125358956118106) (lf 26391299309580) (lf 26391299309580)) (node (lf 9003002018649834406036) (lf 137999715434528) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248952545) (lf 828755799856988180) (lf 17248952545) (lf 17248952545))) (node (node (lf 6641530511650192507012) (lf 7527082315773431414812) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187619) (lf 9150593972437638709312) (lf 3557187619) (lf 3557187619)) (node (lf 15101305037) (lf 138000118448170) (lf 15101305037) (lf 15101305037)) (node (lf 3309873) (lf 828759099599880230) (lf 3309873) (lf 3309873))) (node (node (lf 981886983952629915) (lf 131952938975276) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738356162593) (lf 1035951066711900256) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726941351) (lf 138004682850414) (lf 135805726941351) (lf 135805726941351)) (node (lf 85770967531548) (lf 130855440597062) (lf 85770967531548) (lf 85770967531548)))) (node (node (node (lf 1237127) (lf 1026940568519524363) (lf 1237127) (lf 1237127)) (node (lf 125906229436549) (lf 9150566944242804670516) (lf 125906229436549) (lf 125906229436549)) (node (lf 990904631520952460) (lf 1103500665894404116) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859763) (lf 7010528436916257636364) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 126454038577176) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 136354877866086) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 16844980256) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 101165136740374) (lf 3260681) (lf 3260681))) (node (node (lf 1253401) (lf 136349911810076) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 8486484170782192386124) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967070879) (lf 134701986414640) (lf 14967070879) (lf 14967070879)) (node (lf 3244369) (lf 855785095679164458) (lf 3244369) (lf 3244369))) (node (node (lf 120956816408724) (lf 8855392013067104190508) (lf 120956816408724) (lf 120956816408724)) (node (lf 5570617411) (lf 1130488177992351752) (lf 5570617411) (lf 5570617411)) (node (lf 7181451306) (lf 6493884492663606050824) (lf 7181451306) (lf 7181451306)) (lf 1008905281637974068)))) (node (node (node (node (lf 155659) (lf 15301927012) (lf 155659) (lf 155659)) (node (lf 14966841503) (lf 9150666019036560490540) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 1130488178260787212) (lf 117111747289283) (lf 117111747289283)) (node (lf 132507192058063) (lf 855785093397463048) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 81000834017446539126980612) (lf 1117018059967332363) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101166882275492) (lf 125356808634426) (lf 101166882275492) (lf 101166882275492)) (node (lf 12396716465226540220432) (lf 134700241305622) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 141303956054201) (lf 999910177346666508) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161240211) (lf 9150539907251877609496) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622125) (lf 8855419042361449857082) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711885013) (lf 134701181108260) (lf 16711885013) (lf 16711885013)) (node (lf 3227927) (lf 104458973855776) (lf 3227927) (lf 3227927))) (node (node (lf 119309428007061) (lf 1008892085552283676) (lf 119309428007061) (lf 119309428007061)) (node (lf 34088820293658) (lf 8486529211176512684116) (lf 34088820293658) (lf 34088820293658)) (node (lf 7181492323) (lf 134702925742142) (lf 7181492323) (lf 7181492323)) (node (lf 702645113813434392) (lf 111063426596926) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 1597603) (lf 1026926277217255488) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 9150422829054728552500) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 137998105100300) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507192107185) (lf 666609715362562060) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 139275) (lf 702645111867277336) (lf 139275) (lf 139275)) (node (lf 102816082649251) (lf 125358016593996) (lf 102816082649251) (lf 102816082649251)) (node (lf 1744981) (lf 138001058578458) (lf 1744981) (lf 1744981)) (node (lf 1941725) (lf 972858889278324756) (lf 1941725) (lf 1941725))) (node (node (lf 99516339626131) (lf 9150620972045170425880) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686289) (lf 8412670166292385923136) (lf 11879686289) (lf 11879686289)) (node (lf 122610245001371) (lf 134701315325990) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 855785095276511268) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897410068490) (lf 8264952087519248678956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592287) (lf 8855464095949909688410) (lf 4362592287) (lf 4362592287)) (node (lf 1099004218327990436) (lf 16844980294) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1116976278524854283) (lf 882809985267433534) (lf 1116976278524854283) (lf 1116976278524854283)))) (node (node (node (lf 13221568645) (lf 981901273039798283) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499043) (lf 8043735278220454035508) (lf 99517413499043) (lf 99517413499043)) (node (lf 119860593516738) (lf 1103478675661520916) (lf 119860593516738) (lf 119860593516738)) (node (lf 2056437) (lf 693631315408535564) (lf 2056437) (lf 2056437))) (node (node (lf 1695879) (lf 8412526029114077249560) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 136354072559706) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564352151) (lf 134701985955872) (lf 14564352151) (lf 14564352151)) (node (lf 3162371) (lf 101165002440724) (lf 3162371) (lf 3162371))) (node (node (lf 7822230220957683957892) (lf 810733701947621404) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170915) (lf 8855473088855513284672) (lf 12148170915) (lf 12148170915)) (node (lf 14832738461) (lf 1130534359763107882) (lf 14832738461) (lf 14832738461)) (node (lf 3178821) (lf 111063023796262) (lf 3178821) (lf 3178821))) (node (node (lf 18143888236565) (lf 7822284272944942678060) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362469408) (lf 1117015860944126048) (lf 4362469408) (lf 4362469408)) (node (lf 135255434215590) (lf 134706147213392) (lf 135255434215590) (lf 135255434215590)) (node (lf 864785690750451723) (lf 1071975465952804952) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 9739988966106397196292) (lf 1117012563415990362) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1324114368157466630) (lf 8855446060660679245876) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1062970472097415308) (lf 137998642249748) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007269) (lf 8191120057635816423436) (lf 2007269) (lf 2007269))) (node (node (lf 9731940489) (lf 8855274908481676066840) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 7822284280641524072506) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769369) (lf 16442523680) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 7969849206241004863510) (lf 3195149) (lf 3195149))) (node (node (lf 18143619768329) (lf 8855274910680699322396) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002839869819446395028) (lf 1008918473831350348) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690018337) (lf 134702926594110) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277145) (lf 1071957877793341482) (lf 3277145) (lf 3277145))) (node (node (lf 1302559) (lf 8486484153190006341676) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 134702523547656) (lf 14161633475) (lf 14161633475)) (node (lf 15906676941) (lf 666607513789169672) (lf 15906676941) (lf 15906676941)) (lf 1026919677798285323)))) (node (node (node (node (lf 548883) (lf 15435874315) (lf 548883) (lf 548883)) (node (lf 53328528777241) (lf 116560312827956) (lf 53328528777241) (lf 53328528777241)) (node (lf 15369609413) (lf 1130493675819008012) (lf 15369609413) (lf 15369609413)) (node (lf 1080995317645164718) (lf 101164197412872) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 95118293082253) (lf 131950455947370) (lf 95118293082253) (lf 95118293082253)) (node (lf 101166882259080) (lf 136351925076026) (lf 101166882259080) (lf 101166882259080)) (node (lf 1728595) (lf 134700241387542) (lf 1728595) (lf 1728595)) (node (lf 1121531563521802424) (lf 1071933684510949388) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46732801122323) (lf 9150566928849641881624) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215908654132681342992) (lf 8855464078357723643962) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101272217) (lf 1103478676869480486) (lf 15101272217) (lf 15101272217)) (node (lf 3244315) (lf 999906875724562464) (lf 3244315) (lf 3244315))) (node (node (lf 972878684850667668) (lf 8855464061865049227292) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015911276699) (lf 1035944469642133588) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007363) (lf 138001460822078) (lf 15504007363) (lf 15504007363)) (node (lf 864774695634010119) (lf 104465953521726) (lf 864774695634010119) (lf 864774695634010119)))) (node (node (node (lf 1409359877) (lf 105560230330379) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 8265006135112823734324) (lf 12013887651) (lf 12013887651)) (node (lf 1605768) (lf 1103503963892465676) (lf 1605768) (lf 1605768)) (node (lf 132507124990128) (lf 8191020978444014092300) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 253963) (lf 7822194189957278826520) (lf 253963) (lf 253963)) (node (lf 102266125508770) (lf 119860995244116) (lf 102266125508770) (lf 102266125508770)) (node (lf 48384216547396) (lf 137999044624410) (lf 48384216547396) (lf 48384216547396)) (node (lf 7449862207) (lf 6493992585651732906004) (lf 7449862207) (lf 7449862207))) (node (node (lf 99516339658901) (lf 6641602571436743295004) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030833297) (lf 8412697187890150195264) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956933029609626) (lf 1103478677137915946) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162411) (lf 7231979450987862016036) (lf 3162411) (lf 3162411))) (node (node (lf 120407060603027) (lf 105564659515436) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405471) (lf 9150621008329054142554) (lf 106115691405471) (lf 106115691405471)) (node (lf 61029942616135) (lf 16845176902) (lf 61029942616135) (lf 61029942616135)) (node (lf 10469212171) (lf 1071961172301365310) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 11074183301) (lf 1026937269984591883) (lf 11074183301) (lf 11074183301)) (node (lf 11611185285) (lf 954862084163272756) (lf 11611185285) (lf 11611185285)) (node (lf 5369339916) (lf 1130507970007253012) (lf 5369339916) (lf 5369339916)) (node (lf 2056439) (lf 111060069908492) (lf 2056439) (lf 2056439))) (node (node (lf 927837191354318982) (lf 9150395792063801491480) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 130303739076749) (lf 131956428636256) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967005335) (lf 134702925594656) (lf 14967005335) (lf 14967005335)) (node (lf 3252619) (lf 7969849205141493235732) (lf 3252619) (lf 3252619))) (node (node (lf 10256524826167014998022) (lf 105563585773596) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 837768498751226002) (lf 9150666030031676768320) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6510338079) (lf 134701986136112) (lf 6510338079) (lf 6510338079)) (node (lf 3162439) (lf 101166210678822) (lf 3162439) (lf 3162439))) (node (node (lf 17594132414484) (lf 9150449846254446313516) (lf 17594132414484) (lf 17594132414484)) (node (lf 106115624272048) (lf 1117018059967381604) (lf 106115624272048) (lf 106115624272048)) (node (lf 66527500755045) (lf 1103512765085892696) (lf 66527500755045) (lf 66527500755045)) (lf 94565113888779))) (node (node (node (lf 1122437) (lf 1035951068658057312) (lf 1122437) (lf 1122437)) (node (lf 1035923583015338118) (lf 8855464075059188760628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449747535) (lf 134700240994326) (lf 7449747535) (lf 7449747535)) (node (lf 991351) (lf 909823891147718668) (lf 991351) (lf 991351))) (node (node (lf 1204243) (lf 8486367048604578218008) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 8855301948771138011194) (lf 7449600047) (lf 7449600047)) (node (lf 15101272277) (lf 1130494776941264932) (lf 15101272277) (lf 15101272277)) (node (lf 3326221) (lf 765696603746287642) (lf 3326221) (lf 3326221))) (node (node (lf 48930482233365) (lf 8412634117704157593628) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115288703129) (lf 9150611993433217990732) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332622901280) (lf 16845832262) (lf 53332622901280) (lf 53332622901280)) (node (lf 3178857) (lf 93465468338218) (lf 3178857) (lf 3178857))) (node (node (lf 6375612447) (lf 8486511174787770613804) (lf 6375612447) (lf 6375612447)) (node (lf 46734412128323) (lf 134703731507208) (lf 46734412128323) (lf 46734412128323)) (node (lf 1957999) (lf 828744803935240200) (lf 1957999) (lf 1957999)) (lf 1080962875676033076)))) (node (node (node (node (lf 1204357) (lf 954865381221548043) (lf 1204357) (lf 1204357)) (node (lf 87046200935750735069642768) (lf 126455917625396) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15369543813) (lf 1130496974353940492) (lf 15369543813) (lf 15369543813)) (node (lf 1974385) (lf 666609712812425228) (lf 1974385) (lf 1974385))) (node (node (lf 112710479093893) (lf 1117024658043895920) (lf 112710479093893) (lf 112710479093893)) (node (lf 58826892337187) (lf 123158187999296) (lf 58826892337187) (lf 58826892337187)) (node (lf 14698586323) (lf 137998776467478) (lf 14698586323) (lf 14698586323)) (node (lf 2105595) (lf 828747003763834900) (lf 2105595) (lf 2105595))) (node (node (lf 29139004465157) (lf 8855446045267516456984) (lf 29139004465157) (lf 29139004465157)) (node (lf 11216124835161333661712) (lf 1080966172667363386) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 51683154083866) (lf 1130507971215212582) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211553) (lf 122052770775072) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 9150620974244193681436) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 1117009263874359380) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 57731139018789) (lf 138001863196740) (lf 57731139018789) (lf 57731139018789)) (node (lf 954846689523597323) (lf 130854232637510) (lf 954846689523597323) (lf 954846689523597323)))) (node (node (node (lf 2483134469) (lf 1116998268757737483) (lf 2483134469) (lf 2483134469)) (node (lf 55528894275619) (lf 9150449850652492824628) (lf 55528894275619) (lf 55528894275619)) (node (lf 113813212455107) (lf 1130485979774369812) (lf 113813212455107) (lf 113813212455107)) (node (lf 974947) (lf 6125012663782550487052) (lf 974947) (lf 974947))) (node (node (lf 647215) (lf 8486276976612030644248) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 14227947604) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 1130525562596212762) (lf 117112149942421) (lf 117112149942421)) (node (lf 7382745150) (lf 738671708118220820) (lf 7382745150) (lf 7382745150))) (node (node (lf 99516339626117) (lf 774704904928591900) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607889) (lf 9150566950839874437184) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832853205) (lf 1130511270018580522) (lf 14832853205) (lf 14832853205)) (node (lf 3178801) (lf 882795692287361060) (lf 3178801) (lf 3178801))) (node (node (lf 120409073901723) (lf 123156845821996) (lf 120409073901723) (lf 120409073901723)) (node (lf 864796144299262110) (lf 8486529217773582450784) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 65428391780423) (lf 16845979728) (lf 65428391780423) (lf 65428391780423)) (node (lf 981870486713761803) (lf 1071964470836330564) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 188423) (lf 1117009263874179079) (lf 188423) (lf 188423)) (node (lf 15369281669) (lf 8412697181293080428596) (lf 15369281669) (lf 15369281669)) (node (lf 121509793849485) (lf 137998641971220) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056419) (lf 738667311682322444) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 116558433779736) (lf 3288473613) (lf 3288473613)) (node (lf 1062944631225090188) (lf 131956697071716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1108007568621060246) (lf 16442245152) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3350935) (lf 972859988789952534) (lf 3350935) (lf 3350935))) (node (node (lf 10268893331) (lf 125354795368476) (lf 10268893331) (lf 10268893331)) (node (lf 3557179412) (lf 954875278302806092) (lf 3557179412) (lf 3557179412)) (node (lf 123710025195727) (lf 134701986218032) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293511) (lf 111061815050278) (lf 3293511) (lf 3293511))) (node (node (lf 86322065875085) (lf 8265096202707324796972) (lf 86322065875085) (lf 86322065875085)) (node (lf 140750441873584) (lf 9150666050922397696102) (lf 140750441873584) (lf 140750441873584)) (node (lf 1621361844068098150) (lf 5460866824533992112136) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 12080701492))) (node (node (node (lf 106507) (lf 1117015861950873696) (lf 106507) (lf 106507)) (node (lf 12416589991) (lf 9150620987438333214772) (lf 12416589991) (lf 12416589991)) (node (lf 14966972619) (lf 1130496975025029142) (lf 14966972619) (lf 14966972619)) (node (lf 2040055) (lf 101164465651724) (lf 2040055) (lf 2040055))) (node (node (lf 10134659219) (lf 8412634115505134338072) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 8412670162993851039802) (lf 16040468655) (lf 16040468655)) (node (lf 1843417) (lf 1130500274499485732) (lf 1843417) (lf 1843417)) (node (lf 3260687) (lf 91264834125856) (lf 3260687) (lf 3260687))) (node (node (lf 84122774184073) (lf 8412670146501176623132) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711688377) (lf 8412697198885266473044) (lf 16711688377) (lf 16711688377)) (node (lf 123709958095064) (lf 134704671424600) (lf 123709958095064) (lf 123709958095064)) (node (lf 3342697) (lf 972878686393663536) (lf 3342697) (lf 3342697))) (node (node (lf 4228112407) (lf 8486529189186280128556) (lf 4228112407) (lf 4228112407)) (node (lf 55530505150469) (lf 1103503963624030216) (lf 55530505150469) (lf 55530505150469)) (node (lf 7584211023) (lf 101164196823048) (lf 7584211023) (lf 7584211023)) (lf 12482723851))))) (node (node (node (node (node (lf 286725) (lf 15033491552) (lf 286725) (lf 286725)) (node (lf 14966579355) (lf 9150620983040286703660) (lf 14966579355) (lf 14966579355)) (node (lf 13758931139) (lf 1130484879725854732) (lf 13758931139) (lf 13758931139)) (node (lf 7449927759) (lf 828753600028393480) (lf 7449927759) (lf 7449927759))) (node (node (lf 42334217805837) (lf 1080989263955099748) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416491657) (lf 116560715481146) (lf 12416491657) (lf 12416491657)) (node (lf 62128917192781) (lf 1103486372377247766) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121139288) (lf 111060070219788) (lf 8121139288) (lf 8121139288))) (node (node (lf 12013723795) (lf 8486457120597125791768) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 8412697184591615311930) (lf 16040452263) (lf 16040452263)) (node (lf 16711884953) (lf 138002266619940) (lf 16711884953) (lf 16711884953)) (node (lf 3227925) (lf 118759604551712) (lf 3227925) (lf 3227925))) (node (node (lf 119309428007063) (lf 981870487788011548) (lf 119309428007063) (lf 119309428007063)) (node (lf 34638576115755) (lf 1008922871877861460) (lf 34638576115755) (lf 34638576115755)) (node (lf 1859683) (lf 1130511271360757822) (lf 1859683) (lf 1859683)) (node (lf 3219847) (lf 972874283515314224) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 954868679756480523) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 8412553066105004310580) (lf 2885984291) (lf 2885984291)) (node (lf 1468216364241534982) (lf 1103486371706159116) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 62129789796432) (lf 828743704692031500) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 918828891648401540) (lf 8264843990133075312664) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90068884532267569981440010) (lf 116561923440716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728659) (lf 1130494776270176282) (lf 1728659) (lf 1728659)) (node (lf 2105565) (lf 855765297221861396) (lf 2105565) (lf 2105565))) (node (node (lf 83418980732527781374738436) (lf 9150611964845915668504) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174686383) (lf 918839884214009920) (lf 16174686383) (lf 16174686383)) (node (lf 121510733439179) (lf 137999850012710) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195173) (lf 7231889378995314442276) (lf 3195173) (lf 3195173))) (node (node (lf 85231410240267290920763402) (lf 7527082324569524437036) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244527) (lf 9150593986731289870426) (lf 35738356244527) (lf 35738356244527)) (node (lf 125909316706469) (lf 1130534361507938372) (lf 125909316706469) (lf 125909316706469)) (node (lf 83571944275992) (lf 12348883024) (lf 83571944275992) (lf 83571944275992)))) (node (node (node (lf 9463472261) (lf 1080976068271767563) (lf 9463472261) (lf 9463472261)) (node (lf 11611185315) (lf 8486421107193269551156) (lf 11611185315) (lf 11611185315)) (node (lf 113263389532354) (lf 1130493676355878932) (lf 113263389532354) (lf 113263389532354)) (node (lf 679987) (lf 909811796519632908) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 7527082313574408159256) (lf 1695889) (lf 1695889)) (node (lf 24741830492172) (lf 126458467762266) (lf 24741830492172) (lf 24741830492172)) (node (lf 9002984002601856041108) (lf 134701314785312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248952513) (lf 909820593149657108) (lf 17248952513) (lf 17248952513))) (node (node (lf 7822122132367603810436) (lf 7822230220953321111580) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187603) (lf 1026926275271098432) (lf 3557187603) (lf 3557187603)) (node (lf 15101304989) (lf 1130525563669954602) (lf 15101304989) (lf 15101304989)) (node (lf 3326257) (lf 855785095410728998) (lf 3326257) (lf 3326257))) (node (node (lf 981886983818403986) (lf 136350985551916) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362584112) (lf 8855473106447699329120) (lf 4362584112) (lf 4362584112)) (node (lf 135255904018658) (lf 138003608223824) (lf 135255904018658) (lf 135255904018658)) (node (lf 85769020735499) (lf 130855440597096) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 1368199) (lf 119855827992666) (lf 1368199) (lf 1368199)) (node (lf 8412526040113556504708) (lf 8412724202890844700724) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062962225558880396) (lf 1103503964429336596) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1728691) (lf 7231889365801174908940) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 10201415704) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 16107044970) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769429) (lf 134704670638112) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 972878684648833046) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768341) (lf 8264979100320919928860) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973625493) (lf 9150566957436944203852) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008928926708908190) (lf 138000521297968) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342673) (lf 101166478917674) (lf 3342673) (lf 3342673))) (node (node (lf 120956816408716) (lf 9150539918246993887276) (lf 120956816408716) (lf 120956816408716)) (node (lf 13624713411) (lf 1103472077786349576) (lf 13624713411) (lf 13624713411)) (node (lf 16175177957) (lf 828739306377019400) (lf 16175177957) (lf 16175177957)) (lf 1008905279020367883)))) (node (node (node (node (lf 286731) (lf 15301640203) (lf 286731) (lf 286731)) (node (lf 999903581552459926) (lf 102266661453876) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125907840311491) (lf 134699569905676) (lf 125907840311491) (lf 125907840311491)) (node (lf 132507192058031) (lf 101164197216264) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81000834017453136398098442) (lf 1080990363466727526) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 96768164659336) (lf 126456320278586) (lf 96768164659336) (lf 96768164659336)) (node (lf 101553901350691461298487312) (lf 137998776188950) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1153058410315284696) (lf 111060070498316) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1220629) (lf 8265123213309972791320) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 8412724206189379584058) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564368537) (lf 137999715991588) (lf 14564368537) (lf 14564368537)) (node (lf 3277079) (lf 972881979022753824) (lf 3277079) (lf 3277079))) (node (node (lf 119309428007049) (lf 9150593952646429409308) (lf 119309428007049) (lf 119309428007049)) (node (lf 34088820228122) (lf 1026937270387376212) (lf 34088820228122) (lf 34088820228122)) (node (lf 15504023779) (lf 138001460625470) (lf 15504023779) (lf 15504023779)) (node (lf 774702707851493400) (lf 104465953325118) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 873787397950718084) (lf 1026926274868150283) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013838499) (lf 7527136372163099492404) (lf 12013838499) (lf 12013838499)) (node (lf 14564237449) (lf 138002266423308) (lf 14564237449) (lf 14564237449)) (node (lf 141303419363505) (lf 909808497984700428) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 139271) (lf 9150287705672744402968) (lf 139271) (lf 139271)) (node (lf 837765199746654370) (lf 126457528238156) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 48933972369477) (lf 1103486372645683226) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058959936815324) (lf 999880487445200916) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 117108525670547) (lf 1080947480969691160) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686381) (lf 8486457142587358347328) (lf 16174686381) (lf 16174686381)) (node (lf 120410684874907) (lf 137999850209318) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227943) (lf 972878685588357156) (lf 3227943) (lf 3227943))) (node (node (lf 102815008792731) (lf 8412526040109193527340) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341807) (lf 9150612001129799385178) (lf 4228341807) (lf 4228341807)) (node (lf 9003074083391570215076) (lf 134704670638150) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 774704906874748956) (lf 8781532989073698357310) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 10000375941) (lf 1008922873824018516) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 8265096207105371308084) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 134702523645972) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 8781343810401557757964) (lf 2007267) (lf 2007267))) (node (node (lf 1433759) (lf 8486313005409049673752) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 125359358771296) (lf 95119232770189) (lf 95119232770189)) (node (lf 16577716441) (lf 138000520839200) (lf 16577716441) (lf 16577716441)) (node (lf 3187075) (lf 101165002522644) (lf 3187075) (lf 3187075))) (node (node (lf 7822230220957885309060) (lf 8855247889082935050268) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170899) (lf 9150620994035402981440) (lf 12148170899) (lf 12148170899)) (node (lf 1826911) (lf 134702523875376) (lf 1826911) (lf 1826911)) (node (lf 3195205) (lf 101166210482214) (lf 3195205) (lf 3195205))) (node (node (lf 18143888236557) (lf 8043645201829859950636) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389105) (lf 9150666047623862812768) (lf 106115691389105) (lf 106115691389105)) (node (lf 135255904018598) (lf 138004682096720) (lf 135255904018598) (lf 135255904018598)) (lf 954857688062918700))) (node (node (node (lf 1188959098322862084) (lf 1117012562409111563) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144907794593103878) (lf 9150593965840568942644) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 1103512760522489876) (lf 1695823) (lf 1695823)) (node (lf 2007253) (lf 765688909446594572) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 9150422813661565763608) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 8043645209526441345082) (lf 7449468971) (lf 7449468971)) (node (lf 1549291054346960920) (lf 16845176864) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3244301) (lf 101165404782618) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233367) (lf 9150422815860589019164) (lf 48930482233367) (lf 48930482233367)) (node (lf 1098977826827436180) (lf 9150593979034708475980) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332689952801) (lf 138001461477438) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244383) (lf 7231979454286396899370) (lf 3244383) (lf 3244383))) (node (node (lf 2214846491) (lf 981879283881033772) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 1103486371437723656) (lf 15235375299) (lf 15235375299)) (node (lf 15906676909) (lf 828743704423596040) (lf 15906676909) (lf 15906676909)) (lf 1035926879402246196)))) (node (node (node (node (lf 548899) (lf 16107044875) (lf 548899) (lf 548899)) (node (lf 53330676293661) (lf 119858847760436) (lf 53330676293661) (lf 53330676293661)) (node (lf 13758931077) (lf 1103473177566429196) (lf 13758931077) (lf 13758931077)) (node (lf 131957436039342) (lf 7969849198544423469064) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 112710479126669) (lf 131948912394251) (lf 112710479126669) (lf 112710479126669)) (node (lf 1400875) (lf 112163071557696) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 137998776270870) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410180837560) (lf 675621310113693716) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 29139004497941) (lf 8412724187497681911832) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795126800) (lf 9150611983537613340730) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16711884953) (lf 1130500274633703462) (lf 16711884953) (lf 16711884953)) (node (lf 3277083) (lf 1071964470836232224) (lf 3277083) (lf 3277083))) (node (node (lf 7969822186296669536392) (lf 9150611967044938924060) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015911211163) (lf 8855473099850629562452) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007331) (lf 1103512763341062206) (lf 15504007331) (lf 15504007331)) (node (lf 864774695634010123) (lf 1071961177267748926) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 2483101701) (lf 1080969472745799744) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 8412580087702768582708) (lf 15235113123) (lf 15235113123)) (node (lf 14497120392) (lf 134699570495500) (lf 14497120392) (lf 14497120392)) (node (lf 1153054011731837104) (lf 666609717644263436) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 385035) (lf 8043555118842196099096) (lf 385035) (lf 385035)) (node (lf 102266259726498) (lf 123159530176596) (lf 102266259726498) (lf 102266259726498)) (node (lf 48384216547348) (lf 134703731654682) (lf 48384216547348) (lf 48384216547348)) (node (lf 7919747166) (lf 828752501322055700) (lf 7919747166) (lf 7919747166))) (node (node (lf 117108525703317) (lf 94568469331996) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953460881) (lf 8486484164185122619456) (lf 12953460881) (lf 12953460881)) (node (lf 9224362949183415074970) (lf 1130500274902138922) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195179) (lf 855774093852000292) (lf 3195179) (lf 3195179))) (node (node (lf 120409073885339) (lf 112161729380396) (lf 120409073885339) (lf 120409073885339)) (node (lf 864796144299262110) (lf 1080983764853407834) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029942616103) (lf 134706147213382) (lf 61029942616103) (lf 61029942616103)) (node (lf 837755296490422283) (lf 1071967774740168766) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 13221666949) (lf 1035944471588290644) (lf 13221666949) (lf 13221666949)) (node (lf 15369347237) (lf 8855392017465150701620) (lf 15369347237) (lf 15369347237)) (node (lf 5167939596) (lf 1103489670777962516) (lf 5167939596) (lf 5167939596)) (node (lf 2023651) (lf 6272631652368769122316) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 102264782405656) (lf 1187857) (lf 1187857)) (node (lf 792728653582860428) (lf 136354475212896) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16577716375) (lf 138001460477984) (lf 16577716375) (lf 16577716375)) (node (lf 3260675) (lf 999880487445594132) (lf 3260675) (lf 3260675))) (node (node (lf 1252013892092182534) (lf 112160655638556) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1482805) (lf 8043735291414593568844) (lf 1482805) (lf 1482805)) (node (lf 6376087631) (lf 138000521019440) (lf 6376087631) (lf 6376087631)) (node (lf 3211591) (lf 1071957877524906022) (lf 3211591) (lf 3211591))) (node (node (lf 17594132414476) (lf 8265060173910305767468) (lf 17594132414476) (lf 17594132414476)) (node (lf 1153027620231119024) (lf 9150666049822886068324) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66528037642343) (lf 138003608305758) (lf 66528037642343) (lf 66528037642343)) (lf 1080958476085461003))) (node (node (node (lf 10268844169) (lf 123154362876000) (lf 10268844169) (lf 10268844169)) (node (lf 11879637157) (lf 9150611980239078457396) (lf 11879637157) (lf 11879637157)) (node (lf 6375989319) (lf 137998775877654) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 792710507210866700) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 864774698452910104) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 9150449853951027707962) (lf 11879702699) (lf 11879702699)) (node (lf 1777877) (lf 1103475378200330276) (lf 1777877) (lf 1777877)) (node (lf 3162383) (lf 909820593552310298) (lf 3162383) (lf 3162383))) (node (node (lf 48929945329673) (lf 8486421093999130017820) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416622745) (lf 9150621000632472748108) (lf 12416622745) (lf 12416622745)) (node (lf 53332622835744) (lf 16845979832) (lf 53332622835744) (lf 53332622835744)) (node (lf 3211625) (lf 1071950177185366058) (lf 3211625) (lf 3211625))) (node (node (lf 2080595991) (lf 1008900881645305900) (lf 2080595991) (lf 2080595991)) (node (lf 55530505150531) (lf 138002266390536) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129856929895) (lf 7010438362724686807048) (lf 62129856929895) (lf 62129856929895)) (lf 1080962874132037643)))) (node (node (node (node (lf 1335429) (lf 981886979388424203) (lf 1335429) (lf 1335429)) (node (lf 87046201075363972919820304) (lf 12080463924) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377247941) (lf 1103478675124649996) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856913489) (lf 6051198665889813790732) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112711552835717) (lf 1117024657037197323) (lf 112711552835717) (lf 112711552835717)) (node (lf 58827831877675) (lf 125357211287616) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 1103512760656707606) (lf 14295916739) (lf 14295916739)) (node (lf 2056429) (lf 7010456383720266088468) (lf 2056429) (lf 2056429))) (node (node (lf 46731190509573) (lf 9150593950447406153752) (lf 46731190509573) (lf 46731190509573)) (node (lf 11879702701) (lf 1116994970223198266) (lf 11879702701) (lf 11879702701)) (node (lf 6308978714) (lf 1130511269750145062) (lf 6308978714) (lf 6308978714)) (node (lf 3244321) (lf 1071978764487606304) (lf 3244321) (lf 3244321))) (node (node (lf 50029725442067) (lf 1080949679992946716) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004372998013082) (lf 9150666041026793046100) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 57181383442500) (lf 134703328395332) (lf 57181383442500) (lf 57181383442500)) (node (lf 981868287690473483) (lf 13557497936) (lf 981868287690473483) (lf 981868287690473483)))) (node (node (node (lf 4630618117) (lf 981896874993221643) (lf 4630618117) (lf 4630618117)) (node (lf 55528894341157) (lf 7822338320538517733428) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 1130488178797658132) (lf 120410416455883) (lf 120410416455883)) (node (lf 974931) (lf 6272586616372495335436) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590002182) (lf 774702705905336344) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 131955623329876) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307415701) (lf 137999044902938) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249018097) (lf 8191093040436098662420) (lf 17249018097) (lf 17249018097))) (node (node (lf 117108525670533) (lf 9150359765465805717532) (lf 117108525670533) (lf 117108525670533)) (node (lf 8855301943827497320592) (lf 8412724209487914467392) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14832853197) (lf 138000118366250) (lf 14832853197) (lf 14832853197)) (node (lf 3211569) (lf 8781532974780047196196) (lf 3211569) (lf 3211569))) (node (node (lf 120409073868947) (lf 125355869110316) (lf 120409073868947) (lf 120409073868947)) (node (lf 105565935485086) (lf 1026943867457142880) (lf 105565935485086) (lf 105565935485086)) (node (lf 61029808136231) (lf 138003609108574) (lf 61029808136231) (lf 61029808136231)) (node (lf 1008892087498440732) (lf 8191327254005001420868) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 319495) (lf 1117009264881107028) (lf 319495) (lf 319495)) (node (lf 99517413499013) (lf 8486484157588052852788) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886871693) (lf 138002266488852) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056403) (lf 828753600296828940) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 119856968712216) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693858444) (lf 136354743648356) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135254427451542) (lf 16844898336) (lf 135254427451542) (lf 135254427451542)) (node (lf 3178761) (lf 828753600967917590) (lf 3178761) (lf 3178761))) (node (node (lf 10671562903) (lf 126454307012636) (lf 10671562903) (lf 10671562903)) (node (lf 29140413874196) (lf 9150539935839179931724) (lf 29140413874196) (lf 29140413874196)) (node (lf 15101321423) (lf 138000521101360) (lf 15101321423) (lf 15101321423)) (node (lf 3342663) (lf 111061815328806) (lf 3342663) (lf 3342663))) (node (node (lf 121506572230805) (lf 8412670155297269645356) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 1117024657037197418) (lf 1597507) (lf 1597507)) (node (lf 7382851682) (lf 6051162634893771505672) (lf 7382851682) (lf 7382851682)) (lf 864790088797028363))) (node (node (node (lf 221195) (lf 1117015860944044043) (lf 221195) (lf 221195)) (node (lf 11879637129) (lf 1080962874132480052) (lf 11879637129) (lf 11879637129)) (node (lf 16040714443) (lf 1103478675795738646) (lf 16040714443) (lf 16040714443)) (node (lf 2023655) (lf 101164465848332) (lf 2023655) (lf 2023655))) (node (node (lf 10403094675) (lf 8855355973274968883224) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 954865382698156090) (lf 11745452199) (lf 11745452199)) (node (lf 16711950553) (lf 134702523777060) (lf 16711950553) (lf 16711950553)) (node (lf 3293455) (lf 111062083256352) (lf 3293455) (lf 3293455))) (node (node (lf 101715094462613) (lf 8486457122796149047324) (lf 101715094462613) (lf 101715094462613)) (node (lf 136902151184537) (lf 981901274113589332) (lf 136902151184537) (lf 136902151184537)) (node (lf 1153045214564942040) (lf 138003608961118) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3285391) (lf 101166881767472) (lf 3285391) (lf 3285391))) (node (node (lf 6375596055) (lf 1026915280154820652) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021381) (lf 134699302060040) (lf 55531042021381) (lf 55531042021381)) (node (lf 7584210991) (lf 855758700152094728) (lf 7584210991) (lf 7584210991)) (lf 12885426187))))) (node (node (node (node (node (lf 548869) (lf 15033171979) (lf 548869) (lf 548869)) (node (lf 12819095703) (lf 1080958476085968940) (lf 12819095703) (lf 12819095703)) (node (lf 14295802051) (lf 1103464381473275916) (lf 14295802051) (lf 14295802051)) (node (lf 7449927727) (lf 6494019600652427411464) (lf 7449927727) (lf 7449927727))) (node (node (lf 80999653353768227677749252) (lf 1080989262411497483) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416589961) (lf 119859250413626) (lf 12416589961) (lf 12416589961)) (node (lf 53331750395921) (lf 1130507970141470742) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121024600) (lf 111060070301708) (lf 8121024600) (lf 8121024600))) (node (node (lf 14161207443) (lf 954846691000483864) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 8486484160886587736122) (lf 16040583343) (lf 16040583343)) (node (lf 15101272277) (lf 134701180911652) (lf 15101272277) (lf 15101272277)) (node (lf 3277077) (lf 122058139484192) (lf 3277077) (lf 3277077))) (node (node (lf 101715094446217) (lf 8412724189696705167388) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638576050203) (lf 8855446078252865290324) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 138001460543550) (lf 6913040483) (lf 6913040483)) (node (lf 125353386082315) (lf 8781623053369664536624) (lf 125353386082315) (lf 125353386082315)))) (node (node (node (lf 1335443) (lf 981890277923356683) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 837768493851426868) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 1130507969470382092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129789796400) (lf 7010429357724455305228) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 918828892453732493) (lf 8412417942723020161048) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 102816082665643) (lf 119860458373196) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698569923) (lf 1130496975293464602) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 81368558338068) (lf 2007277) (lf 2007277))) (node (node (lf 86321931657363) (lf 1035911484293300248) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607919) (lf 9150503900445091135552) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510733373595) (lf 1103500667102363686) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227941) (lf 765702103586127908) (lf 3227941) (lf 3227941))) (node (node (lf 85232590831888008332066826) (lf 7822230229749414133804) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362592315) (lf 8486529214475047567450) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820260036) (lf 16845979718) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1080947482513244184) (lf 130854232637520) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 10000343173) (lf 1117004865827602443) (lf 10000343173) (lf 10000343173)) (node (lf 12148056227) (lf 918833287144243252) (lf 12148056227) (lf 12148056227)) (node (lf 119860593524939) (lf 1103473178103300116) (lf 119860593524939) (lf 119860593524939)) (node (lf 64877763379250) (lf 693631313797922828) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1302663) (lf 8043591147639215128600) (lf 1302663) (lf 1302663)) (node (lf 26391299260428) (lf 14630600794) (lf 26391299260428) (lf 26391299260428)) (node (lf 9003002017000365523092) (lf 137999849668640) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248821441) (lf 828759098391920660) (lf 17248821441) (lf 17248821441))) (node (node (lf 7822230220957885309074) (lf 8412526031313100505116) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3959840787) (lf 9150611986836148224064) (lf 3959840787) (lf 3959840787)) (node (lf 14832804045) (lf 134701583761450) (lf 14832804045) (lf 14832804045)) (node (lf 3309887) (lf 882806693175001126) (lf 3309887) (lf 3309887))) (node (node (lf 981886983952621714) (lf 9150422824656682041388) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362584096) (lf 9150621011627589025888) (lf 4362584096) (lf 4362584096)) (node (lf 1108016365720846502) (lf 16442523728) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1116978477548142603) (lf 118754235842640) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 1122313) (lf 119853881704459) (lf 1122313) (lf 1122313)) (node (lf 1324083581831888902) (lf 8486511179185817124916) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1062970472097464460) (lf 1130525562193559572) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224480056518695862450) (lf 765688907164893196) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436088337) (lf 131951596797976) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 16643981418) (lf 7449485359) (lf 7449485359)) (node (lf 53332287332377) (lf 134705073340448) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326217) (lf 999900282413105174) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 8412553052910864777244) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098979476296319140) (lf 8412724216084984234060) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1843297) (lf 1103512762401538096) (lf 1843297) (lf 1843297)) (node (lf 3178841) (lf 972878685991010346) (lf 3178841) (lf 3178841))) (node (node (lf 990878240020267148) (lf 8265123224305089069100) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161584323) (lf 1130496974085505032) (lf 14161584323) (lf 14161584323)) (node (lf 16175177933) (lf 909804099669688328) (lf 16175177933) (lf 16175177933)) (lf 1026919677798285319)))) (node (node (node (node (lf 548875) (lf 15435874311) (lf 548875) (lf 548875)) (node (lf 53328528793625) (lf 105565196386356) (lf 53328528793625) (lf 53328528793625)) (node (lf 125908377182403) (lf 137998104789004) (lf 125908377182403) (lf 125908377182403)) (node (lf 131957436235982) (lf 972878683709308936) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 81000834017453136196747268) (lf 1080990361923141643) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 101166211170440) (lf 12483117114) (lf 101166211170440) (lf 101166211170440)) (node (lf 12396716473473078771728) (lf 134703731621910) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1153058410315284664) (lf 1071967771384725516) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29139004465171) (lf 8412697165899917639704) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416605713) (lf 1008908578226700346) (lf 35737416605713) (lf 35737416605713)) (node (lf 136903762026649) (lf 1130534359360454692) (lf 136903762026649) (lf 136903762026649)) (node (lf 3293463) (lf 107757508788256) (lf 3293463) (lf 3293463))) (node (node (lf 828746454143238280) (lf 8486529180390187106332) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 32438948806682) (lf 8855464092651374805076) (lf 32438948806682) (lf 32438948806682)) (node (lf 15369789635) (lf 1103500668712976446) (lf 15369789635) (lf 15369789635)) (node (lf 810731504870522904) (lf 972881985465417790) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 1089541) (lf 1035933476472012864) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 7822284277342989189172) (lf 15235063971) (lf 15235063971)) (node (lf 1769668) (lf 134699570298892) (lf 1769668) (lf 1769668)) (node (lf 140753663541484) (lf 666609716033650700) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 253969) (lf 6641602569237720039448) (lf 253969) (lf 253969)) (node (lf 95669055742114) (lf 13691076684) (lf 95669055742114) (lf 95669055742114)) (node (lf 48933972369429) (lf 1130507970409906202) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986864223) (lf 81370840039444) (lf 7986864223) (lf 7986864223))) (node (node (lf 117110136283283) (lf 1116976278525526040) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766673) (lf 954868681233039424) (lf 106114751766673) (lf 106114751766673)) (node (lf 9224371956933029675210) (lf 1103512761730449446) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260711) (lf 101166076461092) (lf 3260711) (lf 3260711))) (node (node (lf 120407194837147) (lf 810742498040643628) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732417495893935505438) (lf 1035947768177016922) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1099008066820014244) (lf 138003608223814) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 810733703893778460) (lf 111063425663038) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 11074117765) (lf 1026937269984591879) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436579) (lf 8412670159695316156468) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388872717) (lf 138001058529300) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 101164465258508) (lf 2007251) (lf 2007251))) (node (node (lf 1695903) (lf 810731502924365848) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 126458870415456) (lf 97318390243469) (lf 97318390243469)) (node (lf 14967054487) (lf 16443179040) (lf 14967054487) (lf 14967054487)) (node (lf 3195139) (lf 972878684514615316) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 9150395794262824747036) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 1080969471202246720) (lf 12550824099) (lf 12550824099)) (node (lf 6510338139) (lf 1130507971886301232) (lf 6510338139) (lf 6510338139)) (node (lf 3227973) (lf 972878685722574886) (lf 3227973) (lf 3227973))) (node (node (lf 15944730714125) (lf 8412580083304722071596) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197744825) (lf 8855473108646722584676) (lf 141300197744825) (lf 141300197744825)) (node (lf 1108016365720846502) (lf 1103503968992739416) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 954857684640038923))) (node (node (node (lf 1188963496369373188) (lf 1026943869403299936) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15503515811) (lf 8486529193584326639668) (lf 15503515811) (lf 15503515811)) (node (lf 5436465223) (lf 1130534358286712852) (lf 5436465223) (lf 5436465223)) (node (lf 2007221) (lf 8781415867995595816972) (lf 2007221) (lf 2007221))) (node (node (lf 11879456905) (lf 8043645190834743672856) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 8265006138411358617658) (lf 4228243495) (lf 4228243495)) (node (lf 1549304248956297240) (lf 134706147213344) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3260685) (lf 855768595756744730) (lf 3260685) (lf 3260685))) (node (node (lf 48929945346057) (lf 8412580074508629049372) (lf 48929945346057) (lf 48929945346057)) (node (lf 1098979476296204436) (lf 8486529206778466173004) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287299617) (lf 134703329247300) (lf 53332287299617) (lf 53332287299617)) (node (lf 3318163) (lf 111062083567658) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 9150566939844758159404) (lf 2214846487) (lf 2214846487)) (node (lf 1017928978064244931) (lf 1130507969201946632) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15906480301) (lf 7969660047360073564168) (lf 15906480301) (lf 15906480301)) (lf 98965107064884)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644104312) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 123157382692916) (lf 53330676293657) (lf 53330676293657)) (node (lf 15369674949) (lf 1130494775330652172) (lf 15369674949) (lf 15369674949)) (node (lf 1080995317645164718) (lf 5534689831825006821388) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112711552868493) (lf 136348502524010) (lf 112711552868493) (lf 112711552868493)) (node (lf 32438747504683) (lf 116561118134336) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107586579) (lf 1130525562327777302) (lf 6107586579) (lf 6107586579)) (node (lf 2056411) (lf 828744804740546580) (lf 2056411) (lf 2056411))) (node (node (lf 46731190542357) (lf 8486511163792654336024) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494649641645491191824) (lf 1035930175990972474) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1794139) (lf 134702523793446) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 122052099489824) (lf 3293467) (lf 3293467))) (node (node (lf 972878684850667656) (lf 1035913683316555804) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 102816351084699) (lf 9150621005030519259220) (lf 102816351084699) (lf 102816351084699)) (node (lf 1035953273856082082) (lf 1130534361105285182) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 918817895927611416) (lf 107764488208452) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 4630585349) (lf 1080969471201902603) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 864790091615698996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1769608) (lf 1130534357749841932) (lf 1769608) (lf 1769608)) (node (lf 140753663541424) (lf 8781316788803793485836) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 647179) (lf 8264916047727113371672) (lf 647179) (lf 647179)) (node (lf 1417261) (lf 125358553464916) (lf 1417261) (lf 1417261)) (node (lf 46734747664404) (lf 138002266538010) (lf 46734747664404) (lf 46734747664404)) (node (lf 7919747134) (lf 7231862348601457147924) (lf 7919747134) (lf 7919747134))) (node (node (lf 117108257235077) (lf 8264916049926136627228) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174817457) (lf 981890278997311552) (lf 16174817457) (lf 16174817457)) (node (lf 9224371956382669815962) (lf 138001058709546) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244331) (lf 855774096133701668) (lf 3244331) (lf 3244331))) (node (node (lf 102815008776339) (lf 116559775957036) (lf 102815008776339) (lf 102815008776339)) (node (lf 105565935583406) (lf 1117012562409242714) (lf 105565935583406) (lf 105565935583406)) (node (lf 65427989127239) (lf 138004682096710) (lf 65427989127239) (lf 65427989127239)) (node (lf 864776894657298443) (lf 1071961172301643838) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 13221798021) (lf 116557293109332) (lf 13221798021) (lf 13221798021)) (node (lf 12148056197) (lf 9150539922645040398388) (lf 12148056197) (lf 12148056197)) (node (lf 43985633050636) (lf 1130511268542185492) (lf 43985633050636) (lf 43985633050636)) (node (lf 2023635) (lf 909817294077853708) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 105563317338136) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693907620) (lf 126459138850916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135254830153938) (lf 134703328296992) (lf 135254830153938) (lf 135254830153938)) (node (lf 3318163) (lf 101165136347158) (lf 3318163) (lf 3318163))) (node (node (lf 1252017190694215686) (lf 116558702215196) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 29140480991253) (lf 8412670172889455689804) (lf 29140480991253) (lf 29140480991253)) (node (lf 12913153249393756454942) (lf 134703731834928) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227975) (lf 7231979452087373643814) (lf 3227975) (lf 3227975))) (node (node (lf 15944663597068) (lf 9150503889449974857772) (lf 15944663597068) (lf 15944663597068)) (node (lf 140750441922744) (lf 1080990361923174502) (lf 140750441922744) (lf 140750441922744)) (node (lf 66528037642341) (lf 1130534363252768862) (lf 66528037642341) (lf 66528037642341)) (lf 1116987274648551468))) (node (node (node (lf 1187977) (lf 123152416636939) (lf 1187977) (lf 1187977)) (node (lf 12416508069) (lf 1035926877456089140) (lf 12416508069) (lf 12416508069)) (node (lf 7449731143) (lf 1130493676490096662) (lf 7449731143) (lf 7449731143)) (node (lf 974951) (lf 855785093665898508) (lf 974951) (lf 974951))) (node (node (lf 1812111379) (lf 9150449835259330035736) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 9150503897146556252218) (lf 11879702695) (lf 11879702695)) (node (lf 16711885013) (lf 1130496975964553252) (lf 16711885013) (lf 16711885013)) (node (lf 3211535) (lf 101165405175834) (lf 3211535) (lf 3211535))) (node (node (lf 48930482233353) (lf 918820093004709916) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711622837) (lf 1117004865827848268) (lf 16711622837) (lf 16711622837)) (node (lf 53332220182560) (lf 16443179088) (lf 53332220182560) (lf 53332220182560)) (node (lf 3228009) (lf 855785096081817648) (lf 3228009) (lf 3228009))) (node (node (lf 4228112411) (lf 8855446056262632734764) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 134699301863432) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584211051) (lf 7969669054559328321544) (lf 7584211051) (lf 7584211051)) (lf 1116991672695062580)))) (node (node (node (node (lf 1597573) (lf 102261695397899) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972919787536) (lf 131953475846196) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840311429) (lf 1130500272888872972) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856913457) (lf 6124985642184786214924) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552966797) (lf 85772107743256) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831894059) (lf 126456722931776) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916691) (lf 1130534358420930582) (lf 14295916691) (lf 14295916691)) (node (lf 2056413) (lf 747678904554356756) (lf 2056413) (lf 2056413))) (node (node (lf 46732801187861) (lf 8486529178191163850776) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783085) (lf 9150666026733141884986) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107578394) (lf 134701315047462) (lf 6107578394) (lf 6107578394)) (node (lf 3277089) (lf 130849266532384) (lf 3277089) (lf 3277089))) (node (node (lf 50031738724379) (lf 1116978477548781596) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126002723126591642) (lf 8412724223781565628506) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 57181383442468) (lf 138001863278660) (lf 57181383442468) (lf 57181383442468)) (node (lf 1008889888475185176) (lf 118760813297752) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 2483200005) (lf 1008918473160097803) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275589) (lf 8043699249423435006004) (lf 55528894275589) (lf 55528894275589)) (node (lf 120410282221763) (lf 134700106776596) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 828747003226963980) (lf 974899) (lf 974899))) (node (node (lf 1187975) (lf 8855211858086892765208) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 136353669906516) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330671253) (lf 1130534358689366042) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018081) (lf 828753600833699860) (lf 17249018081) (lf 17249018081))) (node (node (lf 117110136348821) (lf 98966515908636) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 8486511185782886891584) (lf 1466419) (lf 1466419)) (node (lf 14832853149) (lf 138002266669098) (lf 14832853149) (lf 14832853149)) (node (lf 3244337) (lf 999889283538616356) (lf 3244337) (lf 3244337))) (node (node (lf 837756402579759250) (lf 126455380754476) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015844126878) (lf 8855464099248444571744) (lf 105015844126878) (lf 105015844126878)) (node (lf 4353927054535982596134) (lf 16443326568) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 1026906486007955484) (lf 8781650085962545086532) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 581639) (lf 1117009263874179083) (lf 581639) (lf 581639)) (node (lf 125906229502117) (lf 981883681927544884) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886822541) (lf 134700107169812) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056371) (lf 909818393589497868) (lf 2056371) (lf 2056371))) (node (node (lf 2214731785) (lf 123155503644696) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 15435907174) (lf 1433647) (lf 1433647)) (node (lf 135254830153878) (lf 16845979680) (lf 135254830153878) (lf 135254830153878)) (node (lf 3211529) (lf 747680008495218710) (lf 3211529) (lf 3211529))) (node (node (lf 10671546515) (lf 10469851164) (lf 10671546515) (lf 10671546515)) (node (lf 3557064724) (lf 8265123241897275113548) (lf 3557064724) (lf 3557064724)) (node (lf 15101321375) (lf 1103500667773452336) (lf 15101321375) (lf 15101321375)) (node (lf 3178833) (lf 1071967773129556006) (lf 3178833) (lf 3178833))) (node (node (lf 121506572230797) (lf 8486457131592242069548) (lf 121506572230797) (lf 121506572230797)) (node (lf 4765294659) (lf 1103463281693196296) (lf 4765294659) (lf 4765294659)) (node (lf 60480320978986) (lf 6124949611188743929864) (lf 60480320978986) (lf 60480320978986)) (lf 918833285130780679))) (node (node (node (lf 352267) (lf 1035953267681312868) (lf 352267) (lf 352267)) (node (lf 12416508041) (lf 1116991671688314932) (lf 12416508041) (lf 12416508041)) (node (lf 16040845519) (lf 1130500273559961622) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 7231979437793722482700) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 8043735262827291246616) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 8855392020763685584954) (lf 12819226795) (lf 12819226795)) (node (lf 15101272217) (lf 1130507971080994852) (lf 15101272217) (lf 15101272217)) (node (lf 3326223) (lf 104465953177632) (lf 3326223) (lf 3326223))) (node (node (lf 119307280507029) (lf 954848890023739420) (lf 119307280507029) (lf 119307280507029)) (node (lf 16711622809) (lf 8855419056655101018196) (lf 16711622809) (lf 16711622809)) (node (lf 140752589668572) (lf 16443179112) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309935) (lf 1071957878195994672) (lf 3309935) (lf 3309935))) (node (node (lf 6375858207) (lf 9150611975841031946284) (lf 6375858207) (lf 6375858207)) (node (lf 11953868503918561476612) (lf 137997836943368) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7449960551) (lf 972852292208558088) (lf 7449960551) (lf 7449960551)) (lf 14227767303))))))
set_option maxRecDepth 524288 in
private def p35468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43566928dab21ae11dc86a40ada0d6416c05690c8a1ab1cc436b875b085102b607480ad05ce1a6486c90d51a86349417f90dd84d2436e11082b4a1b3039405682e721aa331c86bc22704d1435607280b1015a1cc436b875b08523372868c0df1999432e14e8b18a193432466680e71ab9432682d90c720d63454178805d0d32432406681eb040632a403e80bd0df21b4c3968d650b6a09a41108227056a34d2864d06b1a2a416c86890cb219142b634c90aca1a716f421350d18d3201f403f8ca91a6a40ec17f90cf804e0ad2864d0c705e2017434c80bd0df21b4c39683bf05fe34d411390c8a19b0bfc15a50cb999a07b40f78ca920c631fa864c2690b6a3592863c4771aa94316310861f1b91430e50185ff140d430623b8daea17f01a40018150862f0c5c05e50bd810e0c4c375873d8f0a1cf2835d06b04ee42ee34d869907b60eda85cc7810e152d2e5a785ff169542de8018150862f1bf418b87438dae1d0a85ac007084d42ce173905700b6017c64650b180fa01fc6534bf981d203845fc50af8f061c22622c1c9039602840268c44a11f016c84750ab80b600d406f816b20a301a405e90510db941ae181906b00ca196c32990758b8a09ca38ac77d0e2941ae015830320d6416c34c8697076e0efc1e080cf03d6082c103844b1a7e324402d82ed00fe35646828cdf1b7a0ae4072847920ad41ae34c90aaa0b71a7434c906b20b6417c181907505ae42ae11882b4a10b1a64842505fa0be42aa856c2ff077d42ae8558d6920eb1a6483a83b6a157416c698906b056e1a7434c830905ae0bfc15a8027210e32fc03e90ab2116039467850ab8d320bfc15a8023208a11b482480d30416375a845c2e300ba1a648549056a0b7416c0f5908b20d60b346a5807f059e35a4170820b1bae41241038c9f00b633c407280bd0dea1b3439d82b706261a64854c3c1076d416e34c905b214f0c0c1df505b99e2422c83582cf1ad20b346a58d3100ba0b8403f82b70d32416c1db83c1209d41ee83d8728a14b07d40a850a18f061ca2845cc3720d6427c67880d900f61a748508d4b05b6429410582070406375c64f8cbf211605ac853508b80b6412482d908b017a0ba413a8d30a14b41ac84f82f90d324292853c2831801429683a83baa1471e1438850a1a0d6427c17c86990d2e0ad401590a10776033c2258dc2a14341ac83a909f8d3a1a6416c82dd05fe426a84ec2dd213708ac15a4feb889a1a5c22c8db71b4a373402f846f07be425c6eb847b0aca159c7f550998f061d4a84bc46f00be07e405e86f90da61d5c21250958f0a1bda835d06b1b05422e07c805b2115424e8288718a1231a6434b81c2a0d741846a5869920d6018406380c918020eec1e68cf1212235a2835c69920d635a4842c3cd076d41ae8308d4b20d60ae4687908519e20a14600909180b2039482d82e100fe41cc10582070406375c64f8cbf209205ac847c0f9211b02f4845c6f921131b4c3858152a10f080c81d5085a0d641846a586990186033418182f91a6235a415c82bb1a1e30dc02780a103920edc1e08cf1210a0a146005085a10a058c0b8816b18de327c07d8160a10b039482d805d04321c74841c6d30dc201c2840c70d0efa1cba83fc15100d241f6384907b8f061b7283cc21902461c6e38d90778f0a1c0a835d06120d6352a83ac3cd1b0541ae03f9065078241ac82f8699077e0b7c18182f91a6235a402e904fa09e3732839c699077d41c6387822704ce41be36b8730a0db16242ee506b8cba194c834c20b040e1382833c731017a1b5c37e50658d320eda831c6990d2e4162830c69905fe0ac282fccf120b707ac34c869703da07bc82d505d844e099a82dcc9f197e416608181c6a0af0c4c82ac0bd20a71cec828c7830de9413e07483130e761b3437a80bd08de36da826c1c9039607346378c3720970134050504988ea36da823c699018e03241df50458d32410e06080c3077d410633986b6a07f19dc35b503d84b2403281dc6990d2e071a1dcc6730d050ede1dc80cd076d40e633684110a8e130281bc66d09ee1a42346c6690a161a3281ac33507b540ce03b8432a063191428d502f8ce61ae2816c6690d7a1a3a815c6690d7a1a32814c22f0059409e24a851aa04b085c1e350238cda126427c8549026a130a810c215078d407e03c8436a03b19a4346433b8d320e6c1ce834f055d0c9e19d832701a5406e01380290b2d02562a58094a03308d418082ae812b02540f2449785fe0ab21f0c5190b3a167c31e83e1008616fc1118496a02f0bf41574497892a125c1ff80170e961e0c36550158cd6169c35584c0a02708b4115839ea0230e6c1cf822b201f0bfc157500d8cde0dc41b3500b81f6050a1cfc699073d402606080c50ac9401e0a990058eb2400e3be870ca0030d241b34fff819600b2117c22d045e199a7fec47b08953fee33d868c9ff318bc31c82fb1fef11fc06946958d821a527fac54f0ae93fce07d81449fe3150c2354fef8a221a527f6c6690d293fae21284891fd31d4c7f3c7830ebd137e17d861689b3137c32b84d89fcb1a6c34f85829fc719bc12c85ae849f098c127802c9fc313ac3424fdf8a961ab27eec30105613f6e11882ac9fb3197432785ef1faf150c3564fd5821607027e9c49d093e00b27e8c6850c7e0d627e7c23105fa09ca7e6c3110581) (ReplayFast.packedGroup 6 0x443e34d869d2165443634b80d12217112c6c451078d2e1a640e282b5013e03442238d88a1eb43d482a50ff9b2e43d63108d8ca1930ad469c50b78d362d241ec8c2696930f0434c8b49151d364e1a0838e984f1a646134cab97c60e2c34d83d90d322a3c5f18b49195d309e5a48af097c70e2c86490b719510e2e01f838b219200fc1c587038d320edc1e68caa87170e2c3818be316930e9c55047038e060c246c983c50cb6192c140869d0b52309c13d865313a22d141968b4f0ba2172c5a44c2786520dec19b8a0713fa175c50447038e062f8e19489c08e072a841c583a71ad900fe01f838b8d322a3a1c2cd6d04ee09ec67f82b91a9d071634c81c4852f080c1df41c585660ac401380cd207500fe01f83a3038a0e3c1a083a7052e43d45504347806e01b20e2c38507460e9c0e28239052e2a841ac90f4852f1a6c1eb8aa0838b197c0e2900d15410716325865b0d3a28741ac823d0b522b6201fc38b071a0d1c1a082970e0600fc8648be319560a1c1428ca90572328a01fc2b7195e2fbc8318c8721fe309c8838c5319aa05948318c8719aa07bc8838c5300b60544384870d0f061df4380872f038a417401f8d1b04f233fa87fc2bd057633fc1418d4e8e0743fc6578cd520c6321c06f816b0e05418e10090628e07442402c82b700d21b7436f87830f0a1ca4381905d1a36071461382bd057633fc13a8d4e838b1a5c34c910718a6048c0e481c3038a030400d80a0a20f1a5c34c9106a2131a5c34c80310066309c629910781fa076c0e250ff80b201fc34c90fb219243fc1dd81eb040e082c6388cbb1942037c0b581510e1a1df437d80bd08ea44162388daaa1ff32ac87ac3711439432687d8699040643d486483baa1f70c1c87cc2f901594326101869921920c8c1df50c9840643241839072a1eb080c34c8309015a43c618383bea1bf0d041c550cb8cb6194c862c5cb0c31430e17082e31a2142ee23f8564a16f0c2434d869d015a0c1c83980cf216718e430a504b81d6437a6d9c0c1209530f66d98c3d180a072c6054c3d83a2073461e4db3988232840e78c0e9a77018c10381608c0b42dc02e86fb0e5e02f4302826c9a5b1e043964d0d82ce05425fcc71d17af1e043704a0180ba4412447c16b04311b4e23b8d208d9b016c88540ad8d320edc366906b1a46416c86480ad17ae344403f8d2108ee194c32d85cf21f631e4369869d0d361a641e08cc703de42cc3188d2d053a187c2d98b188d9b42ec36980ad20b64324835869d0d36196c32990f90d9a0a1431885c7111e32445fa8dc10c3e16d4494816b19bd223e14282390d3243fc4478a0104a2431458c8a7917cf0d041ac488fa1fe2f5c5fc82e7111e187c86c829d1a91223e44790cb0c022f9c63d910d19911b3636990c920d6416c34e869b0cb6194c31885c70d9a34146868bd70c3e16d416b8cf721962802366c65b0c961a742d4828d0d9a2f5c16b8d3b0c3e17d46a482b9140134ee86182b9057e34f460d8d490b7a03ac0228bcf014a166c22c8d3a97af1a6434b90f08d9b088c02e82e7220637045eb82690c3e1ca4366873b21ea0c525ebc2b70572418469f46d3815a1a6434b86d317ae32448788c7a97af1b4c05690c920d6416c34c869717ae36cc68890f185fe0ad4015844b2117033c1df4db38d2e016c1738db301a20bfc2258d3d199200a41ee84770b7a03940f7908708561d5c85890f09b671a6432e865319db0efc10584e097af1a6469f8d2305fe0ac415a82b7004e337c84380e503de32dc1df807d0416422c23c8dbc8da701fc05690c920d6416c34e869b0cb6194c31885c717ae44248838ced03de039436984771b652f5e696861f1a4216cc5eb4b4b969217e45a550f98d320de41db4ced8d3a1a6c32d86530c62171c8838cec8da701741738699017a1bd437c86cd0da61cec39690f921ad443602e81ef017a1be4369872d0dea1b3436e816b00d200146a485b504d1442e05e86f90da61c2c0ac51098d3a1a6c32d86530c62171c64d91078c3e16d45eb5105806601a2881cd23220316f46d340ad815a440488146eb8f0a1baa82ad0550629440e835905b1a4216cc6965101815a416c87fc5bd0b6a36ca87ecca50b6a32f287dc0e91a4943e61db83c10bf20c6287bc04f014143d60748dbaa1971a648658bd6a1e717dc86150ed8dea1e0c37450eb80a2029286fc0450141436634c85f7162d280e34c869717622c640cf8998940328042fb8a02815b41ac10390632192416c05690d917f2437a7f2c4771b4d1b6e3ae80bd0db61bfa36bc7290e621b3436b86dd0eb63f9286cd06b21d64364329865b0b9e081c831905b21da4322878c6d321df1be405e50ed8d3a1a6c31a90e8a1d7081c85650e997f20b9c34c86972162329c69e8d4317ce11dc3108bb11632068485ac0bd0dea1be436686d30dba1d5c7f2d0b500d902b683590d90ca6196c2e7820720c6416c86482e70d3a1a6c34c8697015a437c31a90c5111e2f5c5d88b190c023f9421690e305fe329c69e8d3b03420f7c873c0bd084e1be4872c7810ead438e10390729fcb081c34c86970cba194c1df8fe501a2159426b50e18e621dbc3ad50dfa1b2194c32d85cf0d3a1a6c31a90d4a1b3017402f8d20a1ab01fc17386990d2e4354239862117ae2ec458c829d062a1cec36686f50e5202f486b81a11949)) (q (ReplayFast.packedGroup 6 0x1b237ed15b197e01f40f58059209202f437b87850e6a1c440608387044e0a8415b904d034a004c6db90971b9911e667190c308f234a4860915b197601f40f580cf00b21a5c05e86f90f021d5c6de844b1b5e0f74869447999c609ac1038c0b0dfa2d2c85f8479040e1acc679447988f207ac02c807d017a1bd43c1873b040e419c35980cd0d3234e46a782b1056e17e418a4b4b84d6081c8ad86b3195d1bf634d826b040e302c1ec847922b607ac03f86fd194a32bc6508ca9044e0f0c5a54c0b88f2338c8ad81eb019e016434b86fd181642c465b80bd08961be487e8cb307ba1e043ab84269817456c0f580cd00b244d4605807b0062326e05e8c798dea1e0c36e806c8dfb338c37e4c718b7a435a37ec0cf0d2e09ac103847903d6016403e80bd0dfa112c1ee86f90f021d5c6388cc721a63372638c26b0d2e033c103847903d6016403e80bd0dfa111c22686f50f061d7c3598d8d0ada122237ec6b31b1109ae861826b22b607ac066805918e231e464b807d20ca426c37e8c7b2292327c1788c9b20ce038406b914118fd4526135915b18e2430c64b80cf0d32033437e8c7b18f20ac484d906500fa07ac02c86190c2a16c48a4906705c60cb463f5067a0ce09a237ec26b2186325c84d8c7920ca456c638807d03d6033c066805905d2458464f86190b6209a4398876f0dfa454a8b0c26b18f20ba48618c97213632448ad8c7100fa07ac06780590d2e112c64683dd0b7a109c3ab87810df2454e05e914981be31d2861c26b041231e41058c8718ea194c06780cd0cb6430c8628c9ea18741948ad8c7100fa0bbc06f81eb00b2430c398876f0dfa02f486dc473219311dc6d550c385de09a464dc5b51935419606686990442089c15a8c7a8e1f11dc66e426b84d6430c864870ea0c30adc158470f8e1e09ac66a4b4b85e2016407080bd0dea1be43c187810e761cb418c82690c3617d42d88b4a8e1f0334135870f2186033c83290db05c60ba41788ccd199233c483083310c29436e06780cd00b21a6466883cd199a03848a48cf10c3218542d8861b06321cfc3c0872d04d2435c86d51498be602b2387c26b22b632848a483c12186419467980f903d601648a9870f04cd454e06780cd0d320b8c17482f11a9e34e46cb82b1065a1852387c7310ede1c3c0ac5149a18609ac864d15b19420bbc864512b856e0a82864c0f903d601640ac870d0efa1cbc8a450c384d6331a85fc6b31a351c2602c870900e101a602c8068a1130bbc8a3507f97ae1cfa68ed15b195e03e40b580df03d6016483f47098dba1e0c384815299e7033434c8221044e4322651c0df183f016403846d3a1121c4a135c16b01be456c0f580591a3a09ac652807d22421c2438687830efa1b7437d86d3017a307c6798069806a01a260fc0df01820164034802f0062305c87b80a11a2a0b3486146d3819e033432d86530da64314698426b82d6037c8ad81eb22d2307c654826b194644ac8b08ca684d705ac06f915b03d6033c06680590446451c85f82f10ede32fc398826a983f07ac8b4915302d6037c02c91210e121e0c36e9163183e00c4034516982d6037c1719146a2c701640b581eb22421c343be872f0e121e0c36e80df019e03348b1914700d20bc4002803522ca09ae13591678b6218628b2cd4b2256343a8b1c16b03d6037c8b0c2e9228d457e30c8d689a3b347434f915b03ca454e02c816b03d6454c89087090f061b74386877d0e5e05ac06f81eb019e033402c914700d20b8c17482f1000a00d467d826b226a16c430c8d4aa2a705ac06f915b03d603348a382e305d232a489a8ca69a3b1a7c8ad81e502d6037c0f580cf00b21a5c65291210e121e0c36e8d23088e11648a98d1ca2bb0bac1708d4ea2b708148acd06322af194c32e84e099c7037c0718ce2a2ab01648a9c03700d545461798d4aa29f0f74213514d87ba10926c1cd0f04ee360a8a5c56d091d4526066869920ba099c86dd0db1991451e02c90bf0ede1cc41338011000a41fa85fc0590dca1c3c85f514588f241228a1c6970d320e9c5435093817a424c10f5141a26a302284dc4751919425600b80bd212a1b3a39cc76f0e7133ee34c8cfb213634d289fc2fb0c3144f689e8cbea25708ac895513d870e352a89dc44b1ab11d3e3c0874ea27308ac16c513781f634ea3aec7490eb944d634c82cb056143b687680bca26702f42478fe70de944c617d862ea25f34d41c38d4ea25b1024127512b8d320b2415951298cb6194c2e55127870e0692892c05901ae021c035912397ae1bb2890c0f902a1447e1c382a0a23b0be41dd511b80fe0a8288cc3a70789445e17a82b4a22b1a64883511380b2037c0f7821902a242e438e511189c615f2886c7650e921bca378c7390ede1bc287bc0ed059e43da883c23105fa0ad2455c8ab022a04644bf48ab920e047c45550f58be6173a85bc49509d212d2655c6fd01792f8e6579063190d0e2e27f857c83870d041ad403f8d2e1a6401f838b17c632ac83190b71a9e321c02d8cd503de070c06680cf040a364487a8d39056a00ac88550f581ca01fc17090f51b2e185430d905508ea361a87ac47921e9070e83190b7190e33540f7805b1a9e1a7c34b8699038e070c013802901fa07a48838d39221a44446cb90f508da442a87ac2e100fe039487a51118ca61974887847f09c1) (q (ReplayFast.packedGroup 6 0x304e8278c1298af30ec105820918ad30a60e48cdd0396073462d8c2b21ee36cc6148d0298af07240bf81a322b609ac88a90b103d633746468d3d1b0e07341758c2b21ee42ac6814c3b987631260d1915b041a3116842817f1ae530ee0bf8c3d1875310602c8c9a987b44146d74c3b84d644540bf8d3d040e361c175915b216207ac02c80bd0dea1e0c3af83851b5e361c604c6b31b6d0e160bf80cf019a185430d8daf19ba452c6d5417f82fe30241058384981330248ab4c139a720bb46cb4c0982fe081c1c2cd8922b609ac88a90b11afa07ac02c817f070a365c69c82ed017a033c34b864b8896360c1f28d8482ff09ac1c2915b222a42c46be81eb00b2413c05e817f22b6033c34b90b50896360c1f28cb082ff456c1359115216235f40f58059070a413c05e86f90f021c2c0bf8ca11a9505fe0bf915b04d644548588d7d03d601641c2904f017a1bdc3c287350e220e1c32581a4833b1134223417fa2b609ac88a90b11afa07ac02c8385209e02f437b87850e6a1c4406081c902fe067461e8c09070e43040d5801101ee0a8462b82b7181f01440504c099992072c624419d82fe456c1359115216235f40f58059070a413c05e86f70f0a1cd4388819d070e06ac325c01105420adc609419d8392456c1359115216235f40f58059070a413c05e86f50f061d7c36e81a30182350c66481cd183643dc02680a319ee113401a8489042601aa0bfc26b222a456c8588385209e35f40f58059017a1bdc3c28735033e068c37c8781188a192c0ce81c90e1605fc1048c09181e31d46868c40981f072c0a98c3a9813456c1359115216207ac6048153181e33246338cc2981331ec6048c7718cf36cc614c2252255054e02c816b02a5192e0e68cc91986089415e82a082ff068c1c28d7d22b609ac88a90b103d6016482780bd033e31140e486f70f0a1cd41d180cf018e1a7c32586970d3a19741068cd90396073463380fb185205fc86190c70982102c225802d08ce08846d982b7054234fa863c0fb0c96197c0a2814b02fa0d9a633cc6f0d66319a0bfc1a304d6192c32f80fb02fe30a40a1827b06cd430e06780c10d2e111c0518c2c985309ac88a8385209e35f48ad90b103d6015402690c1185133661359115070a413c6be915b216207ac06786972182337c66c83e50895311613a826a9827456c1359115216235f40f58059070a413c05e86f70f0a1c4437a87830dba068c060827500da000c0188035034a330c6228c12a183016480350b5a2b632da650ccc922b6329c0f580590d663282827c2eb22a1401e05e8d838dea1e0c36e8059068d35f61c28d6588ee11bc6e64385819e019c34b838508de36ec68ec44b19070f942194385870a033c06686190b62456c135911500b2320c21490b103d61d5c3c086f9017a33361758cc89907016406781eb04d644548ad90b1019a18642d883851906321c3ab87590f021df437c870d017a0bac6538ca19a8a082463d816b2241321e02c84289907016406781eb04d644548ad90b1019a18642d8838518fe185430d914b1a860bac3874c7f8d2e1d8c3b287810e921d5c37f8427017a0f741758b49889634fa381c56d22650e160d1915b070a1c0c6574385870a33540d1908519a10e1606780cd0c3216c40f58059070a15341058c8702d603e45a49007084d2d260038d1c870b068c1c28d91167342146be4385819e033430a861b0c3216c40f58059070a081c5a480f916710e1606786971b1a15b424787630f021d5c1c284269693068c8ad820d210a320a59cc05902d62d220d1c26b22b607ac06780cd00b2068c6548b391a9e081c105906b199a31fc6b0861902d603e42d88d5508ea2d260a9900508512ce60d180cf019a1a6c34e8b39218e42cc6b44b39834635548ad826b222a42c40d18d3505d607ac02c80bd0df21e043ab80cf0d2e359459c842707ba44ea59cc0cf019a16c42d9915e8347033c066869b0d3a42cc0d1470f80b242d22fdc6db0851068e0d1826b20d6335459c826b222a41ac82481a322b642c40f580590d361a64678870f017a1be46508cc907b21e041c385fb15e12ce60d18cf100b2456c13581a320d644548248cd5216207ac5a4870f017a1be43c085fb8eae1c3c06780590d2e17fc66f844b229e33721c2c3dd2215068e13580cf019a414c30a906b03460e141e190fe870b414c13580cf019a1854835869b07b2068c1c291152092456c85881eb00b2413c8ad826b222a42c40f580590bf6415a1c2c0cf019a185487f8311184e033c066861504d644542fb8d4b0572360a0d1c69b04d6033c06690530c2a41ac1ec911522b61a5c34c90c1070a2ce45798b4f053a352c6538d390d66068c0cf8d45041231ec0b59112870b44541e183851a7143061359115019e0334829861520d6412434d83d922b607ac02c90c121621a6418b8af3169e180489e8d96a1830f0c6cb90db22b609ac88a90b103d6016482a50bf9fca370a643cd910412321a84dc6f501794196002806ca0a71a6c826c69d0c7141268ae82e51a7133ce113906684d7033c06690cb04d5302e829831888f30e1c581426b84d6081c23c86fd8dfa0bc41798d1a8dfb34c41778d9688f3338c13582072186456c0f580cd00b21a6423c8d31197e33c46cb8dd7209201f405e86f50f061b7437e8d4b056a08ac5a5cd0f006a) (ReplayFast.packedGroup 6 0x305c5018c8705da016405e86f90f021d5c37a87830ebe0bdc61b4a0383f201f45a582f71a1e1acc5014b4b9a920bac359914500b202f437a87830dba01946db870f0b6209cc1148b4a982f30f45a48c1718e235cc07080e31b1a0be46ae4d73969230f460b8c710d2e034422583dd05be45140fc807d00b202f437c87810eae43e45a48c8700b2361c8698d1a98e31a5c068844b07ba0b7c8a281f900fa016463880bd1a93038c681c6b31b9931c635986f90f021d5c8a28059084a36da60bcce3091a2d2460b8d031a92451403e81f9190e0bb402c80bd0df21e043968c71015a346a6a4c0ad1b0d340e5a4914500fa07e42468c17190e0bb402c80bd0df21e043ab86f50f061d7c61e8c37986e05fc34c86e9188b361c1dd83cd1ae530de0bf8699077e363260bcb49187a12340fc807d0d66305a615c3e501da11aa60bca0301c63732501c2eb228a016405e86f50df21e0c3c0875f0eae36dc8a28dcd0dd3016434b854f084a12241ee844d089112360bf8699186e123488a90a71a7112365a48c37190e45140fc807d188a123416f82ff05ea361c68d8d4f0b7a0384387448d988a2d2461b8c87187a05fc34c8cf7091a1bf417382f1077634541e68d18891b1a5c34c82b50056112422682b1056e194c32d85cf228a07e403e80590d361a7405e86f50f061ba43af8c2b182e44d404f86350a9e340c501848d1a4a16f46d54d038bee17e486c819f132d321e82d8d96988b30dc69c8c291692352c68882f11a7a30f434b80d108960f746224c37986e034416f8c8705ea340c687c0e121a1340e5a48697187a112c1f2914503f201f402c80bd0dea1e0c36e86b3068f01641a38da4990f30f434b8c3701a2112c1ee82df1a7a31166228d42986f2d2467b8c37222a34f488a914500fa07e402c904f017a1be43c087571a96321c2d98d4899ef038406b80e31a86357489a8c30986f2d241d186fd187a45140fc807d00b202f437a87830dd21acc61b4c2b8062022a60bcc17185633ce2de870e986f01f40bf86970d32352c15882b5056e00ac11584491a1e11347f58035011630da64dc5b31b8130f65a48c3d18ce43ec6c44c3d9692370c0bf86990d6630f2633c6b31b852d2634b8b4918ce11f4223844b1b5e11341ee83e51b4200dc64d8dc499432f5c39b4c9b80fa0164071846f19420b7c1838d9103ee326a650c46f01c6185430c861b0b62122c7f4842698cf2d246de442780b2109a614c17f20e52d265a4830705be034434b8c291b0e36246c6844b07ba3112614cb49060a0bec16f80d103f201f402c86971852319c223844b089a0f741f28ca10b62183c30d8cf31aba36ac6cf80e108ea401a679c1f900fa0164071847119b302f437a87830ebe122a650c1f900fa32846ae8dab01c211d43874ca183f201f402c80e308e231146798d2098cf01646dd8d2301c611c411380bd0df21e043968266969305fc34f86970d3a32846338ca10c2a2d240bf86991b120eec8299047064d32865a486530cba11f465084e0969305fc34f86970d3a2d2423e8c67888e112c0128cf6969330a41758d8303f22d2403e8059192236ec07c80e308e202f437a86f70df21e0c3c287810dba1d7c38887350eae06946c28dbb01c603146818cd9054130a60fc807d0d2e319c614847d004a112a6c1c063169205fc34f86970d3a30a41758d8308fa111c2258cf781a60f9467b846a9b0707e403e80591b76038c23880bd0df21e043ab8d831b0b18642d88da708e2321a6c1c07d1b76038c0fc805908e202f437c87810eae1bdc3c287350e221bd43c1875f0dba03146d38d03054233640d28d7d80261092681c05920c933660e4869f0d3a0adc66c80a1014e01442304cd99b7611c461680850a9e1222614c1f900fa319c63c8c291a79319e6dd84710da52d265a48c67060e33646c84c6782fe1a6466c83bf1b2130f61df8d8896932d2403e869718ce11f422583dd1a060b7c1838d8d187a361a681c69d18ce1a5c23e84470d3e112c1f2846b004a05fc0698cf781da443a633cb4902fe1a648788d8896931a5c34c838718ce008c01280c901960ad45a44cd9870e351463c8dbc999303b431c4ca19b120c1c8714c67870e319c69e8da718f31a6418082b500561a5c23e844a98cf0e1c0d08c2988ea01f40bf869f0d2e1a7434c86d308fa111c225802b07ba0f942358c29188a350c62bc3010569311603e8c3d81c6425a614c69905be0b9406982b501da34d2369c0590d32337c69f80df222a0c0415a8d2304560bbc6828385817a00d463c41a3a22a350a0bfcce322b605fc0d18cb284d70e1c0d541a384d605fc0d1820b1986082488a8d3d0da6361c1c38c66834709ac88a8c29070a05fc661905b05da068c61dd0851a6d30a61c2826b034605fc61e8c3b22b6445485881eb00b202f462286f70f0a1cd438890b103d630a40d48c57070e361a614cc571b0e0e1c6144c579a7231266a286b31a950e16135817f187a456c88a90b103d601641c28c490eca081c3a48cc30dff1bfc05e4c3b9876315c369c209041605fc8ad826b222a42c40f5805919ba323465080f902d61b4a661ccc305d6361a661d1151a7932866468d3d1b0e03e48934c57987608240cf8c570176319a63bcdb708e636aa633c17f0346456c13591152162016466e8c8d1a7a05ac61490830e6d)))) (q (q (ReplayFast.packedGroup 6 0x11fc23d8da700fa07dc02c80bd0df21e043ab86f70f0a1c440d08c09070e35f40d54c0980fa07dc02c80bd19e63582369c6d31812361a6d9c4711b5d30266d986d3167230226eac059017a1bd43c186dd00da00148334dc18666034a6d9c6d31b0e1b4c6788c089b3f01440514c09981236ba678c47d1b4d1b4e03e805908de1b4c59c86fd1b3e36440fc8cf09b3f1b4c59c86fd08de01f402c81f719e302f437c87810eae331a23cc69b0d3e15fc0d086970d32375c6788d610ada11e2663c42508520f7458c91031b851b4e237807d00b21b4c6c88d1b03f2331c64386fd0b7a17ea663c47d1b111b4e237807d00b207dc36986fd090202f437c87810eae1bdc3c287110dea1e0c3af86dd03ee11bc0d0807d00b21a5c212842907ba001c009844900d606ac0d3844d070e12246b082130b7a331a369c47d03ee11bc03e80591b3602f417586d29b37016437b86f90f0a1e043888757084a36160fb81a100fa004c0d583870da5068667181a098530c1c6144d7385f20efa6b2c3072165352634d869d1ac931de1ee8b191b7531c605e86f50df21e0c3c086dd0eae36142124c17860a305a622c46f00b2305c16f8307060234e468d8227188a10941ee8b191b1131163a9875b0f061dbc3af8731091e09a430d85b10c1d123634c81ed077e33520d0c1a1091a1a5c0bf85650d3e1a6c61dc4fb0b05305e23786150c32186c110c5b104410a9623b8059054a0f7458c910308512c6634b844a854b11dc6b9422188523fa424741a1854a123423f81a11b0e02b40bf80d10d320a9462281a1854a123423f81a11b1a02b40bf80d10d320a940d08d8d07760f346bc41a1854a123423f847b044206848358d888343123423f869b0d3a088431a82a5190e068423d819b0cb6194c2e780591ab2440c86a4221854a123423d8d89210a35d20d0c48d08fe0a9411081a1222a41ac69c41a1891a11fc34d869d044218d41528c8708f611b4068819b0cb6194c34c85cf0dc20ac415b873303421d342de8c711a291d3634c90d916311cce374807d00b2356431090548dd30b9c1788d148dc301640338d351a2216f48744221854a088488a8c3b1a710886152848d08fe321c23d80d102fe196c32985cf04421a6469f91031b120ac486c83bb06622c62110c1a1054a123423f8c8708f611b469f8d2305e20882152cce30549124603282f701a50bce6188c171a850a96246817f0d2e0bcc17583870dd211ec2b28d491b3e0a946d08dab07c31a6c34e84731aca36da152c697091a11ec22583e51b3605fc2b2856707ba111c226854d00fa348463b85f31b56089c01b805900da1b7436f86e10f061e143c087290e661d343b18269054a1004248858b0ba20f826cfcd490d2e12340bf86e908f61594179869b0d3a11dc2378dcd1b3e0c146d090b29b3f1a5c23d844b07ca0f74014802500fa05fc02c8d251b3e089c01b806d0dba1e0c365801701ee03e46308c9502c205f46bc4da18d2e112c1f28025088e1a7417b80d301da3fc26a4c6e90d2e123423d844b02fe1594223844d07ba0bcc175807d03ee016405e86f50f061d7c37c87810eae35cc2b384891b551ba66a486e880e301c46cbcbf9043d1ba63748da699370bdc6d586150c36123a374c2f305d61ba403e81f700b202f437c87810eae1bd43c186dd1b2e326c2134d9780b23616003806c9407013c05446e9891a1a6c34e86e91406370c23f8d65860a42ca501c2f305d601f40fb8059017a1be43c0872d1a46435c2dc8dc08dd30bcc175807d03ee016405e86f50f061d7c246817f0d2e1ba417b8dc308fe18542b2861b1b76159c24746e9891a196c3298dc308fe280a179c1f7091a01f417986e9186e31e46b28c76986f34f42378d428dd31a5c23d844b07ca0f7401583a300b21a6461b911518f20ad437e82f5017a1bd437c87830f021b743ab83471ae61ba46904c378d2e05fc23d85650ace112c1ee8447089a34f46b987530f061d7c2448d4285e730dc7f282f31b07445469f42f3986e0bcc0fb8d3f0442360c0fb807d1a420bcc02c80bd0dd31be43c0872d0dea1e0c39d82f300b21a646aa86e905e60c543108daa9b070bcc03e81f700b202f437c87810e5a1d5c691910304d2005421542218d320bd415a82211b4e01f46918cf780b233da61bcc371b8535ce02c84249ac31be43c0872d1a96445469883a30dfa01648b2822304cd30de61b8d499b4e11bc6dd4ce985ca0bbc68a4c3783ee01f43694b4b8d361a7418090b29693016434c8d211a7a0c0486e4b398cb6194c501c2fb218912365a4848d169636bc5018c37187a364459c81ed19d12ce66eb8b3905da11dc03e8059044e33de2de9066987b30dc03e81f7070e30f2638c69b0d3a1a6431086350bfe2c6a61ecdd71b5e11dc1768059017a1bd43c186f90f021d5c37b87850e6a1d7c6e28c3d084e16cc6ea4c3d85da1a5c1ee801508920a9422685f70915280e5a4848d1bae36bc23b807d1a8a445469482f10b7a31c45018d9103ee30f2638c48d1a8a038467b82f51ac130f63878dae986f038c6e24c1785ea44d25a5c48d1b792ce66948b3920d5280e0bf90ac8dd30adc159822104cd1236671848d169230f460b8a03190e0bb48a281f900fa016405e86f50df21e0c3c0875f0eae2d2c8358d870dd236325a5cb49228a01f40fc848d187a) (ReplayFast.packedGroup 6 0x1e1438886f50f061b74581819d054a0d1c30a830107090d1e0d0807d00b2034423f8d371a42361c17780bd0dea1be43c187810e761cb41a385b10c22186c8a18318868f348402c90d716910a961358d54833b09ac0d086970cb6194c34d869d054a18d40ce906b20be173c1d686e11a2a16f4110c5f7175d0676135869b0d3a0a9431a8347034205fc02c86970e664454240819d03ee34dc64385650c420eb42b38220833b0a94399911518260684135869b0d3a18d4240834700fa016434b80bd0dea1e0c3af874d190e1884245819d1b111d361528733222a304c03e8059017a1bdc3c287110dea1e0c3af86dd034209ac34d869d0c6a12041a3817f0e9a2c0e1c3864a8e9b1a5c6a58621091e1acc2b385651a891cce135869b0d3a0a9431a8347034201f402c865b0ca61bf42e786e9017a07dc64383ad1a9d1ba637c87810eae33ca1d6c6210dc10a961a3826b0d361a746b2826b068e35240bf8697054a07dc69b85650ace3112152c26b00fa0164152915d18e10a9613582a5075a33a41718d1a875b0d1c03e8059017a0e1463c830122ce33421c2c07d00b202f437c87810e5a1bd43c186dd1a2201b40028266854b09ac6a78d3518f20a921a3c26b068e0e1483583ad03ee3f9469b43ad834209ac1a39115070a41ac34d869d0c6a1204609807d00b21a5c05e86f50dee1be43c187850f021b743888757075a192c1c38c870c422ed42ff84288c97068403e80591af9120634b8699225e35a458484798bee2c2a1d6cd391a961acc6a2847b1a7d0e16068817f0d3211fc32580d102fe1a641df847d04d601f402c848108fa0d1c88a83ac868f09ac0d0865b0ca61a6c34e83850c6a173c1a381f7190e1b8431084791a9d1b8634b8bb50bfe2ec21a3c26b070a02b413583850dc20d1c14a86530cb6173c34d869d0c6a1ccc3748d291a3634c423d838722061d32399c29504d61b843748d1b0d6634c2374c07d00b202f437b87850e221bd43c186dd0342066c6ea806d0b7a000c643913d03551b8637e86e920bd0d1e34e826b01a21a640cd83850dc20ac415a822b05ba0adc015807d00b202f437a87830dba1d7c58183470e66370a1a3c6970892113422c848b0c420d1a370c6530cb6173c34d869d0c6a1b846a54b039a2a33ec6b4822319ed0e16068817f0d3211fc1c2864b877e34da1c2c4790709123603686dd0f061d4c212447982fe0344839438588fa0344135807d00b21a642468479056a08ac1528d1b1a9e33fc1718384854b09ac03e805919d20a92246c47d04d601f402c8481a2ba02f46cd8d8888f311f41d6c26b00fa016469a8d3905ca0a966cd80bc84d705fc152826b075a36ac1d6846d08ea1a5c6e28dbb1b4215921d6c46d0d2e11bc3258db284d70a9417b817f08f209ac1d68daa84d70a9417b817f0d320efc1d682a505ee445403e80590902123460980bd1b1a09ac03e82a5222a0bdc1d684811a06123602c86191a8616c46c68c7705d6439a1d6c2a505ee05fc1d6847983ee12321d6c3ad054a05fc17b9072875b358415283ad08f205fc34b8daf0c9715946d08da688f301f402c82a5075a330c05e86f50f061d7c32584791b0d192e6b082a5193615b466e43ad9ac20a9488a807d02fe016434b83ad0c96304c05e826b1b2215946d08d8884d71be43c087570dee1e1438882a5222a068403e817f00b21a5c58185651b4210946c1801304d52c0e6a28c3d1b79192e152864b02fe016434b85650ace305a325c0670d2e34746de43ad9ac20a9488a807d00b21a5c1d68c13017a11e43258d8888f315343598478875b358415282f7222a068403e80590c2a186c5818cd50a9a0eb43814b03854a0bdc6b086190b62185430d911500fa0164033869718fe2c0c05e8d1d19a131fe63f914a9ac30a9417b817f0d320efc2404ccd83ee361a240c2a5090207dc6b04481854a44546668c13090235b47f28d909adb0a9488a8ccd182601f402c80bd0dee1e1438886f50f061b7424081a11ada0e1c6bec1ab000601b26b6d1151a8a11ec6c14481999a0a942408d6184f635b2240c07d00b202f437b87850e221bd43c186dd0a9a12040d086971ac20e1c86081a903561acc6d281c901e6000c07b83e500d631bc224816300aa10440a24d618d663582666c47f08fa34dc6668da69a6f07dc0fc8d90999b01f402c8d7d017a333469b82eb1ad934de1529115199a34da1d6c69f0d3615b42bf83ac9afb333423e8d9b1ad9333613d82a49607333466a43ad8d2e1a645818ba3053e0eb469c4cd18df21e043ab86f70f0a1c442138d851b110a960bf86991ae60a92663c17f05f21a641dd83cd19a11b4e174905c854b1b4c6c686d303421a5c152846d167237343008ac6854b35f43698dc903ee01f402c8b390dfa02f437c87810eae331c1528daa998f01646638db69b9311ec6dd4d7d8da635f459c8dc89afb1b4c6be8dc99a0637126bec6d308fa36ea604c5b91b911b4e6be8c091a361b4c0d0817f0d2e3f942b28b390ace321c6c386970cb6194c67985bd0b9e1d4c5d787830bee1d7c2474fe588f63622604cc091afb11b42378473167236da604c6d318122ce437e8d7c9baf0bd40694d7d8d2e05fc59c807d03ee016405e86f90f021d5c67986f50f061d7c2b28567091211342238da699e701646634c098da611fc23d86fd1a46)) (q (ReplayFast.packedGroup 6 0x3941d68c671b7a09b423682a0875b356466f83c31b861a6c1ec869d0d3234fc1c38af10bee18d457943478b362f3a150c05d0d32034415882b720ad09a602e826883530a8434c830105620adc0bf8ce903ee01f46918d5919be01741e180e50352415a150c2a1019e033430a869b02fe4132150c17f1a7e0e1c6ac869f0d2e1a6c1ec8cdf07860a841a343858cee1ad21a3c6970d322bb434f869b1b7a153c57782f389f615f2152c6fb01790a8623f826d98761592110d0ed0115068e19280d2834302bc5fa419d81de034a0bfc0af17ea0a1c6ba41558efa1c1a057c0af21f61a640bf83bf015f06740bf80590d2e1a640aa80af195e353c5f19063038e343c013802901e603f46c4844b08920344236847d08f611340d182b51826321c6c8807f03fa0bcc05e40af82aa067402c869704420a9488a826d070a0d1c05780b9034211ec58c844705420f742269063195232cc65f842519721d4c7f38480868f1a5c0ce817f0ca61a6432e8347075a32ca1a3c69702fe194c34c865d08f20d1c1f042f380b21bd437c87830f021d7c385848105e63252240c62109150f860ce805907c111e60ce805920c60f8665490b1197e038423b80bd0df21e043ab8481229a2c621c2c47d1a910a96110819d00b20a9405780b9034211ec58c82a107ba0f948318cb1196600dc24642a582aa33a434b819d02fe1a641528d55196634840709063038e03f41c242a582aa088434b817f0ca61a6432e82a5075b418c1a3c1c70052112c23d84e0854b33a4152819d00b232fc6548ca521fa11dc0708dd50dae003413442a5833a05fc02c847d18f22c6401483e5207632c46548cb3194a329c01b80e100da1b743c18729068e435a110c22102aa0eb488a86f720c6343c370904f0dee1a5c34c817f038e03f40799063217e01641528d3e870b32341c28c5a844308840aa8d49075b1bdc83182a102aa343c34b869902fe071c07e8ce91a46324462e838582ce451a150c1fb03e231d2136d15d209234d2110c47f22b21bda0aac19d02fe016434b8699075a05546578be3190e071c884802901fa314c0b3822100fe0bb46c4844b08da11ec6718d9103fa4142110c15503460bd469c415582fe1a7c34b869d0442055417b82a10dee111c2258c2b09210556110819d02fe1a5c34c838502aa112c6598029038d05561c283ad0dfa08840bf80590d2e1a643259063038e0a8407980fd05ea0f8469f8d2319223174113816702aa1c343be872f220209b21f0c059193e352c69881fb20e218121c2c3ad0dfa08840ce817f00b21a5c34c8385089600ac01483dd207632fc65290fd08ee10ac3ad876f0e62445c0ce805921ae329a1c2c2210d2e05fc1c285650ca6197437b906309f613721c2c3ad044206740bf8697070a112c014903b08f10e16329865d0dd20e141f046e9875a42fc0ce81a10dfa08840bf805901c61bdc15082f5189201fc37480bc85431a7c34b869905411bde0ce8cb687c3067465c4221844237243298221033a19741f042a580fe02f437c87810e160a94648460580b21812325c19d1965088632983ad0c96088406586970d3205fc0e380270cb6034483a42218d32034434b817f038e009c15a80fd01e6418c8ac847b04421b860fd8c908443413c1104605993e3434637422181c6034402c8dc31a4608846488c5d044e01fc0b386048c97067465b848188f6067423cccbf0d6632ea1d6c3ad09020bec23c861489030eb459c447982fe0ce424843e1870a32e21d6c19d08fe11f4329865d196e0e1683184e0868f16e465e42a1a122071c01080fd0542034a179cd0d18c10a966868c5c854303b40f4426ba1321b720d1c19d02fe1a5c34c8caf034634e2110c19d02fe1a5c34c8cb71a7e068e86781c6834307ec0ff8c9720c632ea0cec19d01c2038c6ae81a1033a037c66341a1833a038c06b80e1034235746c682f3070e068c13d8d78834736ac34b865b0ca61a646928c090b962c1a0cec26b033a02b4614819d834606740d086970d320d1c6c641a38442068c0ce90c91b9908860d1826b186e06a62368b4a834709ac0d180ad1852068e0ce8d8d0352068c0ce826b03420e1c34c869716121a6c34e863508f237320d4c221222a06746a141a3833a0eb403e8059054a09ac1109115209202f437b87850e6a1c440d18d8d033a09ac0d0807d070e06ac0d4801101ee072415082b705760ae46308c311a12352402980c501410886110819d1b5508860ce838504d60684329865b0b9e1a5c34d869d1a4a18d46e685bd04422ec21c2c19d070a36aa1d6c1f71b190e161c2826b22ba067403e80591a4a363411381f71812419a1c2c2a5033a1a646928d431b1a0bbc18082b103ee0adc24042a584d635740cec26b0d361a740ce846d08de0f8431c82a4868f0e1c54342a588de11cc6db846d2252183a0cec26b054a02b4135869b0d3a0a9431a819d03421a5c34c8347070a44546c383ad0c422c2c1c38d3c875b0a941c29115182601f402c819d1b0e07dc05e86f70f0a1c4437a87830dba066c1d64385868e09ac34d869d054a18d40ce81a10709120603e80590342450c82b43ada27a192a1c2c65b0ca636dc2e783ac868f09ac0ce8d54854b05fc34c90f1033a09ac1528cf11a910a960ce8ccd033a361c135869b0d3a18e403e8059033a0a9417280bd0dee) (q (ReplayFast.packedGroup 6 0x3186630806aa0cb1b3c36f506180b6423282fc0570059417611282bd2235416e35f901c88f30b84189847922350a8e170822505720a8a82bc4770b6610aa829c6210631414610183950775413e0428456a09b177c824c3a3052a0e62823c63b0d690b46168903781da02922aac5550c021ad280ac54b013e07a2808c5870b3d401e19483da8d2b0dec34a500182660da27fdc25106cd3fde36086ac9fdf15043564feb8a8213020a6c0fd037d051e0a6801b028d3f9e2fb86b69fcb104c2d34fd7893640e27e7c2ff0779375624d84c09b9b1af43564dc980f601fc6e2c23d0589370e32185a09b83179431c4dbd8a9e15ca6ddc53b0936130a6dbc3f708a936ce24d84c6871b0e9c1c6425f84be0db26d7c09f08d536ae36283370c61369e20b8da5893213126d0c4e50d09366e3398d1c9b2313a43424d8d8d861ab26c4c6c30b05361e24c84c29b0b17dc2f04d838d8e0f5a6bec53f1ad135d62728d489adb163c2d34d69836a14c26b2c4172029358619f835a9abb01f46acc54f0a3935562818d4f80f210e26a5c07d19d1352633986849a871b1469ec33707b50eee17f83ba9a731b143564d37896a34d631e86849a63085c2bb47778b221dda694c1b51a4b12842984d2386423702690c6490d59347627186849a3704fc1b64d15823e075a688c25906cd343e1bc83da9a1b19ac3564d0984560aba67fc07b19fd34161b886f89a0701fc6794cff890a114a67dc07d00f633de10a81d499e716242f14cf1827e130a674c4950a3d0a5e17f8395052d338e02e875b21ca41bc877800d04d1337e29e853499bb10ac66ac26b00d9334601b83af81c201b20d0ccab03420eba666c54503d1331e135806a99873a3c2de8e84997b01140514cbb8ac212842974cb98402040c0df4cb18a523f52657c0c501861852304c61d0b6618222c0c5130af71604352857a995308040be8160994307ec0a84c9f894214e42ac852e993705842678198992f15243564c9585f20cf2648d07b04d11b4e07a86d321020542646c4990981321e07d817b02c131fe24a851898ef081c1de4c7588e21cca638c063040e034a637c031089e01ac633d123011131863738729091d3176104816098b7161c2d04c5381ae00c40354c49870e07dc0d24c458766034a61ec20b182d30de0a2814d01fe0d9a618c4f5093240e2615c56f091130a61ef8424984f09a400a842a982f0c1c7fb4c13810e048c38286ec97f315bc60f8bf9043516962d286669817113c0444c098ade086a600c34107110b4e16986ac97ff001c2124bf5804e09925f7c12b048e00b2092c4b102492f8e1838616979f082c3bf4b4b8de2021a5a4c383034908be1178264967300d40364b078cde19a41c04b0381c2307a579c3df08552bc607d816095df009c082836904c92bb60358a878dba42bc0a94a018392412a3c2cca100d91e0e1f483e70ccd07e60fc87328f0301ac83e87068eff0c1c1de477d8d7a3fb23bdc41308c11c9e12087270e6d1de606d803b057e1dba3bbc58f00591cbe397900302b11dc6870842a80e30164038476f80f642f2110c07b04411dae02e90668daf017c36b476980fe447a3b2c47122951d5e2a691568ea701ec89247518cd23fea3a6c6992021054e0f781528e9307bc8b4442788de109a3a3c6691fdd01b602c806c80df0164037406b80b201aa0d2c07d0349099e02e8266811701ec045408f80f6023a151c07f0545069e03e81a6835701f40d5408780f6021a212c05f084910ae02f842a8853017c214415980b605620abc05b02ad054602d8150811301ec044408d80f6023239ec48508a1120633484808da31e04368473b8f021dda39ac7810ed11c9e3c087268e0b1e0438247338f06426a365c7830d951cc63a4877a8e5b1d243b847298e921d92392c7490ea11c7e3b7877e8e231dbc3bc470d8efa1daa385c77d0e3d1b3e3c286ce8db31e1439240178db2005a36ac6d5002d1b4636880168d9f1b3c00b46cb8d96005a369c05d0da51c1e07c805b2149192e0f6864a8dfb19ec81b46958cd21a522d4c66b0b510dae337836a86db19bc1b6427380ca09ca1cdc6990735130e33684c28a631a5c29845338d2e14ca29ac6970a6914be34b852e82c3018c0b045a78cd6169a2d7c66b0b5d16ae33585aa8b5b19ac2d644c98cda1322262c66d0989130633684c0898f19b426343698cde0da21b7c66f06dd0d9e33783668d1f19a434746938cd21a4a348c6690d210e8634c83a0873b1a641ce43998d320e6229bc6970a6d1bee33c902a8df319bc80046f780ca3f3a057c0af18011bd60578bee8dd302bc5ff46e182ee086a325c07d01ee072c0d240718ade01c2302c0e1140112463638fd6891b17bc16b44818a023fea23cc73d0e690f862f78460875b1594250853483431dbc3a3417f8d4a0f5201fcd75034205fc0578bf504fe348c1428d050446362467490631922016c13387290f061cec6ac819b007e1a6c34c83d919be03941e18a8306260a7415b81c51a7d06a60148422834306a40d0827f1ae90c5e0bd84dc835332dc0d48d8885430c0430c426d8c46123a05ec0bd0c42302a0d4c1a902fe33a40fb807d0d361a641ec826d019a348c6ac8dc319be01741e180e5184e2a0c1c386010bee34fc830831684db1a6c0bf81a919d207dc03e869f0d2e348c6ac8cdf0786) (ReplayFast.packedGroup 6 0x3a047398e5307b20f0c41687ca9de7405c420844d014a0074022804f055e0bd41464df9a43e48a4420922b089a02ac0078001016e01f403d807f08f61114223802b003e0fb429592311c7a3bcc05280eb1bf201b436e9099085648ce2c585e2a46301f403d901705660abc06182ff060202941cd8e4d1c8638ec32c922f8b7a173c409522d908248ac22687d58faa17c403d807f058a11542f1823907e216142d5522b8bda17a4443cd03110d1f4e44a85e90fa548a690f922510821aac3518cff187621da416c23d1059489e32c83989b9306d4902484180fe21042f285eb108b210c6c288449083372442085e7110e220c912c07f1b0937266e492270bde4892913cd030fa548966818842a447175c343522189ea130290fd21f0fea17943f88d030fd5487e03f8d850fe1452633c9148a43b140c26c521b8cc6172a90cc3490735485e23e83010c251b5e00286d6a42b11fc909c20b0ac948461fb9096a41f150426148fd924623f41fb8908a41b2e5c1fb8b748ea700c43a94529821614a260bc06101d6305a905c22305de099a65ec0eb1979482602380fb02f60512903c9f107ee276a902c49b0a61480e33387832403165401651ff89ca1a028fec6c50c69405e1189016a3f7042c29681c6a3f3010c2cd8400a3ef11ec2958564a3eb040c69d51f38cfa1712308c22904e5183e30780d10c2147c687284248f3f1e7c2728e0f0f511da62de8768a3df152c0f451ed8e5609a28f5c10d21e147a629581c0a3cf193c8f2c64909c1478e03d8e5ea3c3018c26c80cb018e36ec2b25091a12213728efc1ef23bb03d40a851db83fa05428ecc311079542260fd908895db03d40b880df00662bb28ebc53d08cd474e0e891d2a3ab01fc11386cea3a7036404451d18a92361a8b9c5b905c60394671842b001e00548b951cf80ca473633e85caa3970afc04551c98bca450a8e3c3d10d59471603191c38cc2195427051c18cca46fe32c84e0a37b153485251bb81c20b8c8dcc73320c21b74001806aa36f089c3b551b5847a0d7a8d5c065235546ce31f835a950f2a1c03451b18eb2439480190ef001605428d7c58d0b5146b6330865509b946ae030828ca35319bc7ef51a78cfa46228d2c6c522bd17362e686550b91468e2a38d86a34319f48bd519f8ce61ad28cec5ef1b5d466e1119172a333032c0128cdca11f07d48475197892a12ca3fbc7d70fee08f44444cdd8bce1112002c015000a33728cac5e50b4d464e29e90e0a2ff018c030917ea3231b7484c8424a31f19ec8a4518d80c210da8c5c67b2311461e83f83149c1f461c33d85010196031c0318e0f0ac94626031849909b9461e03191858a0213628c1c6770bf21ad2707c4a109b937ce707816d1be545fe74b917f1bda018c030918182ca37ca8bfc0631d2e01846fd4e97a2fe05ac0b88e96a2ff3a8c0b38ed68e5f1cbc1344f0782d63c1a3dcc53f036a078a3d7c7af0f7145f62f685aea2f701948bcc58d0b9545de371875922eb1094003806aa2e70b8c3b546d78dae09a28b8c53f03d11da617882688e73031406186188e2f1164378c3e5088514a629481c6834b0e1c15d8717034a000c00886f08e2f1c5c38a87390dde1da400280868de30b84378516f89460fb4333516d80aa108c25e84368c6718cc351863682b307ec0ac516b84220f1a8b4c47d22cf0fb42225165a2ca459c453811912f5459e08a811f120545964658947022e293a3dcc78b0f32047c3c747afa2ca1ebc08c87b8a2cb045c08a87e0a2c7238c2e988e0a2c302140ec515f8d321ab28aec6750d01456e2eb83b8a2b31b1c35651578c860d728a9c63d096945462a2857ea29f175c2cf863b0d05453677786410bb9452e3398680a2930dec89051478d5645160f281e3009a02928a1c58d0b4d45062c3859ca27b0d34097836ca277162c2ee51358bde027c16c51338812106c01641a9803606a2897c5091b7544ae02880a8a25304341ae512784a20dba892c07905253fb636085011fd9448e2428570a2431b04347511f86120b1a88bc079032d444e2f286aca21f152c233510b866e18e2884c309058544162f986b6a207140c26d4e9b9d463a6c0e68e24a20304641ad50ff823e0d6a87ec10d21d143ee28384c0a1f319f426e50f18a8213cc6c350ed8b12167a874c4e51a6d439e2739084a1c71254273811909693a7635581e49ca3394474e50d5892a3bbe2a785189ca3435475281cf1ca13a7674e8eeea1c319bc35650dd8a9e146a86dc4a10a6943662eb8680a1af12140428e7a8d2319ec28286c10d213a7674e81d11c8143560e581cd1c4d41f68aa907d02a1434e2ff903e87130a741c450d18d421a6c867c233046a199a865c667046a0e7a864c07f05c232aa863c5bd08513ef6222844b1e2714f4692415782de055a788cf110ad215bc7894f119f7a15b478850c581da0b2c05250c384060e540df50c185ea0b2485fc22b055942f673e80391da142d633a8682a163175c2d150ad8baa1a0a855c0d10779429603184d8a13715142798cf1893233c284bc5890b41424633085caa10b125425a508386220f1227ec67b09f942066638424a0f711bc66a84288de30aec378507580a60522378c0870de2446a82dc7150dde022227ec4fd20b504960208124a0e70bfc069507187260eda835c0f501f23862833c109038d))))) (q (q (q (ReplayFast.packedGroup 6 0x34c0a581eb1e22303401c822103a224fa110cce119ce334c6398cc501ba11c402d82ef0441373e14a86391e1e373a4a6c7bd0a5a14f421e843f0d2e06f415486ad129a2bac016846b00ae445619582dc9e23319462f856d187d30366178c330ada30324a6c6491e211ef60cd853d087a10fc14a808108b2027404b894d0f7a2bac50b91151a2a259288acd9315f125966c98964a14f29946798a6895d70a9c0dd80d28f7b1f8c3de8d151099253616582cd0102253485385af03360a548598aeb23164454679897b19ee2caa8c5c6c522ef431c8a6cd931b0a2bfa575d0c303360a541ec91150c7225ac6c98cf715d5339667285690ade339a88ac97f19ee2cba861c2ff2186080c01080d2a18f364c57e50b3949e33cc52950a7852a06f4154802d10ae33cc42891c50b59253616685af1299259e8e2802c929b02044b3894ca11b12d47dcc64506b525ae6c98d8512d525a66c9896892cf066c14a8fb91a2a364c4b48cf312cd3ee60cd8295054e06ec0698fb91a2a33cc3df4fb99a2a1f0a7b8cd4916a13c4603184e09e1f0c0430a494d85960204296819b0d2e0a547b88027037a0ad41808dcf0c66429c7878a3919ee36144a64a399b0a28e2787c94b146e08548464ed589c63b542b4856f1e2212c47564ed59daa3ee42b58f0ea14f1b047ed86731fb942360ea894aa0f7178c3218589071e28926e7c6ad0c6a19a46e7503380ba03a40ff847121193dc616582951ee240cc350863320f600b486786711fba404633d86c89fbb1b048088fdca0f71fbc6c287f2a0a70e3451350338d5a18d433482951b9f40447ed914b1432175c50f4ce599ca15b46e7501189ca3f6a7b8c2cb059a0c0485986a11ee13f763428fdb9502361453f4ed589623b542b58ea89f7b139427388d29ee318648d5802d0cfa433a0d2c2e50349326e1048c9a97df095c5f74bf981c62fe2038c0e300e12bbe07d8aee8edf036c3b74f6f88fa3ef2739c5d32169399e07191769ccb03a482946e181be1b82730c0e320f5182623b86088da707ec3694e578cc60e6a01dc03b2395395602e91d49c7717dc8a64df988ee431a605c0dd1815372636186389ad3179c31c4c6f81ba31ba3b2c0e70ec91d5e0a787569a53150487d4cbf8a7e39ca65bc53b1b9132ce10291f6996308148f44ca9a1e24782653c03923a532962a5919c9923081c8534c838ba2404263cc53f1a51221e0818ca8908301f465b8cb300fe329c88a8ca518f232fc32d8653245d1f5634c80c9018e009434b80cb08960efc01f47cf86920e62294c2050a511d1e27b918a8d231afc3a3437d86fa1a423e5c205196118de17e8fda8b93172403d807f058a1f3a2e4c7cf047a214a158c5e90bce02d415880c5014e029491a801f08910ac62f485e7016a111c2229235003e02a205ac7d31dfa0292024d229243e210422685c900921f542f688868093320c158807b1d0e3a1403d807f1cd217a480b91e30bca487c055800f016e02cc05a86371cae08ac1578265060201246618de719c6109a31bd1e300f618dc66185cd102518de2f285e900fa01ec722807f1cd21a8c31587cb1fb90ac690f92290b9221042268df905621f52168c3e5098d0ac690f8841089a0ac4062844507ca40ca158d21f24520b446fc8c8310821134355807b00fe32441588e61190601fc03d807d0d56487c420844d05a248a46fc8c91056238f48cc85c90d46111c0d780d3064a01fc31b42b180fa01ec80b8d6901a211f415782b1005608d422481b50a6238ec7268e430cae48ba6b4c447088a00ac1f58d6905653246648921f190601ec03f8841089a395400f8e6108893956641807b00fe487c9148df91082113472a8e6188fa399c7328de11cc20a1c3194e65815600047b7806c9cab01ec03f807d1c7a17943558447088a14b4015802907ca09947328e55086601e473681430b36388426391649edf003c05b91909dfb007400f8e09855e03442224c91a43e48a46fc90170b9238241808c909c13405c420844d055e00ac222847d192301fc2e692331025320e90f922905a21724420844d190648ac3ea8e090d561a8c2bf80ed0b9248ac03f85e519223dc47b78efd0ada340c4384c918186405c15782b104563242762c6410a3d38262e4922b10821134052804d008a029c0e480ab000202cc03d807f246e3dc47048ec51dfa05c403586e30e16086c2b68452a46f1134052801d202e0abc17a844d014a0114027828c9ce706d42994c83a43e48a4420844d1ce603140758c83088939ce420844d1bf243ac73980a4a46b1aac918c1b5245b14c4779c665073d37e691585c980f601fc2e44c8d89ea3232668c07d00fe364a3e9c0c3018a0abc015844485a348a490f807b00fe0b442e4c8950fa617946e2888285a3487c914922d1bf2172403f807b1cd22104915844d19a203b416890eb1ce701142194cd180fe1a8c31bc6370be617822e4cdf9243e48a4916922b202e172406182af056208ac19c8c918bca1a8c03e807b1922391472b87cb872a1f2a648c0eb0519172690f92292456405c6fc922d0bca003405a807b1de6478c2e48e73246208ac13282af1d1a012402b83011bce3a0c7478cd10b6a32422e4c07b202e478c31582f51d1a3a3c15785b5046a1724409523180f601f47228205051a0184319882d88fe0c0406947cb80f6) (ReplayFast.packedGroup 6 0x472e5348a5321aa297a8d5ca551c7629328cecd8519e643545d5519986520dec1ed518b811e112c1f591778cf6140426b46898d4a112c1f2846b1e1e112c1f683eb059a0b2c84e868921bb1bdc14546898d121a2c26b509d8cf21712808c67b0ccd3a7e74f85051fa926764ce811f17313f561f580290cf63dc60b084e0841b31c41064ed5865a18d2753c02d06a23a8625286669d3f19ec26b8c078cca3f546034c7188fa0cb43194c07877a0e6a106c32d04192d0608f8990841b023c22583e507da169c047820d059a4342106c08f1fee112c01283eb07da0f94014801f0296427434c90d905ba116c153809701a6430c0f58295089a08341d1839118e2301c5a090dd19e62b3455b861b09c23a8437b85c30c652d065a08ad11d3e40844bf4e9f8c361134270895f1d3e19f437b4c07852a301c75391e50cce404449f8295042a33cc33e8a5b054229bc2a785ff1e39301e5298a5f129628dc5348ed50a9e2fee10a8572841b0a5410691151ee243746798bfb17022e7c4c38bc1023e42dc0ae891497f72adc76a8c07070206145fd895aa1bb33cc54e4f7196823dc45c2898b17462f2c08f90b702ba24627b8cabb21ba05741c04b41965e2d445a084e51ee144567548a1c9d5b138c26b4ea999e62862753ccf314693a864ad8e9f823e08547568ea71d423a7c754847100be0b8c0748cd8980f301c4ad50dd980e257a84ec32d2139436635e8638a1a3112c1f290d09b9b19a46e650d188d61a9431c509d811e112c1cb83ed07d61a6484e50c799e6431c8688b8119ee25ea868cd1519d2260a863cb3d1ab22cca861c6c30afd427631c86a10cce18cc33e82a0a0a70a5431c86c320a642cc6798a5b20662992829ca5314be29a4819c49521b940466798a649fef1b147eec3310c71362e23e91fc811f25940474be189ca12e24b2c53d013e079463c843d087e06cc0d7809f12ca0b745f0832b1bad2c6e5f082ff1636339e10181e497c3008c06482b492cb08ac4b24b1b856a034c115832f05b92596129896495d719a47fb408f8a7a023c6924a398bee467a090ccf3024125a619482dc92cb0ad4064802c871f29f486c8a70844333cc6c28bd4829b047c25a41218bc217dc539408f852a066c047838f0d8e1b0c35f8881024208848a68ce50299088614a896504aa25a416e82f504420ad24b4c4590b5d25964b4896522b62f824b2cd931635048614a81211472361414a896491030aa40de843d071e1b0c35f853d087e2bac14a8061110233cc6c288851127104c219488180c2225c440841309f610c2440c89322b62202672c11f0bc62be6321835a95d72bac0168097145310542354a239342047c5ce4965871a28a2402c5f9207d1ef619891fc871f14f42bf408f83360a543de808f06660e3c67289651b26178c6738af8871f0a545118a690bc6190c1c74333887e0ccc40282a9037a14f4016886f883e11aa199c2a9037a14f421e843f052a362c4378aeb005a0ccc7888b851316047c7ee4333866611ac02b82dc9fbb445411c835e9e2333cc6c28bbe9b9f2ef45e5915b1791362e14a90a69a1b33cc2f18b81130e339e32190fe90df21d4679886e99cb364c587408f8f7a063c0474cd38bf2467a662c6550b4d324e08f835e98e70e9c1e34c33905612d25f0cd9316211efe12a85ae8c5b33cc6c28b8e8b4b139486c418f8a5a066c29e843f0d2e0a54235818f17c21efc61985a50caa18b48bb8295187329546c28a529867066c14a90b3218e33cc6c98afa8f7f063c5f0843d0a7a11ac296843f0d2e1efc61985a48c5b18b431990c10b5118b63168301213930ce32a8c1584aa16a2415c6410bc5169635090d1056a032417a802d05ba04242d247bf8a5a1a5c3df882b186640424a6c21311e120ae3df8be1220e1a848688c15056a0bd4415894d0d9130ce196882b85ba08ac15a87e9860218ca3dfc7bf0ce21fa43628cb9033620aa4b4cd93163920ae1f8829510561e940a6482b89c613623f4c2950d8a3f723dfc6c51e1e2f8488386a10b9a30520c7c53d08d610fc14a81bd055230cc29e846b0826063a3d2c11f0971063e1548395037a14f4235819b087e0a5420a8969005a063c41587e912d61efc67987c2831f0fc414a806300c230e41e8917f031e1e9467987a098730f4c0308379086e1ebc27184b89867104c20a802d10ae33cc428496b823e1fbe10a81d28fd31fa467987ee905720ac6798830929b1af478785cc811f25344b58be1011d30961808630982b433c15a85970192199c084802c980f047c10a8ea297f7047c10a8eaa97c3007400d82b5019a06fa4b5c0c301820ad401381be811f14f434b8d0d011d25a607e814a8ea708545a94221846a16a2047c43d0f7a14f4235894d087e1a5c226808e829b25ac4b44121a0a628da047c3f103360a543568221011e45dc089c32d0c71023e8618cb9056e048417a82b5004e052c6068f110072046408f8113011d04868618cb9056e0b7431c822b1e1e0ad406480cd05be0bf4016814d01e630e40908119023e301c047c753011e1bb485c8c1519ca10b45fd91db17c130566c58ca11925301e6128c2f186630746039033182930e66328c5f18a2300c6368c4b187211c406e81ff0c42016c66c42218d5a0adc11082f505ba373c11c8a4f212e294a110d0c319720ad401180270462)) (q (ReplayFast.packedGroup 6 0xf94096802ca3cb178c2c285a6a357153c81742d1805a050c168494d929a25ba5dac0cf0779067e5e4819e90a303f40a14121819e0582047c08f0242152c04f88511769334e04f854b176b233c58d81c703c92c6e0138029056a034422548cf819a033c4674b09821a070a582c029003e0522490c09f0a960cc43628d8b16360f62428c121011e214458e8127824e2c2404f854b052a2c142f186431792066c8f2412795762d0409348658ce63642093cb0910ca0aa457d8bb519a6487c093915b1241334e90f812712592ed64328ba922b62ed2093d0150262049c669802c963b0aa45894afb804a2c72432c2a90d32219457d8abaa2bb19a435f86ac9b5f43545e54b7d894600b2432c54b16fa2edc33486ad0d7e2e8c432854b22ba0fc46d7515d8972043480a4ec586120f2a432c86509ce244490e917702b6128c016841519492146047812105520a545898ec522ba26745bd9239247621445888b8090a319cc342885109d6240c90e91ab194948ee14a8cf2a47319cc762923321aa33cc2a5868509c648d491bc6c30af148d65dd84e30cfa135c33091f2a43f046485b4b7b8a961a646e68b7b19e62e425bdcec50d3233cc2a58dcd21aa2c445e0499d9d8a0aa45898295243e26746798b7a933b19cc4ce829519e636845cf521f8a961a646e691f799e62eb28aec08f02423b1404f82a9161245748c5854b23ee2c445c251f79ab23bbc0cd864523cb079c8f0c10d06b5462e7628b112315472e0cd8ce8a317462c33990d50d0a21d427184e91232329426c91ab87ca10548e5518b892a152c34c8dcd1dde2f2a8aecec50a961a646e68b7d176e19cc6d0899d174541ee19682dc9fb743545364ec588fa112c669c3e519492c265848b4188263292589c09f194a10345898b1d8196112a589c54b081a107c01681b103c92c2614a8b0921652c46361862e96130a540cf8afb892a027c2a58ce90336079c08684b7144b0fc4652499d8d863b520cfca5f19e6296a090c08f02420a545128afb033e2c245d7899c961f19f426b4b0d8cfa173a4ceccf31b0a2e3c4c9899d16252c2614a8baf160b33cc6c28baa833f04845128b0512be0a540cf4afd8cf6135a0cfc19f15fa125408f84b521aa138c2bd8b0e960b023c0908b0914492bee14a8baf162233cc5828b0d15f6067c4bd4b0d975e2c4414a8cf3160a30948838b0d246617344c74b0d852a33cc08f899d092a43545868b178a861b0c5a08578960b2dec4c18c3916092c4614a8b0916222bf44bf819f833e364a588cbaf161230948838cd3162226444cf83b90ba617344cb4b11933a2c7458883b90ba6173458b4cd38d7a30943174b09961226145be8c39823e070a612c47d0602233a5e4cec50bc528960478121144a2ebe51382b501a2112c316c3ed0c592e6617a8c24944f08d411585a8944b0a548598a2719e641ec5128a5b033e251a513ca2714be252c4cec19f19d1233e15a802b0895083652591ab14a50486153820d2316048414a88cf133a2e646c28fdb23a62e4a5cccd85173526767888295173248cc7ec8b94924f13fc26b48cf919e0a9c106808f231604847888295187226746c28baf23a619cc34284e91fb616044934baf9fb22ebc24a8bc9096a047c4c589970a9e334a5e4c4e515a12ebe5d18baf09ca2f227edc67521592f262ea915c933b19ac4ce8bc923a63f6a8e5c15b00593f6e339868509d248cc2c089289793474c8f2923321aa2f124cec69923c22f242a19159133930e614a8c391b0a2b9a7ecc58d23e530e65ee923323a62f6a467c20d052a30e414a820d2316023c7ed88cf1fb236148e551d38826450a8e5cd4909d216044684fd99b0a474c53548cf852a3f6c8e58d4909d216044674dcf8402040c0e04c079b4226225a0c4e3096929f608f85e30b0a1904321835d096e08e41f885ac8c5b0f942d34121a3160834153808f052a169409086c714fa08866c291f70442487c679862d1756047c85b8fd9124529f62d2899d14fa373c91a915b16822ea460390b70cb2248427f84d902ba056c1de81c10735301e5d490b7124213fc26c84d702ba301a91acbb7133e125408f84b509c615ea53eca7f22b629c24ceca7d17322ed44ce8bdd216e24b47ecc4ff09b205740ad8c7703820e6c332865909ad048614a85a50a861a647ec86ad0c9204841c7922b9b0a0a543168295243e047c6798ead210a2eaa788c47d0c290e3e91b8fd924560e3c78889910bae3ab48a54f119fb2047c7888ead24690e3e5db899f092a047c1c7522b976a2674788c495071f3ab425a41218b4a3f640908a7f0ce63ab41c745a5a4563c442d292379732373e5cd915b171916966e791e1246e267c2d28990a46f047c91784e5210a48d69118ba8a45f43545db522b824229fc5388a7d14d2294c2d2c6730b4948a667985e3132a18ec6d0521f99e6264a8fec19b0fdd47de6798a72a3170834047918b019610ec23e8481233a3c628f2d2331761467620987be9e331a9415482951e3211ac04e802d094a45da78fc21503b13c6635f86c11e323c46788919d0c593c6678f8b99170a2df44bf8b2f0a9e085478e8f190c3a3c6a78fcf1f213a19848bb4f1f87e23c7c5e18bbd1792478e2c385d10b393c7e8f090d5166e26145d48baf042a17e42e88f1ea3c343545da51d5892a12da8e9d0d514c1) (q (ReplayFast.packedGroup 6 0x29c4523898987ee1e1e042845485a73bf43168445144e3ffa0cfccd31d51049e02780a2816f1a6405b8787024e0b4c6e68527073a067c78c8ff70779067e06080cf088a007c051819e85a702dc3c38989024e3fdc78c8f1316d60b4c4c04b6b816e1e1c4c481271fee3c6450990a716622dac5bd8b88a14f1e1c78c8f1305a719cc16986849b170c243184b6b842a2dac1e5833f0612362c1ac5053865a0b5a169c4e305a5262605b8787024e3fdc78c898916f714e45bd922d0ca206ec2484989824e3fdc4c442d385a6135c1de9226931339244c44f1981860344190844505b2007c0514f138cca14b41cf4ed5847216ba724c32d06612dae10a839f0732066c1d18cf70792020418482d89313049c05b87871c9226245de898b16d629a4725c3f710b1390e32284b6931326245e08e4316d9262672589871a92138c73988831311392e725811f06be0d6c11c833f05b60e7c040819b1a29392e5328e43148139267248d7515cd392609380b70f0e35d472489951c8625e2724ce49168e390c5934e49842a392408f87ef03b2066c040839d05b20e8c7234e4994ea2924721c3f708aa390c84b4e4786120f22721c23901020b6a6c5c23905ad29165218a45133b17fc83648578df6138c84648558052362a093c12702251ed623e862e824f02dc15487b5133a049c14a86a512d62e4c42a88571b15215691988551b15267635e8112824f267457381270225334e08f90e8824f02dc3da899d024e334a6d0cd751315362e89985a70b5e0fb4130802c998b08e41ac412785521a94362866b16f625ac3c38d25033614b409386730d0a138c8998cc509ad34e608f8b2516d62ebc3f74cd394fe19cc3358b7b1b4229a260ac293181b32f416e4baf833634925c9c58d0b52169c13083e51ffe11125bdc6c30a72457a4cec99d0f692c7623e8634933b0a542f18585182925ae25481bd0a611ed67fb87b492cb19ec756492189c6220e2508b0e9103020416e47f59ce629da3f2ca71246629ba3dac29509421ed43f28cf30fea45dc5cd47f58ce61a1434184e30ba6135c33e8b928fcb2e349198b8b0bc6178433e85850c7617cc26b909d09c61a145c847b589421ed41538295016e1e1c3f28cf30fea138c26b84d90cb2192433d8c770736149c8af86c310360fdc42c899f10cf13944c54859823e20c67dc84b690372ddc2728b6a8feb45dc3f547f187ee12e23f5ccf30fd60fdc25c811f1a92267a3f5cb770f8225da3f2c4a10f6a0a9c14a80b70f0e1f9427184d709b21964324867b0cfa31dc1cd852722be1b0c3f58bd309ca2ef23f5c7bb2466047c5e890e917751f968bb87c58f8a2f4c3e089908f8b178c32084b3096a0fc408f91650f761f0e27f842e8f83047c69b47bba452261a3dac29522291ec653a8cf314fd1e26217804b086d1e1e29f81b50a6248b425483eb055211147ff809903c91a2623e86188663095416b42d38d120b4a0c7c0b7031e033c22583eb011e0cc4344c203040e46fc1cf4331819e112c1f582d387320e7432c820109c1063e04780b7031e0b4c1ce877f077a0c8431942d3811e02dc0c781c100520d4422590ab0731063e34c86c506620b5c16c8d8b08b60b4c225865100520e7c1cc8203038102de047853d245a06ec7fb80b70192063c248c3bd0731067e19682d8831f14f491680630a5a46fa093c7c3106225ac43a40b7811e10f429e922d037606f421f8d2305ae0b6404e82450059023e05b818f011e2c745d7408f831e02dc669808f031e049c05b408f831e02dc04f808f00fa01ec0cf8c25119e2c6c49083bb038e0e3e7208e4d0d6639220cfc18f016e023c14a82a9033e26745bd92392476214a0cfc867231621620c7c965016f02dc0cf8baf031d067e0c7853d0d2e023c05b819f00fa0a54248838f0cd63632248c19f00fa0a54248838f871e1a242d2914c8d1301f46c987b4892319ac69c84910d12334440d46898b4a33443da45a580fa01ec68a44918f621f9467d87dc831f023c0cf807d00f60a540c78cf310a634543e0419f80fa01ec3f887c51a2a21620c7ccf30fd502de0cf80b7031e023c03e8295044212445e4884a89230a5404780b70a861a640c7866b0d5a1b0c110838f00fa01ec68a8bc90f750e3e6c287f4844301f44338ce910b1067e05b818f0a861a648ae82a7011e0a542d282210d321244327819e8443088444a888322b622620cfc5430d32457414a84910d8e19241c7922b00fa067a1c7c38f0fe1169605b83338a86430a0c7c8811e2502de8ce8333054e063c2d28f110cd21e1c047807d00f61a248af845b016e391c726861d1c950cce3c3818f011e186c19980b78156003c05b807d00f6113422d8e431c8e122c8f887628f0f063c3c385a509021a261538f1115f61a2421d8f188b4b063c14a85a48f0f063c3c386a50f1200a4225896788fa3b523c4c78708b6063c0e0832d019e43423c3c18f06670ccc047807d00f60a54638844b07ca11ac1659053218e21dc43390d510b10cce0c782951fee16943609198831f0aa434c843f0a7a3c4c0de83330cd61ab40c782cd08b202744b385ac831f063c78943339e2606f429e843f05521a6404782950f0e00b404e87890d5a063e0c783328f1301ec60688771a1a429a3c3c78719e61e2291fc1c3151548f610a8211122948767e984c10986) (ReplayFast.packedGroup 6 0x265c3208921096524de05a8493022224dc316844508fa1fbc16989390d1e266a49cc7b50d8619cc3478c06926f02dc05a84930222250c49b893916d61f7c4ad4b6b92f225cc754906d0d1e11142f9897507da427249cc939127a2da635e819e926f124c49b8b670fbe1a3c6a48921131d2d9e4b9823d13f746d46a484b1212d24de24989391a9213940cf86c3126d250e499894b128618b4222847d0fde1a3c4a449439296250c4a387df87ee33cc22a82bd2421124e29f9230822302d405b811109261f7c316844508fa0b4c4fd8b771412021468a819b13e618ba4fdc47d1b5627ec3da86a50d8627cc69c819b010a34524fdc7b519a61b0c4fa47df816e04443ef8492935f1af424047df823e149e4e08527010a11541fb8ad88a4f46d45b84493935e1f7c5234111816a02dc08884930c5a111423e82d30fde149c40d89fb14892bae19b8b1c948b1a3c502481b8d1e2dd2293c47d0fde149c40d89fb810a34540cd87b513e71a94916481b8d1e1ed43618cd316d11fbe8d785cd04ea18ca293c68f0f6a1b0c08f8cd306be27cc11c91ae8927044405a80b7023e206c24985271ac20e7a249c9fb023e1fbc5228085033e345422981d9033614c42bf849307d612d4222856f1d522f02522c68f236a29065b9885716dd1fbe08f86c30d8a1af4916819b1a2a021459387ef16d927ee08f89fb0d4a28b24fdc19f13fe1a3c42b89fa945b1b0c36286bd245a27e48fe89d29037047c40d86a50a72149c1ce83a3145a46d45558acd205e0214229856d03b1206e40d8a410ce625944e4c085175e34524b2c9c912c92906361922d033634540428965823e334c1af823d16cd206e40d8964945b067c4de49658ce625944e4d1110d0925964b28cd313a9206e08f86c30d8a48b40cd81d31036259608f8cd306b6481c721481b93aa08544e44111816e04443ef89a28fcf1a9431747df9422021422a83f10b4e16bc8b482390e4f447c319468f8b1617fc2ee411182221a941f9ca19033f41b408ec5f30c5d044608880b70d32047483685f3033e0fdc22a808513620b4e35e862e833f292452286bd0cf21734347827b0c6104766e68a74822302d41c181110a4e0e741cf83a30cb2198c08e83f30107020c679411d8ce6434c537811d0d6d044605a80b70706067c16986c522be48b4328819b07320e8c088864d0c92020c1f945cf8be636aa1f9ca4520da04762f985c4822301fc52189ad0fce19cc14c829b010a1ae40ea81d708aa114c35b81f301ce047408883f308e64252169c19f07060b4c2e7808387ee41b417684552422021404182250e4e41722e7c2d3033e01fc4d28a2d053241b42f986010c5e1f7c30d86c3245a29040cd84e5042a15cc2bb855319ee037466c42d3946a290c4d68085175e33dc8618a648343066c67b419f833e33cc2f08a43135a29942f980850d86362c16140b5816e2dac16981a10b9e02d463c897e816b0a5467980b512f614fc3f5c1b503c9173e0d080b716d60b4c14a881b0fd6405c14a85ce903702dc14a8b6b05a6068485947eb93c22d6c7048b8c8b9f33cc91985e1171614962f985cc834302dc5b582d3052a173c36281a10fd614944af86c50fd6206c67985e30bc248cc2c285f3213a263a40dccf3132914962e786c50fd6068405b8b6b05a6405c14a8525129624ec4c8823d05820c2431c47eb8a7e1eee0da915f0c9e14c2292c2950a4a14e429f8cf30f6335d44c34525a2be193c324864d0a6206d467992330bc243d44c741a18b9e02dc5b582d31dfa02d414a81c9029606843d887bb023e1b1434c8f1316f62bac2928aaf07ee259425c47bb852a33920d0c6c5202e0a543dd87eb023e02d480b8b7b034214e440d83f717c22b4240dc67f103634da0d0c3c10706457c3278c59188e3194601853100be11d403d819b072a074c62881f301b20bbc0d04b7b93fa2dc40428e331806457c0ec84530a7215b45de47eb823e0a543628cf30bc61784320858b0be612d427184e5246a14e42bc47bb948e17842f18cf30be6161458687e48b9f02dc5b582d3016a405c14a8f1916f61eec2e7899f16ee2f4c29f81b503ce0fdc298810d092612da2e7ccf30bc617844ca85850b1617cc29f81b50b9e2f423ddcb7b016e3c645b582d3202e0a546198c790f7626443f58e731242265a3ddc29519e63c643dd92291a9214e45e14c33986631e44a54c338bc2178c67985f30b0a251c3f2853f036a173e2e786570a612dee05b8f1916d60b4c14a8b7b18662d446798b46986702dc5bd8f1916d60b4c14a87b118663c4a78cc6bd1d5211140158b9997320aba789ca0916ee38245e94ea98d7a1ed2619c1c9052a3aa461985391a1930ce08f82950d3237346798bc10d8644446194ea9852a33cc08f82151d523c4c9198c3309c61bec0ec808513f53c4e6798aaa9d5327fc8b08b728f631ec45238cf30bc2178c3f285f30b0a4272704c23d1a4302141624b7b816e0a545b582d3033e19fc77e81c9029602d45bd811f1a6e138c5e185390a4a149c68689f51036135c5de823d010a19643a68e1c9787138c14a86991a4a14b469084d70c9219f435686c3177a39cc5e14d219a1a1b0c356864909ad2dee14a819f202e1a645238cf314ca14e467985e10bc629943f285f30b0a1b0c69085ce96d7009c0148e08833f334c0cf8a47935e)))) (q (q (ReplayFast.packedGroup 6 0x47411f83f30c0641b42f9862f0d861af453690d514c50fce316844b08fa3aa43f7868f14f508fe224823f0d8a18b41f9423f8392111c2248029019e034437d8447089218b47548a74823b0474362819f047d213e8e5839e8fc30cfc1cf47b18c5a1ed4225411d8392020c11f87b1031e33cc83685f3023a216c3f08a3121aa18bc3618a328fc318bc361884f0fc1216e32c86630b89213e14a839f0732066c1d18ce916d229623f0c9a921aa26aa08ed06d0d1e297486a8a670d8604723d8c1c90e77111c22480d1019e00a437dccf3052a02d60e080b4847f020c11f86030c5a112c23e87b50fde1b0c3478a5d21aa299a301c1c914b6125486a8a650a861b0c2bc84e309fe459425a42c38a9e3c7211fc44907ca0fb41f585a70d1e29bc33e8ead1a9102d61de839c8107020c05a85e70bca17a435586a318f208fc1618b5b12fe27840428b8d047a0b141638295061248b40cd81d71156430c5c28cf71a1e2cba161cc7901060b0c4ab45c98be618ca161c23f016a020c2f28ab7058608f42e485e7154917260428942858717a44db423f816a17a42f38c790106269c51e8945010a17945278a530bce219c51e4083816a179c2f285e918f2020c11f8991129624ec49c8976847f179c2f285e90d5608fc523811f236a270211fcb7114e227244fe4083847e17243ef80b50bca31e44ad85c9010608fc05a85e90bce31e415880490d560b0a2e7c7110eb50b0e042811f12d634540cd845303b214c491681ed01ce0fac14a90171dfa111491982c3058a052c236919b1c3d172611f8083016a31e42e485e50bce25cc11e835f12e6046445085cf16ce1bec4bc45cf933a25d22e4c083047e02d42f385e50d561a8c5f0811f0d1e29043398964847f020c2e485cf0e760e0c1fb906d19e6180c908845508a208fc82e80dd16951cee2e485cf1c96020a2e7c0b50bd2179c4da45c9816a17a42f289bc87930cdc3194083810602d42f385e514221f7c50c408398f202d42f483830bca179c49989ad0106269214cc3390c7102de2728a66816b02d405b8893016a14f434c8dcd0f620a6463c897b130219cc34185d312fa24843424299816a0a6405b889285331ec405a853d0d320a646e686c30af2138c1e48d49033e2e4214cc0b50a7a1a646e680b7016a1ec414c85c90b9e14f439d8aba8f770cdc1ea473b8e7608f483690970be60fc45ac86328e772cac300c6c51459173e4ee89e10b9e272a2e4c0b7016a1ec429e8299087a1f845298a4f0f7628ba14ccc6515760a6430084e3039214f42e4873b172208f484b83f113e51cee27186730d061a3c30d885b078e0f2c1d483ab06120c3c31985f320da467c4278b810bb2154439d90ee90b7084410a8901170208f484b83f11a9d180627189dd13c241b42ff888313bd0a66226861b05320f266a48b9a853333942e48d491722216c5c48cf320da08542b982990c0215dc2a986b319b20c3c1e44ce59a922792632ca53149e293410a906d0bfe294449085f30ae61acc723863298b708541e54c51a26218e2619d13f0c711ec63d880b7016a224e29e84131126169c2d781b5180f198c3a64baf847216a23a8c5050ea12dee27187508df7141437d4b6f896a12e432283f11daa0d72449c41308d6412c4494b6b882627ce235904b08711eee36291a50c9e41b429885f316dd1ec63d889f3016a14f405b87bb16f631e44a5893b133e08f435e8b6b07e235a45acc46b0612020416347bb8f6227cc3dd8b59033e1af44b147bb98f2256a3d8c9f3016a14f43d887bb0d86366c2bc4a2d866e35a23ddcc791b411ec64f980b50a7a1ec436187bb033e256a3d8c7b1145a2d6691d8492945b352427289588f6331e43d849f3816a02dc5ac89f3145a2eba5f0c23d19252ebe08f853d16f646d434c8dcd14112dee34c8dcd17a528b629e811f1a6e138c91b8cd315a127ce05b80b516b22dec42b8cf320da0a542f9862f023e14f44f98a2d033608f468a909701020fc42354857823e2b74347885715ad2dee05b80b516b22dec0cf853d023e2ebc5ba4bc386be0d6c322863f096e166c3414bafa22234da5bdc11f0d862dd48da8cd313752dd608f8d3716e713945664b59943a2d641f94b6f83760c9c3184b598d861b1435e8b59141d068e19c81a296b32d64679906d052a27cc0cd8a2116de285c27282150d6615ca5b7c9a3142e2da610a8cf705760f225acca75034335d45324111847a316a05ac0b5092604444ab8111016e06844f08b5b010a2d64316844508fa0b4c5cd845507e21c9a5acc0b7022206844f08b5b010a294c5c6823d058e115418483f10e4e43645cd47278ce62dba0d0c111016a02dc393862d088a11f43f78b690d1e2d640428dab0f6a2cb436189f303422e0a5b4c68f13bd1c9e08880b716e61c9c5ba45cf8b9e41b2393c68f16d22adc11e906d0be62dec042872696f72d645ae909d1d52459a5b4c9dd16d227925baca4f16d2295a5b9c673136e2a94042845507e22dbe34284e3085d265e042823d128741b416389378be60c243194867a0da17cc2ff8a5108aa0fc431985cd04fa10ca088c0b5092602dc0888943126e25dc49d8939132218b4222847d0fde0b4c4cb899f0cea11f4169899f0f6a1b0c4338684927308f41fb8939133e2dae2d086410b0e12cc4cb84e30df524e62d185d30b42) (ReplayFast.packedGroup 6 0x112400f80290056111c0688afb01060abc4a585491b3648724a5c0cf01a202d20cfc19f12770e7c807839a91431bec041893b1296112401583e507d6007c57d89650a92228490e49659296111c224802b07ca0fac00f802915f61b144b286ab15d5259636282d1098e13040c58d3c929719b42f385472349250e2a090c292771bec19980831276240622483e507d6152448046458c8a3bba49dc44907ca0fac223847d01061ec43f3c5e90fce2402499c933073924e605a8933852a178a480c4c11143131c2718893821a1fd2441c6410a31215e14a85e923c918b61ae862d0b4121562c8884f849216a23fad1b30d091fbe33a8d1c8fbf164412685a88f8b131c1f890968f7b19f433346fb8106126c29d8cb712d613d437d47b58ce21a1237dc4c11b76015480f81428c5b0fc408684c68c07290c04289ac866730c404142d38d1e2f1a08ec47d0c65023e2f2862c8107023c55d8083066604742f386fb023a0ccc04782d30be641b455b42d38bce0b4a08ec0830c06020c22380d10666033c22483bd0056047415783990cb20ac208ec6bd0239180e223847d079117862278e58870b17a43de433381060ccc1c285e10bca16343f785a708fa103422545e1811e1a3c55c43858bca18b42244333811e0ccc55f838520da17cc6a484e30c66173413e84368a2b0e8c1ce43859ce62ae2199c08f156d0bb653887f514fd0ac61f58332823b17a44b3408f811e1aac861811c844308f479e8f391e763c942d182ed20ae182438f875a823b020c04785e70892111c23e811d0bd2034401582af003e0f9401480cf05621aac1e480b5085e14540a481e8823b020c04785e708920f943da8083011e17a42f285e708920f9408e8221070a228486a87df16d90e165b287df13dd088611090d513760d0e3ef8aa8844335d45af87df13cd067e32c85c4823b1c9c449408f8106023c110869910ad023e041808f04421af4334811d033e1abc30143339faa141426b42218442020c1994221811e020c11083430c5a11243e28daf0ce60e1434243438bc21f141a190d5179627d4339893b047a1a1425887e19b860d623e2cbb71aea2e8a3dac7b521aa1c9c5e547b58e4e2eda0cfc98b21aa2612047c08f023a020c34c86fb10ae067a37dc62d1d52112a0cfc6bd0cd2180c357819f130e43544c146af8d323f7a301c6bd0d5d12be2a7818e86670ccc3018446811f023c19984ae8c0711f458844af811e1b0c04186ae811f020c257808f0c5a112c23e8dab0c5a112c23e87ef019e03444998d750c061a3c5d0438589c6104c217418f8bfe0e12047c4af01062bec047844900562152047c18f01062c4c047809f049a0b6a367d0d515a91abe3da8446895f020c36784af092a1bec449858920da33cc14a851919d21abc0cd87e10c8d1bee24a867321aa2b342c48bc30f8a3522257cacb0ce61bec2c48bc31a9212bc3e2c64706af12c41ab90968df735d45cf46cf8d9e3f6c24a867321aa29942c485e30c8e0a5419f884e8d9f29646ba8a628d1308f47e8460399d2066c293c3bd06750886041822118e2111a110c18f011e08821fec1191a6d08861969134823b020c08e8689044218b4225847d1b5618b4224844b08fa0b4c3f787b50d4a1b0c1fe8ae7023e07244418d3687fb297c51b8a6914ee08542a78f171e3616cc78e42218d120474041822107fa047c49c86030a4d0ff652f8a470c060d0e86a8a688443072408e808304421a2437d87c51d52112c0158029003e09940a58ea908960f941ee811f15b2270411e8ebb1d723adc75e847100be0ff41ae834506861b3c3aa8c2890af3aa448084468f8b047c3e28a0917a62edc4c48495245e2ddc58b8bca8f8b047c3e28856927324ec2f047c592721f1449dd1b513da43544fa49398bc21f1669b86c30f89215e0e487b1888e112406880cf005600a415780b48df7297c52390d5066629a2344c0830392063c224844701a2033c23e87bd023a1a2474f8ae68d13020c0e4818f08920f9439345e1975243545de411d823a072404185e1031e1bec36286890f621b140cf88569157066c1ce46898c061b143d886888c071b143014689823e1a248da8dab0be617743208b7309691a26362819f0d111bee04186fb115618b4225847d1d521ed43f786c312671a3c5e390d5176522ae37d81c90bc2063c08e811f01061a6445586c30a8615e42718901033e42145d649018a863732455c11f1156067c4498ea908960fb434789010be6248657c85dc920342745d390d5177522ae08f86bd112633cc14a88a1047a0d7419f839f033633a40e98ba5042a2cea450c9ef21aa27e2449cbc121aa2eb237dc5e1023a047c0418bc30df611f4225862d06662dd237dc083023a047c2f081c9031e2f0c37d862d08961ed43528b6f1107138c5b5486789c610da37dc6fb0c5d1f162a191108df71b0c5ba468993d243544f845e18106111c22480d108fa00ac01485e1055e36ac06780d1039202d22f0c08308920f941f68029088e11f406780d1023a07243de80b5052a1a2437d8b1d06120b242d68e9f19e62d1c5d685e1092a146435983c48df71b0c35e8a7d19e607245d690d51a191a260e4844708fa1ef42248029019e034405a8b11052a29f433f829519e607243e284e51a19180e2a1857e87e7192432685c4847f3144344411d8106)) (q (ReplayFast.packedGroup 6 0x19e42c685eb10de213a110c9af044124e62f5893896970e7c7e7839a95d70c443134221958e2b941108ade9307106c2d5481b93062b445a5881b18f2153456985f70d6a1aec31d83a315d5206e40d8b4b15a52d7e3478bc4969728d42f28afd948616a419f8cc4946726bc5294939927228f420680c701920ef45194af99c1e28f62f58939083e28f24c1c1b50336294c4d28ad115f22b0424a898295f32de43f389af170d213e427914294a72c4c5108af9134a0b4c0da89cb15fa2c4c29f8c790a9a2d2c5294b5b8d460f6a59ac8a11669294e5298a3914a92be64e582d315fa2c4c5358af914d12c4e4e582d315fa31e42a68b1315ce2ba42fb86b516b318ec2ee4b4ba1fa078a57ccaf918f12cd68a380c30a4d2c7618884850bee18a257ec1b50a7e2bf258bc47b08892c4e1698c790a9a06d429f902f07460e6c19f873b06b52bf651a85e5232a290c20d84090cca0d3c1a88fff088a14d257cc54d14712bae1ce8a77852a177a169c2d3142a0b4c50b85e3143926ae53487e313561f9c0cd8a6b148f1794415ca4312720d3c1a8913285a720ac1698aca944f09bc2e542d3948e29dc57384e3092a43544d28a270a32066c169854d14e129de523919707e229dc86a87e705a647245e64a77a45e2f2a523c9a5148e2e22415c82b158229dc2728d35096612d41f8811911ba1a143388675158a163428185ab0b9609e421a4aa992e62cd253ec97316c529de4d28ab290af13a41fe482b9056215c272919707e21394674819b146a17847e84a71946a19f42e584d7202e3bca42bcad1092a3524271851f033614642a6868f10ae2b3c2f2867d1486199426b4a658bca46ba531c54d233d297e2f285ae905720ac4d285e3157529761bc819894b7085c1e5482b934a2ad2228c45108aa15a415e882b0a31291e2f18b9a948b1aac0f14a27944e147c5d24a43946a1d342d44a4184b616ba4cbc5910b1e265a427c40d109d28f651a85eb0b4e16a42069013132d213e8bd884f132d272e2f589cb146a3f924e5c5eb10de272c7f2486f8a9617ac04d886e939706c40d681b50b22163c7ff89cb132d28d63318591127528ce1cd839d069e26d2517c0c9077928b60a481e2944f2e9424a8b8893eb0184032829093e7289c4da42ab93160e6211bc023046e0aac06949b5936a265a4f8c58b0bea177a4f6c5cb0b8a09c430a49cb8aca47124e4c061086526d606482ae935b0f5c14083d89357147c52c49a5882e25d24cec98b0735265e4c5802d132306c449d498b869e0d440164121888e0484270498585ea0aba4c1c51f158125fe1f2844492ef19ac34c834f0b22199a4bac4990a9248824b9c58b0bfe413481f49678c7a0e8c2ef851b11570a54455494b867e0d6249cc5a7180e16ba480cd85052a0e641d187b08a1f126428748a1819a0cee105833a910717ac8e946418cd617ac35745e38a9e3564777819b0c8218f42f186b90a2b0a5428a485795a6206e56087e78bee36143d885dd052a0e8c320839d0fcb066c28f47b18bee177431d86b68e7704340f146fb87360e7c17f8c768c8b0c4462d45e1847216aa229c485010a114a285c3110c5112be2c685aa86670afc1af42ed87ca1122110c54f230504d627187f4816b08f4858408f8bd6169a041c083128602d409a86fb066611241f28083011e29fc285842e811f04d405a86fb06661124047844707da11f433f91f305d904d637d833308920fac05a8083044204d457342218666088437d844708fa11241f283eb0fce020a110c6fb0666112400f802b016a020c0478265095e111c22483eb15a200ac06882af018a007c05283e507ba11f41108ea90d56143e28584c084432edc5048bd316ee08f4110854f0bc23cfa257c3330df61124015844707ca0fac014847d019e020c25786c51202070449d86591d5a143a31ac54f0d71143e3fa810d098e1aac31744af86661bec04189010f610f2610981d2870b179c6e642d18bd2457a164c67d240502d61648083016a0b4422483eb02690b4657d86bd0cda179c2a386af1d52112c0158029003e0fac1f282d10a1e1302164c083093604d405a419f847a425a09ac4f715f902d604189430df60ccc22483ed088e11f409a80b50d1e47cc53d40b58df604d4199844907ca0fb41f5844708fa020c0cf80b5070a1524263885705920a548f98cf30bc6162c5e842c98bd20cb406780d1077a0b640ed839c816b1bec199844708fa067c1c284490052033c0688135016a0a541648cf323ee2f0449c854f11050b2637d8333088e11f40cf8385019e112401480d1016a17a41f283ed07d6020c2d68239059218d435284c7021a455c49c419f8df60ccc09a8083033e11241f58549011e111c1f6847d079247cc39d858905a61914522823d0c590f268f983c8833f1bec1998135089200a422380cf0382023c01583ed08fa067c1e4873b10360b4c5228997095e266a39dc68f17650f263478bd0826b1bec199844708fa0f2404189430df60ccc224801f00562bec04181350e76152427a921c826b252c45086fb066611241f283ed07d6007c0158afb01061f942a4921d098e138c09a885714b628d453288cb0a9e259610b857290af17a42d347e58df622841998447089200a44a580cf01a202d42f4844907ca00a401587e5172628623f2c29510ae1f924a5c6fb0666) (q (ReplayFast.packedGroup 6 0xae444b47e784ee17323a3cb51078e085c39d892e8d5f0d243378919073e198480b85ca8a1f1cec46d4385a12e12c41af437d867218ca1a1c5e70d5d08862428d3083cf08840f380251599088611081e715a108863a3838506fa079c01283430a1e41b411085f70d7a27da287c5490a1e0fc411086bd212e08f452c87e714d50d0e33d834313ce275490389db0fce465c4fb84e320550d0e1a18ab4870b079c2a589f30d320e1456943ad804e26421bec6690d3206d429f867b18f2128448c85610ac60eb41a483511c1e265c360837d120d273629f81b5087e04c44c541e7a31e079a4b3c19b03c5243e27b8d86920f0584483809501a60ec41ce8dd706f60f52483c67b088a137400f84f7145923be1a8893a90df014c5fa420d8a960e120f3c025132e079c106886f11de178c56c48f5a08e177a477c9e917522d8458e89af175521be5a285e316650836106886f0bc626bc572486f932e0834346c9af1591088633d868c841b079c4cb8747041a08844b389c1143a08f47e68295129615de2a78399073e0e8c0cd86b90a3718f428d4221932e079c3a3820d158e17dc437420d8aee08342a7867b0c36259c51b8221047a15d42b884e311de27bc47a48ef82e60d7a2bbcb21166e28c44e6823d212e484424083f116521a94287440b890a15da106ce3b13a1079e01286990a960e140f38adb03ce00944cb820d20462b0c56c85f711de2ada106c1e7004a265c54e820d081627f41888906881700944cb81e7153a08342fb840b11de30c44ee440b804a152c10685f70cf60c44477890f093213dc6c3812d081606b40b084dc921f296c48148ef8a9e411c51a420d93d2083448741e78d32152c1c2899703ce2b242f18ae483cf079c4e08967145d079e517874711de152c1888967120e408c55d90330336287411e8fcd058e0a5404081e6920f152c61889072066066c0f1810d21ce2392483ca5b120d259e2a785890bee1aec4b386b4947f139c08c908c945f265c56389f38bee41b2477c67b13e626cc3a3899711de28bc51f8a3721c623d251fc9970e8e23bc51785890bee28d251ec5010d2528d62a786bb2066177c455c3a3115528be6188a9691df23bc518823d18622ca4504c11906bd1d1e33d850106ee1a4a282c5050cf627ba0f3c39f03ce0cfc894440b8cf6152c33484990a1e1d1c09e840b123127ce28289ef86fe1a4a4f0c3f10b41272e2fb8896936b19c435c49aba3661ae24cbc1b50a7e265c63c84a10ac6158429a8445003e149c06180a503c9265e29f81b50cd219ec2508cdf1c1e10fc48c898b0136079248cc699219624ea098c1310136079a205c40b1315225e2c485de90eb08f41ac4849823246d240dd02313c11f4e11e92108c830a0c21943cf83c60b4e0f2824f809a0522110cb4f090a2c92012c025036a08845298af90442009452981b50a7e269463c88a1049e2d2c332865906a214d423d8445003e078c0a4850509ba05f4349424f934a31e452981b5146a14fc33586990cf60df425085610cce14d41a8881a8443093c0128349036a1d3490c839f05fe1be4335822118f222841de424f804a06d41a4893b0046093a110c53f036a1a641d983cf22be451c06287d3075a32fa106c31114b50096012820d0cfe0b4c11089f310ea1a3c8d08872844300945608025134a083433f82d3069219cc1108b850d0a142e274873b12310886012820d0cfe0b4c1a489a5044224045c34221804a083433f82d304420d244804221892a19cc28c86850a9a33a45af84e3033629c2012c20d0cfe0b4c012854b082617ac51e80250c82083433f82d3069240f43644025841a26940128d75157500964d2820d0cfe0b4c1a48263044227cc0118025136a1f3c1d191ab1aea2122110c9a5041a19fc1698221112e0d242fb8d7513b22d54242850b207a2ca244bcd7516fd08864d2822104191cee1ba9000844335d42a78a390e7508361068ad11396083411082d3112e27cc1068221112e0b4c1a48263132e2edc2a789a517362ddc5ee848513562d441b9892f09ce15c24d5cb7717ba1214504850b0be617e48f98bd8844328bc1108a1c841b088410689ab14b228bc5d249ab939608344d582d316ca27bc4358a3f13e62ee251fc3490bee1214285903d167526ae1108a2f147e26ac4d78a60935717dc242918f1352142c518420d841a26ac169887b13e60d244808bcc935726941108a2f149a12544d5437386e6400251ec46115f627ca42ec4e712c908364d2820d05a6435442e8e3b13e62e72106c221134a28bc86a89af041928be1a48a2e93e70d2413189970bca291c8ca89f30b5128ce23d8446945f0ddc68849f3836244b24f5c2590b55093e1a485eb148606c413189970b4e16a4206824e927341dc3aa484f8a9e066c813482b805a26d406483bd0f9d098e09d826306d9206e222801f145908861aa8b13231e088239dc5e316fd08865298221036a31e47078a3d166a20aa110c81b044228cc39d884f0bc62b242fb8a9910df26e44378aa68e7728cc110881b14a61cec2f189390cca2b140c7854d22ed24e653e8aa912e62ec458e89ea90df1214285473b8bd621bc49c81ad082635b42d389f30cc6265c51783988443206c52989a5044219e42c68abb0e762aec8198ac68e77066c563849515fa1a8c355901d09c61cec25a484f94a6) (ReplayFast.packedGroup 6 0x1534450ca3915791cee1a4873b11420dcc164890d09d2456c45f490da2b6278a450c2c906e60d2439d88a112032aec274915b1259228645088ff89d2114447348a1a2b62af21b9c37315ce27cc574481b804a15140da88a11696149c064881a91430094450857a917b3f5c45e4373804a1afc5bd82c9804a0dcc16484f3004a1514463c6c70b0522be26e8c5d09ad0b2646380250592224e2a28d8885930b241b988c7115e00942a288931b0d23262e985d714f122f62a284112072127446486a311fe1182457c2c9117a22ba47fcffd0af523262a285828bc706d429a42c9859200942a288c71b110b2645e88c9118e0dcc33680250a8a30c487884992046178c09e812d09820e04164865902423e7a164c3f115ce1a6447f90970fee08f416490f320d923fe4808a80919300942a286bf0b06231e1b984f30049231606180c1077922f61b9909b004922d61b88d42915f488c50f487585f20ef21b9cd4906e521ae51683668967128c8b783ee86e712cc1b980250bc6151455f8acb092a12d408691cb03c52136351846090370d241a88665036a14d44e683ce86e7009435f865906e5178e2ac8c788967178c40d84b29057282c11e8a80903700943f1c6c70a8a30ea3e2c54d0af51e7e2a2863b89f63622259cabf004a12cc31d474787e21abe27d842e8c7728d456544b3892a13ec259862d87e210ba2f1c4fd004914460d688a086e7144480e419f8ba217d448340958a92130a012c095004a067c56643578b16177a0cfc19f012a00941ab90231a9213ac4704357833e02540128d490687139455b41e789d6240a0cfc991012b067c56881e70686152404a833f06ad0d0e0f38373033e26ec1c28ab483cf067c04a8349142d067e04a819f03ce0cfc1ac823d1381079e0cf809506922872090ca330241067e0cf809503ce0d441a786590cca35242a484e32312130c260813d080e00b20f3c19f03ce352427289b683cf079c04a833f10e9079e04a8349033e35242728a12833f178c1a18095067e19940f3819e8bc702541a481e70b121a3c53d85dd0be6216a0cfca370a9216243164095812a067c4dd435789ea47846c3419f86ae1264521819e8a4b19f4333850f8b264802285c5e7082211821abc09515a20dcc1ab8343033e025455a83850c76279c8ad89f6870b08f41c24357812a067c1a1874706e619cc2c4850b1582125432383571785142e04a8ab4875b165451343739a920d0a0cfc0950a161f8c1b985490cda067c1d686990a4a138c24c8d87098204f4164850e8a170dcc09f836906e2067c1b9813f0ce60db43a681ad0a920eb44154373812a0dcc5348b85033e142c6a44373812a0dcc526819f0a4a15de27184e9203e23221b9c19f012a0eb434c85250aee0dcc1b885e306cd18ee4ed84e9116d15de292819f012a0eb434c857706ce40042f1c23921da19bc2e9863b09d21e7c2f189168c7719bc4268b830bc727bc5164577833e025429285770bc60db42718285086d178e27183b90266043428b85d30bc642dc46f45e3970619f435781ad110e46b426c90bb0b8915de292819f012a15dc0b1813306da1d340da89d08aef28d45bc84e9121914966a4819e8a1f39cc533419f812a079c536809503ce0d0c5e5813f06da08e42a487c4812b21ac04a819f135213ac27285250a9e143c40d88bc8a4b178c04a450f8ce608f435c83a307360d640cd903088a317dc4cb419f90d6143c4d484eb09ca11440cf8a1c88a3269c81188ae833f162443589a909d6138c04a850f033e15248118499098230c41f888c508a216820cfc86b1352139404a850f0ce6153c2bb9017031e1ad42928a50812b21ac31d809511fe15248118499118e26a427184eb098222d448883f1033d231e28788c70c7523fe31d809510d6143c46389a909d6139447f89d9047a279c8a78b7e9353352443548c7812a28523ddc6c50f7518ee435850f118e28d431d8549137212644f0463b8c7635d44ec463b8c76139455948c790d6143c51a89a9148e292c81188c6948f139431d4a35836a28d463c4a438a922782463c9a9118e13ac31d49e1847a278251bc23d138927861af8359021a190c4f084c6946b158c5a5450f946a0d0c6ba850e905728dc1238257105528de24e8d1d098528d609f8a318a9228ba3e2c4990f8928be27a8d86945b091c12b802c93fb164c2e5450f86863524275850e93d30ef418383030b990d0e1a1899183ce009456e434383ce2b541a181e7138902560da839f0e9a24ec80b81b5073e08d4015839b076614fc63c84a10ac214d411b809508890d0e1a1886b067e21d44c849e786f2350a435c1e710d62b9c0f38cf3052a15dc565499183ce2882435cae7036a48ec1cf434383ce0d0c56a484f8bce11aa3a3c1b51696228463c434383ce27140f38ae713ce1d1c1a483431a0a213c3a6434383ce279c3a38991069227a41a48d05047219bc34c921116ca0d0c5dc886b0cde17dc48385d117de2ecc4f7c4a30b261ef24f4c37106d126461a489e88e8f079c4f3874715ce2b2c2c48a350be617fc8198ae3033619f44c84747869206d490c839f07460a54679874686871b141a149e9836a1d3480649e783ce2afa4ead10d0911274639d890c932f175c483463b8d1228522cfc6850c76167a4c8c3490cde24641cf8661202e171a483d0ed0c4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bf677e8a750ba22a0248bc4e509d2245a536c66b0cd219b478386690cde3bf47de8a6c9e27260408c894e9de73bb42eb85d31de5246e27284e912353c1e5c88b9d0ba22e5a77ec66b0cd23ae408c89310ba22492779c4e9125131de773864d0c92193c2e285cb09ba135c182820908fe31da777c23917cd3bb6335866d1dda2e2e2ea85d717153bb6335866d172b2e3c2e98b9485331a8435382989dcf1924327806309b93b96271901e9db7266c2e889a09dab1aa46c44ebd8c921a84353864f018a3aee7fc84d69d7319a4337892b023229ea75bc6a90d42160a5d4c041175102f607480bc992f19b464b4ead903600b2754c2a9073d02a602680a89d43095474fc5ed0b513a66145828d00f20e02538c20514e108762b6821c9d2f016407082e10549362e0158023003a0aaa034cd8b00d1263e2eb898e9ccf19b434b853b0d59305e2a48c16964b01145924e65a1e215042798e4780aa13026f9c5f70bbd2d7e2f68b5e9bdf391c6f78df29cb317ac2d74e5581fa04042984e4f8a92131a725c6a903c5391e0e88df29c873e242dc8f449c7f0b8c708c5b919c5383e33e83ad13fa00b2704c0d700d937fe2a7851b0d6937de6fb8f5d1f8216f47e24df79bee3d6c2d98f5e9bef16e42da8fc29be7393c0e58e3e8ee3089c23b87709bdf073c7764ded86ca0f6a6ebc3070c291d0638587409bab37cc0bb816b1dc9370e01381429b5f0c0c1464daba19e0ab26d0c47b0a561bc26c6d0cf092d362e83f83129adb0b948494d618a8213cc2c14d3d80fe01f471e40bd85ce02f223cc225057211e269cc1651c4934d639286f29a6334c42dc8f350b363eaa698cf230b363d5a604c0e718113446023900a9a1f011c0a44ce399c610ac007876b802a1daa686c3e5162d341672a91ec99cf1a8c16b4ce58bd20b5a65fc3790f75156e2ad8578996f03848c3806c98f30c143084c7781a601dc21b4c7180ae099251ec67b1479319603c8b628b3f175c2cf4c5b8cc214c429a83ed162d311634b853f1b99276e23d8442916f199432c84da9167276c45b84e5116530ce4f289f909ce23024edc4eb09d2276a60bcfd30981302e14a8c00980f129426e4bf9a2920dec86e4bf58d8a0f625e5c69723252f0e02b8a5a977b17a48d24bb783b607020fec1fd23b92ec623a8c28975711bc6144ba987be12c41ff480b8a7648121d2c3a507891ed603285cc832319ec5d488730f6a205c27584e509c6032c0638021003219f485285650322050c65487988323018c0308021003206440a58b67101620425d4c8730f6a205c27584e51002408c3c847b58f6a383c40b4ba79dce3c1c7084ba588ee088c3b84ba39ce61e825d0c5bd233d2e7e20b91949017105c739880a90f713d48c4487380c210dc707887b173e1fbc4394b9f9c1e21ec5c2d1cf238a15345c24b93a0ca01b25c6c0a305b92e1603285cd16ff17cc8cf4b7b8bca105c8a14b7984162f3c8d283be96e711bc7334b7185ce39925b7c16523bd178e29f85e28a17151c2854b6b8bda1efa5b4c20b182d00ee06d803a955314e455444518a7e11423efc5ed0fbd2d9e29d8dd494a71a64529446580b646c2231c4650d56118a3b8c5bd0ee21da25b2c16b1cce400c0a9801300064202488c91100490cce19983ca96c7140c21b4b61865a0944149432f865e0c7c0694b5f84aa46ba5aac5a710aa44ca5a7c495168b045c25a4b3b86460f4a59bcc330c5d2cd606680cf0c290c961928b298c1a18ca20fc5e5083e2902592c0eb0149103e2c7840f0b4d069606d81a4962714fc5894b218b86199a58ec3a711a92c4e39d8535197608140694afd99ce0eea57dd1070b8e2be630682b495cb01540a44ac9946a00b2562c02d03622672561c4a307dd2aa62ac8d24954f3a5c6fd91811bd9244634c891094ff19f47504a7d8bca16a253cc7390c6529c6105839a88a306cc2284a6b807a302a534c34906d1299e100810302c1298614e8d9294b70f940164a5994b23aac6f7816b1d31296652c8df702e23b6a52cc16502ce37fa4f7c9ef1361294e01580270d2e071c84380cf14972c6401f4a4787d6110a463c8c70d71290e3318655235a40041b484d7041204ac0b04619860e186251cc43f08c128d629f84a9036628d451bcb170a6928d629f873b0a6211140d98ffe944f06bc2984a07806a3982450c8a1154527de7bd8f2d05723d9a4f7ca2b053a29fa4f1c5a90cc6163c2c8836d13b304ac01649d186960d3401644cb89a2132c33349cd89421cea4e1c05d237527061828272935305dc5fc49a7874e1ae24cbd13d06da0d2c0164991954217fc54f492d8a923f4c016812d098524462a28d8c921b1aec81f8bb30a9e2f1a480c09f221d23fe2728a84918f19dc57148bf9f1e3dec1e18f04917b382c76481711dfd22861d38a92903703fc08086668f8b1a940f1473b8a7e14ba2c0c10509b9149e1d388048a23024c0f24451895214c21c2c3b118890dce2a29158826300942a282c909c6231c098431786f61a42098c2c909c600942a28d890592138c01288bd06e60b240128131062e456c50343179386138c3e28a3882631cec1b982c90262456c5724131804a22fc27185450b021534288881b11420e140cd8b4b0a4e078c09886650cb203244c58405062e10c21c2c451204e0e1453048bf9202138c47f80250af6) (ReplayFast.packedGroup 6 0x17403e86130c121dae87790e51c5616f43b5842a96430e6c15a47459c56041c082802704e6040c70c86130e8a17ee2fd8e2e8e8b1da46ed8c03180a2c8471b84770b6201f40c0870e8c2741943098e3705ce415a309cfdf20ca0b7c010802700d2034c83f82b51c420b8471186130e8a40c2309c3390c2541fe16f802120ca00a400d8027180a300c4c584a520d709cc590c5c11641419616f8021004e01a470f82f105c60ba471b8e231c4241941578d230c29419670f82f120bf38dc7efc47d1c593dbe2a68e2d1a7600a48fa8fdf1c463dbc71b82f104f6387a7efc2e71ede38da381c1f30e0537e628b85569883037c0bb806a88cb1194212472f9882160a034c0691c5517ee0738e1a80d338bc23785fb1c2e080470c807d03d601a470f805d1c36039c1038e2705de43bc87282091c66033c06687030c3610a46fc85b10c2e38da2fdce2f1c36039c23780691c3e01740f5872f1c4e080c70c807d20be17ec0348e1f05c6388c7178e1b08de039c5b28fdea0bf01a48058e1e8e5f38bc70d846f01ce01a470f82ef20161cba7efcfdf1bb5417686782b480d3386c034905c98831aac31c406980d207ac0b580df1c2e38941038201041209dc13d8e271c3238cc70e8e2305ca01f401a8e2b08ea3102581c0e51c3501a6712827f00d22c0c85781eb040e080c70b906b02a12c0e36e8b0320b90c66173831896072c0c82b406980d2386a82ec7691bb5415e8268e2280d341340668e231bb6389c1e182e501be1dc470e8069056e0ae47108231055d413613d8e248633187c18c504181c631027d5c27d1fae388a3b4c27f1c491cbe0fd805b0e5e43bc3668d2d002209a2397c00b001a1cba3a2c07f1c56017c71a80d5018a030406190411bb606747178e1b1c4611bc31182e10572415418a81f30e8a38cc39487691f5638c2823c46f1c55410671780350b623984715470388e21c0a81ec177183d40c671282771c390676030819ca05701fc17590eea0271e0c82f476983de1da2807c4cf1c61402e2dc8e349fff00d47fbc0e300d9173e2e7842a9fcb388c7efc2871c4909b6074826c9fb716e41344fd78aa638d2663c4770851173e2e785d896e301fc8db4a079c42414470c4769899e385a38fc42b002b00543b4460988e638ba0c0c1811c49154e5038b710b660b9c31080e908de017c663842b0eb64394388871f0ec617642ed8609091e340c2a990ee998f188417380e90b6611bc02f800f08521d6c87287110ec643bc2ed848f0aa70eac2a9902e940f16cc237873f21ca10a239bc7370ee309dc71247379c6a16cc5038e1c8303386c0f581ed03e607c470c8e331c4e299c0b181811bb638ac39b90e517ae45d239bc2971c42299c39b873f0ee2387c181827704f60de470e8e23076a089415c838322351dc614b8e211c56299c0c08ddb02c6018c3b88e37187a2f3c1e083cd1c460c6430d8cae8ee31dc46fc8007198d3f563b48e2a9f9f228c45284e511593a6e0298144970313a42758b80868b17a419683449bdf37bc74d4fcd91422a347398a8b953a0e9c5454a8d953e0e9c5464e958c220a4a6fdcf051bf605bc76b4c33914223fe61983a711fe3cfa619ca9709ca2a6a486d041121905d60b7817502ee3a52447c0df111d09ae626826b1af52cc65988971023e28ea459c8b31865289e29f8a269f87152c2304fc187be415a7ded20d17a13eae237856f091d3e7e6ec8db10b7a34aa7bdc04d02953af6028866b0cda3af27b3c05502953af61f28ebc98c3038c6304d1f9a3e16d42dc8db49a3f34bc2d98d1e9ebf41842328f5d802610927adc39f04060e624a4c8a912fa04644a44b1d963a235a7abca17137608f45664f3f874e2a2279ec109037d3cee10b8c7286d728b41b54f3989321ef279ac33705253cb6321810d0b420fc46d24f258a960792791c085023e076278ec25914c936262838d889e37105c8a186ab19191fd608a87f49e3313ac6a44f178a0e483a77ec41719193ace2f3862e9c0f0af415d8eb29c0708e416a4de39dfe05ac7704ddd82ce3b22349c6931c06377415c8de29c070aec15e8e029c0309fc2e54de18cb2486a6e6c1cd04351a4e6f08e01057e381a27cc67b0d2506562f48dcc82b704a40ad84f903293bce77682a905553bb601681bd13393b9e16d80ed01450d1612882d6821f0d14087835a94e7230c46d811f113d29be35086a70c7123264648a6f0baa29ca772c66d0cde20043c881190fb531de07180e11ab529b6040848508ad232e7738a6d1dca12c44658119077219a4271866b124a31dc8a0892a9dab03a418948cb89c619ac334866f119629d463b914114f5232e33784e30cd613a476a88ca9dcf3b9453684e30cd219b47768ee712153bb60b98a6d19d508ee11d8c829dcf31dc85a89049dab19bc33488d318ee39cc466426b94da35fa037c26b00dd3af622c84229d77038c8aa4eb9931a047c5c44c518d421a9c77386490c9e3aea536c4e30cd619a43378ee518ee079c5368c511dfa3ae2628c66b0cd219b47834a6d94da1a843538c5094db138c63b81e71daa29b427182991d7a033c63b86a10d4e2cda75ecee71d7a034a76ac4e31d6d079e271866b03ce13a47768ed51de6247c491c5d512453bb627484e5122e174c48a41e789c619ac3368eed1daa2e0c2e981e717012e0e5c184eb1209)) (q (ReplayFast.packedGroup 6 0x223e4a4888f022e047c466488f920a0454528446388d614f422584628ecf1b1c8af40b189da1d9c39a90990e3a109405c80b104350ed6103830307691c6e0b98c090e360492426cff708de46423c0c29d13e11dc60808b7c86d70dd42a081390986199424e849f06d51dae2f48e668ed303f40e04745809a028a39bc6a50d56442a395c66f13a2292c333471f88fa1c5a38ac02b05651b6e7e084770db5069e01e80d9039a416c0d3470f8eee16aa36bc4850c491b363618fee8c2717a4129907a8c132d5442a8777226629022fdc6c50bd23f722dec5ab0cc60db22d6c58d1305154e2c985c48a4717bc16e45218052007c0a14479941627e424289d68857245c5c140f381e639d472d82b91cd90f3635183d48633174431242a580ca0a92174c2e916e10be66ea8dfa84bf0d34095825e85e3105c2628661232909a62f685ac84cf195432b8d6483f709740a0836c83eb1a9442641818bde24020acc061085a24b2083c45905d9040e07e8bb681e703cc7b082bd1e5103ce15f82bb1e4d01a60738c74805f014452d401188b243aa000c0011c3e413413440019c4a00041748e2105de389c03482e31c46040c70b81f51bb6386c0b580d5079a004470e803520a21e0470c401180020b8c1408e228003411c0818e1703ea376c0c08000801b0d241b640018002004470f800d00fe01f47108e19072a441a008c1031c2e07d46ed81810206385c03480d503ea376c02c8011078200bc36e86e30e16386c0f7888f0e66005603e81d6802300040818e170022041c00a402f80d203540fa8c1f1bb5005600a8e230206385c0fa89c31bb500560008e25079a0034008c07f00fa281a006c1031c2e01a470d81ef01aa07d46ed80592371000603480d503ea376c02c81031c2e389c0fd800121de34b485c800d1c3e099c0088158801b040c70b8e2703f607d46ed805900d2035400087330dba003471480f3005e00d470e822900d202fc00a8a5b1c5903ce0818e171c4e07ec0fa8ddb00b201a406a80010e661b74079400d83ea376c01b80f28003000400682f11c3a03cc36e90a104ce1dc470f42f19c3607d46ed800b0206385c03480d502d62a1a079c1f51bb603cc03442a58452404a081c269020638ac15290991c5e11bc8058428854b09a408186dd00d2386c71780d503ea376c81e8e31099e38ac719846f03e6307c152816305de38947b78e26854b01a406a82f884d301a40fa80f080d301a471540bb806e3fda034ce2f017601a470f82e303ea376c581846f20161b5a111c523038101a603483051c6e02ec7178fd71c5501a67178065017601a471a80d31c56154c82f40bb9c4638d408180bb0b7238aa05dc1f51bb60a9403285fb1c3e38ac71282811c3a088c01a806d0dba42648508269017610a2152c103054a38dc0fa8ddb05e217ec71584770dad0a9603482fb1fbe034a0facfe51c5e0a9471a83191c2e07d4715838785c611bc2dc826d0ec643946968c2686330b8c5818e351c3607bc715846f1c210bf614b83d283eb386c2b6856f201e38ca085c46f15e503ce06a806c802b38ac18c85fb01e6387c71580151c2e184c70d81ef05f103ce08582fd1c4201fc30982f71c462c0c00a8e1700b60c0c71381fb21de42e40798e1b20c2054c69c827f1bb5042e0fa8e19021604240138c0518060e1c8358e36870f38bc1c38ddb0e6e38aa1c3cfab1c550be68058ce283eb07d417c8e2283eb07d471b80151c2e01f4715861300d20bec2fd8387033a376c70d8e2f02d611bc847438783ea417a17ccb031c560c641c341f58bf638ac23b82f91c3e16f400a8e1703ea01f402d861319561bfc837875d0e3d0be601382f908562c0c711846d85ee09ca215c2f90856005470b81f500fa38ac309846d1c6e389413f8e351bb616cc387446d85f2009c4e0442b9c56009c23b89c11c6d0e1e00a8e1700fa07d407986130d990be671582f9063311bc71742f98bf616c400a8e1703ea01f471586131c4a09fc3878dda854b1da470f418182d6386a083c1ef1c35040e8268e1e802b38ac00a81811c6e0c1470f83011c42089c3098103201609a2081c015030238dc0818e19060e389c1808e21070e041c06880f300520a94395418185f21cac00a81811c460bdc70f82f51c42089c7ea42f98206386400a81811c460be471382f51c420e1c08380d101e600a4152d0a320fd060671581811c3e0a946ed80590206386400a83031c4e2c0c083807d0c2611dc655874306320f0c70d431996060c6471a42a58206386400a81811c3e0c0c71382fd1c420e1c7138e1b07862c0c23c82791c3906063048b03020e01740818e1900fa184c3b541078206060470c40159c36041c71b8609020638640f687451c3e01740818e1900fa184c0108069002a034c06a82a50e2a38b45908e2701e600a41df83830356145c2254107802a2c847138107020600a460186151c5a41942258cdd0a422de20c0c1ed1c3500562fd846d0c26060423687451c3e01740818e1900fa184c65590ef20de43947ef8e371c5616f400a846d08552c868188fdf20ae1c540818e19074604140138b2103ee03cc014838720ff06ac28b844b1c59419622584450a7a14c282bc5fb020638640fb87451c3e017403e8613054a411e8238e2ea06317ec8184b2196423882818ce37020638640fb87451c3e) (q (ReplayFast.packedGroup 6 0x140c8c647a38a82141c8d38efd17461e8a69dc1f304352e86852854d00c646b41aa84ab00c2065c0328021003205247658ebf239e2e843d14d1d827e393c41cc66506d120d60328061051d18962f28fe28beb17d4312482f906a20bc27185011a9220e2417c063214a46b42a691cf230620ba41ac835135e20e43398d1d231934962a08d889943199c1cb8daa98930de481a42ff85fe388a4bbc66b0d3225dc7534c13a20e0b525d6c6a70d4218ba576c61d0c463e1a232d10705ad02f623980bc81b7036c73d80e91ce1036e06d80dd1ef1078629f81e1004a071a007cf5f001e119251cc07b1c89282e2f48dc8940b3f4c26349ff87ee115a4e6cbc117aa2f4c71d8bac8e2b04dc26247138d2e199c254c4a9094e00b2384c1ef18111b562398621091d1b4615d8e928c6f05bc38446059bba382a23bc47d088907e603e81f8876b080c1c98f3c80bb016c02e8ede860301840238eac837306e42b18d24844f012c21141f79416201450241cf9c0e00020d2cf731d220aec7c141559f92187c7c040f5876e262c5a5406f940a282c2e889fe809f3b340378a6901ea32e477b806306aa0dbc1b4834d009e3de487b90c104ea39ec7b28f4d0072073c113805d02aa0f74516415581ee01f436886d50e26055462481231f1a058c69d404f86de09441b4834d01ea06947c6820702c2058c32c866506de3b340378a6919723bdc07b83551aee35e40278d8d1cf63d9401c81cf01b60aec60941a586d20d341b78ecd00de29a407a8cb91dee03dc03e835505ca07dc893804f1cf600e40e780db034a3d9431b90bf1e9a0334180805d02c23e9c0b181230e021ccc23b8f98809f01bc02783b5014103d67668ee31e0601bc534835506de0da4332865901ea39ec02783b504a2028207ac1ef02ca03d401c81d101b2048c83c86050e0a1bb404382b71cb60f12369ce6503c1181607a81230e0242bc65043b580de3c0c76680eb1c1a05c401980ed1ef2035453483550da63b8c65c8ef701ee072c0f6812320f205541e083c30dc63e3430283b51e991b4e0758f031d9a2bb4706422d880a28e210cd0050e0d01be03787190dba0dbc1288369069a07245348ecd1e0608b4706806104f20a0c7338f4d1ef22c940728a2d0a961c540f18f65139a3b8c0b281ef0da608648548f8c939b384421f8f9c845b00cc06f817100d501be1b4834d06de08b40e48a691d9a0d547818e6d1c1a00cc06f817100d61b7c83b812301ea03dc7718ef700c6384464d8fa3139a2f0c7cc8f9708ea01ba736d0a106de09441b4834d14d2018413c82831e9a3e947bc82e3145a1c547b282271fb63e62733c36906de29a41aa81e11cce3b3473d86590cca072478181651cb60a0c7bc4e679dc639968b88e109cb703d406d80391aee35e409187010e0a42bc376808705763d946c68ca11f19396603f82e121dd38de35586a30b0501be614803700dd119e36185430c72119c0768c0e9c0717b471b87df22652c66102847b207600a458c4c0f88ce303c2304b4f89ce2d3a391c0811c051b2e3658723048539261968dc09bd305b46f44e378b4e1ddc13085ae9c6b38d438e4a47948e1372719ce3312a11d06122825300590c4e07283130e82087a71ad0b90e0d38ce1d389529c6312647f548d391a63c4c08b811514ad234e48588ad023e234a506c3a7141938be7df8f150ada3eea716c34122012a460e18a909c572f342738b9c965f2cb42ff8b2e85df3b2477f81651dc10bae17782eb1e8106460c891888ea72f343a989a09c53072c6394e2784aa297a712c3a721bd388e32c86510cbe199482e4e218cc6196432f8665219e441c62b85c6826f04a409b802c9b9b07b46e645bf8cee16fa70fc66d1e71387603f8e968ab714e42ad4a35804e28d2098c59902610b262cc82c8834b07dc0d24c758a1a31d22bec6c70af9386e2f7919c8ed71b143b54bcb8bde2f2a2a9c67d0aa534460bd8d109c1300c470449fd8cfa27f270cc47d1e1d07f60b481fc9b4f13d46d34d3d80f634f270bc4991cc9384610090589bf7194c32d85cb0c1d08de1a782369627128458948c7a05e231a51ac01b146901c60bb807095df006c5774a398a7a28e261dc5431875378e2f68e489bb73a541484dd580a640a26e6c0d91b992d9e0a1814700aa2d9a111c20501fa07741114d398a563ff264bc5e9192d34d636283371b81338e335911299bb08ac62b4cab80ea024c0784c75826e106426247518d7a1d42613c7cb09b930162c691790b8a0c144e14c03880e13024b3c10d12cd2fd633e849909ad15f62a2857c976f17bc8af4aa983362aa2387c2490e1d1b3633686cc96ff2dfc31943318bda0ca41984b8396061bdc1cc41d3823e074a5becb7d17b617fc5ee4b7d8bee17e45ec4b799bc6382a2dfc58b0bfe16fa513c563144d2dc604282c68b2b165415a4b658826465218cc5f906312d5626e80fb115d2c8677c8edd02d63812581c30304e5191e10183bc895b12b43234af3a05e35242b583c6950f11bc2454a4b807a0ffc69a80888db7017c36d4327864e2fd24e1c47f0c290c1e4e181e504160c1c52590bb036a0efa525c9c3060e11fc31d8614948311bc5b24a0783de086a4e1c53f0a8a48524e0c173024914862908597203600740a14983882639624a4c01d004e051248bc13b0256143a480c36520e9) (ReplayFast.packedGroup 6 0x1efc12a88f105b922ee45d82d692f72a744ad90211599251e0a3800084071f3c3a6820313d1246e19b86c518920e143058632881b3034146408f881a023a48bc81b0289242621585d50c81141e20b85068b5709642d342498b56092426045078a0e34a42d58249893a127c12448eb823243a245cc8eb15fe487c585464192362e1c27589088493096c124802c8ab713ec64f855b088916f60808ae48b5f46bc35586a3180a15fa2d5c5ab0b5e198448b45a78b5616f42c785910281131e3208a5e884313ec21b440f8036108445c840f0cd6169c330865b0caa131a482c12d1c9d23ee27a84dc8fd30abc17a87e88e2b105c286871491e3367c0768a78919b09e48bc48bb824e0b6238ac40f0b4e19842c88714917316bc2d484210eed22a680d881a8bbb17744e8488f965625bc4e788f1164613a408b8085096a12540eb8aa91665180e8b281470002223c301885712f627740428b568c07180c4a3488f914e23ec04288b8902f44ac592843888cf174c447846712fa29444ef88171209119e2e98d3709d222a44668be1117508fe36189d10bce08fc2334915821a12e22eec5f30bb9240e48a84e512051c3e203870e94b30f2c1848b7e945b17a40c88638944f143480f4a0b8942289a1e6c6c5079a18c2169cb05028e14fc51a81af05a52676305899c940b40642e649e38cda199c34f84c293c3032c0c88caa93b345b4219497785520b5a0a0c14112ed27463618eb29393391c261472f8d860f14184872e898f1f24263499d8c1a032a40bc211102d265e1968a0a9317101c0164977825e00b2496c2391fa11ef63b887bc922f1aac260489b89461492446c349201a0dc412b88898e9a29a4442c0fd028921fe1058b4a90f73bbc29144f389e638c2439c6c30a86160a435c54919e120d604f8f24832715140f18e11032520b67758e1502d63c32284c3f1021a36921b5c50906d5205e19981d88fe70324261425d9caa2d9a125c4c70fe6127c24e825d049600b2195c31d0656032a408c74505a920063108fa88fef0b847a047ed818243aa3edca6703c50676145819d051d1f5e10181e28fab25241b64011802228123e8c01110591c4e008871289530044254471580221c523e6c01112ed1f260088dd48e8300443a04137802204da3dac0111c0503d600880f4834700440d1436b80220daa3b8c0110ee1143e008850e8a4b004429247af8022245a395c0110e550c9e0088326805f004401747ad80222f0a3d4c0111de51e9e0088eec8eef00443bb47a380223a9a3d0c011182d1e660088e0e85570044155432f80220cba304c0110c111e5e0088ac88f230044562478f80222c4a3c6c01113c51e2e0088a5a870b00441c2470f802224b22cfc01113a115f6008899688bf004451643d18022262a1bdc01113390996008913283c3004483941918022348a0bac01117dd04d60088c3c81a700447fc40cb8022034a016c011005903260088fd2818f17bc04f82da817f0fdc8f140b586a20d240a14065802221aa031c0110e1d018600884931afa0aa425440238bce3fc2010c143028e040481c4019802204ec4ec4011819600441bd80111fda032a008c06110ce01943da80b50032008c5d18021002205240318800816b006401180cb17460084008814906e220d2008c0cb026a200419480c7017e008400c8011014a33340f081e8802302d400889c9019604d440087d50a9647bc22f91c6816b45fc0ba4063902e22348a54011817e2004065832913921aa409a81e9002219ac33783f1066e2e8c0308063019220443d487a70f1a1e8405a878e81933b9461f406380c6323a032c80101960cdc0644023826a152464680cb00460dc427a8135032215f42a688010652006405f8411014a15240f484bb066e105c8d387ed00ca099473989e10fa10996442889b10fd019640080cb06520cdc3fb88888047104420b880101960ca403280610032008c132880101960ca400c80bf014a04d42a4813f03d105d65d18790826b2e8c09a81750f5104d6065813510020cdc5d1806102ea1e9c1e8823904b21e84433859e87a3032c09a83711746008400c836f201a051432c887a82eb032c09a837117460184010801922fe051427a8436826b205c0ba8ba3026a1e8c5c2413582ea2e8c40080cb06521e3c3c587ad003200840a180bf01421e643d7813521d200045d08873010a0f4461d879682eb1f6c00c80211746050c0ba90f1170905d600c80211746050c03180610f5e04d40ba8a588f5b00640108ba30286200406583290fae1f243c687ad022a320c52c84fb09ea21cc87487cc9907138c2748ca90f992f7e1ef8ba4970b13d40c84a5980c6018452c426584ca0a3a446c25901960cdc4468b851af222362e985d711192e16065833704b22212400cb85100127d622f91ee90031f6c40b80cb00c227d41bc84370f22138c27a83fd10012e16065806500c20dc414849658d8e0f6a3f9c96506d91fb63f991830fd920460b5816517bd05d60ba8de919051fbe29d8db281971fbc06588108fdf2e143f7918c970b4634280881692cb1994263482f84a2346a065cb85231a138c5d1882f0a02473c27d87a9238a21cc2a689648193032c06486149907018c03081751be205a46f5489ba37a460a448c1191061222644d8889190622426bcc5d510fd148e04f85229747)))) (q (q (ReplayFast.packedGroup 6 0x924335810f0bca2444011867302b6352447f86b70ffe17fc4c88af315a1056e011815a8537092408784131aaa2d942c786550bca152c3bd8413098e0474319844b0be6298c34442498492349408782490046352481188928493043c3238808847f35240ecc42b0ba60f3208dc5d31519043e011810f0d86046c2f28b11166e11fc09cc4fb0af5046e0878d251a92138c011810f047e046c0ec81390492174c447872f15160d244014249957213a48b141d9821e349408d8023021e08fc40680a703b2180c2e98d4908ce2cb427488f283b3043c09cc513203d046e08786c31a92138c19b8dc90c661aac2f98a630af1043e24186731a92138c08785e5173e182442a841704920bc438a866301fa24ec39b84870bb21772087cd490046120c087889306ea04e2087c8b5090630c4011810f0ba61a3c56c410f90262b5c50d8a9f155a2b7c4df8acf101e2574579810f010a08f45b8821507560ea416281d9212e0c3c52c829b02360fd42a89094916b008c6a4815b1127458c2758acf0ba62b32406c73906f9120e0118d4910121ffc24185e50c120d44406897315752036272868f15a120266a4802306871ffc2e983431599200e4b98ad8816f02dc52847ff959e139455c47d5837a23ba241cd490cfe1f54011867318661adc3ff85ff0906257c8108ad08fff19fc3398c330d6e1ffc2ee9021159d1ffe59f84e5165d1f5601186c51a920cdc0ad842b0ba637041e6cb811205056e03c8379066e0a4c1488611060a0c0c1e6402382b6008c3e9c54920461dd23e6c13f1a3a0da43e0c419080e167a3bac67d09ea1264349cb55145d142687581e887f7142412b824707f51a2650584a108a23dc20adc02302b6191e6a484e3112518b601484a3115d16663b88b54861719941a688ae82b7008c012830b02b514261b3836f0276167a1fdc0190b3e0da2185c023004a0c2c6a483370d8a138c1fd899d0c650fee1ec83278416081c26c430b8186030406283bf064d0666202843282b7120c33f86731a9230cc1e289370d6d008e0118f1d03320c94185815b0046352427189530e5e0e8c71983fb069214220ccc5990616056c01186731a92138c0cc85dd9c660f1c35c856b12b11666185895302b7008c185815b0b323524271872f0bba06661a481990a130dd428445dd874e138c3398c65163a3644542867d09322d54878459982b60c2c0118599033234942ee459982b60c2c2cc45dd89f61084217878910e609fc0d487988b332a0c54e8aa11366162414e85dd0bbe2a542f98085221218ca0adc30b0046056c1a4819906ea352427185098cfa0eb449d8a6721f21f2c26c415b8b32142418580231a92056c2ecc5d9078e408410888de8bb32c742758f3e8b3314241858d4911fe40844bd8a8915a226ec2aac29d19e5142618580230906056c243ca9b1e32235a0adc37502b5120e54d8d75152d06661928462827301e409c850d0331118e1a486f907f6191c3a643fb86921be46848398861722d4011422f86961f520d5c67d2121008e011888323920fc40d58a11127e1e1c4d141ab804617943048a6504724724204841b035616345f389510cfa12943e641ab845e16c430d80230b3217643888a6523920fc44418b7b0bca08e40d58dc90612324c4db8b71154906ae64989b7154a1ffc55a81ab152e18b45b88d210906121c1d590c8845f34d401141ab936e413c552402387f6008c0d5415b80f219f424c815b18ea35541d6898a8357349433989d1142d008e01183fb12b6257c49a823d0d12138c84b850906bd008e11783fb004616c430d84630bb22aac4de8ad9101a202454e87750e6219cc087808521461a4c1e58c73078e0754185830f075606ac2aa86fe8d2708546928acc88c708bc1fd846313661a4c6a484e314b215345fa4693842a34944dd446387f608f47e8835f06b2138c796422f87f6349419b866d0046118c5668aab137a19cc04286851e32138c470881706f2449433e8499184631d41174463866e118c33986850d260d7c08a87c1197e22c2349c33704721a4c3e988b08d2713ac6928f5688c70cdc11e8463155e19cc690829517ce0d64547833f0f820e62231c3370b9241b21fdc4631426118c1fd89568c5b2a5c8108ab487f7118c55b8463004616c4316810f136e2a9454b8abb10061ffc11e80851b8a0b1c7e8830b061e425c1af829505360c2427183fb07ea045440b8b931a0a236c03c8ddf1bca09dc349462d88c6008c31689b7154a2aec6908295053a2a141af8359022a0cfc46d891b073118b611e89b688c7118c316893e8fa70de4892462d88c6008c31647c18c660e8c882462d942228644c489a288c7118c011895512b6257c3e9893488c7047c3e084e30c5a20c2011cc31004626dc55b8abb142608f42c48d490ce6138c4398ab50b423f841f88d4f11b5008e0118463127e256c4af89fb1269118e011846307e2277450e90971431277623180230c02047c33f867d18ca0eb41c0814718e23ad2231c463209610ca011c023137a268c49a859b10b1008e011893f047a256a011c9dd07e2008c82586730d0a138c21c49dd90b2287450c85890ce617747ab89d19fc2273e63288c288c7179c23586a51ad23acc305843308c601cc13e80290f31008e1f8859b00462dd450c497d8cfa45e2478c93f07fa227a3dfc5e9065a) (ReplayFast.packedGroup 6 0x2dc0118ad311ce07ec10984eb0ae61534122c4f517e906de0118960816f008c6a48abd09d2239a049c093016e06dc2ea8a1a836f024c12240b7816e09240db424b87e21f0a124c58d0cd6108427d867d12fa1abc1d6827904ca46bc252869d0b02199a0dbc093036e02dc1258093004619cc52a8c651b222342113c2a50baa263a049c2270492175c2ea8093016e141c56b424b8a8231943ba4249844e02dc01180930a0e07ea113c0b7012615043ba8a270127024c11385d51572175442b88e30baa02dc3e1895d07e22162113c023157a008c11386731b22239a113c0b70f860fc40118abd10b22582049c093016e008c6a484e3084219f446691af0d461aac60285788343096c2d64093844e175c63291650126089c2eb8c6522ca02dc01184e3085e108433e81a1080a012c03b83ad005a129458784dd0aba15642af8dcf13da032c13885cd1bae395c91f40939a6e008c04942278046258405b8023044e0924202841518ca352427184210cfa01dc1d6802d094a2c3c26e855d0ab2157c6e78105019609c42e68f0f1bae0e8445c834121fe2af2124c6af016d089e39380b718ca06860d4842109f619f41fa8226816f068415585d5143602dc78d81a1055606de2eb8a18834302dc15585d5036e0684618841716d60a820dbc1a1049602da0d0c2ab0bae2b340d082ab0bae13ac63288e0834302dc15585d712b61fd42eb8a2711c102de15585d5049202dc15582490bae06dc44181a0836f0aac12481b7061e0d0c49f430f84920aac187857714990d0e50b8a110816084c4e741a18342293a124c2ab0baa092455c895d0ffe0ff408f88e3047e12e2187cb5f09c6205c33f84e509d625f4632843711663f3c47c827f21ad09261248c6505a70c3c27284eb11b50926124895718ca23c2124c24907e21fd463287a511b5092612481b78556175c0db424b882e12bc11c824b1fa10aae0118a1f00462b4c16984eb05550b4e01189610fea0aae63288e6854b26642e98992854325745678aad08a626fa14dc10d0fdd094e2ea8ad68497138c2c684991ac9092649684ae848b008c50f423f87e2355200bc0170e4a100a0fdcadb0ba62b8205bc0b71a9106de5668ab71432334c4ad41378cae19844f6411d9dc205bc7054093957a175c55b40238046024c09b811d0a9204fc1258419080e09442be411d8046024c0db8137065a0d141d4811d0a15056620b8a5e826f06dc04980230bd219fc19685fb0c7218cc20986a504a609140648137070207ec11f8029025a393c0ac8c79052108fe01185e9065a19fc0db85fb0826024c31c86a50e82081e2038c8c83f71ce43528011186222ec1508c57019e1dfc014837b01fa28ba0dbc0931862008c19680930cda17a431981b7049207ec1288345055638844178cbc83f7008c19681b70bd218e435285fb012619fc103823e836f024c3e98023065a024c2f481b704a20d141a481fb227a0b74154802d197a101c21941b780460cb42f486390d4a17ec049867f036e081e1298245019204dc3ba4011819204dc0a1802d080e004209bc50d026e130a0dbcc15144e0e0209bc50d180604da049c023036e024c1038181065a44d408ec633023a0a82103c093036e008c6528405013e152c19685230c661d0410382488127008c1528093036e17a44cb83ab05360d0a152c023054a024c0db83ab068a0c9488382b5004e1e62152c023036e024c1288345075619bc34c8349001a0aa414cc7af0f79081e0d8835108ce0e7a049c023036e17a433f832d07560b4c10380c301820314049829900ee0df44f08a2d0bf60b7416c83810d361a941de8245056a0a4439c87910b8600a421981e5072e0a92169c32d0bd22d7c12a85fb0825081e01189970686008c19685e90bf606dc1d5867f040e08fc6a484e3086e09e44fe8423085d081e011832d0c66182c19285e90c721a9434d8a6f0bf606dc1d582d3040d0fd61f388ae85a706dc011832d0c66182c19280cb035a17a431c86a507ea11141f281e3086601e41694207888e032c0d68465048a19f4241820704161f5c3b884e089070e74233c2cd03c9119633f8e990b86170433f8e9904de31941c082930f4600a425183ef085a22ba225c67515ad104e74c840f8dee0b5a1fac53f05e20cb459480ca8757026430941b7836e01dc6cd8436836f06dc011832d132e0eac319860b06870d0c6a441b780460eac0db43a9865a17a41d4834487572d7c70d87be836f008c4cb8c65036e352427181d9085e0c9433e8405082a032c1d6802d02be301a11fc4651d3106de0118997036e08fa1d4c6f704a210320dbc023065a17a46a484e30cfa06dc45d83a90c9e197433084a315f61e243d143a98cfa2c3c26e82090fa218ca178c1bb05e214cc3328a7085e306ec29a42ab88ca0a32124c32d0bd20b7416c824515f106de00e82451719056e014801b05560dec15381b70195043e04185328047043c12480230bca15245cf8417081e198448287768047092408785e50046056c361854516222cdc23f82f282b7092408785e502b60bc4131c263053709643c6415b82b60a6c124866b021e179448880230ce619fc6a488b308562034304885500360acc0528d35076e0e0447f86b71cee3d8c2da82bb057a3d147bb82751e550c3e46f84e915690bc6331834b069a0b16132919482b7)) (q (ReplayFast.packedGroup 6 0x81e216829083432afc3678aca82eb067402e81750256091c12b80bd8ee21e6433e81a10aa50176057819d04a2017405e888c837324ac5cb84e7178d0696715893082ab0f34739842a817b067412382070d4a37b202ec19d04ae091c057836304b209441b8866f07b61a6c3528207028a166401481b90936017472a854d07a60e8c2cb89b51035017632e814501fa0f6c360869d078219d402e856509b1017682580cd03d642fc30b8d3d097201740aa88b30e6e069405e86d11ee905560aa85a2837302bc1b883db0d82067412c82470d4a081c1b1859904ae05141298e550a9a06e41e983a3118d06e6057837107b61b040ce82470d4a081c12b814504a209641b1859904a603f43b885350d3a06e4014844508be0a4413883bf07a5117e35286a3209610b423542538ee21a741ed86a50d8205140dc84e3021a159427083d30cfa2f8c12941b9819a06e422f86110cfa138410583d288bf138c08687270c2e094e12985a31f4a2004397420786e204bc1038342815f0674128845f004a02ba2f8c1990be102be0ce845f02ea0cd4191828309a202bc21b44d19416195c3c740af833a095c123845f025609d40ba877106e20a0c1b1866f09a21a1c51e89fd09be008c5be80af0dd20fa421946e98cce132c26685b5176624ac38a8bc689a3067422f817504ae0dc4095828306c61344343c0cf0b56071c0cc82a507ae1a940f244d189c606741b88a3d04ea27f4141825904a219bc26f84d10f121a1c5748b7d11822494483892e89a31ba427184d122de452c5be8fc48f13384c784816b1dd112e601184b90b7b1dfc56e42538b7a1dfc1298adc8eff1744323c5d715c516f66a484b88b47452c25c445f833a0a0c22f8436897326845ce8bb912622d3c5e6445f833a0c8c13a837104a20964323845f15de0404393824704ae16f428084e30506043411c84b907e210ca25cc5a31a9212e478345a3a29612e42d18b908e4f19f42e689c309c1191e0ce828304ae00a40a28407086a067412b802909ea05120cec3711a860dc41b3819d06960d34145865d0cb2199421dc2710ef50c065cd8bd9017e2f4a0cec72706e20d9c3bf866f06de197c32c866306960c04323832304fa0c2489082ab0cca14cc271842d07de10ec0ce8a0b0f12008c57489cd0ba22f1c5d98e3b17b11c9e1b8877f00e61c9a3c5cae720da27323bfc3711e6a0dc4149837106460d9c1a6877f0d9910ee21d844102411e268a58b7d0c4e2ba23bfc3230cb219943bdc09310b51cde320862707722df2320cad30c822af427389308e5f452c5be8627157a42145dc472786ce0dbc29984f5186d1c9633186590cca2b0c2708cb30aca14fc0f147158a9e2e9a36ad0d317a11b361b3828f069609ca357c37105251a762d583d28d0300dc426463781f218da090c1210052112233fca7f113600b2093c2ed007e427c82281268ceb0a4432ecb0307a5195e22080ca8b7b167c2de44c590721312323c27d1bc1184e32b83ee8b6b184c2da85b91f35184e7a485b31ea9036606c90928c0700a400f81448bbb30dc1b745d985222c0c1ea45d581be087a2e1c6c7206905560aa8fcb1f0a18847e345c18cc60fba2dec14106d116b614e89e48b570344845459986ce0da40298ff2893719f418584dd06ce0da42528e9a8907120c1b742f5893615dc1f28534818f148c06382f520b9163e8a986808b03389471481c2895b12b4340457d80560cb43a085e912ed15de24d8a3710151546652878b030114ce32c830a84bf097c3da4491892248f44a68b3c8a1b03a436a449d81ce127210ec0e70439142e06f8a40897712ec2de44e5805228d2047c58f011d131e03e8a3885ff0e4417f449f8cc2290a034c1f300d112762378c2a843b07cc10e42b18cf60ac2248c96f114e085c4c3448792a6084c54d42d18d860b42241c055186d119e2f486cc88cb09c418e828888a7051401480fd1caa21fc3d444219eb61242209c2dd05b60c7415a440380aa108a1fec67d093213d445743f5819234a21d4ca971e7e3cec54243a18d2e128429243438282117c1b741b78cfa0eb40db42d39c0210ca12dc0230771092621d89ec80cb0dc4332849f093a0192064c419080e05040648f168443008c341415595da05520fdc54909ea28bc64689c9025a101c1e88741005a0aa41cf81db05a906861388093966a270c7b8402398ca008c2ea81fb0126141c0d082211572286c42b88e28443024c12481fa8343024c01181fb0baa141c0d08ab910ca238a049c0230baa096c110809315722b3c50d88eb11c5024e110809303f6008c12d888306860b4c1d491230a9a19f434483a1158e239455d90e314390ea65528a1111d623621d0c1fb1fb217cc12d82d316b21a121a1c2d311be285c1fe8ab48443096c16980230baa07ec0d08acf11c609641558983201a2ab41108a9e834306840fd425b83f6096c4d2809284b7096c0fdcc650046175c2ea8ad71a92238427484eb156e0a8456641b786160dc4806836904ae16620d0c2ab04b246bc1b6869d03421634335897d04de1ef2011cc65004502de2ac857a8047008c0db80b703f606dc4d280b683f71f4c0fd430f8b262b0a167c20b1ae50aae331834b069a09944f542a5859e40da0dbc1b7012602dc12dc4170b5506de0db80b70046096c2a0877503f50a862a0877484b7) (q (ReplayFast.packedGroup 6 0x51421983e904b622840bc82ab06d20cfc5bc8154855719bc1b18667036f19c435b41798cde132c1b181788243007c01484e300ba0edc08d803f009e19bc2c9825b11421f342518ac30a4a0fc4216833f02aa036c09083630c0a3b840bcc1610fda1b4a090c91506dd046e027811b07f60f946a785030237046c02783fb0056315c1a282f91ff5046e337916908fa013c1fd811b02f2017409086710be6096c45086b682f3007c0158713088d04861f583e505e619ec34b81208237196418581791966013c1fd865907ca0174155850105f210cc03b8b250602046c29f81e48237347419f85f3036e046c48641b7876e3e4c0db8a8a86030fac19284d102410be623e91690c1e19644f6417989c6196402783fb07ca34741f5801f00521384344814f02c2030405286d3021a1404219806702f2237c6a4890b21aa244a179c67b09650bbe2fb8b9c85d33b9c16b42a584b622841db8f33057a2712124c25b162a2f545a3852717a1070612d8b7d114240fc08e41b9972a2e720dbc8a1151a06dc3398587095a45020dbca97074e2a120d2c59304910516149846d051d047612d8ae2809f319402740db854a2792027c323009e0d2437c8a691ff6095c06d404f809e1a4408e80bf1ff504760ce8323009e05141b8805d076e13ec21d825b0c762284355811d050637220a2c323028a096402e83b7009e13ec21d849b1f9a096c30781c0823b04747c7414580ba051458e832306ce1774039836f009e13ec0db849b116e153446341458646013c2ee807306de13ec0db82f8809f28f41df825704a20c8c02783491111036e442874c809f067418083bf00ba0edc0d2825906460ea41fa82831f26013c1e681d9037218cc2f9903e809f01741db81a506460efc128825906020ea4123825707ea0a0c027863305de0da40a286030ee203f480d80db0e5613348328f8a81b711f47c5404f87ea09e4825920915de317417980cd03d60ab402780db1ec63d147c98f911c8611c417443f596f216641b188bc860306741df805d064619f4180827908710c061df825100ba0edc191825707ea0da4553859f14ce066412d8a03114239444b141a5877e095c128832300ba069418080cd08c50d0e109821116850b3e2e88930834b06741df825100ba0edc12c832304ae091c167828308be0d0c1d48f93079a24240dc880503490f3645f84871e190ea645083a909d211a21a1c3b709c60f342348f931f1a0bbc1b487710686120c463854d09c219c435b861d163e2d4c3a98c72890719cc2e985d71fc22f12177c36305dd11a671988a102360ea408b858e879b09e482583b714ce482426782f3079a07ac0278f451f123ddc7c98eff1f2211c48b9445f877e09e402e83230cfa10e66f085cd0b9616642f9866109c2096c2a688a10d750b3e02e83b7077e09641288439059e0bcc3c4811b16f110ee299859888730efc02e83230cfa0fd41b4842b8cca0d3421d8de087eb0edc1b18599040e2de21e6cdef1c650efe191837189060dc42ee4343876e0d0a1b8c07308650d0e2488efe82372a2c08d88a086470c8c27a837106d204bc1238343080e10ba1b8c3630f82131219ec91d042a23da191c36709ea14ca181c25b15cd0c061a48a69110a2d2a179caef02c10b3e06681351bb50a965cd83891601081e12d88a083ef22840e0cb7d1f2906de02e859915e20d8c09a8292833b096c474415584b62c7446088ed071224ba09ac0cd01820cf2064c1c116950196533913707350176632837100ba1b1c2e18065066e1eec6e486330d5604d4179406586e2017403280bf06d101960ce825904a2091c1b8805d0cde01944b2854500320a0c0aa85f10ecd019602e819d06e20194363828307b501960ce805d048e0194128888d00ba0dc44b2819d04ae01741238065028a096406481b70d8e0b3c4d641b780521b1c21c85790a86108a064c4fb00b901962a080c900ca43ea0cec05d06e219bc80686f90cca197c32c866306960fd40aa891700e61abc337900d0cc60174332834b06e21be41fa86590cbe055448b807306460dc427d81b70d9905563638d8312ca15146b9820b0afd02fe27d853280bb0dc46a1837100ba0da41a6819d04ae167c32c866514d2096429980bf03ee16ac0aa82531ae60584103872484a71964332906883ef0dc40ce825904ae01741b48a690b3e0d3429980bf07a60a0c0fb81e90d4a26b20fbc199054902fe32c91210cc6199405f81f7074605546f0802316fa40fc57141f7a2422cec049802323e616f457440bf8cb2448427186630cca02fc1d183b502aa37848a58ae916fa189c18483db0d4a1e2c29881758a9a1aea0aacc91060633b205fd12109c62cec04991f322962ba45be862706120f4a02ec3711a860172057c29d0bfe177a02ec19d04a20174012819d04ae091c3b8805d025605d40578253141605840aa80bf0d2a22bc26c86710a9a04fe5be86b4817f14fc34b825704a2091c3b8813f00320d8c12c83710cde140457480bf21b61cec0ed84cd07a60f6c3c183a30d4607dc23483010daa067c57140bf96fa183c574869722de10fc1f284cd017e0f4c1d181f71c5e0c0436a819f24190c061808b7684a702bc1b8825307a644dc2d5921309b1055602e813f033a09640ba81551a91094e02e813f1b3614040d040bf97122db45e080bf178d) (ReplayFast.packedGroup 6 0x4ac14c800c80ef01cc032805d069219bc099802512221b0c066860d0c1618ac21091511a120a34157901914e201dc11b407380ca0174015837500e6094419685e9068a265c095800d05ba0134319834901921a64337867d0cfe1dc42c984e1028229c43e880bd08a64022039c06506921a64015837500ba04cc066860d0c16108468490191c3e01ca066c05d069204cc2e64073801a0d24117893b019a22140d18072819b03341578f5a80cb00ac1bb825b15d201740158377023604dc032805d00560ddc12d811b11422d7c0979083138904de12d88a1026d046e0158377023604ec12d8ae30d1e2b9a09dc06504b2097c0c94121852a27c208dc06504b2046c20b85a6823704840328259001a0d24015837506ee08bc09d8b830836046a095c2a9025504ee442839b074604de402811c823700ac1ba806504b208bc006834900ba19bc4f58fe30cc219542f6811b123104d602e825b00560ddc551412180ba00ac0328b5f069204cc12c84af001a0dd420b816e80cb0174015837700ca096c5be8121114204d481f8bda826b019402e825b00560ddc5be8121076e22843078249023a17447db412180ba00ac1bb8065024204ac14a825b16fa2b7412d889715cd04ae128800d06920174210839f01860c7424682d503b61d12090c25b15d2066412d8b7d04b62b8c2e8812115d62712090cb51033e274a064ca670df502f653882231695019609582510cfa0eb4064836d017a0192064c67d00560dd421540658256094403280c909f613d401583750c06048413d827f220e304c246804d084610ca090c02b06ee0174364867d075a09441ba85cb0b9a198459a8caf18ae2bc4270872721760c745e58810819319f41d6802b06ea0484316853306da04d40a0920880cb19f41d6812b04a2017412d802b06ee0dd43378349001a043403280bd0242138c27a84fb0d92066406491c314e22d2c3b48abf17961fc455840c98d3219f48f98a7f0192199a097c25b154504ae09d805d00560ddc12d812f114204ac14283b70dea09dc12b83650fa627f43cc85cd094a17cc09b84fb0d9210cc21189f5235104ee015812f025609dc12b805d04b600ac1bb88a106ea1e642e684a50be604dc27184f5033a2afc35b863d034904de0ba8b0e825f00ac095836104ee095c123805d0d3219bc33f8a05040504ae097813704de09c401583750cfa02f41b68665069a1dea05ec02b06ea04ec09580bd003104de0978de102f20db2097c05d00560ddc09b8375025e13d4271825b11422ba40ce8abf034206965a28962834318f47f38ae6825f00ac1ba8533025d01ce039828c825f00ac1ba836d025e09bc13f81358cfa2d5421a80550ee104be1b6802b06ea04d40d0812f07f906869048120826b0db402e802b06ea0a3409a8af1024104de0c981368333096c56e419380ba0d24099800d02f304ac09d8798826f01741a4813300560dd4006816f09ea04da0b7c9491276046e4428073051a261408d8398827f04fc0bb816d1be904fe6fe816f1db104de0158375069200340328120826709c480b8420824343e426c91ad23e611fc09b411b918a3252064c4a1166a032205fc33d1159013e08090f8805700ac05f879f009d02fe08d804f00561a4405f834914d2400403283fb094613ec26e84d90ce2153412d813e823700ac34880bf0c1e017412d83b703ed02fe027866f017e1a641a486f914d20fec12b812b113502fe02780bf06ce40041b4824704ae04ac05e83fa817f19f4015804f0cca048408d80bf005504862ac89270d11046e09984ff032500ae0158349009e3fec01240db81a22ed2049c4a3202100ae02783fb01b600ac128832d068a441c145402b81b6024c51e802a81271024312402b80ba0edc04981a10aa6096c56e802b07e20f9408d8ae30b0e16742d98fae82370edc7db8fb315c616dc35b402b809e017404980db04b61f3456e83b7034200ac159855306fa0f7400f8121033218cc141827d023634c45714121876e2b74052817902422b8c2c38ab107ee3db42d08e7f04720a920bccfad207e4832090cb9b0bfe2e5a06dc05d0126036c0d0812104b60edc51e81788343017412d8a3d114105e65be8fb5087e24320aacb9b0b5a2c02090c0930aa5036e06d8a3d00ba070206dc0db07d2024c8f940db809e036c0908367012605e43e68259147a05520bcc5930c2617120aac05d04b62df445083b71f5a3ef44028ae8824319942e040db947a036a08dcfb71f623cdc5d28f5881b7017404981c107da47ca049c04f0126036c08d85e702423f0a08dc0db0c1e046c0278093024310141fd411b809e0c3c1fd40db8126013c06d811b041a194c816411b809e024c1fd825b07ca347421f81a081b7013c1fd843f005211f430a860f166a0c1406d811b0cf2069208dc05d0d9237ec8d440db838e117474e4093947a024c80f850301270174027809310d617cc09080730236036c12c81a908460f9c12d88a1036e22ba06dc09301b5046e02780930236127c56183fa8243024c21b40db809e0dbc1b3812b0cca196445740938236013c1fd802b0052036c7fd82510cca196433183ef085a05142328b610125036e271805d023617cc02787cd0946048421683ef0cc60da412d810d11421adc31e863f096a036a090c04f094601741db811b007e0484014802b0be6))))) (q (q (q (ReplayFast.packedGroup 6 0xe0158f4900063d1c0758e5d007a3d342278bab0eaa1bac209402b80063d1c7a68e0500563d22001cf4d0172000a03acca31c09000e7a680d900063d3c2678edd00ea38141a28ef880eb01d47a4808d01aa031406080c301de3d0c77c81ef001e0b9c1708f551e8208cc1c882ad077617ec30a4075811a0eac0c48ef8800701d4702800302ee3be203ac4e3011a196433284dd011a1964332810500ea22ba001c0d9011a3d347028ef90ade000c76e810519363d2402a8b730e161c3427684ab029607b477883932085052e60481c9001a052a001cef90006400c3718ca280073be40f7808d1e9a03540a9870700063bc483883c105e5036677c8f45011a03540f881571c0a03bc7a183d305ca03647a784cf1e923b74007818982ca3afc078c00d01fe062206cc1571c0a03bc7a183c305ca07c41e78e5d1e9a03042b780d902c605cc0b68ebf15e23b7206cc07b01b203c43c9415783e20f3c72e807b011a3d3406a805900620d147a7856f02ee310436e86e3215e1ccc38582eb1b9a1b840ab8ef103923b741cb8cb8879f3d3407580ed1c0a3d0c77c83c303e20d140388f4e868b0f9c7a442f38ade05dc6cb8c40811b3d3404680b988de3d22046c3cd1cba0fb47a784091c0a3be40bb8f4d0ade03b47a1808d07d23182046c0b91e8e3be42048e05011a3d3468b8d19006600d475f8f211e92142c76e84d509a60d1205cc3ed1e9e102470283cd1cba3be40bb8f4d0ade03b47a182f30dc61b9c3858729079e02e42ea83c1078623147a243cd9df21024702803107da3d3c0468f4d0ade31040bb86df0dc61bac3858dcd1de20f347a383ef089a0fd21e6c4091c0a0fb47a7803118821b7c3758f4d011a03042278a6b194e0f32204cf4907da3d3c04684091e8e107c22684399a1a3d2a20fcf4d08de3be41f68f4f011a12743b1876121ca1bac5ff841381d639741f78ef888133be40758e5d1e9a113c20f849c87db3d3406a8f4907da397420480ef1e86104c7a3844f1ea6188c20f8a86886b43945d5442b8912107e7f48baa882710b4204cf49011a3be470283e71e990fee77883f59b423d2a1f7c0d50182329c1e6808887db3d340468f4901d6381477c83e7899e142c76e4175a1322eaa046c08d1e9a3d442b68ef8811b3d447a483e71cba3be403d805f1e9a11c406a81f3011a05d487783eb1c0a03bc7a183e98c463d4a046c3e91e9a11c41f68e0501de3d0c17282e11e8a3d041e787610dd63d2c7a680d501860fbc01d8f210456342462b82b7072a0f5c04643ef889a113c23b83e51e8d0fb60f98f4d08e2035406283eb0ec61db4244844d089e3d2c7a38df90de10fae03380c117ae314c1d4c16307510fa67aa8ef900be3d341f485fd0eca1d8c30390e5198d0fa677c8f5500f63d340ba861d1ea50f9e07680eb05210f5e0e68ef0879f3d341368f52879b3afc1dfcf4b0392073477880fd23d10eae2678b2087533be47028b2102e22bc475f42fb98d631a4356418187520bec0c043a98a46337489a438b874e1ec21beca2315010dde34c88cf2075033610a83cb019a3c7a1bacbe704720f146008309052a33921b8cb0920290dbe88c830910f50db615382d8813717bc04d855086d30e8c5be86b686cf096c469436192c6047c55f435391be236424288e68313062412ec4bd15c9073e12e8a7480bb073c02e4307803a370a160cb69060d0986841904905810936130824d00590d3607180df1e150d1607d87830f910d0e0f481e501fa343a19ec651073d0c4e11e831286472ebc160431d87a22d2a189c00d14410c3e33e8b5486170e4c1a9430181d2415466c82b7089a2c9217cc39320cd0bd6857909908ea3d748ed42f3806e01ac75d80df1df504fe09f882c858b45bc22142b38d4a0f6a155cf4908ea3d42152c3bb223a0b6214cc47b0ac90a263a082d483f707ec652408f8bca215420f808f005909c62a78570839f00040e782bf1d8104f627a8237027a106472742638652029212eca810ba229ea12cc3f1047202f212bc6a507ad09462be802c8493151c23042478552362a11bc70f0f4108be16b9107051107ee04f854b202a07ec0f2409b8a96026c514422383620e7a101ca6709b507ee07e8ae483ef2b9423541819e2206020e2c0fb079d07060e1896721bd06de13a8b0c826b04d420941a986f20ca489240938cd2024a0d3c53b05e9069629d857680c7007403141a1893207ea0cfc49911f5064e0068e9882f30714650417581ce1c0a0b7c1ed034d050629d825d1b7503c603a80f082771b1c1c54135809a04d2056c329015904de17283c3062504d6174874501860ad2099c6c70ab504ae04289e482371ddc16240cd86122202050c01d014102f62d090970b0e2f62057cb9109ce2f02032c02d0ee203ec26d405d839e3ac2015c3df0d01003605e805d00560ddc0068065019a096412d88a114fa198c2c285e51e3a0dd4131811b11d22a4c095916b133e02bc4cd412ba2d624f208dc25b13a62d345a880af15e902f603289970179033605e8065132e00ac1bb800d04b62a4c56e89c50aaa2b9a05ec02b06ee096c56a813500ba00ac1bb800d04b62284812802b06ee0dd40ce40779e7e2a6a039c34300e6085c4c6400d801a0d24015837704b62b8c4b98ae680e723dc1a18970801b0d2434c80650cde01cc03b82510756) (ReplayFast.packedGroup 6 0x3d3201ecf4d00563d1c00980670ace11bc08080dd085500ae7a68037086e00ac00980a8805700ac1f28f4a805712ac7a480371e9e11bc0338567002e13b439a87631e9615ec2ac847b13b61c5c2268e5d01ba1222009c067007a397400b80131e8e3d3477c81db1de207b42b381c901ce086c38e90e50055004e01e8e5d1df2076c77881ed0392019c2b380171e9a039c10d871d17ae01d47a68f4908de00f472e8ef903b63bc40f680670ace005c0e480e704361c7439a842d1e9e004c76e808d095613b201ec0670392159c01e8f4701de381477c8f4d01af035c00b8c5302961b8c7a8870b1a7503be77c8f4d00ce00f47a380ef085a02042a281c90ace005c2bd81e5040a3d242378013190e3b72009c1ef140e004c38c403d807a03be06e8f4c807b03c476e81c91e920f7c09b803d002e03bc5258e050956023209bc44f1e9903c60e480f10dde29ac7a640f18392019c2b380170e16281c77c40ef98a6035c63340a980f202a206cc0fb001a3dea062c2df0195019e7a680371e9e03ac06c8ef900ce02340628edc80274264857842500260542033cf4d1df203bc7a880671e8e015401b8e05026e054c72e80f10296065c10483be82a7000c3a284591e9504de7028f4d1df203bc7a880671e8e07240a581371cb9052e07380170062314c36f86e30dd61c2c0448dcd089a0fea09bc1c91c0a00dc7a78f4d03b63bc40f689a881df00dc7a78f4d01b203bc0e481371dba02347028ef903e626a209bc037029e153426c40ef806e03640779117015103c606c8017110a0f5c45240ef80ce3d1c06c80fb01dd019e77c83f1006e03640338edd0862023607d804702f60232033c0671c0a031603c81ef006e3d3c7a680d9002e00340a38d0f039203f46048e351de1019e0a78f4d006e3d3c2b780e701b2005c0338ebb032e1b8c3858a07039202a201bc5031e9a036400b8ef901ce00dc7a380f11c0a011c7a4800d07be343c06280fb1de23b7407cc219175503c607c80f08203000c226844f0e8a397207cc017006e3d1c75d86e30e163be407381c918de39740ed8ef103da086c2b683451ea100de77c80f91dba003401b40f99e9210b42858e0481e3036405440ef801a3d9a06cc4f5186210bc06c8437001a344421c84d881b304b427a84f9186210bc20380550f323d2c2228f5308fa008c06c8b7d1ea903ae2b78ef881bf037c491892481bf174c16740d99ea61df42e685b501ab008c57140b5828e050c08084c0802f005c77c40778046176a021cf4908523d2c38f85b4806f03ec12e401782c600dc70280771dba05b40b28f4f1d7e10b40238f491e8e3d341ef846f001a039c0628ef101f2005c72e81cd089e054c05a816f0ada31fa00bc0771dba058c0b28ebf006e3814023816d1e9e10b47a38f4d1e920f7c00680e7018a3bc407c807d08de07bc02d801701b203540218a0081b301dc76e80371c0a05b47a7842d1e8e3d347a483df1ea60a0c79091f9014b05d43a540179ea6000c22680a5056e010c14190c5002e3c847a083f707f2089436540439ea63d0c145862306020b343fb4017850643147908f410086166c112801681ab01f47a98f430516188c180848b05ca0b843b08f451e82428c11582cd1692125a062c0fd028605240e481db0956397405ac44f149501de0b18a67006e381403b8ebf02e63d3c2168f471de23afc2678f511e9a3d4c7a482ab00be15b407381cb03da01f45d587550eb24394851870b0ec643bc325821d04da0e9203bc16301f631740b180371c0a000c023800d01f6343c0a185491ea202d4216841109763d342bd856d09ae44dc32c8f45073601dc1e9826303c902d607d8163006e3814023800d028625d468740a9801a051a01bc06702ee3d3c1d582ab1e9205c475f8b2101f6037c0b1800d04ba3d1c01b8cd5185102360068148800703041e68e5d01d60ea41e68e5d01d6381402c80ed1e86000c7a88ef903e63d342b680a908e2023406a80c1018a3d0405a82b7194604dc36e86e30dce3d14385872905f2087c3b28ef1061a07e2062c05903e611c472c8bd7194502d61e68e5d01d6381402c80ed1e86000c7a88ef903e63d342b68471011a198c32c866501aa030c68b8233055a05e41c88ef11e8a01f41e18d6c8153145c06280b51de202a472e81cd1df102a6001808d0cca145c05a85310a7a1aac4058ef1018a072477c81cb1d7e03fc0548f7b06c60d241a58134816b03140e48f4d00063d44238808d018204241da81bf1e8a0e5c0ff8f41016a397407580ed1c0a3d0c77c8e1d0ada0f0c38583a90ba902d604680c503920ed47a28109018206fc1cb8f4100063d440ff8f4d08e2035405a8f4301de381402c83eb205502d604680c50392042406081bf072e3d0403f83b51e8a0bac0018f5103fe3d3406a80d91c0a3be42b6814b0786074410f8ebf02c6011c05a40d99e9a000c7a8847100624102062cef9018a39747a680031ea211c404680d5018215b40f980d91dba054c7a385570eda1cb485c872116de086c75f8b2102da03c47a74153889e2754535414b80063d447a687210e521d94359861b195e3d52062cf4d00063d44238808d01aa030477c856d018a036608281f302c2155c0b1872d0e42086a062cf4d00063d4477c856d01d6035476e8b21140e1c745eb807481734264015cbab1e91)) (q (ReplayFast.packedGroup 6 0x2652089c1b917163c1a06fc0df1252191c48f410b8d7a17a4089410984b62712026c699032a020c29f8a32804332f40268020820f00341c0410391da008c1dc88ec816b02d42644101878a2f9c184823918160b5a07cc54f0d7503de48786a50df903c634b837681df042418540ed8b1a3a7a031c02700c503ae12d8a8081cf1a5c09340e194ca16ba057cb81015d037608a83c881b308e406640d790620fc42f0835e818b0ca4198825517f102e624c813c81630c841b640a9847a0c44163835f03a24762052c6bd1c9102860e188c2812f23044d8811913c9024604b89c4811f04544c6406b8e4633da02fc1390d8637042ae855f0345015e1b08a208037017c00d86c3004a015c29e85e701420244607853d00be1b0c02b80a10122006c05280a9001a009421e808f0106007c69c86bd04b6007449d833f0a9a02c457186770d720e8c1ce829504b62b74679806a8123024442740b1864a0cec06540a1801a015c02f80a103e902a6006853d00ae1fbc054804d109d02a602b85e70142092202bc4150a7a017c02b801b0d86009405286a10bce475c60780ed0c661ce4054834f074102a600d80a5080a00b202bc00d0036017c362843d087e0284041801d00ae012c69c80a90fd20e72054c20b077a068c6d740a5804e1f52050c05f0d8a020c2b1843f1a720c72033c3850731017e033805e812f0c4c56e406780ce1a5c29e85e721c2020c295833d0d5901ae4cf8a1d21fe2e6a033c01b00be179c5cc8235202e10f48e68b3680bf179c29e86970d5a179c8eb864f0bc6006c29e85e71992303a00dc067003614f403582f1012e0644246809d00be06f42f3822d0e81025e00d853d1975019e00d853d00d60bc404b82a71976032a02fccdf0cca3aa4254401b80be179c29e86970a5610f400d806701421ab2033c651065a29c41cd839f03c2025c03340a1865a006c21f85e70e8201d616e8ce7013a0aa4016401b80be10fc21e852b004e006c1a887a714e206446b486c501e9017e02f853d12d614bc253806b013a0942035c5e723ad019e2f382d905ba213c15487ac80bf003404140518cfa0ff427a8c068087003450f404191a6251a01ecae90ba22b7201cc117022a284a01bc2a707620e72015c04d01fa076c0a140298a96027c0f2837906520bf489a40179192073a009c0e1054600d43c2400f91423bfa004c3952199000e7a58ef90006010c72e40039e923be40148f4d089a004c75f803d1e8e005c0048ef100fa03dc0f681cb001e00e401b802b00060b7c065820b1e8a0bac1728f4305960284157403980260024014845b03c5003e23783df00be039c020873321de336484a87010e96439409184010476042a004c03700563d342378ef901ce002400b8003040a032c16f84cf1dba07bc007403780523d3401e8f4708de3be4073844d1ea215b4215402b80523d342378ef901ce11340098ebf002e11ec21e8f51005607cc2b6821b091207240e5875f1de20bd46e78edc80533d3477c803d1e8e00240098ebf0052133c7a48edd08de30a48028b6e80533be47a680e7007a3d1c00b8f5103e615b4015821b039232f47028ebb00521b72015c719005300f405c8f46801300e472e8437008a3d3c0098ebf00063d2400480a3089a11647a680291e8d00260288f511e9e3d240098ebf00123bc407b80391cba005c0e4802b006e3d1a028c0131d7e0024778805103963be2028c0391cba019c22c80511e8d019e033801f162d019e01e8f470072397400180a30392014677c80131d7e3d3c0048ef101ee07b438d8f4c807b00e401b8e5c805302945d4400980123d4401e81c9005100f601c8e5d00123d4477c852b08f61c5c7a38f4d1e9e00f42268d3900263afc258804107ba0ffc7a4874f0ec6127201ec0391cba3d3c7a680091ea23be42b7852b08f61c5c7a380131d7e12c400b89db07ba02c47a440099e9a00e472e8f4f00263afc00b856900ce3be40f9805101ce086c38e87190e4242e439a872903fa3b7410080091e8e11643b2803d088900260738569002e07cc10d87210e521c7439a87050e32004c75f800313821d94004800b007a03140344067807239747a684371e9e15a423880131d7e005c0e48cbd089a11647a384b100ce12243b1873504b613c2033cf4d01ce3be2028c56b00263afc00b83dd07ca3d1c7a484b1016100e60098ebf00723be2014c52b196200a47fe404380263afc01cc1d1007100f684c85691e96005c23e8f491eaa187466385bb0d0613ba01ccf4d007a3d2c02883e5007211340338f530086187423b8f5480873d347a4846f007a3d3c06e80170085019e0758f4e80733d347a4803d1e9e03740098ebf007202243798729093a3be201ec03d00a33d347a38f4914d610d43764043891e1d8c39a802309dd00de01b84590006367c00991d10006014422c83e50846367c8758043020e17b4228824d0eee16a2021c4591a1900de7a4805108b2000c6cf90eb07ca004c75f8017085a13d47028f4d1ea6108c01980e308de1f7c035802f0dba426401b80431dba133c228403d885a3d247028f4d006e3b742678f511df2004c75f81d10ada035a01bc50b1df100ae5d889390249004e7a48067002600ac2794013802600f472e803701b23b7201bc037029e00f472e802b1e8e019c00b84d90ab2157c0818ef101f2) (q (ReplayFast.packedGroup 6 0x2bf47268e410d661ac4030804d8bee013441b4061903e269c419402d8d2e14fc0ca800900fa01ec03f80ff017a00b471e8afd00c23902016c0ff005a02f2030c0b719fe01361d38820805b1a5c29f819501e900260048841013e01f401686bd0bd2325c6228061009a028441f8d591079028605c80a0809b1af42f4809f00fa01fc12f804d1dea0b2c31c40b980fa02e44308ce9156902e603d8d5d1b6e212a050c07d10e2218c819885280c300b42f48c45020e02fa016c0fd0192028441b807d00fe02e400480c9013e14fc050809900c2139462d8895005a1a3c25388130a6a19e423d89ec8143027c05040ff80fa01fc40c8d93001a1f72050c07f19fe028205fc829017b01f403f838d1511002603f80090d7a03fc05f81b5013e02f2087c07d00fe0e32083c07d00fe3574413838d1039040e03e851d10c103fe00486bd01fb01fc05f809f016e357467f886881eb06d405e40f19c2219a433d91c109c20b1406791fa81cf0ac422440c980fe02fe43b8d8510f102f605b807d00fe33fc41b80b9871a208205bc07f108902866c288428013077c334800901421ab201fc8cf1636071a004c07b00fe1a6434b88410012306c05b8c2c8013210452986970d32027c05c8009056a00fc068844681732104831807f18f634fc3ab8b191a8902de58d80f0806f00dc18b8899006e02b6681888b00be489444e4037815a00dc8c78d5d10d902b601b887d10c21a5427b8d4b156900de8c78036814300340244037801a1fe40568899001a02843e3853f00fa00940da80370a22489444e8bbd021e194465a8a7108f6032a050c0a1016b00343fc40a180fa01ec05a87d91a2a217c0eb80a1053502d62d2885f00fe1dac44e8d85113102c66c98822815b334441140a187e201ec03f8dc511161e1c20e884680bb0adc012405198be312c3108c6c8057045c50b402192f22c9c10a8b6c801f003c51387750d4a12041fe8051020a039c20c815f14ce0a843e984070042041c12d805d01e900860738c31001e1f4c1228a27054213d424c830f1b7640246cf83fd00a2057c85d87750d4a1aac4b487e7200d003e0508a2f001a289c07384190056050c07e814f001e008412d8ae30cee101c20b83f1186219b40568bbd06d20dea056c307021a2b8c05e8239026a17a48a091e3002e070c58f40a181421aac007802b01ce106461882e90dee0ca420640a181ce053c010825b04b100ae056800f016a003c073800d029e008412d832915c6126427a8095021a0fc48a085d1034202fa010c00f0bf6039c20b814f09ea00840158dbb016e2732015c00f06520284010814f01ce105c01580b9139900ae096800f001a039c20c8407144e30c40d38797005602c435183d9052e0a2205cc0e7082e02de2258220816344e416e40a181ce053c20b80211862003420c8407144e02b433681430a4203f440d81a50ce208844e640219862039c20b800f029e003420c8407144e02b427a866d21e204cc05081430a42206c010867104422b8a010c2ed0c1e10dc0108df681431f8c007c0ad001e119c0a78a27020e039c27a8c3104b62df430780b705da3e82007c0e7001a05442f4814f144e041c20c840709ea30c424c825b0142003c04a80b9025a0bb406483d1055200b4210802b016103261db88a11f15003e0a7825b0142039c51381070832101c27a805d1e0a03fc25f8ea3001e01741e8810701923b5c0b488e881ff289c083800d04b6039c20c8407186228bc0a180ff01fa03d406786f11e01003e1db800e8143096c073800d144e041c20c840709ea14ec6dd80a10282050c02e814b0ac603fc07ac0f51696003a050c4f51b76043412d80e7001a289c0838c31025a282c0b081a7036a0edc4508eff1dc23e3c0b680a10205054612d8151029e039c1f88ae323c62ba20a8c14f144e039c20b8add02a2112c5df90ad17750546225868509d6037c341414f944e13d424c867b09021a9434940e789ea10ba05fca9101d500b601683d11d5102b627a8c310d321a5c34f8c8d05da00fc1db80ad204606a434b82ed007e1a6407383271ae502b627a869918621a5c34f8c8d05da00fc1db85ab0ca6126432f865b13c60c3c30c80ac816b1b1464b4073885a301a02ec073017d013e6268c4f0d59012e33e862c804309f413f82790dee00845ad82d68043096c02586f7004209f413f800d04f21a540278601234601747688ec71d863ad415c806e80bb044c04b8f2f1efa0ae47b4404f80961bdc010827d04fe003413c869507822c9402780b500ba044a05ac0f31cfa3df47b490bd118226c417081150edd017613f8d42809f01744e2404b809609f413f8b5b10a9012e37b802104fa09fc0068279160609cc1ea817f0f760c1402586c719ce1a5412d8ae3016a025c02740b593ee19042fc8f311ed60ae47bf404b8992012c3f9404f91663b3a010c27d04fe0f4c89b8b5b008e003413c80b505ba0b5c01082310dee08dc0278d0e816b096c13f827d001a0acc1e99137008e053c0a380b5060e12ec87c8b02829f09f413f800d07b61b1c086869514420d6c1a080251525052e3e589c910a2130a09ec385073504de5338c2709b100e6539803912ae046449f41278cc625ca092c10514fd048e00680ea822f070c544411381be003400b81190226045408681171462089a08bca311db6) (ReplayFast.packedGroup 6 0x1a9c01a82d7009a004c003404d8cd619a4011806e8027005c6b18d0b0026183c6ec403b806a005c149403584ee08a400280170ca21a843348c7916062e0c2ec825b01260132003c00704ee2faa003c00517fa008c334866b002e2fa45fb862317aa19bc3538be5081e20aa002c017000a001c35384331afe09dc0304013806a19a4337862101d60b9c335866d196e0ebc11e86e717aa2e3c394867323fe1432002c01700ee31dc137803b000e16c4335866f1b8e36c41f9843308de17cc63880051a1600d41d786df0db236fc75e90171a8e03cc009906d048501de0038bfc80c30b7475e8dbe8077001c00b8d62800f00ec00b800704ee353201dc03b002e001c5f48d5b0b6233e47ff86e50e2201da01dc017000e2fa46ad80e30b6219a433686a71aa610cc21b846f09c600ec13b800519f23ffc01a86dd0dbe426437586d91aae109c75e83e3183a0b7480b807f0486090404580870bae0534095403b802e3534003c0e7000e187c3118dcb0866005c63b80f516721b7c6dc86eb08fa3af4617803b089a25fa003c0e70b62018413b8077002e31dc2d887730e624264373806d1672001c07a84271a0101862d880e71aee01843b9873121321b9c6b88ff7000e109a07acd0704ee35da073c8671a922fdc31180170cd619a4353866f17aa2fac13b8be501ce20ac16e8ebd17e503c62cd8cc081cf2f942cd8bf080ff005c03f8c1d18220ae460c40d985de2e6a069c0171aa2354c67c8bdf1a25032600b828c818f347c7cf403d8cd619a401e40bf8b722b8a055cc590b72311a049c66916f901364508d94803b1d740494017809a09ec00b801d17d609d467e80350b6235c47308d76809b19348e68016803b005c326827d2399005e00e866b0cd219bc055801718ca044c1af866b0cd2096c0268329012102ae026825b0cd619a419480910191013612d801d009a19a43078b7d1bb1013612d801d009a0a1c5b18b06809b19a45718651015621d46b588a1009a034a055c669019e137c5be8d80803b007414380ab0ce635fc03c81e70d0902ae00e828705060cb43358669012233f200ec01d0cd202ac19b80c715c602fc0648b0701a7000c2dc8d70818f031c01180c99a160a046bf40c7866e02ac00e80bf84722c1c14740ab866e0ce42818c5102ba07ac5d686a70d42192432886690c9e140c8818bcf015629c41038cad17da363c642834d0c6d007613e84370a0609ec19b827d05ee1aa432886a10cd219b4353866f17d609cc00e80270292013c1b380bf1902059c02683b7163a35aa05fc6a90fb502f61d38100817303641af40b78cee3f9a05ac34106b629845f3810d033608e43c08ae3148a46ba059cb5f0662048457140b1942e3004544408f811e285a056cb15047a28aa052c5fb16be02946f1832d04aa1bdc0c940ab840a034a050c4fd1569002600483008137002436d4069801201a2049c0090dfd02165f38a8880ff01fc15e82bf1a6501fe67a82bb19f101f635083d9160d01ee480836510dd01862d8807680bb0614533405581be19040ec80af0ba22b8a026c2f70dee1082024c9a10bee267a023c3f107c100fe1b788d4806f18fc19f8643005b37cc8248fe68033172444b40159492253c04289b0801300241108673001300fc01b80190f2a00343ee807b0012045400a4019801a00fc0168009003201f403d837f03ae043407b403f807e201c67d8008807f13f400c400980121eca016c009006e01f403d87b70fba34544124019805a00dc41d80090f8e01f403d81d703aa33ec086821110fa1eac8978018805b00243e38037107601f403d886d19f621f40eb810d1a9643c442f401990be345405a40098012226400480ad001202d400480190fb2002403e807f113233cc4458b41179221b427287b48033002403e807f00ba02c2004c03709fa0022005c1191569002600480250ff6043c3fe4009805a002c0048019098e384402391848033011c005802d001200fc00c807b00fe306c024820d0301012603f807b1a7a306c078401980160edc0048047003100fe005802d184a01241dd803f008e002403e807b071d0126005802d119d011e01680090cf6011c06782050412131c41a8501148d011e016800b00120a6433d866900f630b426390670a52199c2b2807b00fe39a4068847f0b2a3a3c74288130b663a32005c00b008e06b441a4047801620d40058047072a21d489a4047848e06c404d800b801201ec030800b005a011c2a68751020602dc74384851029011e030807b00123a2c01680471ca5002e016804d0015006603d807f1cde39ac3598e628017002403d800b000200b403e81e91ca615240238e8b00321e74813879a808f01f403d807f1d0e15b44308bc910ed006603d816502e638e42678e888017018434c8009098e07740ca807b1ca601fc734839503620aa41cb86690156002c059809300321e4402380551bce3a0c02486ad1cf21a2c4438e891c7205b483e409380f601fc734801f0126143c409860f19861bdc72f4061805a013622380cf08f6039a016c0090a7e1fac006802d001217bc34b853f032a01840d782a500f6060405c80a11d02013474740a18d2e14fc0ca802d00120184296843f014102e603e807f103e364c50e40a18d2e14fc0ca8061036619a433d8741018d018629f807d00f601fc2638e3d1c32)))) (q (q (ReplayFast.packedGroup 6 0x1b612d8b0080d7096c4b8406984b625b2032c25b1361018e12d894e8093096c4b1402384b6260200bc25b066e0364006801716fa008c2c680d704b60cdc5be85f30b1a003400b8329066a043408f8049036e46bc25786ab0bd61422011c25b001a0cdc00b80d90046043408c805d11d1008e12d83290045005e00b80ea80c31144002405d80f2140c52e405b80f2144c52e40598a9606c40fb405586663c7a028c7b90009013e2a7851b0c69000600088a8809b00040924045800219fa01dc00105a100d60008372806700045db403180022442013c0011231008e048835e802714f4002c0050a021a5454c800d0026285200bc5f71439004e00988dd002e085c011800523b21a3200bc0171581008e00b8ac11372003c5598a3f11b900761d38374802f13f400240138a0a0012004c23d0fc1001e1cc839d067e066c0358358800b096c5654003823e0d7411c8079095e018c0a24001800a00041f9800309c61aa432486a10cd219b4353864f00f21374465808d18da316417d81e7000d000e00080170d421a9c318800300020014335864d0c9219a433680091ba201e40468d7b18c609fc2e381128013001400982850011004e000800507e6060c354866b0d4219a433686a71afe044c046804e801300142168001002600246ec4013800200141f9842d0306005c33586690cda044c13f808d018e0144621834718a900260028db11b46342c13f8bdf1a55000e0018dd10002374c3348dad07e616cc06a400389f6000a003c5b315c5000e0028007085a00041f980170d4e1a8431880050d5219ac334866d0cde000c089801d0026367462a8d511912335c6cc862108de051c173805b03de00241a1401d8002001400b8d671b9632746c08cef1b6a03a423781ef04fe38fc6974013800a005c0098d4d04fe0a1406940138cd219ac06f811305ce187c00e80e50026322c2d9809b041e2f1200ec00519c2336c667846f07be16cc14280f10b9d004e02d861f05ce0014354866d0cde03940f7809b1b52316423980090065000e00080171bb232646b18dc71b62368c67582e708e6016c0748bab03de0072000c00500060a140028023002e1a843538639085a000c0c6800104b61aa4335864d0c9219a4336866f05a6044c6b18d0b004e025c0099217057e11845928c34804f001401180170d421a9c31c80010cd619a4001818d0c9a10b432482d302260b5c90b8dbe8047096c0018005004e09fc011402791960002011cd271ba2193432486691b5a172c05f4001800600040118005004e19bc3368147011a00c48f34027800a000c13f825b0d52193432486a10cd21a9c17d8c63085a0b4c0558ae2804700140c680228003001c0138001000a1aa4337866d00670d0c0a340018d4e005c01382dd000e096c00180050d5219ac32686a10cd219b417d8001116609fc6e491cd00dd009e334825b000e23a40018005002e19ac326866d0d4e09fc01980350076009c621859b015e37248e6860e804f001402284e30c9219b43378b05028e343c013803100c900ee00286a90d4219b435382fb011a33ac0b68c988067001435486490d4219b4353866f00660bec687808d00e500d6002866d18aa023466b816d191100ce002800304fe138c00b86a90cd6193432486a10cd219b435386390b96160c02a4001802e310c62582bf000100c60018005002e0b0403e4023830e318a001c005002e19ac3368d4d000635fc011842d14de35dc6b88d6f01d2188c237807917561d6c87287430ec62a1c247844d089e23f46108b25056e0c5418d82e52049008e00280791af635fc00280170cd619a4336866f0c9e09ac68780fb21f229bc02a400780f20012001cd7f002e35346bb80070ace001433586690c463adc2168d711ade0e1c001827919fa166c0118bd4800b0014003c01714dd00165b1804d002e00d463b8007000a00c4019806d0dba0164334803b0c4618846758d2b02e20b8c4748069233d00ee335864d0cd2371c8e68112806300ec0268035000e0014335866d0cde00c402e8c5f160a051c03d81fb13b1017635486a10cda1a9c337862319d60bec695907501f61d2464c404d8cd200f612d8ae88077005c0028290806b10cc018823907e22fdc003866b0cd22ff4311802317ba425c5ea4031800a0322003c0171ab62fa463b80070dc61c2c0028031006a00ec0e48d4d007a19a400b866b0c9a358c8e680de807b005c0c5817d1abe31f43848cca807700d400b8d5b17d200146898c77006219b43378147002e356c63b8d4d031605f46af8c7d199642240f783c500e100d600b8c4b1ab62fa463b8035002e356c5f48c77000e1b7485788cb002e35346af8185007500d600b8c4b0cd219b43378367002e312c00386dd215e00d401dcc7d16de332a01ac0171a9a312c725805d1196357a018c0070dbe1bac00b8031189605c4665403182c6005c335866d0cde2c140a381c9006a30740188a6b011235442268402806b058c336866f002e093c07d8ccb02d631f2003c0170cd619b433780bb1aa22ce4704806d183e33e460e803302c6312c6a6807b160a051c04f8402800b001400b80071ab603d401a82b90dee350201ac017000a001c6e3803b04ee1a9c207804c800f001401a80070dee19a40098023007a2b8a009c0171ac6342c15c8d46800f001437b8017000a) (ReplayFast.packedGroup 6 0x642f78013006604d40a5839706520b5a019c013006617bc1a8866507a201d404e832f05b6051401dc39702950046006803b014a00642fd800f01e6004201dc01901260c0c052803b01da066402b80ab014a003c19489cb052a123416a80af00a629b202bc5f7014a225c14a8399073e0e8c0cd807d001e037407a808b012a067201dc30300320f0405282b7023a00ec0cc85ed130645f420d812105d100ee08e85f70efe02dc2df90ed0bea189c1718ed50e7e34b49054019801a00640628041003200ec007807d014a0124052809300ae029c5fd82150105029e54b80df2119020e2a680830292066c0e9808a80af022c2738c65033900ee089803a8033003400c819b014a024c00780571f72147a00cc00f0082029400c921901260e6c19f805706b5025635b863d047e12da029c02307ee02ba020c00d0082003c0454041814a024c024811f00820d6a01ac0e1004f009c01280350d56025402980a7060603ac24a851f03360322075c047006a179409140c98f6214546c240a780a6003c006808c80a7003c0458027006a0094029819d09fe38da04ac0c50256023e092800480a70464181804706b622441af833f07e208e44b984af0239009e0ae802700a6017c0cc800f021201245f0808a80a7009c0ae800f00a60124045807d011e1804064408f82123c8c109813080a7003c0ae835500ae012403e812f00aa0422013c027007901361bc8014804f01340138302809b057400780f4804f00dc1ad815c8023029c049400f89ea00440078da7173e0564133859100a6067c07d811a801f004427a8499001e43e41228209004e43c46c386ab0d4a04540818152804f0034007849909ea43e43e98d11086d003e0a7811d029e003c2a68026801f00440a7800d0126250c03e800f022a153c013c18f0605003e0a7800f033232341f8811102110046007814f011e13cc28383f10332004408e800d0099004624c84f5004e0c3c09487d3011e0dac70b867d0a820eb4008408f804e13d424c815118ca0c3a013c14f001e13d46d38da503320fc40068027023a01362c385a123c603aa013c4f5203e126427a90f90cfa02540a7800f001a361c6d381990d3e36941f890f1186206741fe8137009a04142c280270b42006c075873d011e00aa072c0e502390356034811f00d902c608b80b118fe152405886ab006a045c0368a97074e1ae431e8518816300342a281170a9e1aac01a8a8901aa0e9c50b80b1078a04045f382b9010d013e0a68b17022e001201ac699014a009401a812f008e00c41818165007a17dc0278295020e1822072c30301ca0d5a098c9e70339011e0b08047001a06640b28c31011604c4049410d86220982023c167008e059405281990592059c2a2823d09c60d7c3f0810d0962361c0694167860606640b3816482d3003404d416799e6059c15e874708a9059e3a3909682cb0294084413182ca02940984165847a03241fb87e0806302940184161814a009207ec3f70e79029600780a5024a03f424a808a81fb02943f28124814b02940cc830301fa00642c4893281fb00f4052819913e60c0a052c0fd16d602942d880e50606162c3ef826514ee041a078c1251069039e078806501ce0a7408c8a890273139c8464015802a04e2070c00d062e024c02d85fb014f0d6c0af8041807a190c19f863f005a0c0a00ac00d062e024c00a854d00b61b1c4d583a307b1005600683170d8e0ca419a816101c21f8c05380151ac201020abc239001a20c41f884af03320fdc00d40e182ae19f4194831700b60d7c11c80e1012105863638c3a82bf00841ad415d801a024a0abc317023a0cdc18180e52275019604480651c5a01da02dc00d0fc647ac086831700b60d9a09dc12b027505565f3806c82a7145c2b2414d8a2e1122002c5310009052e29a8004829314dc0024145887a00120a1c1bb000905062208004826b10fc00241338ac20012096c563000904ae2ac8004824b06d400241178a7e001208ac53b0009044e29c8004818b128400240b3818a02ca087c9af0115013e18885df0b0a0c8a023c00d017d00861a0806e803702fc11e80c68033003c00c85e920a60e8c00d811d21a60c0a00dc5fb0746265c00d8239060602940108019008e124c10589e8808f0e8c4cb8005008e066c674804f1569011e00c8047073d041e1a88222804306640109211020d011e2fd825313d1006e006801b132e0c0c05281990b12043c11c832d1ad218cc35292150b42020c023410f80320cb42464019865a0062083cab5152e4084011402180420f1c05d41038c1618ba00cc2950606029400c819881ff17bc3a0832b00e9015610a805481fb2d7c08e40f784b63ae206cc25b01b102b612d80ac816b096c05a40b384b602ca047c25b011d005612d801480af096c02b402184b60082048c25b0121010612d804081eb096c1b040f384b60df2078c25b13dd03ae12d882a81d3096c51140e784b60552072c25b16f9038e12d847881bf096c59840d784b62bd206ac25b1685034e12d8b5c8193096c55840c784b6275a05fc25b149102ee12d8b26815f096c4bc40ab84b6263204dc25b1475025e12d8a2a8127096c510408d84b6295a045c25b157d022612d89e4810f096c4fc407f84b6274a03ec25b15a901ee12d8af680ef096c4e3407184b62c7a037c25b1525)) (q (ReplayFast.packedGroup 6 0x3450b804300a63b4a021c00f09ce0154024403b801e285c0b181471d4a00ce10b8213007500b6029830f0fb643e2015c00d0056006400d8a17005a085c8ec89a2805b006401a402b8086006600d800f003200f409c803300330064015800f042e058c55e84e710ba36f42a680048057006400d8ad28033006c0238019009e138c026835506b600ac321833f0c7e00b4568404f801e006c00c908d1569006610b8c73000f003c10b835502c6013c2738a85000e00642428aa523b207ec4db404f801e085c20591d9147e2a144db8007154a36f40784027801e00c435280c5000a0494099812d03c6052c0138b0506a203fc0274005818a014c01886a50009017e092811703c900160238203000900a6007802880bb252c086401d84fe007202dc27b003901261e3803c8057012401540578d4a07143e24055842e139c01e4017802e2c72001c9af0005014e2808002809b407400140498d7e000a023c67b0005010633c8002807b005c54b403b802e250201cc017076d00de00b88d6806b005c5074033802e2a6a018c4810005006600c8007800e255a00ccff5003215d2014c0071145009e00b8b4a8047005c06d4021802e2834507401f800e251200eca3d0005001e0038ab7002e000c0068a97135e141427e8ab500722af432289b704aa17b4066401b89fa000a003c0030142003400d8017152e085455e8a13015216041e389b707962a141d18309000e0a544e58aba8037003400d801700062a5c50989b70a0a00e402a401b8216000a00cc0c50a9a153c08b808e802f463c001400b8016285a00ac8b1047a2382009c1250735004600185010355000e007815d0026005400c801100ee000c00d806d06060ca40598199003a272c11c829505aa1234040807b006627fa008c00300fa005c013801b060600dc6628010802f153c181801b0bee03e46ff88ab11e9005615b8027003201ba001c01301c2042400c803506aa005c009805b0032013400a8027003e00848ea835d07e2000c0564017802e00640138068803f044c09d40198116005c61c8048802f006c00980170fc6029400f8a8900da008c5a082550066006413885710a9a01843da401989ce0062011c017014a007c03680130fc62a2400d8199004603f403d4023802e029400f806d00260ca42918239005228240ce401f802e0dc4777801700261f8c05280230652072400f837900f22d6c117401f8606066400d861b00260f040ce8e2d17ce2ad406c801f01a5008e009801b01660c0a00bc0130fc605841aa801b0c36008c018823913060c0c00b819d00ca039c05a80e500da04640ab4017804600c411c83031306006c30d816100260de403c829306120cd400b862901c600cc1a08a610712066c1d18257228900ce544848500f500c60b0801d802600740184023808e02440118031833a28240aa4023808e004c00ec0212252017200dc013007a17ec00e801b02c20574011808900da2f9c11e8d350331008e0ae8031007a004c08c813080370034009801b004600c60068093007a004c2fd802702bd008e1bc8366803b006c0268012803700f46a18012803306a40ce40138026006c091801d0032004c00d80e903860104038401d8026006400d812301d2070c01380708037004c00d801d00da003454b801900461604046401b860600642fb801b0062003404b80d5124100c6009801d8082009a00dc019003601ac61c816880370e2c1814019803202940134019840e01bc0ae80b10381004e006809300262f9c0098383040e00640978c01078a0ae40844013802602c4018806e802700640138013003a01b200cc019003601ba00ec85900d1006e09780190bd2081c0804013801a006c04d801d00fe006406b80130036007403f8a97144a014c05d401d8036003404d83f1003a02c401880d700762f9a00ec00d0036026c15b8a9700d630e401380d68037043c0ae801b016200c400e85e9144a00cc029c3f107ee389c0cc4033817a01ea00ec01b003a02c4018803300a6015c02f808480af0664042824b10920672029c16517ce01da019c01b003a0fc411c8a5f03320fdc11e80c70066021a00ec1090ace05841f8801d007708e411e8a5f0331007601083588037007401d801b07e200340298093147e35540ce401b8076017c0cc83f7003a0034125819d06ce015c02f8199211a0d7c27188730035015e36180bf00c635a41088ec480a7003450b80f70386009c544403b803a0034011808d0b0200d6013806c803b006400680930bd200d400e80d5017201a200ec00d003a024a01ac019001a024c2f480bd132e2a22018c6990062011c3518ce2806713ec439402f8416054a00fc485112e1b5c314829f0b361de422b401381be070a008c01900220ecc1948053003200440a180c1019e04f4332832907660e741818295069e198c0ad814b07b21a8c16e802f04d233cc0cc40118022030c00c831f054e123405282d50146007c1d887cf01a200cc0334011803200d400680190022004c1948033803200cc1a7866500ae1a8c355803b01de0f6202bc66505ae0bfc1cb803b00a71a941ec403b82962c5c002401380ae007c008866500320294009805300ea032c051814100760b5203ac0190bf632bc18186630cb21a3c2e2811c80271aac352801305d20bfc1ec405786520062029c0110cca) (q (ReplayFast.packedGroup 4 0x160008037000e00240028001001a230c01f8007000a00242a5800d013e079400785ef013e152c02c81e8800f001c000800d1186002c46a88b1002a0172005c8c3002a2f9a004c01b001e003400088c3000a001c46d88e111b20d4c1fb8009063222c44718041075a014c02580310d4a1a6c351802d0cc2199425291cd008a1d0402d809905b9001e00088e6800b00040068005001e230c0a388e10052047c42c801b1926166c01b88df042a3aba002c89f000300340078007000a000408c803d003640940054007801e00140008119007a0e9c55e801b001e046401e80070015001600d800f142e058c01a8a13042e139c2b98a170a9a153c00240018036003c00c800d142e000400e84e70056004c0198163028e0042009c00d142e007427380210746058c009801e803b003c5094013801e285c0b18217003a014402f801306a2093a00ec00f007a435450b40018032003450b8001042e00d2000c01d0002008c6eb8163007200640068a17143a00ac01d8027005e17dc1614027804e00e201dc00f02c6285c52a84e7003f36f4013401d801e058c00c800d142e051c00f84e7006600460298eaa8003014c0068043003200ec015800f001a058c018869b0002299c02b4001801e011c0068163027e00746878011000201cc5b540438032) (ReplayFast.packedGroup 1 0xc632801b0002239c0038001000a22c446f90830c8a005c012889e800b00140038001001a23942f688c3017a23545af8ea1024e238a003c001006d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35468 : (runProg 6 (evenMask 217) (s35468,get4 s35468 0) p35468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h37 h46 h54 h58 h61 h63 h64 h69 h80 h84 h91 h94 h99 h100 h104 h107 h116 h117 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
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
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35468 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4330 u27 27) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),(R Z5303 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1735 u36 36),Z6028,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u63 Z2839 63),Z6794,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z247,(R Z4678 u117 117),Z247,Z247⟩,⟨(R u84 Z1007 84),Z5415,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6194 u28 28),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7003 u37 37),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z422 65),Z4861,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),Z5549,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 (R u100 Z2276 100) 107),(R Z6374 u99 99),(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨Z3412,(R (R (R Z7447 u28 28) u37 37) u80 80),Z3412,Z3412⟩⟩,⟨⟨Z580,Z5019,Z580,Z580⟩,⟨(R Z1443 u91 91),Z5768,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z6566 u28 28),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3854,(R Z7723 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4411,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,(R (R Z5325 u27 27) u91 91),Z811,Z811⟩,⟨Z1758,(R Z6062 u28 28),Z1758,Z1758⟩,⟨Z2888,Z6889,Z2888,Z2888⟩⟩,⟨⟨(R Z294 u69 69),Z4740,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1044,(R (R (R Z5439 u27 27) u91 91) u117 117),Z1044,Z1044⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6236 u80 80),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3200 126),(R Z7071 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z460,(R Z4890 u117 117),Z460,Z460⟩,⟨Z1212,Z5600,Z1212,Z1212⟩,⟨Z2323,(R Z6424 u99 99),Z2323,Z2323⟩,⟨Z3475,(R Z7491 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z615,Z5054,Z615,Z615⟩,⟨Z1499,Z5818,Z1499,Z1499⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6620,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4026,(R (R Z7758 u28 28) u37 37),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4531,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z885 u20 20),Z5366,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1908,(R Z6112 u80 80),Z1908,Z1908⟩,⟨(R u57 Z2945 57),Z6923,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4782,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5481 u27 27) u91 91),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2183,(R Z6294 u80 80),Z2183,Z2183⟩,⟨(R u126 Z3303 126),Z7107,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z486,Z4939,Z486,Z486⟩,⟨(R u57 Z1242 57),(R Z5634 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2386 126),(R Z6474 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3548,(R Z7568 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R Z647 u69 69),(R (R (R Z5218 u27 27) u91 91) u117 117),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1606,Z5841,Z1606,Z1606⟩,⟨Z2652,(R (R Z6668 u37 37) u116 116),Z2652,Z2652⟩,⟨Z4099,(R (R (R Z7821 u37 37) u99 99) u116 116),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4623,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,Z5394,Z909,Z909⟩,⟨(R Z1971 u104 104),(R Z6152 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2961 121),(R Z6972 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4807 u27 27) u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R (R Z5500 u27 27) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R (R Z6330 u80 80) u104 104),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3353,(R Z7248 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4963 u27 27) u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1316,Z5726,Z1316,Z1316⟩,⟨(R u107 Z2438 107),Z6524,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3690,(R Z7641 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5273 u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u1 Z1668 1),Z5962,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R (R Z2743 u37 37) u54 54) u61 61) u181 181),Z6719,(R (R (R (R Z2743 u37 37) u54 54) u61 61) u181 181),(R (R (R (R Z2743 u37 37) u54 54) u61 61) u181 181)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4345 u27 27) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z749 71),(R Z5308 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1741 100),Z6036,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2848,(R Z6823 u37 37),Z2848,Z2848⟩⟩,⟨⟨Z269,Z4686,Z269,Z269⟩,⟨(R u84 Z1017 84),(R (R Z5424 u27 27) u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2052 u36 36),Z6202,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3104,(R Z7023 u37 37),Z3104,Z3104⟩⟩,⟨⟨(R u65 Z430 65),Z4865,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,(R Z5562 u117 117),Z1182,Z1182⟩,⟨Z2281,(R Z6384 u104 104),Z2281,Z2281⟩,⟨Z3422,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z587,Z5037,Z587,Z587⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5772,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2512 57),(R Z6580 u37 37),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z3959 u117 117),(R (R Z7734 u28 28) u99 99),(R Z3959 u117 117),(R Z3959 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4443,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z5337,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1790 u36 36) u43 43),Z6072,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z6893,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z298 u69 69),Z4746,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1054,(R (R Z5457 u27 27) u91 91),Z1054,Z1054⟩,⟨(R u121 Z2128 121),Z6252,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),(R (R Z7077 u80 80) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z470,Z4895,Z470,Z470⟩,⟨(R u84 Z1219 84),Z5609,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2334,Z6440,Z2334,Z2334⟩,⟨Z3498,(R Z7520 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z623,Z5200,Z623,Z623⟩,⟨(R u63 Z1562 63),(R Z5824 u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2608 u116 116),(R (R Z6634 u99 99) u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4042,(R (R Z7768 u28 28) u116 116),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4558,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z894 84),Z5371,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6124,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2949 121),Z6929,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4792,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,(R (R Z5485 u27 27) u91 91),Z1103,Z1103⟩,⟨Z2188,(R Z6304 u80 80),Z2188,Z2188⟩,⟨(R Z3315 u127 127),(R Z7128 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z490,Z4947,Z490,Z490⟩,⟨(R u121 Z1268 121),(R Z5643 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2393 126),(R Z6488 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3613,(R (R Z7590 u28 28) u99 99),Z3613,Z3613⟩⟩,⟨⟨Z652,Z5236,Z652,Z652⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5847 u117 117),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z6684 u104 104) u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z4190,(R Z7845 u104 104),Z4190,Z4190⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4639,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z940 u20 20),(R Z5399 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1975,(R Z6162 u116 116),Z1975,Z1975⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6976 u37 37),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4811 u27 27) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),(R (R Z5506 u27 27) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2258,(R Z6340 u80 80),Z2258,Z2258⟩,⟨Z3372,(R (R Z7255 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z550,(R Z4975 u117 117),Z550,Z550⟩,⟨(R Z1337 u94 94),Z5733,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2459,Z6532,Z2459,Z2459⟩,⟨Z3727,(R (R Z7650 u28 28) u116 116),Z3727,Z3727⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5286,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1695 65),Z5986,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2813 126),Z6731,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4350 u27 27) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z770,(R (R Z5316 u27 27) u91 91),Z770,Z770⟩,⟨(R u100 Z1749 100),Z6046,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6845 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z286,Z4702,Z286,Z286⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5428 u27 27) u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z2056 u36 36),(R Z6212 u37 37),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3120,(R (R Z7029 u104 104) u116 116),Z3120,Z3120⟩⟩,⟨⟨Z447,(R Z4879 u117 117),Z447,Z447⟩,⟨Z1197,(R Z5573 u117 117),Z1197,Z1197⟩,⟨(R u100 Z2285 100),Z6404,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3443,(R Z7464 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z594 u80 80),(R Z5043 u117 117),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1484,Z5777,Z1484,Z1484⟩,⟨(R u121 Z2542 121),Z6592,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R (R Z3990 u27 27) u91 91),(R Z7738 u28 28),(R (R Z3990 u27 27) u91 91),(R (R Z3990 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4454 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z5344,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u104 104),(R Z6084 u104 104),(R (R u100 (R Z1866 u99 99) 100) u104 104),(R (R u100 (R Z1866 u99 99) 100) u104 104)⟩,⟨(R Z2926 u116 116),Z6897,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4769 u27 27) u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5462 u27 27) u91 91),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z2151,Z6264,Z2151,Z2151⟩,⟨(R u63 Z3229 63),Z7083,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z477,Z4901,Z477,Z477⟩,⟨Z1223,Z5615,Z1223,Z1223⟩,⟨Z2344,Z6448,Z2344,Z2344⟩,⟨Z3505,(R Z7530 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z631,Z5206,Z631,Z631⟩,⟨Z1581,Z5829,Z1581,Z1581⟩,⟨Z2613,(R (R Z6646 u99 99) u116 116),Z2613,Z2613⟩,⟨Z4059,(R (R Z7780 u99 99) u116 116),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4566,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z901 84),Z5377,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166),Z6134,(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2953 121),(R Z6937 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4796,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1118,(R (R (R Z5490 u27 27) u91 91) u117 117),Z1118,Z1118⟩,⟨(R u107 Z2225 107),(R (R Z6312 u28 28) u80 80),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3321,(R (R Z7135 u28 28) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4952 u27 27) u91 91),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 Z1280 121),(R Z5648 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u63 Z2409 63),Z6502,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3641,(R Z7594 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z663,(R Z5243 u117 117),Z663,Z663⟩,⟨Z1650,Z5855,Z1650,Z1650⟩,⟨Z2667,(R Z6694 u116 116),Z2667,Z2667⟩,Z4234⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4651,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z950 84),(R Z5404 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1986 7),Z6172,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,(R Z6982 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4832,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u7 Z1148 7),(R Z5517 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2268 u36 36),(R Z6348 u80 80),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3378,(R Z7322 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z557,Z4989,Z557,Z557⟩,⟨(R u84 Z1431 84),(R Z5739 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z6542 u28 28) u99 99),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3757,(R Z7675 u37 37),Z3757,Z3757⟩⟩,⟨⟨(R u7 Z713 7),Z5292,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z5998,Z1712,Z1712⟩,⟨(R Z2821 u117 117),(R Z6749 u80 80),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4299 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4371,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z779,(R (R Z5321 u27 27) u91 91),Z779,Z779⟩,⟨(R u100 Z1753 100),Z6054,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6885,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z290,(R Z4715 u117 117),Z290,Z290⟩,⟨Z1027,(R (R Z5435 u27 27) u91 91),Z1027,Z1027⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6226 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7049,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z456,(R Z4885 u117 117),Z456,Z456⟩,⟨(R Z1207 u20 20),Z5578,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173),(R Z6412 u28 28),(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173),(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173)⟩,⟨Z3469,(R (R Z7480 u80 80) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R Z598 u80 80),Z5048,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R Z1495 u94 94),(R Z5783 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2560,(R Z6602 u99 99),Z2560,Z2560⟩,⟨Z4010,(R (R (R Z7749 u28 28) u99 99) u104 104),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4462,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,Z5349,Z864,Z864⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6102,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z6911 u37 37),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4778,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,(R (R Z5468 u27 27) u91 91),Z1077,Z1077⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6276 u104 104),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7088 u99 99),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z482,Z4931,Z482,Z482⟩,⟨(R u84 Z1227 84),Z5629,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u126 Z2377 126),Z6460,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3524,(R Z7539 u99 99),Z3524,Z3524⟩⟩,⟨⟨Z638,(R (R Z5214 u27 27) u91 91),Z638,Z638⟩,⟨(R (R Z1602 u91 91) u127 127),Z5835,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2623,(R (R Z6654 u37 37) u104 104),Z2623,Z2623⟩,⟨Z4082,(R Z7809 u104 104),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4575 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z905 84),Z5390,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1957,(R Z6142 u99 99),Z1957,Z1957⟩,⟨(R u121 Z2957 121),Z6956,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4802 u27 27) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1126 u94 94),(R (R (R Z5495 u27 27) u91 91) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z6320 u80 80),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3327,(R Z7193 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z4959 u27 27) u91 91),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5712,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2428 107),(R Z6512 u37 37),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3647,(R Z7603 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5269,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5864 u117 117),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6710 u116 116),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z4247⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4663,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z999 84),Z5409,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1997 7),Z6184,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),(R (R Z6995 u28 28) u37 37),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4849,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),Z5544,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2272 107),Z6358,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3385,(R (R Z7413 u28 28) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z5010,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,⟨(R u84 Z1437 84),Z5761,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2501 u104 104),(R (R Z6552 u28 28) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3799,(R (R Z7692 u28 28) u104 104),Z3799,Z3799⟩⟩,⟨⟨(R u7 Z720 7),Z5296,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1730,(R Z6012 u104 104),Z1730,Z1730⟩,⟨(R u63 Z2830 63),Z6767,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4331 u27 27) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),Z5304,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1736 u36 36),Z6030,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2840 63),Z6795,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z265,(R Z4679 u117 117),Z265,Z265⟩,⟨(R u84 Z1008 84),(R (R Z5418 u27 27) u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2032,(R Z6196 u28 28),Z2032,Z2032⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7010 u37 37),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z424 65),Z4862,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),Z5559,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 (R u100 Z2277 100) 107),(R Z6376 u99 99),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,⟨Z3413,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3413,Z3413⟩⟩,⟨⟨Z581,Z5030,Z581,Z581⟩,⟨Z1447,Z5769,Z1447,Z1447⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z6568 u28 28),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3866,(R (R Z7725 u104 104) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4415,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z5333,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R Z6064 u28 28),Z1763,Z1763⟩,⟨Z2897,Z6890,Z2897,Z2897⟩⟩,⟨⟨(R Z295 u69 69),Z4741,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1046,(R (R Z5441 u27 27) u91 91),Z1046,Z1046⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6240,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3201 126),(R (R Z7072 u28 28) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z461,Z4891,Z461,Z461⟩,⟨(R u84 Z1213 84),Z5602,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2325,(R Z6428 u37 37),Z2325,Z2325⟩,⟨Z3488,Z7492,Z3488,Z3488⟩⟩,⟨⟨Z618,(R (R Z5193 u27 27) u91 91),Z618,Z618⟩,⟨Z1553,(R Z5819 u117 117),Z1553,Z1553⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6622 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4030,(R (R Z7760 u28 28) u104 104),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4539 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),Z5367,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1919 u69 69),Z6114,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2946 57),(R Z6925 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4784 u27 27) u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5482 u27 27) u91 91),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2185,(R Z6296 u80 80),Z2185,Z2185⟩,⟨(R u126 Z3304 126),(R Z7108 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z487,Z4941,Z487,Z487⟩,⟨(R u57 Z1244 57),Z5636,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2388 126),(R Z6476 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3550,(R Z7578 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z5219 u27 27) u91 91),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1614,(R Z5843 u117 117),Z1614,Z1614⟩,⟨Z2657,(R Z6672 u37 37),Z2657,Z2657⟩,⟨(R Z4106 u117 117),(R (R Z7822 u37 37) u99 99),(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4627,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z910,Z5395,Z910,Z910⟩,⟨(R Z1972 u104 104),Z6154,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2962 121),Z6973,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4808 u27 27) u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),(R (R Z5501 u27 27) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,(R (R Z6332 u80 80) u104 104),Z2242,Z2242⟩,⟨Z3355,(R (R Z7252 u28 28) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z546,(R (R Z4964 u27 27) u91 91),Z546,Z546⟩,⟨Z1322,Z5727,Z1322,Z1322⟩,⟨(R u107 Z2440 107),(R Z6526 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3691,(R Z7643 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5274,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u1 Z1674 1),Z5968,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R (R Z2744 u37 37) u54 54) u61 61) u181 181),Z6720,(R (R (R (R Z2744 u37 37) u54 54) u61 61) u181 181),(R (R (R (R Z2744 u37 37) u54 54) u61 61) u181 181)⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4346 u27 27) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z751 71),Z5310,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,Z6040,Z1743,Z1743⟩,⟨Z2857,(R Z6839 u28 28),Z2857,Z2857⟩⟩,⟨⟨Z270,Z4687,Z270,Z270⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5425 u27 27) u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z2053 u36 36),(R Z6206 u99 99),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3116,(R Z7024 u37 37),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z431 65),Z4866,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1184,Z5563,Z1184,Z1184⟩,⟨(R u100 Z2282 100),(R Z6394 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3425,(R (R Z7456 u80 80) u104 104),Z3425,Z3425⟩⟩,⟨⟨Z588,(R Z5038 u117 117),Z588,Z588⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5774,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2518 57),(R Z6582 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3974,(R (R Z7735 u28 28) u37 37),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4446,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z5338,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u43 43),(R Z6076 u99 99),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2908,(R Z6894 u99 99),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z302 7),(R Z4747 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1060,(R (R Z5458 u27 27) u91 91),Z1060,Z1060⟩,⟨Z2136,(R Z6256 u28 28),Z2136,Z2136⟩,⟨(R u126 Z3207 126),(R Z7078 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z472,Z4896,Z472,Z472⟩,⟨(R u84 Z1220 84),Z5611,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2336,(R Z6442 u116 116),Z2336,Z2336⟩,⟨Z3500,(R Z7522 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z625,Z5201,Z625,Z625⟩,⟨(R u63 Z1563 63),Z5825,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2610 u116 116),(R (R Z6636 u99 99) u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4043,(R Z7769 u99 99),Z4043,Z4043⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4559,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z895,Z5374,Z895,Z895⟩,⟨(R (R Z1923 u69 69) u117 117),Z6126,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2950 121),(R Z6930 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4793,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,(R (R Z5486 u27 27) u91 91),Z1105,Z1105⟩,⟨(R u107 Z2219 107),(R Z6306 u80 80),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3317,(R (R Z7130 u28 28) u99 99),Z3317,Z3317⟩⟩,⟨⟨Z491,(R Z4948 u117 117),Z491,Z491⟩,⟨(R u121 Z1270 121),Z5644,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2394 126),Z6492,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3632,(R (R Z7591 u28 28) u37 37),Z3632,Z3632⟩⟩,⟨⟨Z653,Z5237,Z653,Z653⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5848 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6686 u104 104),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z4203,(R Z7851 u116 116),Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4642,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z941 u20 20) u27 27),Z5400,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R Z1976 u104 104),(R Z6164 u116 116),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6979,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4823,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),Z5511,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2261,(R (R Z6342 u80 80) u116 116),Z2261,Z2261⟩,⟨Z3373,Z7261,Z3373,Z3373⟩⟩,⟨⟨Z551,Z4976,Z551,Z551⟩,⟨Z1338,(R Z5734 u117 117),Z1338,Z1338⟩,⟨Z2461,(R Z6534 u28 28),Z2461,Z2461⟩,⟨Z3729,(R Z7651 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z705,Z5287,Z705,Z705⟩,⟨(R u65 Z1703 65),(R Z5990 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2815 126),(R Z6733 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4351 u27 27) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z771,(R (R Z5317 u27 27) u91 91),Z771,Z771⟩,⟨(R u100 Z1750 100),Z6048,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2874 u117 117),(R (R Z6846 u28 28) u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z287,(R Z4710 u117 117),Z287,Z287⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5429 u27 27) u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2083,(R Z6214 u104 104),Z2083,Z2083⟩,⟨(R Z3121 u116 116),(R Z7036 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z450,Z4881,Z450,Z450⟩,⟨(R Z1203 u20 20),Z5574,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u100 Z2286 100),Z6406,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3445,(R Z7465 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R Z595 u80 80),Z5044,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1485,(R Z5779 u117 117),Z1485,Z1485⟩,⟨(R u121 Z2547 121),(R Z6596 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3997,(R (R Z7739 u28 28) u116 116),Z3997,Z3997⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4455 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z5345,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),Z6090,(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116)⟩,⟨(R (R Z2927 u104 104) u116 116),Z6898,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4774,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5465 u27 27) u91 91),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6268 u99 99),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u63 Z3231 63),Z7084,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z478,Z4921,Z478,Z478⟩,⟨Z1224,Z5626,Z1224,Z1224⟩,⟨Z2345,Z6450,Z2345,Z2345⟩,⟨Z3517,Z7531,Z3517,Z3517⟩⟩,⟨⟨Z632,(R (R Z5209 u27 27) u91 91),Z632,Z632⟩,⟨Z1582,Z5830,Z1582,Z1582⟩,⟨Z2619,(R (R Z6648 u99 99) u116 116),Z2619,Z2619⟩,⟨(R (R Z4063 u27 27) u91 91),(R Z7781 u99 99),(R (R Z4063 u27 27) u91 91),(R (R Z4063 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4567,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z902 84),(R Z5378 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R (R Z1948 u37 37) u46 46) u54 54) u166 166),Z6136,(R (R (R (R Z1948 u37 37) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u37 37) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2954 121),(R (R Z6940 u37 37) u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4797,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1121,(R (R Z5491 u27 27) u91 91),Z1121,Z1121⟩,⟨(R u107 Z2228 107),(R Z6314 u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3322,Z7141,Z3322,Z3322⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4953 u27 27) u91 91),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1282 u91 91),Z5650,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u63 Z2411 63),(R Z6506 u99 99),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3642,(R (R Z7595 u28 28) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5245,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5858 u117 117),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2668,Z6698,Z2668,Z2668⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4654,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z969 u91 91),Z5405,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1987 7),(R Z6174 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6986 u37 37),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z387,Z4833,Z387,Z387⟩,⟨(R u7 Z1149 7),Z5518,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2269 107),Z6352,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3380,(R Z7336 u99 99),Z3380,Z3380⟩⟩,⟨⟨Z559,Z5006,Z559,Z559⟩,⟨Z1432,Z5741,Z1432,Z1432⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z6544 u28 28) u99 99),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3793,(R (R Z7680 u104 104) u116 116),Z3793,Z3793⟩⟩,⟨⟨(R u7 Z714 7),Z5293,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1717,(R Z6006 u37 37),Z1717,Z1717⟩,⟨Z2825,(R Z6754 u28 28),Z2825,Z2825⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4383,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z780,(R (R Z5322 u27 27) u91 91),Z780,Z780⟩,⟨(R u100 Z1754 100),Z6056,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2878,(R Z6886 u80 80),Z2878,Z2878⟩⟩,⟨⟨Z291,Z4722,Z291,Z291⟩,⟨Z1030,(R (R Z5436 u27 27) u91 91),Z1030,Z1030⟩,⟨(R u121 Z2115 121),(R Z6228 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3195 126),(R Z7058 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z457,Z4886,Z457,Z457⟩,⟨(R Z1208 u20 20),(R Z5581 u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6416,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3470,(R (R Z7486 u80 80) u116 116),Z3470,Z3470⟩⟩,⟨⟨Z599,Z5049,Z599,Z599⟩,⟨(R Z1496 u94 94),(R Z5784 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2576,(R Z6604 u99 99),Z2576,Z2576⟩,⟨Z4011,(R (R Z7753 u28 28) u99 99),Z4011,Z4011⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4463,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z873,Z5350,Z873,Z873⟩,⟨Z1898,Z6104,Z1898,Z1898⟩,⟨(R u57 Z2939 57),Z6919,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4779,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,(R (R (R Z5469 u27 27) u91 91) u117 117),Z1079,Z1079⟩,⟨Z2171,Z6284,Z2171,Z2171⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7090 u104 104),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z483,(R Z4933 u117 117),Z483,Z483⟩,⟨Z1228,Z5630,Z1228,Z1228⟩,⟨(R u126 Z2380 126),Z6464,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3545,(R Z7541 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z641,(R (R Z5215 u27 27) u91 91),Z641,Z641⟩,⟨(R Z1603 u127 127),Z5838,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2630,(R (R Z6656 u37 37) u104 104),Z2630,Z2630⟩,⟨Z4091,(R Z7811 u104 104),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4581,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z906 84),Z5391,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1959,(R Z6144 u99 99),Z1959,Z1959⟩,⟨(R u121 Z2958 121),(R Z6957 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4803 u27 27) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1127 u94 94),(R (R Z5496 u27 27) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 Z2238 107),(R (R Z6322 u80 80) u99 99),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3328,(R Z7198 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4960 u27 27) u91 91),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5713 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2429,(R Z6514 u104 104),Z2429,Z2429⟩,⟨Z3649,(R (R Z7612 u37 37) u99 99),Z3649,Z3649⟩⟩,⟨⟨Z683,Z5270,Z683,Z683⟩,⟨(R (R Z1658 u80 80) u94 94),Z5866,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6713,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,(R (R Z4254 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4666,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1001 84),Z5410,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2018 71),Z6188,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6996 u28 28) u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4853,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),Z5545,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6360,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨Z3386,(R (R Z7418 u80 80) u104 104),Z3386,Z3386⟩⟩,⟨⟨Z574,Z5015,Z574,Z574⟩,⟨(R u84 Z1438 84),Z5762,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z6554 u28 28),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3800,(R Z7693 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R u7 Z722 7),Z5298,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1731,Z6018,Z1731,Z1731⟩,⟨(R u63 Z2833 63),(R (R Z6783 u28 28) u80 80),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R (R Z4315 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4342 u27 27) u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z746 71),Z5305,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1739 100),Z6032,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u63 Z2842 63),(R Z6808 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z267,Z4682,Z267,Z267⟩,⟨(R u84 Z1010 84),(R (R Z5421 u27 27) u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2044,Z6198,Z2044,Z2044⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7016 u37 37) u99 99),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z427 65),Z4863,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),Z5560,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2278 107),(R Z6380 u37 37),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3415,(R (R Z7449 u28 28) u80 80),Z3415,Z3415⟩⟩,⟨⟨Z582,(R Z5032 u117 117),Z582,Z582⟩,⟨Z1458,(R Z5770 u117 117),Z1458,Z1458⟩,⟨Z2507,Z6572,Z2507,Z2507⟩,⟨Z3868,(R Z7728 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4431,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),Z5334,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6066,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z6891 u28 28),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z296 u69 69),Z4744,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1049,(R (R Z5454 u27 27) u91 91),Z1049,Z1049⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6244,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3202 126),(R Z7073 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z462,Z4892,Z462,Z462⟩,⟨(R u84 Z1215 84),(R Z5604 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2326,(R Z6432 u104 104),Z2326,Z2326⟩,⟨Z3489,Z7504,Z3489,Z3489⟩⟩,⟨⟨Z620,Z5197,Z620,Z620⟩,⟨Z1555,Z5821,Z1555,Z1555⟩,⟨Z2596,Z6628,Z2596,Z2596⟩,⟨(R Z4034 u117 117),(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4543,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z891 84),Z5368,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6116,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u57 Z2947 57),(R Z6926 u37 37),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4788,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5483 u27 27) u91 91),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2186,(R Z6298 u80 80),Z2186,Z2186⟩,⟨(R u126 Z3305 126),(R Z7112 u37 37),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z488,Z4942,Z488,Z488⟩,⟨(R u57 Z1245 57),(R Z5639 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2390 126),Z6484,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3551,(R Z7588 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5220 u27 27) u91 91),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5844,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6680 u104 104),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨(R Z4107 u117 117),(R (R Z7842 u37 37) u116 116),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4634 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z915,Z5397,Z915,Z915⟩,⟨(R Z1973 u104 104),Z6158,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2963 121),Z6974,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4809 u27 27) u91 91) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5503 u27 27) u91 91) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2254,(R Z6334 u80 80),Z2254,Z2254⟩,⟨Z3357,(R Z7253 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z547,Z4972,Z547,Z547⟩,⟨Z1328,Z5730,Z1328,Z1328⟩,⟨(R Z2451 u127 127),(R Z6528 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3696,(R (R Z7647 u28 28) u104 104),Z3696,Z3696⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5275,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1692 65),Z5974,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2809 126),(R Z6721 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4287⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4347 u27 27) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z754 u80 80),(R (R Z5313 u27 27) u91 91),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1744,(R Z6042 u80 80),Z1744,Z1744⟩,⟨Z2858,(R (R Z6843 u28 28) u104 104),Z2858,Z2858⟩⟩,⟨⟨Z271,Z4698,Z271,Z271⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5426 u27 27) u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2054,(R Z6208 u99 99),Z2054,Z2054⟩,⟨(R Z3118 u116 116),(R (R Z7025 u37 37) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z440,Z4876,Z440,Z440⟩,⟨Z1191,Z5566,Z1191,Z1191⟩,⟨(R u100 Z2283 100),(R Z6396 u116 116),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3427,(R Z7457 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z592,Z5040,Z592,Z592⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5775 u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2535 121),(R Z6584 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3982,(R (R Z7736 u28 28) u104 104),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4447,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z845 65),Z5341,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1859 100),(R Z6080 u37 37),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2913,(R Z6895 u37 37),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z303 7),Z4749,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1070 u69 69),(R (R Z5459 u27 27) u91 91),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2138,Z6258,Z2138,Z2138⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7079 u80 80),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z473,(R Z4898 u117 117),Z473,Z473⟩,⟨(R u84 Z1221 84),Z5612,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2339,(R Z6444 u116 116),Z2339,Z2339⟩,⟨Z3501,(R Z7527 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z628,Z5202,Z628,Z628⟩,⟨(R u63 Z1568 63),Z5826,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2611,(R Z6638 u99 99),Z2611,Z2611⟩,⟨Z4054,Z7775,Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4562,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,Z5375,Z897,Z897⟩,⟨Z1924,(R Z6130 u28 28),Z1924,Z1924⟩,⟨(R u121 Z2951 121),Z6931,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4794,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R (R Z5488 u27 27) u91 91),Z1108,Z1108⟩,⟨(R u107 Z2221 107),(R Z6308 u80 80),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3318,(R (R Z7132 u28 28) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z492,Z4949,Z492,Z492⟩,⟨(R u121 Z1271 121),Z5645,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2401,(R Z6494 u28 28),Z2401,Z2401⟩,⟨Z3633,(R (R Z7592 u28 28) u104 104),Z3633,Z3633⟩⟩,⟨⟨Z654,Z5239,Z654,Z654⟩,⟨Z1637,Z5850,Z1637,Z1637⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6688 u104 104),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z4214⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4643,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z943 u27 27),Z5401,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1977,Z6166,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6980 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4824,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),Z5513,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2264 u36 36) u43 43),(R (R Z6344 u80 80) u116 116),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3375,(R (R Z7297 u28 28) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z553,Z4977,Z553,Z553⟩,⟨(R Z1339 u94 94),Z5736,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2463,(R Z6536 u28 28),Z2463,Z2463⟩,⟨Z3753,Z7652,Z3753,Z3753⟩⟩,⟨⟨(R u7 Z707 7),(R Z5288 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z5994,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2816 126),(R Z6738 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4359 u27 27) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z774,(R (R Z5319 u27 27) u91 91),Z774,Z774⟩,⟨(R u100 Z1751 100),Z6050,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6852,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z288,(R Z4711 u117 117),Z288,Z288⟩,⟨Z1023,(R (R Z5432 u27 27) u91 91),Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z6216 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3123 u116 116),(R Z7038 u80 80),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z452,Z4883,Z452,Z452⟩,⟨(R Z1205 u20 20),Z5575,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u100 Z2288 100),Z6408,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3446,(R Z7467 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z596,Z5045,Z596,Z596⟩,⟨Z1487,Z5780,Z1487,Z1487⟩,⟨(R u121 Z2548 121),Z6598,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3999,(R Z7740 u28 28),Z3999,Z3999⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4458,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),Z5346,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u116 116),(R Z6094 u116 116),(R (R u100 (R Z1868 u99 99) 100) u116 116),(R (R u100 (R Z1868 u99 99) 100) u116 116)⟩,⟨(R Z2928 u104 104),(R Z6899 u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z309 7),Z4776,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z5466 u27 27) u91 91),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6270 u37 37),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7085 u28 28),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z479,(R (R Z4922 u27 27) u91 91),Z479,Z479⟩,⟨(R u84 Z1225 84),Z5627,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2346,Z6452,Z2346,Z2346⟩,⟨Z3519,(R Z7532 u99 99),Z3519,Z3519⟩⟩,⟨⟨Z635,(R (R Z5211 u27 27) u91 91),Z635,Z635⟩,⟨(R Z1600 u91 91),(R Z5832 u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2620,(R Z6650 u99 99),Z2620,Z2620⟩,⟨Z4067,(R Z7786 u37 37),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4570,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z903 84),Z5379,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166),Z6138,(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2955 121),Z6947,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,(R (R Z4799 u27 27) u91 91),Z334,Z334⟩,⟨(R Z1123 u94 94),(R (R Z5492 u27 27) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u107 Z2234 107),(R Z6316 u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3323,(R Z7164 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R Z4955 u27 27) u91 91),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1288,Z5709,Z1288,Z1288⟩,⟨(R u63 Z2415 63),(R Z6508 u99 99),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3644,(R Z7596 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5261,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1654 u94 94),Z5860,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2671,(R Z6704 u116 116),Z2671,Z2671⟩,Z4243⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4658 u117 117),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z997 84),Z5406,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1995 7),(R Z6176 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R Z6990 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4834 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),Z5519,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 (R u100 Z2270 100) 107),Z6354,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨Z3382,(R Z7337 u37 37),Z3382,Z3382⟩⟩,⟨⟨Z561,Z5007,Z561,Z561⟩,⟨(R u84 Z1434 84),Z5745,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z6548 u28 28) u37 37),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3794,(R Z7687 u116 116),Z3794,Z3794⟩⟩,⟨⟨(R u7 Z716 7),(R Z5294 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1718,(R Z6008 u37 37),Z1718,Z1718⟩,⟨Z2826,Z6755,Z2826,Z2826⟩,Z4303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4391,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z782,(R (R (R Z5323 u27 27) u91 91) u117 117),Z782,Z782⟩,⟨Z1755,Z6058,Z1755,Z1755⟩,⟨Z2884,Z6887,Z2884,Z2884⟩⟩,⟨⟨Z292,Z4723,Z292,Z292⟩,⟨Z1032,(R (R Z5437 u27 27) u91 91),Z1032,Z1032⟩,⟨(R u121 Z2117 121),Z6230,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3197 126),Z7059,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z458,Z4887,Z458,Z458⟩,⟨(R u84 Z1209 84),(R Z5582 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R (R Z2319 u37 37) u46 46) u61 61) u173 173),Z6420,(R (R (R (R Z2319 u37 37) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u37 37) u46 46) u61 61) u173 173)⟩,⟨Z3471,(R Z7487 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z606,(R Z5051 u117 117),Z606,Z606⟩,⟨(R Z1497 u94 94),Z5786,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6610 u104 104),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4019,(R (R (R Z7754 u28 28) u37 37) u104 104),Z4019,Z4019⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4523,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z882,Z5363,Z882,Z882⟩,⟨Z1899,Z6108,Z1899,Z1899⟩,⟨(R u57 Z2940 57),Z6920,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4780 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R (R Z5470 u27 27) u91 91),Z1082,Z1082⟩,⟨Z2177,(R Z6288 u116 116),Z2177,Z2177⟩,⟨(R u126 Z3301 126),Z7092,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z484,Z4935,Z484,Z484⟩,⟨Z1232,Z5632,Z1232,Z1232⟩,⟨(R u126 Z2382 126),(R Z6468 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3546,Z7545,Z3546,Z3546⟩⟩,⟨⟨Z644,(R (R Z5216 u27 27) u91 91),Z644,Z644⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5839 u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2632,(R Z6664 u37 37),Z2632,Z2632⟩,⟨Z4094,Z7812,Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4582,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z5392,Z907,Z907⟩,⟨Z1960,(R Z6148 u37 37),Z1960,Z1960⟩,⟨(R u121 Z2959 121),(R Z6961 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4805 u27 27) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1128 u94 94),(R (R Z5497 u27 27) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R (R Z6324 u80 80) u99 99),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3351,(R Z7217 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4961 u27 27) u91 91),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5715,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 Z2432 107),(R Z6516 u104 104),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3651,(R (R Z7621 u37 37) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z685,Z5271,Z685,Z685⟩,⟨Z1659,(R Z5869 u117 117),Z1659,Z1659⟩,⟨(R (R (R (R Z2740 u37 37) u54 54) u61 61) u181 181),Z6717,(R (R (R (R Z2740 u37 37) u54 54) u61 61) u181 181),(R (R (R (R Z2740 u37 37) u54 54) u61 61) u181 181)⟩,Z4263⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4667,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5412 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2019 71),Z6190,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6999 u28 28) u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4856,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),(R Z5547 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2274 107),(R Z6362 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3388,(R (R Z7428 u37 37) u80 80),Z3388,Z3388⟩⟩,⟨⟨Z575,Z5016,Z575,Z575⟩,⟨Z1439,(R Z5764 u117 117),Z1439,Z1439⟩,⟨(R Z2503 u80 80),(R Z6560 u28 28),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3823,(R (R Z7695 u28 28) u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z723 7),(R Z5299 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1732,(R Z6022 u116 116),Z1732,Z1732⟩,⟨(R u63 Z2834 63),(R Z6784 u80 80),(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R (R Z4319 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4343 u27 27) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z748 71),(R Z5307 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1740 100),Z6034,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u63 Z2843 63),Z6818,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z268,Z4683,Z268,Z268⟩,⟨(R u84 Z1013 84),(R (R Z5423 u27 27) u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2045,Z6200,Z2045,Z2045⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7022 u37 37) u104 104),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4864 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),Z5561,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2279 100),(R Z6382 u104 104),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3417,(R (R Z7450 u28 28) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z586,Z5036,Z586,Z586⟩,⟨Z1461,Z5771,Z1461,Z1461⟩,⟨(R u57 Z2509 57),(R Z6576 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3951,Z7729,Z3951,Z3951⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4439,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R Z5336 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1788 u36 36),Z6068,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6892,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z297 u69 69),Z4745,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1051,(R (R Z5456 u27 27) u91 91),Z1051,Z1051⟩,⟨(R u121 Z2126 121),Z6248,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),(R (R Z7075 u80 80) u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z467,(R Z4894 u117 117),Z467,Z467⟩,⟨Z1217,Z5606,Z1217,Z1217⟩,⟨Z2330,Z6434,Z2330,Z2330⟩,⟨Z3491,(R Z7510 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z621,Z5198,Z621,Z621⟩,⟨(R u63 Z1557 63),Z5823,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2607 u116 116),(R (R Z6632 u37 37) u99 99),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4038,(R (R Z7762 u28 28) u104 104),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4547,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z892 84),(R Z5369 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6118,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6927 u104 104),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z327 71),Z4791,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z5484 u27 27) u91 91) u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2187,(R Z6300 u80 80),Z2187,Z2187⟩,⟨(R u126 Z3306 126),(R Z7118 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z489,Z4946,Z489,Z489⟩,⟨(R u57 Z1254 57),Z5641,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2391 126),(R Z6486 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3611,(R Z7589 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R Z651 u69 69),Z5233,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5845,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2661 u116 116),(R (R Z6682 u104 104) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4115,(R (R Z7844 u104 104) u116 116),Z4115,Z4115⟩⟩⟩,⟨⟨⟨Z141,(R Z4635 u117 117),Z141,Z141⟩,⟨(R (R Z938 u20 20) u27 27),Z5398,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R Z1974 u104 104),Z6160,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2964 121),(R Z6975 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4810 u27 27) u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5504 u27 27) u91 91) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2255,(R Z6338 u80 80),Z2255,Z2255⟩,⟨Z3359,(R Z7254 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z548,Z4973,Z548,Z548⟩,⟨(R Z1336 u94 94),Z5732,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2454,Z6530,Z2454,Z2454⟩,⟨Z3725,(R Z7648 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R Z703 u94 94),Z5285,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1694 65),Z5984,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2812 126),(R Z6725 u37 37),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4289⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4349 u27 27) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z765,(R (R Z5314 u27 27) u91 91),Z765,Z765⟩,⟨Z1746,(R Z6044 u80 80),Z1746,Z1746⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6844 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z272,Z4699,Z272,Z272⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5427 u27 27) u91 91) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z2055 u36 36),(R Z6210 u37 37),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z3119 u116 116),(R Z7026 u37 37),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z446,Z4877,Z446,Z446⟩,⟨Z1196,(R Z5568 u117 117),Z1196,Z1196⟩,⟨Z2284,Z6400,Z2284,Z2284⟩,⟨Z3428,(R (R Z7463 u80 80) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R Z593 u80 80),Z5042,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5776,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2541 121),Z6586,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3986,(R Z7737 u28 28),Z3986,Z3986⟩⟩⟩,⟨⟨⟨Z35,Z4450,Z35,Z35⟩,⟨(R u65 Z847 65),Z5342,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R Z6082 u104 104),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z6896 u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4768,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R Z5460 u27 27) u91 91) u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2140,Z6260,Z2140,Z2140⟩,⟨(R u63 Z3228 63),(R (R Z7080 u80 80) u116 116),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z476,(R Z4899 u117 117),Z476,Z476⟩,⟨Z1222,(R Z5613 u117 117),Z1222,Z1222⟩,⟨Z2342,Z6446,Z2342,Z2342⟩,⟨Z3503,(R (R Z7529 u28 28) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z629,(R Z5204 u117 117),Z629,Z629⟩,⟨(R Z1574 u27 27),(R Z5828 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2612 u116 116),(R Z6644 u99 99),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4058,(R (R Z7776 u37 37) u99 99),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4565,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z899,Z5376,Z899,Z899⟩,⟨Z1937,(R Z6132 u28 28),Z1937,Z1937⟩,⟨(R u121 Z2952 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4795 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,(R (R Z5489 u27 27) u91 91),Z1114,Z1114⟩,⟨(R u107 Z2222 107),(R (R Z6310 u28 28) u80 80),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3319,(R Z7133 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z493,Z4950,Z493,Z493⟩,⟨(R u121 Z1279 121),(R Z5647 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u63 Z2404 63),Z6500,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3635,(R Z7593 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z657,Z5241,Z657,Z657⟩,⟨Z1639,Z5854,Z1639,Z1639⟩,⟨(R Z2665 u99 99),Z6690,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z4215⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4650,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z947 84),Z5403,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1984 7),Z6168,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6981,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4830,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),Z5514,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z6346 u80 80),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3376,(R Z7298 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z555,Z4985,Z555,Z555⟩,⟨(R Z1340 u94 94),Z5738,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2472,(R Z6538 u28 28),Z2472,Z2472⟩,⟨Z3756,(R (R Z7673 u37 37) u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z710 7),Z5290,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1706 u99 99),Z5996,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u126 Z2818 126),Z6744,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4298 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4362 u27 27) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z777,(R (R Z5320 u27 27) u91 91),Z777,Z777⟩,⟨(R u100 Z1752 100),Z6052,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2876 u127 127),Z6884,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z289,(R Z4714 u117 117),Z289,Z289⟩,⟨Z1025,(R (R Z5433 u27 27) u91 91),Z1025,Z1025⟩,⟨(R u57 Z2102 57),Z6224,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z453,Z4884,Z453,Z453⟩,⟨Z1206,(R Z5577 u117 117),Z1206,Z1206⟩,⟨Z2295,(R Z6410 u28 28),Z2295,Z2295⟩,⟨Z3447,(R (R Z7471 u80 80) u99 99),Z3447,Z3447⟩⟩,⟨⟨(R Z597 u80 80),(R Z5047 u117 117),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1490,Z5781,Z1490,Z1490⟩,⟨(R Z2556 u117 117),Z6600,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4006,(R (R Z7743 u28 28) u104 104),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4459,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,(R Z5348 u117 117),Z859,Z859⟩,⟨(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),Z6100,(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116)⟩,⟨(R (R Z2929 u104 104) u116 116),Z6900,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4777,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1076,(R (R Z5467 u27 27) u91 91),Z1076,Z1076⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6272 u37 37),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7087,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z481,Z4930,Z481,Z481⟩,⟨(R u84 Z1226 84),(R Z5628 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2347,(R Z6456 u28 28),Z2347,Z2347⟩,⟨Z3521,(R Z7537 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z637,(R (R Z5212 u27 27) u91 91),Z637,Z637⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5833 u117 117),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2621,(R Z6652 u99 99),Z2621,Z2621⟩,⟨Z4071,(R Z7796 u116 116),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4574 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z904 84),Z5380,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6140,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2956 121),(R Z6953 u37 37),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4800 u27 27) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1124 u94 94),(R (R Z5494 u27 27) u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z6318 u80 80),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3326,(R (R Z7192 u28 28) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R Z4956 u27 27) u91 91),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1296,Z5711,Z1296,Z1296⟩,⟨(R Z2423 u43 43),(R Z6510 u37 37),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3645,Z7597,Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5266,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5863 u117 117),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2677,Z6708,Z2677,Z2677⟩,Z4246⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4659 u117 117),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z998 84),(R Z5408 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1996 7),Z6180,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6992 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4836,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),Z5540,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2271 107),Z6356,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3384,(R (R Z7357 u28 28) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z564,(R Z5008 u117 117),Z564,Z564⟩,⟨(R u84 Z1435 84),(R Z5748 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z6550 u28 28) u104 104),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3795,(R Z7688 u28 28),Z3795,Z3795⟩⟩,⟨⟨(R u7 Z719 7),Z5295,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R Z6010 u104 104),Z1729,Z1729⟩,⟨(R u63 Z2827 63),Z6760,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4407 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z783,(R (R Z5324 u27 27) u91 91),Z783,Z783⟩,⟨Z1757,Z6060,Z1757,Z1757⟩,⟨Z2885,Z6888,Z2885,Z2885⟩⟩,⟨⟨Z293,(R (R Z4736 u27 27) u91 91),Z293,Z293⟩,⟨Z1038,(R (R Z5438 u27 27) u91 91),Z1038,Z1038⟩,⟨(R u121 Z2119 121),Z6232,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3198 126),(R Z7069 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z459,Z4889,Z459,Z459⟩,⟨Z1210,Z5584,Z1210,Z1210⟩,⟨(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173),(R Z6422 u99 99),(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173)⟩,⟨Z3472,(R (R Z7488 u80 80) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z609,(R Z5052 u117 117),Z609,Z609⟩,⟨(R Z1498 u94 94),Z5817,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6612 u104 104),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4022,(R (R Z7755 u28 28) u37 37),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4527,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z884,Z5365,Z884,Z884⟩,⟨Z1902,(R Z6110 u80 80),Z1902,Z1902⟩,⟨(R u57 Z2941 57),(R Z6922 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4781,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,(R (R Z5471 u27 27) u91 91),Z1088,Z1088⟩,⟨Z2180,Z6292,Z2180,Z2180⟩,⟨(R u126 Z3302 126),(R Z7097 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z485,(R (R Z4937 u27 27) u91 91),Z485,Z485⟩,⟨Z1235,Z5633,Z1235,Z1235⟩,⟨(R u126 Z2384 126),(R Z6472 u37 37),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3547,(R Z7558 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z5217 u27 27) u91 91),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5840,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2635 u179 179),(R (R Z6666 u37 37) u116 116),(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨Z4098,Z7816,Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4583,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z908,(R Z5393 u117 117),Z908,Z908⟩,⟨Z1969,(R Z6150 u104 104),Z1969,Z1969⟩,⟨(R u121 Z2960 121),(R Z6965 u37 37),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4806 u27 27) u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,(R (R (R Z5499 u27 27) u91 91) u117 117),Z1129,Z1129⟩,⟨(R u107 (R Z2240 u99 99) 107),(R (R Z6328 u37 37) u80 80),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3352,(R Z7225 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u107 Z532 107),(R (R (R Z4962 u27 27) u91 91) u117 117),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5725,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2434 107),Z6518,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3689,(R Z7622 u37 37),Z3689,Z3689⟩⟩,⟨⟨Z687,Z5272,Z687,Z687⟩,⟨(R u1 Z1663 1),Z5958,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6718,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4269⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4674,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5413 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2023 71),Z6192,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,Z7001,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),Z4860,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),Z5548,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2275 107),Z6368,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3390,(R (R Z7444 u28 28) u80 80),Z3390,Z3390⟩⟩,⟨⟨Z576,(R Z5017 u117 117),Z576,Z576⟩,⟨(R u84 Z1440 84),Z5765,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2504 u80 80) u104 104),(R (R Z6562 u28 28) u116 116),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3824,(R Z7696 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u7 Z725 7),Z5301,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1734 u36 36),(R Z6024 u116 116),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u63 Z2836 63),(R Z6789 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4329 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35468 ok35468)
