import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s37407 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954862086109429812) (lf 127554489204768) (lf 57349)) (node (lf 810742502202318980) (lf 918826689671823400) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 981897982156300426) (lf 1117012562409111610) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007221) (lf 1130525563267301412) (lf 2007221) (lf 2007221))) (node (node (lf 352267) (lf 112157300195339) (lf 7969903258232626429990) (lf 352267)) (node (lf 24741897609229) (lf 1116987273641410604) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522515988) (lf 8486511196778003169364) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293461) (lf 1130534361507938372) (lf 3293461) (lf 3293461))) (node (node (lf 14161240211) (lf 756690506419077148) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 918833286741590068) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690034775) (lf 1130500272620437512) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490125) (lf 1044931879700398088) (lf 3490125) (lf 3490125))) (node (node (lf 120956816408724) (lf 8486484144393913319452) (lf 120956816408724) (lf 120956816408724)) (node (lf 1581232) (lf 1080976072969683020) (lf 1581232) (lf 1581232)) (node (lf 136355549880488) (lf 1130500273559961622) (lf 136355549880488) (lf 136355549880488)) (node (lf 756690508365234204) (lf 909808493555613716) (lf 756690508365234204) (lf 756690508365234204)))) (node (node (node (lf 1335431) (lf 105565330604043) (lf 999910174259494944) (lf 1335431)) (node (lf 1384489) (lf 1080956277062549544) (lf 1384489) (lf 1384489)) (node (lf 13758931085) (lf 9150503900445091135552) (lf 13758931085) (lf 13758931085)) (node (lf 136905708437736) (lf 134705745018918) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 112711552966797) (lf 123151745466379) (lf 8191264189316566958122) (lf 112711552966797)) (node (lf 1062946280693907596) (lf 1080958476085805100) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232641372183) (lf 1035951066443415638) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293473) (lf 134705745428568) (lf 3293473) (lf 3293473))) (node (node (lf 7822230220957683957892) (lf 810733698726395932) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362510377) (lf 98963160743988) (lf 4362510377) (lf 4362510377)) (node (lf 122610177917086) (lf 1130534357481406472) (lf 122610177917086) (lf 122610177917086)) (node (lf 3342687) (lf 1044953869933281288) (lf 3342687) (lf 3342687))) (node (node (lf 12819095707) (lf 8486276985408123666472) (lf 12819095707) (lf 12819095707)) (node (lf 5704884293) (lf 136351656640598) (lf 5704884293) (lf 5704884293)) (node (lf 7449960551) (lf 1130494776270176282) (lf 7449960551) (lf 7449960551)) (node (lf 1116978478823964700) (lf 909809593067241494) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 2483200005) (lf 119855827861562) (lf 7453340379872779288612) (lf 2483200005)) (node (lf 128104984289447) (lf 1116985074618548264) (lf 128104984289447) (lf 128104984289447)) (node (lf 1958095) (lf 981890278594658368) (lf 1958095) (lf 1958095)) (node (lf 3187075) (lf 1130507971886301232) (lf 3187075) (lf 3187075))) (node (node (lf 1187975) (lf 1117012562409111563) (lf 1044943977012838448) (lf 1187975)) (node (lf 62125695672361) (lf 100067638427700) (lf 62125695672361) (lf 62125695672361)) (node (lf 136904298930389) (lf 8855473103149164445786) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309867) (lf 7305586267904576503816) (lf 3309867) (lf 3309867))) (node (node (lf 118757323341960) (lf 100066027814940) (lf 118757323341960) (lf 118757323341960)) (node (lf 483357) (lf 1035926877456089140) (lf 483357) (lf 483357)) (node (lf 15504007331) (lf 1130511268005314572) (lf 15504007331) (lf 15504007331)) (node (lf 3441003) (lf 127552744325132) (lf 3441003) (lf 3441003))) (node (node (lf 11208532131) (lf 100066832891944) (lf 11208532131) (lf 11208532131)) (node (lf 6912925767) (lf 1080990366620844134) (lf 6912925767) (lf 6912925767)) (node (lf 202317723713584) (lf 137999849668640) (lf 202317723713584) (lf 202317723713584)) (node (lf 92368037249064) (lf 7969876227838769135638) (lf 92368037249064) (lf 92368037249064)))) (node (node (node (lf 319495) (lf 954868679756480523) (lf 1044928583178731558) (lf 319495)) (node (lf 58827831861283) (lf 954863188104085548) (lf 58827831861283) (lf 58827831861283)) (node (lf 131955221430416) (lf 1116998268758081600) (lf 131955221430416) (lf 131955221430416)) (node (lf 3260681) (lf 1103492972131467326) (lf 3260681) (lf 3260681))) (node (node (lf 9731940489) (lf 1080990361923141643) (lf 8191327254005001420868) (lf 9731940489)) (node (lf 1080961228892078224) (lf 98963160514612) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9224371956933029675162) (lf 1117024657037197418) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211591) (lf 8191093033839028895752) (lf 3211591) (lf 3211591))) (node (node (lf 8043492070650799079562) (lf 1116978477548388380) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819284126) (lf 136351656640570) (lf 12819284126) (lf 12819284126)) (node (lf 131407143297191) (lf 1130507970007253012) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408249) (lf 7305793435686459179020) (lf 3408249) (lf 3408249))) (node (node (lf 55528894275589) (lf 1008898681950650408) (lf 55528894275589) (lf 55528894275589)) (node (lf 50033081294923) (lf 112157300195386) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007267) (lf 138004682096672) (lf 2007267) (lf 2007267)) (node (lf 981879286095626284) (lf 7453250302382673575962) (lf 981879286095626284) (lf 981879286095626284))))) (node (node (node (node (lf 155659) (lf 1008905281637974068) (lf 909823886718533664) (lf 155659)) (node (lf 10847144904496058220550) (lf 8043735271623384268840) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 182524098199620) (lf 1080987063388209210) (lf 182524098199620) (lf 182524098199620)) (node (lf 8121147479) (lf 1130496976098770982) (lf 8121147479) (lf 8121147479))) (node (node (lf 1400971) (lf 116557561380948) (lf 8191327237512327004198) (lf 1400971)) (node (lf 97318390292645) (lf 864785693166534700) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307415701) (lf 1080980466318475348) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277079) (lf 1103503967784779846) (lf 3277079) (lf 3277079))) (node (node (lf 10182981059645083369476) (lf 774704901707366428) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134152566636692) (lf 9150503893848021368884) (lf 134152566636692) (lf 134152566636692)) (node (lf 6510338135) (lf 1130511267736879112) (lf 6510338135) (lf 6510338135)) (node (lf 3473749) (lf 7453340364479616499720) (lf 3473749) (lf 3473749))) (node (node (lf 1302559) (lf 1035913683316555804) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 1008922876978135124) (lf 5033746499) (lf 5033746499)) (node (lf 1630361895557480490) (lf 1103490770423824406) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 85765799510027) (lf 7453250299084138692628) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 1597579) (lf 123157517230176) (lf 130857453862944) (lf 1597579)) (node (lf 3288670247) (lf 9150566937645734903848) (lf 3288670247) (lf 3288670247)) (node (lf 130305886822541) (lf 8486457142587358347328) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056411) (lf 1130507971483648042) (lf 2056411) (lf 2056411))) (node (node (lf 7527046286980976582794) (lf 126450683002891) (lf 1044957170749915178) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 1008900881242652716) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215052822) (lf 7114358870) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3309861) (lf 134705745477726) (lf 3309861) (lf 3309861))) (node (node (lf 1252047977422446598) (lf 810733700605444124) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 171528109326376) (lf 981883681524891700) (lf 171528109326376) (lf 171528109326376)) (node (lf 1585320401457315872) (lf 134699569905676) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490145) (lf 7453151215494289850380) (lf 3490145) (lf 3490145))) (node (node (lf 14966841503) (lf 810740295796162600) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 119858982109274) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927759) (lf 1130511268944838682) (lf 7449927759) (lf 7449927759)) (node (lf 774711504212951080) (lf 7305649325995941199894) (lf 774711504212951080) (lf 774711504212951080)))) (node (node (node (lf 11074084997) (lf 9060515898) (lf 7969876235535350530084) (lf 11074084997)) (node (lf 128104447385737) (lf 7527082324569524437036) (lf 128104447385737) (lf 128104447385737)) (node (lf 14966972615) (lf 9150566950839874437184) (lf 14966972615) (lf 14966972615)) (node (lf 3252619) (lf 1130512369932877872) (lf 3252619) (lf 3252619))) (node (node (lf 1695883) (lf 1035951066443415563) (lf 7305793463174249873470) (lf 1695883)) (node (lf 91882494582086001678942224) (lf 1035927981933772852) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136354476007636) (lf 1035951066711900256) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260721) (lf 693629111553441800) (lf 3260721) (lf 3260721))) (node (node (lf 32437539397651) (lf 1035927980323160092) (lf 32437539397651) (lf 32437539397651)) (node (lf 434221) (lf 1116991671688314932) (lf 434221) (lf 434221)) (node (lf 1603336999258325028) (lf 1130514566540247052) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342703) (lf 7969741114352389636108) (lf 3342703) (lf 3342703))) (node (node (lf 11476983971) (lf 981884785599922216) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 1117024661198012528) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194289) (lf 138000520839200) (lf 16175194289) (lf 16175194289)) (node (lf 1116985075625295912) (lf 1044943975268007958) (lf 1116985075625295912) (lf 1116985075625295912)))) (node (node (node (lf 1368199) (lf 981890281211904064) (lf 8191147093527231856678) (lf 1368199)) (node (lf 90068884532266470469812234) (lf 1035927981396901932) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1728595) (lf 9150539935839179931724) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 134705745215550) (lf 3244301) (lf 3244301))) (node (node (lf 1187977) (lf 136348770959466) (lf 1044946177512521798) (lf 1187977)) (node (lf 3959857203) (lf 7822284277342989189172) (lf 3959857203) (lf 3959857203)) (node (lf 15101305051) (lf 1103464381204840456) (lf 15101305051) (lf 15101305051)) (node (lf 3424585) (lf 7969741112153366380552) (lf 3424585) (lf 3424585))) (node (node (lf 1286173) (lf 8265006121918684200988) (lf 1286173) (lf 1286173)) (node (lf 4362592289) (lf 981890284097585216) (lf 4362592289) (lf 4362592289)) (node (lf 9076843046387410583718) (lf 1130514567077117972) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506553) (lf 7453376395475658784780) (lf 3506553) (lf 3506553))) (node (node (lf 95119098552483) (lf 1080956277062320168) (lf 95119098552483) (lf 95119098552483)) (node (lf 58829979639883) (lf 116554944118842) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023651) (lf 1103478676735262756) (lf 2023651) (lf 2023651)) (node (lf 94565113888779) (lf 7453367395972985421850) (lf 94565113888779) (lf 94565113888779))))) (node (node (node (node (lf 548899) (lf 1035926877187244043) (lf 909831583300042784) (lf 548899)) (node (lf 127004935774371) (lf 954855487093506088) (lf 127004935774371) (lf 127004935774371)) (node (lf 13758980293) (lf 126450951569466) (lf 13758980293) (lf 13758980293)) (node (lf 16712130791) (lf 1103489671985922086) (lf 16712130791) (lf 16712130791))) (node (node (lf 80999653353768227677749252) (lf 116557293060180) (lf 7453277332776530870314) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 9150449846254446313516) (lf 130303739125925) (lf 130303739125925)) (node (lf 9002984002601856041108) (lf 1117009263874359380) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195163) (lf 1103512763877933126) (lf 3195163) (lf 3195163))) (node (node (lf 10537312389) (lf 774704903586414620) (lf 10537312389) (lf 10537312389)) (node (lf 105015642742935) (lf 8486457135990288580660) (lf 105015642742935) (lf 105015642742935)) (node (lf 105784551419033653416149022) (lf 1130514566271811592) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424599) (lf 8781532959386884407304) (lf 3424599) (lf 3424599))) (node (node (lf 6375612447) (lf 6641602578033813061672) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 1080980471016194132) (lf 15235326147) (lf 15235326147)) (node (lf 131957301805228) (lf 1103500666028621846) (lf 131957301805228) (lf 131957301805228)) (node (lf 85770967367708) (lf 1044957169273520148) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 7158066364012550996100) (lf 136351656640523) (lf 8191102056431446442020) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 8855446054063609479208) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 981890277923536960) (lf 6375989323) (lf 6375989323)) (node (lf 2007261) (lf 1103492970789290026) (lf 2007261) (lf 2007261))) (node (node (lf 385041) (lf 136347495612427) (lf 7453340386469849055280) (lf 385041)) (node (lf 4228243499) (lf 94565114347564) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882133) (lf 136347495776342) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260711) (lf 134706148212846) (lf 3260711) (lf 3260711))) (node (node (lf 819742003734659206) (lf 8486313007608072929308) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1405189058732654632) (lf 8486511179185817124916) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15101321433) (lf 1103473177566429196) (lf 15101321433) (lf 15101321433)) (node (lf 3424613) (lf 7010456379322219577356) (lf 3424613) (lf 3424613))) (node (node (lf 10625756950164884652048) (lf 810740297675210792) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 116561924366530) (lf 1035951071812173920) (lf 116561924366530) (lf 116561924366530)) (node (lf 16108085478) (lf 1130522264061280282) (lf 16108085478) (lf 16108085478)) (node (lf 864783496760524840) (lf 1044926383081701398) (lf 864783496760524840) (lf 864783496760524840)))) (node (node (node (lf 13221601413) (lf 7114014727) (lf 7969885242734605287460) (lf 13221601413)) (node (lf 1044928033423917192) (lf 8264952087519248678956) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16174932173) (lf 8855446067257749012544) (lf 16174932173) (lf 16174932173)) (node (lf 3318163) (lf 1130525564072607792) (lf 3318163) (lf 3318163))) (node (node (lf 927828394321723526) (lf 126452897726564) (lf 7969885257028256448574) (lf 927828394321723526)) (node (lf 132503030833321) (lf 864790088797077556) (lf 132503030833321) (lf 132503030833321)) (node (lf 1558297154224275482) (lf 126450951569508) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227961) (lf 1044919785072312328) (lf 3227961) (lf 3227961))) (node (node (lf 50031738707987) (lf 918820090991296540) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356244527) (lf 116560447045690) (lf 35738356244527) (lf 35738356244527)) (node (lf 13208400242012121219142) (lf 138004279689228) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457393) (lf 7453250294686092181516) (lf 3457393) (lf 3457393))) (node (node (lf 15235113123) (lf 100066833285160) (lf 15235113123) (lf 15235113123)) (node (lf 5973270597) (lf 1008911876090232890) (lf 5973270597) (lf 5973270597)) (node (lf 16175145137) (lf 134703462531104) (lf 16175145137) (lf 16175145137)) (node (lf 94561892663307) (lf 1071984264730230806) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 2751602697) (lf 105560230330375) (lf 7969849215037097885734) (lf 2751602697)) (node (lf 11544125578) (lf 864785690750566444) (lf 11544125578) (lf 11544125578)) (node (lf 5839151123) (lf 1008922871206690900) (lf 5839151123) (lf 5839151123)) (node (lf 3211535) (lf 1130512371275055172) (lf 3211535) (lf 3211535))) (node (node (lf 1812111379) (lf 756690503197851676) (lf 1044957172628963398) (lf 1812111379)) (node (lf 12282388643) (lf 8486367063997741006900) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 137997836353544) (lf 15101305045) (lf 15101305045)) (node (lf 3195211) (lf 7453250292487068925960) (lf 3195211) (lf 3195211))) (node (node (lf 15944730714125) (lf 954848888681562140) (lf 15944730714125) (lf 15944730714125)) (node (lf 532529) (lf 105565330948160) (lf 532529) (lf 532529)) (node (lf 132506789404841) (lf 1130534358286712852) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359103) (lf 1044946173620207628) (lf 3359103) (lf 3359103))) (node (node (lf 95119098552453) (lf 864783493203755048) (lf 95119098552453) (lf 95119098552453)) (node (lf 99740291233317385855918090) (lf 6711590970) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056403) (lf 1103489671851704356) (lf 2056403) (lf 2056403)) (node (lf 100067638149131) (lf 7969903251635556663322) (lf 100067638149131) (lf 100067638149131))))) (node (node (node (node (lf 1204357) (lf 1116991671687872523) (lf 909834881834975264) (lf 1204357)) (node (lf 1035920284480454790) (lf 1008898681950879784) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886871749) (lf 1117024657037197370) (lf 130305886871749) (lf 130305886871749)) (node (lf 2039929) (lf 1103492970520854566) (lf 2039929) (lf 2039929))) (node (node (lf 112710479126669) (lf 1117009263874179083) (lf 7453367404769078444074) (lf 112710479126669)) (node (lf 130304007577741) (lf 9150539918246993887276) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775720983) (lf 119853881704534) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178785) (lf 134705745313866) (lf 3178785) (lf 3178785))) (node (node (lf 14295408773) (lf 774704904928591900) (lf 14295408773) (lf 14295408773)) (node (lf 1107989974220161174) (lf 981883680853770292) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1008928926708908190) (lf 1130525561388253192) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391835) (lf 8191264170624869285896) (lf 3391835) (lf 3391835))) (node (node (lf 4228112407) (lf 7822194198753371848744) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 12214632534) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929871) (lf 1130534358420930582) (lf 62129856929871) (lf 62129856929871)) (node (lf 1035913685531148316) (lf 7453178242589612261398) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 2483101701) (lf 116557292929082) (lf 7453277329477995986980) (lf 2483101701)) (node (lf 97318121824421) (lf 1116985074618499112) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449862223) (lf 105560230510656) (lf 7449862223) (lf 7449862223)) (node (lf 210014640652382) (lf 134705745051690) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 647199) (lf 1035947767908483083) (lf 7453367408067613327408) (lf 647199)) (node (lf 7449600047) (lf 100067638198324) (lf 7449600047) (lf 7449600047)) (node (lf 6510288981) (lf 8855446081551400173658) (lf 6510288981) (lf 6510288981)) (node (lf 3162411) (lf 7453115184498247565320) (lf 3162411) (lf 3162411))) (node (node (lf 14563844233) (lf 100066027585564) (lf 14563844233) (lf 14563844233)) (node (lf 34638576050203) (lf 1035926877187637300) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913040483) (lf 1130500272888872972) (lf 6913040483) (lf 6913040483)) (node (lf 3424615) (lf 738667307118886924) (lf 3424615) (lf 3424615))) (node (node (lf 1335331) (lf 8486313014205142695976) (lf 1335331) (lf 1335331)) (node (lf 116561924366468) (lf 126456051843172) (lf 116561924366468) (lf 116561924366468)) (node (lf 16040902862) (lf 1130534358689366042) (lf 16040902862) (lf 16040902862)) (node (lf 92364748423179) (lf 7305703369191469744150) (lf 92364748423179) (lf 92364748423179)))) (node (node (node (lf 7231862348606289805445) (lf 136348502523962) (lf 1044953871812329508) (lf 7231862348606289805445)) (node (lf 32438747504683) (lf 8855247897879028072492) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174915729) (lf 1035933474525855808) (lf 16174915729) (lf 16174915729)) (node (lf 3383707) (lf 1130534360165761072) (lf 3383707) (lf 3383707))) (node (node (lf 3288473613) (lf 131948912345099) (lf 1044953873557159998) (lf 3288473613)) (node (lf 106114751733905) (lf 981883680853540916) (lf 106114751733905) (lf 106114751733905)) (node (lf 122610245066907) (lf 136347495776356) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244351) (lf 6493992579054663139336) (lf 3244351) (lf 3244351))) (node (node (lf 85232590957989897410068490) (lf 1008892084880883740) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935550622) (lf 12214632506) (lf 105565935550622) (lf 105565935550622)) (node (lf 128108608643239) (lf 1130493676355878932) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391859) (lf 7453277316283856453644) (lf 3391859) (lf 3391859))) (node (node (lf 29140078370853) (lf 918826688061063208) (lf 29140078370853) (lf 29140078370853)) (node (lf 180325813108804) (lf 1080969471201902650) (lf 180325813108804) (lf 180325813108804)) (node (lf 811091) (lf 134704670638112) (lf 811091) (lf 811091)) (node (lf 954857688062918700) (lf 7231871359099246788634) (lf 954857688062918700) (lf 954857688062918700)))) (node (node (node (lf 756683911430455428) (lf 1116998269764829248) (lf 7453376409769309945894) (lf 756683911430455428)) (node (lf 26941055131685) (lf 1008900880973905964) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 1117009263874195540) (lf 14698569923) (lf 14698569923)) (node (lf 3326223) (lf 1103503967650562116) (lf 3326223) (lf 3326223))) (node (node (lf 10403111059) (lf 756690505076899868) (lf 1071984268219891786) (lf 10403111059)) (node (lf 434213) (lf 7822338320538517733428) (lf 434213) (lf 434213)) (node (lf 14832803997) (lf 1130494775062216712) (lf 14832803997) (lf 14832803997)) (node (lf 3375437) (lf 7305703361494888349704) (lf 3375437) (lf 3375437))) (node (node (lf 86322065875085) (lf 8855392004271011168284) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567408) (lf 112162400550988) (lf 12953567408) (lf 12953567408)) (node (lf 1117024664621465768) (lf 1130493676490096662) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3473791) (lf 1071984264059142156) (lf 3473791) (lf 3473791))) (node (node (lf 810742502202319010) (lf 8486367057400671240232) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 120410282221763) (lf 119853479051322) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 1103492970386636836) (lf 1728691) (lf 1728691)) (node (lf 864790088797028359) (lf 1071984264998666266) (lf 864790088797028359) (lf 864790088797028359)))))) (node (node (node (node (node (lf 155653) (lf 954862082686615563) (lf 1071947978161569824) (lf 155653)) (node (lf 1368103) (lf 8855355982071061905448) (lf 1368103) (lf 1368103)) (node (lf 981896882577490058) (lf 123152013983802) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023543) (lf 134705745002532) (lf 2023543) (lf 2023543))) (node (node (lf 614411) (lf 1117004867103031372) (lf 8191264187117543702566) (lf 614411)) (node (lf 3020251149) (lf 7822284272944942678060) (lf 3020251149) (lf 3020251149)) (node (lf 12544182333624451366932) (lf 1008922871877861460) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3162391) (lf 1130514570432561222) (lf 3162391) (lf 3162391))) (node (node (lf 1220629) (lf 8855193845887406506012) (lf 1220629) (lf 1220629)) (node (lf 134152566751396) (lf 8486421107193269551156) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332690034767) (lf 1103486371437723656) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375445) (lf 8781442887394336833544) (lf 3375445) (lf 3375445))) (node (node (lf 120956816408716) (lf 981870487788011548) (lf 120956816408716) (lf 120956816408716)) (node (lf 1597507) (lf 1117004869988712524) (lf 1597507) (lf 1597507)) (node (lf 61030076604459) (lf 1130507970141470742) (lf 61030076604459) (lf 61030076604459)) (node (lf 756690508633669660) (lf 7453223277486374420500) (lf 756690508633669660) (lf 756690508633669660)))) (node (node (node (lf 1597575) (lf 105565331218496) (lf 127556905418784) (lf 1597575)) (node (lf 26940786663461) (lf 8265123222106065813544) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832738445) (lf 954868679890862144) (lf 14832738445) (lf 14832738445)) (node (lf 136905708437720) (lf 138004279902246) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 6346382602072256233604) (lf 123154631229526) (lf 1044946175633473578) (lf 6346382602072256233604)) (node (lf 1062944631225090188) (lf 1116987273641639980) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151174) (lf 123152416637014) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178789) (lf 138004280311896) (lf 3178789) (lf 3178789))) (node (node (lf 1237015) (lf 7084360458003596869660) (lf 1237015) (lf 1237015)) (node (lf 8120705077) (lf 1080962874132316212) (lf 8120705077) (lf 8120705077)) (node (lf 1843297) (lf 1130484879725854732) (lf 1843297) (lf 1843297)) (node (lf 3375457) (lf 1044957168468213768) (lf 3375457) (lf 3375457))) (node (node (lf 14966579355) (lf 774711501998358568) (lf 14966579355) (lf 14966579355)) (node (lf 6778626117) (lf 1008926175513018458) (lf 6778626117) (lf 6778626117)) (node (lf 61030076833871) (lf 1130496975293464602) (lf 61030076833871) (lf 61030076833871)) (node (lf 774711497837576199) (lf 999881586956828694) (lf 774711497837576199) (lf 774711497837576199)))) (node (node (node (lf 4630814725) (lf 119852807700491) (lf 7969849213937586257956) (lf 4630814725)) (node (lf 128104447402121) (lf 819754099771080748) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893198023) (lf 8486484164185122619456) (lf 13893198023) (lf 13893198023)) (node (lf 3195139) (lf 1103489672657010736) (lf 3195139) (lf 3195139))) (node (node (lf 1302673) (lf 123154362826848) (lf 1044946176036126768) (lf 1302673)) (node (lf 62126769446957) (lf 981884786405228596) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101272277) (lf 1080983764853407834) (lf 15101272277) (lf 15101272277)) (node (lf 3178801) (lf 7453160220494521352200) (lf 3178801) (lf 3178801))) (node (node (lf 14496743560) (lf 981884784794615836) (lf 14496743560) (lf 14496743560)) (node (lf 532533) (lf 8855473082258443518004) (lf 532533) (lf 532533)) (node (lf 55531981545509) (lf 1103490769752735756) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457387) (lf 7231862344203410636812) (lf 3457387) (lf 3457387))) (node (node (lf 11476967587) (lf 864791195288076328) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 1117019163639873638) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 24696987696) (lf 134701583253536) (lf 24696987696) (lf 24696987696)) (node (lf 92368305684520) (lf 8191237156723686408214) (lf 92368305684520) (lf 92368305684520)))) (node (node (node (lf 581639) (lf 105562176667712) (lf 7305703377987562766374) (lf 581639)) (node (lf 90067113590792198824411146) (lf 100067101556780) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1080987069697327248) (lf 9150666030031676768320) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3293449) (lf 1130514569895690302) (lf 3293449) (lf 3293449))) (node (node (lf 11879456909) (lf 1117019160485757030) (lf 1044953873959813188) (lf 11879456909)) (node (lf 1080969475564863632) (lf 1080962874132086836) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9224371956933029609626) (lf 1103458883646619656) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227975) (lf 1044925282630533128) (lf 3227975) (lf 3227975))) (node (node (lf 981871590655615114) (lf 7822284264148849655836) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1581121) (lf 918839889314283584) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394310) (lf 1103489670777962516) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424633) (lf 7453367388276404027404) (lf 3424633) (lf 3424633))) (node (node (lf 88253503491431971867082756) (lf 92365688094760) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829174317131) (lf 1117004865827602490) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007251) (lf 1103473179177041956) (lf 2007251) (lf 2007251)) (node (lf 94564711235595) (lf 7453277323980437848090) (lf 94564711235595) (lf 94564711235595))))) (node (node (node (node (lf 286731) (lf 98962757812235) (lf 972874282441244704) (lf 286731)) (node (lf 10847144907794660253702) (lf 8265096200508301541416) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1495237412451287052) (lf 1117015860944044090) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974951) (lf 1103478676869480486) (lf 974951) (lf 974951))) (node (node (lf 1663115) (lf 981901273039798283) (lf 1044953871946547238) (lf 1663115)) (node (lf 97318390292621) (lf 8486367059599694495788) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330671253) (lf 1117009263874310228) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293463) (lf 1130525565549002822) (lf 3293463) (lf 3293463))) (node (node (lf 10537312403) (lf 7084324429206577840156) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841255) (lf 954862082821095476) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376087639) (lf 1103490769484300296) (lf 6376087639) (lf 6376087639)) (node (lf 3490133) (lf 7969849198544423469064) (lf 3490133) (lf 3490133))) (node (node (lf 2214846491) (lf 8855473069064303984668) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 116560447176788) (lf 13356277955) (lf 13356277955)) (node (lf 16175177933) (lf 1130512368188047382) (lf 16175177933) (lf 16175177933)) (node (lf 85771235573788) (lf 7453277320681902964756) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1335443) (lf 126456052113510) (lf 6494001601647080685604) (lf 1335443)) (node (lf 26940786663433) (lf 1008898682219397160) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 954868681233039424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056429) (lf 1130511270018580522) (lf 2056429) (lf 2056429))) (node (node (lf 139275) (lf 9060565078) (lf 1071984266072408106) (lf 139275)) (node (lf 4228259887) (lf 8486511174787770613804) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 136347495727190) (lf 1777753) (lf 1777753)) (node (lf 3162407) (lf 138004280361054) (lf 3162407) (lf 3162407))) (node (node (lf 10256777031044682629126) (lf 8043591149838238384156) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 171531867521076) (lf 981883681927544884) (lf 171531867521076) (lf 171531867521076)) (node (lf 193520556818464) (lf 137998104789004) (lf 193520556818464) (lf 193520556818464)) (node (lf 3514795) (lf 6272568601973985820684) (lf 3514795) (lf 3514795))) (node (node (lf 999903581552459926) (lf 7084360464600666636328) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55531042021381) (lf 1080983769551077466) (lf 55531042021381) (lf 55531042021381)) (node (lf 110620845065368920025317422) (lf 1130512368456482842) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 810740301231980584) (lf 7453223278585886048278) (lf 810740301231980584) (lf 810740301231980584)))) (node (node (node (lf 13221568645) (lf 6711361547) (lf 8191237164420267802660) (lf 13221568645)) (node (lf 128104984289417) (lf 7822230229749414133804) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040714439) (lf 1008911876358930496) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 1130514568956166192) (lf 3260675) (lf 3260675))) (node (node (lf 1302663) (lf 123154631311456) (lf 7453367415764194721854) (lf 1302663)) (node (lf 91882494649641645491191824) (lf 100067638591540) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1794139) (lf 9150621011627589025888) (lf 1794139) (lf 1794139)) (node (lf 3309873) (lf 6125012661583527231496) (lf 3309873) (lf 3309873))) (node (node (lf 50029725442067) (lf 100066027978780) (lf 50029725442067) (lf 50029725442067)) (node (lf 434205) (lf 9150666023434607001652) (lf 434205) (lf 434205)) (node (lf 195719848296484) (lf 1103500665357533196) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375473) (lf 1044926382410612748) (lf 3375473) (lf 3375473))) (node (node (lf 12013854883) (lf 1008906383364194344) (lf 12013854883) (lf 12013854883)) (node (lf 126457193447558) (lf 954868679756480570) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175177961) (lf 138001460477984) (lf 16175177961) (lf 16175177961)) (node (lf 810742494416699403) (lf 8191264178321450680342) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 1630343) (lf 1008911876090232843) (lf 1044931881713664038) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 100067101720620) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 1035940071327170636) (lf 5839167571) (lf 5839167571)) (node (lf 3260685) (lf 138004280098878) (lf 3260685) (lf 3260685))) (node (node (lf 1450129) (lf 6346436651858344083484) (lf 8191327255104513048646) (lf 1450129)) (node (lf 12282405043) (lf 864790090273521716) (lf 12282405043) (lf 12282405043)) (node (lf 14832853205) (lf 1130485978969063432) (lf 14832853205) (lf 14832853205)) (node (lf 3457353) (lf 8191102041038283653128) (lf 3457353) (lf 3457353))) (node (node (lf 18143888236565) (lf 864776897073512476) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592305) (lf 1008911881861857344) (lf 4362592305) (lf 4362592305)) (node (lf 9076870068535266164902) (lf 1130525562193559572) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3187075) (lf 7969885229540465754124) (lf 3187075) (lf 3187075))) (node (node (lf 99517145063587) (lf 1116985074618155048) (lf 99517145063587) (lf 99517145063587)) (node (lf 58829979607107) (lf 1080980466318344250) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023635) (lf 1130500274499485732) (lf 2023635) (lf 2023635)) (node (lf 94567328989228) (lf 7969876230037792391194) (lf 94567328989228) (lf 94567328989228))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98963160465419) (lf 972881979022753824) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 8855392010868080934952) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832738507) (lf 1080990361923141690) (lf 14832738507) (lf 14832738507)) (node (lf 16712130743) (lf 1130511269750145062) (lf 16712130743) (lf 16712130743))) (node (node (lf 81000833945388945089052676) (lf 1035944471588290644) (lf 7231979454286396899370) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 918828889097732140) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002017000365523092) (lf 1008926169741606998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244315) (lf 1130534361642156102) (lf 3244315) (lf 3244315))) (node (node (lf 12147990677) (lf 8043555121041219354652) (lf 12147990677) (lf 12147990677)) (node (lf 135802505322647) (lf 954862084163272756) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025195727) (lf 1103500665089097736) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473751) (lf 7969885227341442498568) (lf 3473751) (lf 3473751))) (node (node (lf 2080595991) (lf 819749701456068648) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 1117009268035223636) (lf 13624729795) (lf 13624729795)) (node (lf 1957999) (lf 1130525562327777302) (lf 1957999) (lf 1957999)) (node (lf 981870490002604060) (lf 1071984264596013076) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1089541) (lf 105557411708935) (lf 1044926384021225508) (lf 1089541)) (node (lf 2751766537) (lf 9150593959243499175976) (lf 2751766537) (lf 2751766537)) (node (lf 7449731147) (lf 1008911876090413120) (lf 7449731147) (lf 7449731147)) (node (lf 1941725) (lf 1130514568553513002) (lf 1941725) (lf 1941725))) (node (node (lf 647185) (lf 1008926169741606923) (lf 7969849220534656024624) (lf 647185)) (node (lf 7449468971) (lf 1116987273641754668) (lf 7449468971) (lf 7449468971)) (node (lf 6510288983) (lf 1008926170010091610) (lf 6510288983) (lf 6510288983)) (node (lf 3309863) (lf 138004683096174) (lf 3309863) (lf 3309863))) (node (node (lf 10134659209) (lf 810733701947621404) (lf 10134659209) (lf 10134659209)) (node (lf 4228341803) (lf 1008905279691817012) (lf 4228341803) (lf 4228341803)) (node (lf 15101305049) (lf 1130494775330652172) (lf 15101305049) (lf 15101305049)) (node (lf 3457381) (lf 7453178237092054122508) (lf 3457381) (lf 3457381))) (node (node (lf 87046201075363972919820304) (lf 8043591156435308150824) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 954875284410613892) (lf 123157516992608) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131957436235982) (lf 1130525562596212762) (lf 131957436235982) (lf 131957436235982)) (node (lf 954855489039663144) (lf 7305676347593705472022) (lf 954855489039663144) (lf 954855489039663144)))) (node (node (node (lf 11074183301) (lf 7114014731) (lf 1044943976207532068) (lf 11074183301)) (node (lf 1044931881915957384) (lf 810742497637990444) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16175079631) (lf 9150593972437638709312) (lf 16175079631) (lf 16175079631)) (node (lf 3449251) (lf 134705745100848) (lf 3449251) (lf 3449251))) (node (node (lf 1187857) (lf 126450683117579) (lf 7969903271426765963326) (lf 1187857)) (node (lf 106114751766673) (lf 918833285130829876) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558297154224209946) (lf 1080990361923141732) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277113) (lf 909801896485847048) (lf 3277113) (lf 3277113))) (node (node (lf 85231410240267290920763402) (lf 954848888547131420) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592315) (lf 12214517818) (lf 4362592315) (lf 4362592315)) (node (lf 13208400242012121219110) (lf 1130534357749841932) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3482023) (lf 8191120057635816423436) (lf 3482023) (lf 3482023))) (node (node (lf 8338730055520019054755) (lf 1080963977402253352) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294601) (lf 105559827677242) (lf 4765294601) (lf 4765294601)) (node (lf 1085498367919587504) (lf 138001997414432) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 94567328596012) (lf 855768595756744730) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 9740061023700435124228) (lf 105560230330379) (lf 7453367402570055188518) (lf 9740061023700435124228)) (node (lf 94569476931722) (lf 954857684640153644) (lf 94569476931722) (lf 94569476931722)) (node (lf 14698586323) (lf 116554944135252) (lf 14698586323) (lf 14698586323)) (node (lf 3244303) (lf 1103492972534120516) (lf 3244303) (lf 3244303))) (node (node (lf 1812127763) (lf 7084306414808068325404) (lf 1071984267951456326) (lf 1812127763)) (node (lf 12282388627) (lf 864790091615698996) (lf 12282388627) (lf 12282388627)) (node (lf 15101305037) (lf 1103472077786349576) (lf 15101305037) (lf 15101305037)) (node (lf 3244363) (lf 7969759126551875895304) (lf 3244363) (lf 3244363))) (node (node (lf 18143888187405) (lf 8265096193911231774748) (lf 18143888187405) (lf 18143888187405)) (node (lf 532513) (lf 1080969475899916352) (lf 532513) (lf 532513)) (node (lf 136904835915945) (lf 1130488178931875862) (lf 136904835915945) (lf 136904835915945)) (node (lf 3383707) (lf 8781559983183671934988) (lf 3383707) (lf 3383707))) (node (node (lf 99517145063557) (lf 8043645199630836695080) (lf 99517145063557) (lf 99517145063557)) (node (lf 99740291233317385788735498) (lf 7114244154) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056371) (lf 1130511269615927332) (lf 2056371) (lf 2056371)) (node (lf 98965106671668) (lf 8191264180520473935898) (lf 98965106671668) (lf 98965106671668))))) (node (node (node (node (lf 1335429) (lf 1116991672963498036) (lf 127556502716448) (lf 1335429)) (node (lf 8486322021408760414342) (lf 92365688324136) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112713566560397) (lf 7822338327135587500096) (lf 112713566560397) (lf 112713566560397)) (node (lf 206716307161176) (lf 1130514568285077542) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 95118293049477) (lf 119855827861590) (lf 1044942877098541098) (lf 95118293049477)) (node (lf 130303739076749) (lf 981879282807259180) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106488855) (lf 1080983764853276758) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211553) (lf 138004280197194) (lf 3211553) (lf 3211553))) (node (node (lf 14295670933) (lf 8855211860285916020764) (lf 14295670933) (lf 14295670933)) (node (lf 1107986125593821334) (lf 1008905279020646452) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123160269373598) (lf 134705744773128) (lf 123160269373598) (lf 123160269373598)) (node (lf 3440987) (lf 1044946173351772168) (lf 3440987) (lf 3440987))) (node (node (lf 6375596055) (lf 774711500656181288) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 126456051843158) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856929839) (lf 134700509429786) (lf 62129856929839) (lf 62129856929839)) (node (lf 85771235967004) (lf 792716001010778134) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 4630585349) (lf 116553870163979) (lf 8191147092427720228900) (lf 4630585349)) (node (lf 92919941079177) (lf 1035920280386322472) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695947) (lf 1080969471202082880) (lf 1695947) (lf 1695947)) (node (lf 210014640652350) (lf 138004279935018) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 647215) (lf 1035947770391609434) (lf 7969876242132420296752) (lf 647215)) (node (lf 1450033) (lf 864791196093382708) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 9150593986731289870426) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195179) (lf 7453151213295266594824) (lf 3195179) (lf 3195179))) (node (node (lf 10067542152) (lf 864791194482769948) (lf 10067542152) (lf 10067542152)) (node (lf 532539) (lf 98963160858676) (lf 532539) (lf 532539)) (node (lf 7181475939) (lf 1103486371706159116) (lf 7181475939) (lf 7181475939)) (node (lf 3457383) (lf 747674506507845644) (lf 3457383) (lf 3457383))) (node (node (lf 2617548835) (lf 810740299017388072) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 131953610063972) (lf 1630279) (lf 1630279)) (node (lf 1974385) (lf 134701180551200) (lf 1974385) (lf 1974385)) (node (lf 92368305569832) (lf 7453277321781414592534) (lf 92368305569832) (lf 92368305569832)))) (node (node (node (lf 1105927) (lf 136347495383051) (lf 1044957170347261988) (lf 1105927)) (node (lf 58827026571307) (lf 9150395803058917769260) (lf 58827026571307) (lf 58827026571307)) (node (lf 16175079569) (lf 8855473088855513284672) (lf 16175079569) (lf 16175079569)) (node (lf 3178761) (lf 1103489673596534846) (lf 3178761) (lf 3178761))) (node (node (lf 2214731785) (lf 136348502524004) (lf 7969885260326791331908) (lf 2214731785)) (node (lf 132504104607913) (lf 1008905279020417076) (lf 132504104607913) (lf 132504104607913)) (node (lf 122610245001371) (lf 1117024657037197412) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277119) (lf 7231862342004387381256) (lf 3277119) (lf 3277119))) (node (node (lf 120407194837147) (lf 85768618328092) (lf 120407194837147) (lf 120407194837147)) (node (lf 12886466742) (lf 126456051843130) (lf 12886466742) (lf 12886466742)) (node (lf 131407277777095) (lf 1130494775867523092) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506547) (lf 7231979437793722482700) (lf 3506547) (lf 3506547))) (node (node (lf 55528357437477) (lf 954855485616898088) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477229060987322376) (lf 1116998268757737530) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1666396739890462770) (lf 138003608223776) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 94567060389932) (lf 7305658335394219212826) (lf 94567060389932) (lf 94567060389932)))) (node (node (node (lf 1138699) (lf 1116998268757737483) (lf 7969885243834116915238) (lf 1138699)) (node (lf 3288703019) (lf 94564711350316) (lf 3288703019) (lf 3288703019)) (node (lf 14698569875) (lf 8265123246295321624660) (lf 14698569875) (lf 14698569875)) (node (lf 3178773) (lf 1130525565414785092) (lf 3178773) (lf 3178773))) (node (node (lf 12013723795) (lf 8043537106642709839900) (lf 1044957173836922968) (lf 12013723795)) (node (lf 434197) (lf 918833285802065972) (lf 434197) (lf 434197)) (node (lf 14832738461) (lf 1103475376321282056) (lf 14832738461) (lf 14832738461)) (node (lf 3391821) (lf 7453277314084833198088) (lf 3391821) (lf 3391821))) (node (node (lf 121506572230797) (lf 1008892084881113116) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953567408) (lf 1008918478931624012) (lf 12953567408) (lf 12953567408)) (node (lf 131957033582760) (lf 1130494776001740822) (lf 131957033582760) (lf 131957033582760)) (node (lf 3506559) (lf 7010456383720266088468) (lf 3506559) (lf 3506559))) (node (node (lf 774711505958748292) (lf 864783494545932328) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 120410416439491) (lf 1035947767908483130) (lf 120410416439491) (lf 120410416439491)) (node (lf 9224480056518695862450) (lf 1130514568150859812) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 864790088797028363) (lf 909817289648668704) (lf 864790088797028363) (lf 864790088797028363)))))) (node (node (node (node (node (lf 286725) (lf 98965106901044) (lf 909820588183601184) (lf 286725)) (node (lf 10846892702916925472774) (lf 9150503887250951602216) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 981897982089117834) (lf 1035951066443415610) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 991351) (lf 138004279885860) (lf 991351) (lf 991351))) (node (node (lf 1155211) (lf 116557292945492) (lf 1044946175365038118) (lf 1155211)) (node (lf 3288703013) (lf 864785692227010604) (lf 3288703013) (lf 3288703013)) (node (lf 1531270608053633044) (lf 9150593983432754987092) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211543) (lf 1103500669249847366) (lf 3211543) (lf 3211543))) (node (node (lf 46732801187861) (lf 6641602571436743295004) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152566751380) (lf 918833287144243252) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510338139) (lf 1130507969201946632) (lf 6510338139) (lf 6510338139)) (node (lf 3391829) (lf 7231979435594699227144) (lf 3391829) (lf 3391829))) (node (node (lf 990878240020267148) (lf 1008892085552283676) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4765294659) (lf 116560447062100) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098538) (lf 1103489670912180246) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 774704907143184412) (lf 7453232284685629177876) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1204363) (lf 116560447463508) (lf 1071967769371164704) (lf 1204363)) (node (lf 2751782949) (lf 981877084455125032) (lf 2751782949) (lf 2751782949)) (node (lf 15906480269) (lf 8265096213702441074752) (lf 15906480269) (lf 15906480269)) (node (lf 1121531563521933528) (lf 1130534359494672422) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7526974222789667537028) (lf 9060515926) (lf 8781559999676346351658) (lf 7526974222789667537028)) (node (lf 1062946280693858444) (lf 981879283478380588) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215151126) (lf 1080987063388209238) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195173) (lf 1103512765085892696) (lf 3195173) (lf 3195173))) (node (node (lf 1252017190627065862) (lf 7527082315773431414812) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 8120606761) (lf 1116991671688151092) (lf 8120606761) (lf 8120606761)) (node (lf 53332690018337) (lf 1130485979237498892) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408225) (lf 1071984263790706696) (lf 3408225) (lf 3408225))) (node (node (lf 12819095703) (lf 9150359772062875484200) (lf 12819095703) (lf 12819095703)) (node (lf 6778691653) (lf 119858982060122) (lf 6778691653) (lf 6778691653)) (node (lf 7449960527) (lf 1130500273828397082) (lf 7449960527) (lf 7449960527)) (node (lf 774711503944515624) (lf 127553415413782) (lf 774711503944515624) (lf 774711503944515624)))) (node (node (node (lf 9463472261) (lf 119856096297018) (lf 7305793448880598712356) (lf 9463472261)) (node (lf 97318121808009) (lf 810742494819418156) (lf 97318121808009) (lf 97318121808009)) (node (lf 14966972619) (lf 981890278997311552) (lf 14966972619) (lf 14966972619)) (node (lf 3219847) (lf 1130511270421233712) (lf 3219847) (lf 3219847))) (node (node (lf 1695889) (lf 123152013983755) (lf 1044953872617635888) (lf 1695889)) (node (lf 62126769446953) (lf 1008906384169500724) (lf 62126769446953) (lf 62126769446953)) (node (lf 16711885013) (lf 123152416669792) (lf 16711885013) (lf 16711885013)) (node (lf 3211569) (lf 8191029983444245594120) (lf 3211569) (lf 3211569))) (node (node (lf 14496727176) (lf 1008906382558887964) (lf 14496727176) (lf 14496727176)) (node (lf 532525) (lf 9150620987438333214772) (lf 532525) (lf 532525)) (node (lf 195719848542276) (lf 1130512367516958732) (lf 195719848542276) (lf 195719848542276)) (node (lf 3506539) (lf 7453223273088327909388) (lf 3506539) (lf 3506539))) (node (node (lf 12013838499) (lf 954863187835650088) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 131953610063978) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175194345) (lf 138000118136864) (lf 16175194345) (lf 16175194345)) (node (lf 1035920282332479528) (lf 7453376400973216923670) (lf 1035920282332479528) (lf 1035920282332479528)))) (node (node (node (lf 1122439) (lf 105558888153099) (lf 7453277330577507614758) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 1008906383632629804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131956429406352) (lf 8486457149184428113996) (lf 131956429406352) (lf 131956429406352)) (node (lf 3178765) (lf 1130522266477199422) (lf 3178765) (lf 3178765))) (node (node (lf 1187981) (lf 1117019159478976523) (lf 1044957172494745668) (lf 1187981)) (node (lf 1080969475564830864) (lf 1116991671687921716) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 9224362949183415074970) (lf 1130480481410842632) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260743) (lf 6494001586253917896712) (lf 3260743) (lf 3260743))) (node (node (lf 981870491076804746) (lf 864776896133988380) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 532543) (lf 954868686333313088) (lf 532543) (lf 532543)) (node (lf 9076870068535266394278) (lf 1103490770289606676) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3449251) (lf 7969876222341210996748) (lf 3449251) (lf 3449251))) (node (node (lf 88255274378863047984037892) (lf 1035920280117526568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50032947060803) (lf 116554004594746) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007219) (lf 1130494776941264932) (lf 2007219) (lf 2007219)) (node (lf 94567328940076) (lf 7453340374375221149722) (lf 94567328940076) (lf 94567328940076))))) (node (node (node (node (lf 286739) (lf 98965375451188) (lf 882809985133166624) (lf 286739)) (node (lf 10847144907794593103878) (lf 954855486690852904) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 182524098199564) (lf 7114358842) (lf 182524098199564) (lf 182524098199564)) (node (lf 974935) (lf 1130500274633703462) (lf 974935) (lf 974935))) (node (node (lf 1155085) (lf 1008922873824018516) (lf 1044957170481479718) (lf 1155085)) (node (lf 130304007577771) (lf 864785693569187884) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002018649834406084) (lf 1035944469642133588) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326231) (lf 134705745281094) (lf 3326231) (lf 3326231))) (node (node (lf 12147925139) (lf 7527046286976412385308) (lf 12147925139) (lf 12147925139)) (node (lf 105015642841239) (lf 8265096207105371308084) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376087631) (lf 1130512367248523272) (lf 6376087631) (lf 6376087631)) (node (lf 3359063) (lf 7453367386077380771848) (lf 3359063) (lf 3359063))) (node (node (lf 2214846487) (lf 1080949679992946716) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 1035944474742407252) (lf 13624713411) (lf 13624713411)) (node (lf 16175177901) (lf 1103492969447112726) (lf 16175177901) (lf 16175177901)) (node (lf 864776894657298443) (lf 7453340371076686266388) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 1597587) (lf 12214919274) (lf 7453232293481722200100) (lf 1597587)) (node (lf 2751782921) (lf 8486511172588747358248) (lf 2751782921) (lf 2751782921)) (node (lf 1695823) (lf 8855392024062220468288) (lf 1695823) (lf 1695823)) (node (lf 2056413) (lf 1103490771766001706) (lf 2056413) (lf 2056413))) (node (node (lf 139271) (lf 131950455947350) (lf 7231979457584931782704) (lf 139271)) (node (lf 7449485359) (lf 9150593961442522431532) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348821) (lf 1117019159478976598) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211559) (lf 1103512765488545886) (lf 3211559) (lf 3211559))) (node (node (lf 12282159251) (lf 8264952078723155656732) (lf 12282159251) (lf 12282159251)) (node (lf 171531867422760) (lf 9150566944242804670516) (lf 171531867422760) (lf 171531867422760)) (node (lf 193520556769312) (lf 1103472078054785036) (lf 193520556769312) (lf 193520556769312)) (node (lf 3375461) (lf 7453160222693544607756) (lf 3375461) (lf 3375461))) (node (node (lf 53330676293661) (lf 7527082322370501181480) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289283) (lf 1117012566570106970) (lf 117111747289283) (lf 117111747289283)) (node (lf 132507192058063) (lf 1103492969715548186) (lf 132507192058063) (lf 132507192058063)) (node (lf 100066833522728) (lf 7305658333195195957270) (lf 100066833522728) (lf 100066833522728)))) (node (node (node (lf 10000375941) (lf 9328951354) (lf 1044942876695887908) (lf 10000375941)) (node (lf 792726454291169416) (lf 810742496698466348) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040845519) (lf 8486511185782886891584) (lf 16040845519) (lf 16040845519)) (node (lf 3285391) (lf 1103500667773452336) (lf 3285391) (lf 3285391))) (node (node (lf 1695879) (lf 1117015861950873696) (lf 7969876249829001691198) (lf 1695879)) (node (lf 91882494649641645491159056) (lf 1080963978207559732) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232909840411) (lf 1080987063388291168) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178809) (lf 7453178234893030866952) (lf 3178809) (lf 3178809))) (node (node (lf 50031738724379) (lf 1116992773615976476) (lf 50031738724379) (lf 50031738724379)) (node (lf 368669) (lf 105565330604090) (lf 368669) (lf 368669)) (node (lf 1892455) (lf 1130525561656688652) (lf 1892455) (lf 1892455)) (node (lf 3408241) (lf 7010528436916257636364) (lf 3408241) (lf 3408241))) (node (node (lf 15235080355) (lf 100066833236008) (lf 15235080355) (lf 15235080355)) (node (lf 126457663250566) (lf 105558888153146) (lf 126457663250566) (lf 126457663250566)) (node (lf 132507057856689) (lf 134703328296992) (lf 132507057856689) (lf 132507057856689)) (node (lf 810742500255236140) (lf 1044946174291296278) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 1122313) (lf 105562445217856) (lf 7231979452087373643814) (lf 1122313)) (node (lf 11544125602) (lf 1080963977670688812) (lf 11544125602) (lf 11544125602)) (node (lf 6107603027) (lf 1117004865827799116) (lf 6107603027) (lf 6107603027)) (node (lf 3293453) (lf 1130534361105285182) (lf 3293453) (lf 3293453))) (node (node (lf 1204243) (lf 6641584557038233780252) (lf 1044953874094030918) (lf 1204243)) (node (lf 12148170915) (lf 8265006135112823734324) (lf 12148170915) (lf 12148170915)) (node (lf 14832853197) (lf 1130488177992351752) (lf 14832853197) (lf 14832853197)) (node (lf 3490121) (lf 1044926382142177288) (lf 3490121) (lf 3490121))) (node (node (lf 18143888236557) (lf 864776897476165660) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592289) (lf 105565330899008) (lf 4362592289) (lf 4362592289)) (node (lf 9076870067985174806694) (lf 134705744871444) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3219847) (lf 1044943974596919308) (lf 3219847) (lf 3219847))) (node (node (lf 99517413499043) (lf 7527136365566029725736) (lf 99517413499043) (lf 99517413499043)) (node (lf 99739700883462732043010058) (lf 1117009263874179130) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023603) (lf 1103486373316771876) (lf 2023603) (lf 2023603)) (node (lf 1116987274648551468) (lf 1044942876024799258) (lf 1116987274648551468) (lf 1116987274648551468))))) (node (node (node (node (lf 1106053) (lf 1080962874132037643) (lf 1071961172301299744) (lf 1106053)) (node (lf 127005875298467) (lf 9150539916047970631720) (lf 127005875298467) (lf 127005875298467)) (node (lf 15906480331) (lf 131948912394298) (lf 15906480331) (lf 15906480331)) (node (lf 16577781943) (lf 1103490771497566246) (lf 16577781943) (lf 16577781943))) (node (node (lf 81000834017446539126980612) (lf 1035944469373550603) (lf 7453340383171314171946) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 954857684774584364) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834291348) (lf 119853479051350) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3277083) (lf 1103503968053215306) (lf 3277083) (lf 3277083))) (node (node (lf 14295474325) (lf 8264916049926136627228) (lf 14295474325) (lf 14295474325)) (node (lf 855784546461073558) (lf 8855392017465150701620) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123710025195679) (lf 1130522262853320712) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490135) (lf 8191246156226359771144) (lf 3490135) (lf 3490135))) (node (node (lf 4228112411) (lf 774711498777133096) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 119858981978198) (lf 14161600707) (lf 14161600707)) (node (lf 62129856929895) (lf 134705744887830) (lf 62129856929895) (lf 62129856929895)) (node (lf 1008892087498440732) (lf 693636808134836246) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 872488965) (lf 105557411708939) (lf 7453250307880231714852) (lf 872488965)) (node (lf 3288670217) (lf 1035920280117870632) (lf 3288670217) (lf 3288670217)) (node (lf 6375989319) (lf 105559827857472) (lf 6375989319) (lf 6375989319)) (node (lf 137455329968348) (lf 1130522265135022122) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 253963) (lf 1008926172627337306) (lf 8781505959779352690736) (lf 253963)) (node (lf 4228243495) (lf 1035922479409578028) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769431) (lf 8486511200076538052698) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326247) (lf 5534653800828964536328) (lf 3326247) (lf 3326247))) (node (node (lf 14563860629) (lf 8855247889082935050268) (lf 14563860629) (lf 14563860629)) (node (lf 4228341787) (lf 8855446060660679245876) (lf 4228341787) (lf 4228341787)) (node (lf 123709958095064) (lf 1130496974353940492) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506533) (lf 8191048000041778364428) (lf 3506533) (lf 3506533))) (node (node (lf 10625756967207516225552) (lf 8264952085320225423400) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 112163408068740) (lf 1080987068085960800) (lf 112163408068740) (lf 112163408068740)) (node (lf 16108085454) (lf 134705744920602) (lf 16108085454) (lf 16108085454)) (node (lf 954855489308098600) (lf 7453250300183650320406) (lf 954855489308098600) (lf 954855489308098600)))) (node (node (node (lf 13221666949) (lf 9329000506) (lf 8191264186018032074788) (lf 13221666949)) (node (lf 1044931881915941000) (lf 8486313016404165951532) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16175079629) (lf 1035933474257403968) (lf 16175079629) (lf 16175079629)) (node (lf 3482023) (lf 138004279984176) (lf 3482023) (lf 3482023))) (node (node (lf 1140957193) (lf 9060565092) (lf 1044946176975650878) (lf 1140957193)) (node (lf 132504104607917) (lf 954862082686664756) (lf 132504104607917) (lf 132504104607917)) (node (lf 1558295504352788506) (lf 1117019159478976612) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162431) (lf 972852292208558088) (lf 3162431) (lf 3162431))) (node (node (lf 85232590831888008332066826) (lf 85767678803996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893935505438) (lf 119858981978170) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 13208400238163494748198) (lf 1130488178797658132) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506545) (lf 1044928581433901068) (lf 3506545) (lf 3506545))) (node (node (lf 1351717) (lf 1116992774421282856) (lf 1351717) (lf 1351717)) (node (lf 5973270537) (lf 1035933474257109050) (lf 5973270537) (lf 5973270537)) (node (lf 974947) (lf 134703730999328) (lf 974947) (lf 974947)) (node (lf 864785690750451719) (lf 909811792090497050) (lf 864785690750451719) (lf 864785690750451719)))) (node (node (node (lf 11342520453) (lf 105562445267008) (lf 7969876236634862157862) (lf 11342520453)) (node (lf 11476942986) (lf 94563771826220) (lf 11476942986) (lf 11476942986)) (node (lf 14295916739) (lf 116555346788436) (lf 14295916739) (lf 14295916739)) (node (lf 3260687) (lf 1103500669115629636) (lf 3260687) (lf 3260687))) (node (node (lf 10134659219) (lf 7527028272577902870556) (lf 1044953874362466378) (lf 10134659219)) (node (lf 1482805) (lf 8855301945472603127860) (lf 1482805) (lf 1482805)) (node (lf 15101304989) (lf 1130493675550572552) (lf 15101304989) (lf 15101304989)) (node (lf 3260747) (lf 1044928581165465608) (lf 3260747) (lf 3260747))) (node (node (lf 2214830101) (lf 8486457122796149047324) (lf 2214830101) (lf 2214830101)) (node (lf 4362477601) (lf 1116998272918945856) (lf 4362477601) (lf 4362477601)) (node (lf 136905372803241) (lf 134700240994326) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408255) (lf 1044953870201716748) (lf 3408255) (lf 3408255))) (node (node (lf 99517413499013) (lf 8265006128515753967656) (lf 99517413499013) (lf 99517413499013)) (node (lf 113813212455107) (lf 131948912230458) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859795) (lf 1103490771363348516) (lf 1859795) (lf 1859795)) (node (lf 98959939239947) (lf 1044946174559731738) (lf 98959939239947) (lf 98959939239947))))) (node (node (node (node (lf 1597573) (lf 12214919226) (lf 909835981346619424) (lf 1597573)) (node (lf 1035927981128999046) (lf 1035920280117755944) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14832738501) (lf 918839882871832640) (lf 14832738501) (lf 14832738501)) (node (lf 136905775456473) (lf 1103500667102363686) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 112710479093893) (lf 119852807929867) (lf 1044943976610185258) (lf 112710479093893)) (node (lf 792728653582860428) (lf 94564711579692) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641470535) (lf 1117012562409111638) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244321) (lf 1130534361910591562) (lf 3244321) (lf 3244321))) (node (node (lf 117108525670533) (lf 9150359765465805717532) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220062870) (lf 98962758090804) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1008928926708908190) (lf 138004279656456) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473755) (lf 8781559980984648679432) (lf 3473755) (lf 3473755))) (node (node (lf 6375858207) (lf 8043555127638289121320) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 12214681686) (lf 1613893) (lf 1613893)) (node (lf 7584211047) (lf 137999044313114) (lf 7584211047) (lf 7584211047)) (node (lf 1080949681536499740) (lf 855766396733489174) (lf 1080949681536499740) (lf 1080949681536499740)))) (node (node (node (lf 1409392645) (lf 9060401210) (lf 1044931881579446308) (lf 1409392645)) (node (lf 128104447402149) (lf 8855473075661373751336) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695943) (lf 1116998268757917760) (lf 1695943) (lf 1695943)) (node (lf 210014640521278) (lf 1130534359763107882) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 81605370723245044590002182) (lf 119853881704455) (lf 7453376415266868084784) (lf 81605370723245044590002182)) (node (lf 35737416622121) (lf 918834391621926964) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120901717) (lf 1080983764853358682) (lf 8120901717) (lf 8120901717)) (node (lf 3244331) (lf 5682272789415183171592) (lf 3244331) (lf 3244331))) (node (node (lf 118757323341960) (lf 918834390011314204) (lf 118757323341960) (lf 118757323341960)) (node (lf 483381) (lf 1080962874132430900) (lf 483381) (lf 483381)) (node (lf 7181492323) (lf 1130507969470382092) (lf 7181492323) (lf 7181492323)) (node (lf 3359083) (lf 855760899175350284) (lf 3359083) (lf 3359083))) (node (node (lf 2885984291) (lf 8855247895680004816936) (lf 2885984291) (lf 2885984291)) (node (lf 6912794691) (lf 136351656640612) (lf 6912794691) (lf 6912794691)) (node (lf 24696987758) (lf 137999715434528) (lf 24696987758) (lf 24696987758)) (node (lf 981877087072370728) (lf 7453340372176197894166) (lf 981877087072370728) (lf 981877087072370728)))) (node (node (node (lf 73735) (lf 136348770959418) (lf 1071984265669754916) (lf 73735)) (node (lf 58827831877675) (lf 100067101327404) (lf 58827831877675) (lf 58827831877675)) (node (lf 131956429406412) (lf 9150620994035402981440) (lf 131956429406412) (lf 131956429406412)) (node (lf 3211529) (lf 1130511271360757822) (lf 3211529) (lf 3211529))) (node (node (lf 3288473609) (lf 136348770959460) (lf 1044943978355015748) (lf 3288473609)) (node (lf 132504104607889) (lf 98962757861428) (lf 132504104607889) (lf 132504104607889)) (node (lf 120410684874907) (lf 1117019159479009382) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309887) (lf 7453223270889304653832) (lf 3309887) (lf 3309887))) (node (node (lf 120407060603027) (lf 85769020981276) (lf 120407060603027) (lf 120407060603027)) (node (lf 12886466718) (lf 12214681658) (lf 12886466718) (lf 12886466718)) (node (lf 131407277777063) (lf 1130496974890811412) (lf 131407277777063) (lf 131407277777063)) (node (lf 3252619) (lf 7453340366678639755276) (lf 3252619) (lf 3252619))) (node (node (lf 55528894308389) (lf 92364748570664) (lf 55528894308389) (lf 55528894308389)) (node (lf 180325813092360) (lf 112155958018106) (lf 180325813092360) (lf 180325813092360)) (node (lf 2023669) (lf 16443572256) (lf 2023669) (lf 2023669)) (node (lf 981879282806915079) (lf 7453232287984164061210) (lf 981879282806915079) (lf 981879282806915079)))) (node (node (node (lf 106507) (lf 112156897542155) (lf 8191246172719034187814) (lf 106507)) (node (lf 26941055131661) (lf 94565114003500) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 981901273710936148) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195157) (lf 134705745264708) (lf 3195157) (lf 3195157))) (node (node (lf 14161207443) (lf 8264898035527627112476) (lf 1071984269159415896) (lf 14161207443)) (node (lf 3557072917) (lf 8043699249423435006004) (lf 3557072917) (lf 3557072917)) (node (lf 8265136760400524181660) (lf 1130496974085505032) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3440973) (lf 7969786148149640167432) (lf 3440973) (lf 3440973))) (node (node (lf 121506572181645) (lf 85768618557468) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581246) (lf 112162400665676) (lf 1581246) (lf 1581246)) (node (lf 136355080093864) (lf 1130496975025029142) (lf 136355080093864) (lf 136355080093864)) (node (lf 123154362793995) (lf 7453178241490100633620) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 810740302977712260) (lf 8855301938875533361192) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8043708269824413548682) (lf 119853881704506) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040053) (lf 1103500666968145956) (lf 2040053) (lf 2040053)) (node (lf 864790093830291508) (lf 909818389160312864) (lf 864790093830291508) (lf 864790093830291508)))))) (node (node (node (node (node (lf 286727) (lf 98961818288139) (lf 891809487940616224) (lf 286727)) (node (lf 88859811084653856798556166) (lf 954855485751328808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 123152416636986) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 1130534359360454692) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269899) (lf 116554004594699) (lf 8781559997477323096102) (lf 1269899)) (node (lf 26941055082509) (lf 8043645201829859950636) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522401300) (lf 116555346903124) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3227927) (lf 1130522267014070342) (lf 3227927) (lf 3227927))) (node (node (lf 10182836931262867980292) (lf 819749700650762268) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1098977826827436180) (lf 8855355988668131672116) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332690001999) (lf 1103489669972656136) (lf 53332690001999) (lf 53332690001999)) (node (lf 3424597) (lf 7305766411889671651336) (lf 3424597) (lf 3424597))) (node (node (lf 120956816359564) (lf 1035913683048103964) (lf 120956816359564) (lf 120956816359564)) (node (lf 5033730115) (lf 981901279213862996) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545428901930) (lf 1130511268676403222) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 810733698323546123) (lf 8191102047635353419796) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 1335435) (lf 12214919254) (lf 127557845057568) (lf 1335435)) (node (lf 22542605918217) (lf 981877084857778216) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793800333) (lf 954868680830386240) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905574121688) (lf 1130500274902138922) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 7527046280383705464964) (lf 126452897726550) (lf 1044953872214982698) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 981879283881033772) (lf 3288719403) (lf 3288719403)) (node (lf 103367511405016791359471638) (lf 1117015860944044118) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227941) (lf 1130534362850115672) (lf 3227941) (lf 3227941))) (node (node (lf 10256777031044682629126) (lf 7822230220953321111580) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8120705065) (lf 8265123228703135580212) (lf 8120705065) (lf 8120705065)) (node (lf 193520556818520) (lf 1130488178260787212) (lf 193520556818520) (lf 193520556818520)) (node (lf 3440993) (lf 7010429357724455305228) (lf 3440993) (lf 3440993))) (node (node (lf 14966579351) (lf 819754099502645288) (lf 14966579351) (lf 14966579351)) (node (lf 5704818693) (lf 1035947773277290586) (lf 5704818693) (lf 5704818693)) (node (lf 7449960495) (lf 1130507970409906202) (lf 7449960495) (lf 7449960495)) (node (lf 774711497837576203) (lf 7231862349700968775702) (lf 774711497837576203) (lf 774711497837576203)))) (node (node (node (lf 10000343173) (lf 123154362794042) (lf 7453367401470543560740) (lf 10000343173)) (node (lf 128104984289445) (lf 7084360466799689891884) (lf 128104984289445) (lf 128104984289445)) (node (lf 16040714443) (lf 8855419045659984740416) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 1103490772168654896) (lf 3227907) (lf 3227907))) (node (node (lf 1302667) (lf 1035951068658057312) (lf 1044957171152568368) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 100067638542388) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16711950553) (lf 1117015860944076896) (lf 16711950553) (lf 16711950553)) (node (lf 3244337) (lf 1044917586049024008) (lf 3244337) (lf 3244337))) (node (node (lf 1269787) (lf 100066027929628) (lf 1269787) (lf 1269787)) (node (lf 532509) (lf 1080962874132480052) (lf 532509) (lf 532509)) (node (lf 195719848542244) (lf 1103492968776024076) (lf 195719848542244) (lf 195719848542244)) (node (lf 3285391) (lf 7453232280287582666764) (lf 3285391) (lf 3285391))) (node (node (lf 15235063971) (lf 100066833121320) (lf 15235063971) (lf 15235063971)) (node (lf 113263053914246) (lf 136351656640618) (lf 113263053914246) (lf 113263053914246)) (node (lf 132507192074417) (lf 134701985955872) (lf 132507192074417) (lf 132507192074417)) (node (lf 92368305733672) (lf 8191246163922941165590) (lf 92368305733672) (lf 92368305733672)))) (node (node (node (lf 1237127) (lf 981890277923356683) (lf 7969786164642314584102) (lf 1237127)) (node (lf 90068884532267570048622602) (lf 100067101671468) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 131956429389968) (lf 8855392030659290234956) (lf 131956429389968) (lf 131956429389968)) (node (lf 3195149) (lf 1130525565012131902) (lf 3195149) (lf 3195149))) (node (node (lf 11879456905) (lf 131948912394251) (lf 1071984267817238596) (lf 11879456905)) (node (lf 1466419) (lf 7527136372163099492404) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 1130484879457419272) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408201) (lf 7453232278088559411208) (lf 3408201) (lf 3408201))) (node (node (lf 981871590588432522) (lf 8043645193033766928412) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362592305) (lf 105565330784320) (lf 4362592305) (lf 4362592305)) (node (lf 8781695141208057757862) (lf 1130512368053829652) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473785) (lf 1044942875085275148) (lf 3473785) (lf 3473785))) (node (node (lf 88255274414891845003001860) (lf 92366090747944) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 58829979623499) (lf 1008922871206674490) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 1130496975964553252) (lf 2056439) (lf 2056439)) (node (lf 1035922479140667403) (lf 7969849208440028119066) (lf 1035922479140667403) (lf 1035922479140667403))))) (node (node (node (node (lf 548883) (lf 1035926879402246196) (lf 891817184522125344) (lf 548883)) (node (lf 100616656707747) (lf 8486457129393218813992) (lf 100616656707747) (lf 100616656707747)) (node (lf 182524098150412) (lf 136347495727162) (lf 182524098150412) (lf 182524098150412)) (node (lf 7986798679) (lf 1130507971215212582) (lf 7986798679) (lf 7986798679))) (node (node (lf 42334217805837) (lf 1008922874092453972) (lf 1071984265803972646) (lf 42334217805837)) (node (lf 95119232770189) (lf 8855301941074556616748) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406036) (lf 1080980466318524500) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162395) (lf 138004280164422) (lf 3162395) (lf 3162395))) (node (node (lf 14295408787) (lf 7822194192156302082076) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 954862083760619572) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376054863) (lf 1103492968507588616) (lf 6376054863) (lf 6376054863)) (node (lf 3408215) (lf 1044942874816839688) (lf 3408215) (lf 3408215))) (node (node (lf 4228128799) (lf 1116978477548781596) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 116560447225940) (lf 14161584323) (lf 14161584323)) (node (lf 15906480301) (lf 1130514567211335702) (lf 15906480301) (lf 15906480301)) (node (lf 954848891969896476) (lf 7305793440084505690132) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1597603) (lf 136351656763512) (lf 7969741127546529169444) (lf 1597603)) (node (lf 3288670245) (lf 1008898682622050344) (lf 3288670245) (lf 3288670245)) (node (lf 5302214727) (lf 9150539929242110165056) (lf 5302214727) (lf 5302214727)) (node (lf 2007277) (lf 1130512369530224682) (lf 2007277) (lf 2007277))) (node (node (lf 253969) (lf 136348502523990) (lf 7305766433879904206896) (lf 253969)) (node (lf 3154468903) (lf 1035922479141126188) (lf 3154468903) (lf 3154468903)) (node (lf 5973401685) (lf 131948912394326) (lf 5973401685) (lf 5973401685)) (node (lf 3227943) (lf 1130534363252768862) (lf 3227943) (lf 3227943))) (node (node (lf 12282224791) (lf 810733701544968220) (lf 12282224791) (lf 12282224791)) (node (lf 171531867521064) (lf 1008905279289163828) (lf 171531867521064) (lf 171531867521064)) (node (lf 15101321437) (lf 1130493675819008012) (lf 15101321437) (lf 15101321437)) (node (lf 3391845) (lf 6272586616372495335436) (lf 3391845) (lf 3391845))) (node (node (lf 10625612834976808796176) (lf 7822230227550390878248) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111747289221) (lf 123157516943456) (lf 117111747289221) (lf 117111747289221)) (node (lf 131957436235982) (lf 1130514567479771162) (lf 131957436235982) (lf 131957436235982)) (node (lf 100066832744459) (lf 7453232285785140805654) (lf 100066832744459) (lf 100066832744459)))) (node (node (node (lf 11074117765) (lf 126450682773515) (lf 7453376408669798318116) (lf 11074117765)) (node (lf 1044931881915957412) (lf 8043591158634331406380) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15101190349) (lf 1008911876761583680) (lf 15101190349) (lf 15101190349)) (node (lf 3293443) (lf 1103503966308384816) (lf 3293443) (lf 3293443))) (node (node (lf 1695903) (lf 1117015860944044043) (lf 7453376422963449479230) (lf 1695903)) (node (lf 106114751766697) (lf 1116992775226589236) (lf 106114751766697) (lf 106114751766697)) (node (lf 1558297154224275530) (lf 1117015860944126048) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211577) (lf 7969687068957837836296) (lf 3211577) (lf 3211577))) (node (node (lf 50031738740763) (lf 864776894657544220) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 112162400469050) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 134705744805900) (lf 61029808136231) (lf 61029808136231)) (node (lf 3441009) (lf 7305676342096147333132) (lf 3441009) (lf 3441009))) (node (node (lf 12013887651) (lf 1035927981128466472) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 981890277923356730) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177905) (lf 138001863180320) (lf 16175177905) (lf 16175177905)) (node (lf 94567060160556) (lf 8781559988681230073878) (lf 94567060160556) (lf 94567060160556)))) (node (node (node (lf 2751537157) (lf 1035933474257109003) (lf 7453340380972290916390) (lf 2751537157)) (node (lf 94569476931722) (lf 1116992774689718316) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107619411) (lf 981901273039814740) (lf 6107619411) (lf 6107619411)) (node (lf 3162383) (lf 1103490773510832196) (lf 3162383) (lf 3162383))) (node (node (lf 1543675923) (lf 819747501627473948) (lf 8781623065464292442182) (lf 1543675923)) (node (lf 12148170899) (lf 864790091213045812) (lf 12148170899) (lf 12148170899)) (node (lf 14832853149) (lf 134699301470216) (lf 14832853149) (lf 14832853149)) (node (lf 3162443) (lf 7231889363602151653384) (lf 3162443) (lf 3162443))) (node (node (lf 2214830107) (lf 9150449837458353291292) (lf 2214830107) (lf 2214830107)) (node (lf 35738356162593) (lf 1035933479626129472) (lf 35738356162593) (lf 35738356162593)) (node (lf 136905372803303) (lf 138004279754772) (lf 136905372803303) (lf 136905372803303)) (node (lf 3416479) (lf 8191264172823892541452) (lf 3416479) (lf 3416479))) (node (node (lf 99517413531813) (lf 7822284270745919422504) (lf 99517413531813) (lf 99517413531813)) (node (lf 99740291179273090748661770) (lf 123151745466426) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056419) (lf 1130507971080994852) (lf 2056419) (lf 2056419)) (node (lf 100067638829108) (lf 7453376403172240179226) (lf 100067638829108) (lf 100067638829108))))) (node (node (node (node (lf 1138821) (lf 1116991672695062580) (lf 891820483057057824) (lf 1138821)) (node (lf 819747502366670982) (lf 981877083784003624) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13758980237) (lf 136347495776314) (lf 13758980237) (lf 13758980237)) (node (lf 136356019617974) (lf 1130512369261789222) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 95118293082253) (lf 1117009264881107028) (lf 7969849217236121141290) (lf 95118293082253)) (node (lf 130304007577765) (lf 954857685714108460) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232775721031) (lf 1035947767908483158) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293467) (lf 1130525565817438282) (lf 3293467) (lf 3293467))) (node (node (lf 12147925125) (lf 774704904525938716) (lf 12147925125) (lf 12147925125)) (node (lf 1107989974220161190) (lf 9150539922645040398388) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123160269373646) (lf 1103503963624030216) (lf 123160269373646) (lf 123160269373646)) (node (lf 3359067) (lf 1044943974328483848) (lf 3359067) (lf 3359067))) (node (node (lf 6375596059) (lf 7084324435803647606824) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 123157516910678) (lf 15235342531) (lf 15235342531)) (node (lf 7584211051) (lf 138004279771158) (lf 7584211051) (lf 7584211051)) (node (lf 1035913683047514123) (lf 7010456384819777716246) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 1409359877) (lf 112155286781963) (lf 7231916400593078714404) (lf 1409359877)) (node (lf 10920688686960707141640) (lf 1080956277062664232) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 7449731143) (lf 1035933474257289280) (lf 7449731143) (lf 7449731143)) (node (lf 7449862207) (lf 1130525563669954602) (lf 7449862207) (lf 7449862207))) (node (node (lf 385035) (lf 1035947770123173978) (lf 7305793455477668479024) (lf 385035)) (node (lf 7449468967) (lf 1080958476085968940) (lf 7449468967) (lf 7449468967)) (node (lf 8120901719) (lf 1008926170412744794) (lf 8120901719) (lf 8120901719)) (node (lf 3408169) (lf 5682227753418909384712) (lf 3408169) (lf 3408169))) (node (node (lf 14563860617) (lf 9150395794262824747036) (lf 14563860617) (lf 14563860617)) (node (lf 3959775259) (lf 9150593965840568942644) (lf 3959775259) (lf 3959775259)) (node (lf 1859683) (lf 1103478675124649996) (lf 1859683) (lf 1859683)) (node (lf 3359079) (lf 8781343810401557757964) (lf 3359079) (lf 3359079))) (node (node (lf 10625756967207516209168) (lf 810740298614734888) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 116561454579844) (lf 1117015865104990304) (lf 116561454579844) (lf 116561454579844)) (node (lf 131957436235982) (lf 138004279803930) (lf 131957436235982) (lf 131957436235982)) (node (lf 92368037134376) (lf 7010555464011580047382) (lf 92368037134376) (lf 92368037134376)))) (node (node (node (lf 13221798021) (lf 131948912001035) (lf 1044946175230820388) (lf 13221798021)) (node (lf 1400875) (lf 810742498040643628) (lf 1400875) (lf 1400875)) (node (lf 15101173905) (lf 1116998268758032448) (lf 15101173905) (lf 15101173905)) (node (lf 3514795) (lf 1103512762401538096) (lf 3514795) (lf 3514795))) (node (node (lf 2214731789) (lf 131950455947364) (lf 8191327250706466537534) (lf 2214731789)) (node (lf 132503030833297) (lf 98961818337332) (lf 132503030833297) (lf 132503030833297)) (node (lf 12765570287405265141786) (lf 131948912394340) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211583) (lf 6125057697579801018376) (lf 3211583) (lf 3211583))) (node (node (lf 85232590957989897477251082) (lf 981870486714007580) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691372703) (lf 123157516910650) (lf 106115691372703) (lf 106115691372703)) (node (lf 13208400242012120989734) (lf 137998641659924) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3359091) (lf 8781415867995595816972) (lf 3359091) (lf 3359091))) (node (node (lf 55528894275619) (lf 864783491727310888) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973254153) (lf 105560230330426) (lf 5973254153) (lf 5973254153)) (node (lf 974931) (lf 138002265882656) (lf 974931) (lf 974931)) (node (lf 864785690750451723) (lf 7453223280784909303834) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 11342585993) (lf 1080969471201902603) (lf 1044942876830105638) (lf 11342585993)) (node (lf 1417261) (lf 981879282807029804) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 1080980466318360660) (lf 14295916691) (lf 14295916691)) (node (lf 3293455) (lf 1130522266879852612) (lf 3293455) (lf 3293455))) (node (node (lf 10403094675) (lf 7822176177757792567324) (lf 1044957172897398858) (lf 10403094675)) (node (lf 3557187621) (lf 9150449850652492824628) (lf 3557187621) (lf 3557187621)) (node (lf 14832804045) (lf 1103473177297993736) (lf 14832804045) (lf 14832804045)) (node (lf 3342667) (lf 7231916385199915925512) (lf 3342667) (lf 3342667))) (node (node (lf 2214830093) (lf 954848890023739420) (lf 2214830093) (lf 2214830093)) (node (lf 4362477601) (lf 954875283403079756) (lf 4362477601) (lf 4362477601)) (node (lf 136355549880550) (lf 137998775877654) (lf 136355549880550) (lf 136355549880550)) (node (lf 3441023) (lf 8781650055176219508748) (lf 3441023) (lf 3441023))) (node (node (lf 6641602578041397330052) (lf 864783494143279144) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 120410416455883) (lf 136347495612474) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859763) (lf 1130512369127571492) (lf 1859763) (lf 1859763)) (node (lf 98965375107124) (lf 8781559990880253329434) (lf 98965375107124) (lf 98965375107124))))) (node (node (node (node (lf 1204359) (lf 105565331185728) (lf 999907975236206624) (lf 1204359)) (node (lf 1035927981061849222) (lf 92366090977320) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906480325) (lf 918839883811356736) (lf 15906480325) (lf 15906480325)) (node (lf 1121531563521933528) (lf 1130525563401519142) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 112711552835717) (lf 123154362794070) (lf 7969903260431649685546) (lf 112711552835717)) (node (lf 1062946280693907620) (lf 94565114232876) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232641470487) (lf 123152013983830) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277089) (lf 1103503968992739416) (lf 3277089) (lf 3277089))) (node (node (lf 117110136348821) (lf 819754098697338908) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 1035926877187522612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269275294) (lf 1103512759717183496) (lf 123160269275294) (lf 123160269275294)) (node (lf 3318163) (lf 8191327221019652587528) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 8264916056523206393896) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021443) (lf 131953610063958) (lf 55531042021443) (lf 55531042021443)) (node (lf 7584211023) (lf 1130493676758532122) (lf 7584211023) (lf 7584211023)) (node (lf 1116978478555529244) (lf 891795194289324054) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 2483134469) (lf 5771837451) (lf 7231979450987862016036) (lf 2483134469)) (node (lf 97318121824393) (lf 1080956277062713384) (lf 97318121824393) (lf 97318121824393)) (node (lf 1827023) (lf 8265123235300205346880) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 1103486374122078256) (lf 3162371) (lf 3162371))) (node (node (lf 1187979) (lf 119856096428122) (lf 7969885249331675054128) (lf 1187979)) (node (lf 35737416605737) (lf 954863188640956468) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120967257) (lf 1035947768177016922) (lf 8120967257) (lf 8120967257)) (node (lf 3260715) (lf 675614713043927048) (lf 3260715) (lf 3260715))) (node (node (lf 14496743572) (lf 954863187030343708) (lf 14496743572) (lf 14496743572)) (node (lf 483373) (lf 1116991671688265780) (lf 483373) (lf 483373)) (node (lf 15504007363) (lf 1103489670241091596) (lf 15504007363) (lf 15504007363)) (node (lf 3391851) (lf 909804095509102604) (lf 3391851) (lf 3391851))) (node (node (lf 2886000675) (lf 9150395800859894513704) (lf 2886000675) (lf 2886000675)) (node (lf 6912860231) (lf 126456051875942) (lf 6912860231) (lf 6912860231)) (node (lf 202317723713584) (lf 134701314785312) (lf 202317723713584) (lf 202317723713584)) (node (lf 1008898684568207400) (lf 7969849206241004863510) (lf 1008898684568207400) (lf 1008898684568207400)))) (node (node (node (lf 188423) (lf 918839882200645643) (lf 7453250308979743342630) (lf 188423)) (node (lf 58827831894059) (lf 864791195556511788) (lf 58827831894059) (lf 58827831894059)) (node (lf 123159128408208) (lf 1080969471202246720) (lf 123159128408208) (lf 123159128408208)) (node (lf 3227913) (lf 1130512370872401982) (lf 3227913) (lf 3227913))) (node (node (lf 3288604689) (lf 126450951569419) (lf 1044946177378304068) (lf 3288604689)) (node (lf 864788446778294416) (lf 1035926877187293236) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 9224371956933029675210) (lf 9150666050922397696102) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 7969732104954111623176) (lf 3350935) (lf 3350935))) (node (node (lf 711654513434574986) (lf 1080949679992553500) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105565935550622) (lf 131953610063930) (lf 105565935550622) (lf 105565935550622)) (node (lf 128108608413863) (lf 1130500273425743892) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375481) (lf 7969849200743446724620) (lf 3375481) (lf 3375481))) (node (node (lf 55528894341157) (lf 981877083783774248) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 981896874993221690) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 16846225440) (lf 2056437) (lf 2056437)) (node (lf 981879285827190828) (lf 7969741122048971030554) (lf 981879285827190828) (lf 981879285827190828)))) (node (node (node (lf 221195) (lf 1035940071326973963) (lf 1044943976341749798) (lf 221195)) (node (lf 3020251173) (lf 1080958476085575724) (lf 3020251173) (lf 3020251173)) (node (lf 1531272257522516036) (lf 1008922871475208276) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227925) (lf 1103512763743715396) (lf 3227925) (lf 3227925))) (node (node (lf 12013756563) (lf 756690506016423964) (lf 1071984269562069086) (lf 12013756563)) (node (lf 3557072917) (lf 8265060178308352278580) (lf 3557072917) (lf 3557072917)) (node (lf 1826911) (lf 1103478674856214536) (lf 1826911) (lf 1826911)) (node (lf 3457357) (lf 8191147077034557440008) (lf 3457357) (lf 3457357))) (node (node (lf 86321998758028) (lf 1080949679992782876) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953567408) (lf 112162400714828) (lf 12953567408) (lf 12953567408)) (node (lf 1117024664621465768) (lf 1103478675795738646) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 126452897726475) (lf 855765297221861396) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 810742502000967812) (lf 7822338313941447966760) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 927853687049044106) (lf 1080983764853276730) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007253) (lf 1103503965503078436) (lf 2007253) (lf 2007253)) (node (lf 918833285130780683) (lf 972868784883023904) (lf 918833285130780683) (lf 918833285130780683)))))))
set_option maxRecDepth 524288 in
private def p37407 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x348212fc7a504c1026604c826104be0d72130c6290fc2080406181a9034a06847578d991b7203cc3268e9d088644e212fc62901321f8432991a71b722a4c71e8a77154e097c13087df0fba08040408361232a0c447578e252336081435686af0c8a192434886f10ce602f406980d11bc2035c06d919f1aa634840aa80450876003c0538e9d080e0fb2329c6530be6179c1b0831b070246f61208eb2a2733a4c2508a9a81332a4c04c8e3c952702241384099952602643d291391d5e4656033865307020b648ca91bb887e03428cacde10c5a02140438d53030636e40b68784a273020404c80670f4a08048cd83610622389403081bf055e081435786490ce602f40698de101ae354c04291a701a236e421d84cd1d392a9620b840095271e941ae45578c521482136c60b22a502663d2809906b9075e07680f3154902661b191951d5e36643d286530402155c31485f30bce0d8418d8069041e09b471e91bb1b7203cc0f081d70706026474e808b227102661f587eb0131075e34286450c861a0c320866501e6020402f81d70066004c0de8e0700a6013c11d8d711aa6348406a81710121078602f812483af0d8c02f86830d0a190432286cd0c862a4c0ff832903c2381c0eb801295270d8c17a832883c307fc19481e11c0d02666dc83eb07120f9453e8e93152605342248919013203428ddc05f0c5217cc2ef808702ce006407680f71ae20c140ff81251c0e1a0c17e86410d9a0ca28cacd9900be1e9410086290be6177c2859195099a36e4043816704e2006401580ed01ee38f46b8812b060a1a0c0ff86411c0e1a8c0de91b985fa01040f151b7840a46d632886b2a32b142c3d286291d3a022c1388e3d14ea0cdc6dc891182ce00b43d4c43b08091e9631686290186031c06781a903423abc6dc8de10a1613348cf8e9d0802244420b81828ca718a44ce86530352465475746538ca60d7239fc76f0e7d194e32987a90f4a18a42f985df070246d40b38019005603dc0fd8d71060a381c17e8990a36b18b40c18181009a46d2329c7a9132a18a44ce88eb02c6194a8dac0e301a2029c22882e0a3671acc8d8c0bd0ca219da8d3c629234d08068d78de083f307e400d8200a35f0624314818b031a36e46cc91ad810e469a8d5c1bf040946a62908eaea34f03e40b351a5858e468e05e91a18d86244e3b5866e8c9b36e46f0919f233601fc3168629099a244c0aa818303021a5402680a70c9a101c37a83ed070e1084740519f82d205ac0b68d711aa6467602680a2a33718a421a843123333a4c2218e9ca32f032c1b051958a16266a8c9c0c306c14646034918f8382085a8c6c0652311462e03481c104311d463bc85bf0cab19543a8518980f2461e06180e7230b0e041ae51838c0a18ec887d10f0c3546062f785e704261592753c01d005e07da557c04b22452a9654b8db8953b038403c4a978c522a2604381668fcb11242904653829a36e22abd1810ca6155c32cc5f30bce0c6a329d18115122acc1a786050c761dc432c875f23063a9c53d8629154a1f9431685f10bbe06940968a9d02ce12c46dc8a97029a123c08a89168aaf3acc8c08a8915660d3c302863b0ee219643af91830eee194c39c8203062246141dd855f0aae2aba8c2cd991d4e3a4c24d8a9ca3071814255861a95132a2426385e70bbe188a544c629154a2aa42828a891d5d460653d87e504e20d8471e81a1066e36e28bfc5b9019e0d728bec4bf22a12a260d48a8906c107360e581cd0bf545ee262915e8caf195c3b4517985b60e02544c34f155213fc5448ab30c0a45d43b886590ebe12fc30d51778c0e186a8bac6050c7945c60898ab18c0245c2544d16d09562a740d4834f09fe2a2428f860d018a18f43bb86530e221ce430985fd0c422ac4557915b0ae60b841c04ab18c1a0f048b985d90aa216845584a8994f60cec54451738c1e0f04251517185d60c128b7c1a906b945b6309915ea2d74594294461f8bfa187a8b4c6050c3507160e28030a2cf149c8b2c7050ede1c928b1c115030145862768634a2bf17f431147078eca1c1a8aec30500a607ea8adc5fd0ade184431047178ee61c5a30fc56f0c3d456625191578e061c363b9870ca2ab0b74068409989f602640c151538c7216f43b887730e95454630d852708cf1d8c3b2872688bb11740628466a29f12bc8a6c46b08fd3d967b28287217509be04481c304dd0ff61c983fc8887022c22183930809452e3008302a2930b248a3c6ab228b1dac36151438892069c28c46d58ed61b528a0c06b078d44fe3a38688a27b03240668030838b07140e385faa27701ac22183c6a27311142025137889a0342312c6110c4944d62c786348c4f17f43135133887e1192898c06501ce091403c512f80ca092403c512d821a07b401843fd8116110c1fe512b887e1194061851ca25334442668d18a23b022c1c6911ca24f10f428dc06b07160f2228bc51b019e145a892c43d08c9448e032912181d201e288fc065087a0f2288ec41108760ff288dc43d078d446627d8634a22f1d84397c76f0e5d44562c7911389e618d2888c5f90bd6067c0d08318a21f1d7c886c7730ee1442e23a84770061166e2cc859b01794426280846f099d44062599100a20f12dc25f8c32a20b12dc25f8b96a207440c19389cb096a271a881cb67096a2daa880c3c107b1) (ReplayFast.packedGroup 6 0x35dc6c980df06ee10e4003522986ee374a913c3771bb548961c0862b0ba64884911c3771bbd48864fd859713f9487e027921d80d201e290dc687242f1d7433952118702021437a81c1009e01a411082192426485c2af80790c52484402f823519e233b46868cfd1a320ddc21b84a1179a30c40a691caa43344fc0925217844201e490ac2351a39484e9048dc91b4a389c6c08e510566017c0798439024a1a1c3248673017a036c03c8d00859719dc16586518ca21b2a908c23519d5483e11e8db6a41b48346d9819b1ae548360c981971b25001e1568629058e4694361800700be018c3208d7d1b161ae422182652417160c6c7520980fe02046d140ad815a4612903c05f05fa0ca409286cd23c31dac34140ad8c56021437a829f00d200040618189035206940d0920701020acc90480ad0442471c8f052099bd635e46cf8dbd1c02037c21c91391ab302140b4816b014601346ac40ad8002021437a9207056602040d081a503520624061862b053e18a40568dc91b4a360472884391226340402280a7082e392c2c184cd144e090c72a513980be44e2489c05f0072036c3eac073017a244c32d40ad8002021437a9207037a06840d281a90312033c315829f04f202b41c087d4815b021431480ad01be19145528dd68fab0acc04086290faa36746bb8ddb01e6017c21c8645017a375c33984430c92374c34391e5894204aa3eac2b30102479436186410cde1ae413283770faa169405e51e585664792903c1a1034a06a40c48e271b4635f471b8dc5055a01fc902c0f300be10e406f9203817a4806339864923ff1a1c09251fd8e8e1a52322c2b3010218a42198583154e099435d86450ce202f406f8d9d099a376a8f0c22f046634028d7c0c3230937ce6f98cf507a637da32cc9a30b42268204cc38106b500063158099000202148f082010cb20a7c37ac1c904e9196610080690002021404c86290cb21bd41ad8361059e033c0d481a1042e3abc6dc802f080a3a7426689c88ea31d4431d46f58cb208046f091af23c2381c1888d9900be1bd409286830c82196c8fe823f1a4200e406d8072a3fb026413b800123c2381c1458e3d037a080432c83111b32017c6f091af0dea049434186410d4647f434286450c86020404291fb23fe00e48918d20a3ff18a4009838308063a741c383b51d0147f6019804d03c60bf46b851fb837a020421084171d023a740218387002547e61b181ae8deb03b407987df1b7119668f0820100d2381c00086f5044208cc8e38d20840347847038e25044a080432c51f1a28e0b1a32cd1e11c0e38940dd80610002021437a809923e239641458e3d01020abc32c91f9040a1abc3ae91bf0ce6034421680bca3f30264000828b1c7a0abc040806103523abc8cd91f7817a19cc8f9c6490d5e46aa32cc099000247c472c8de10dea036c6908065008a47cc0d2865906b647d61678078a3e70d741679122a3e347847038e250376000404280990c560aec14f827500561f7c6dc807f23e647c406f8de0a3e70004042827500421bd4216919b01a206a475751f1855201848dbd1b7017947be11491aaa3c347840c4800101320a3c71e8081052a396415381a91d5e466c0d28d9900be378406f80bd0ce6192434381a11b7247b607981248c9b193435551eb832604928f4c03700e5479e11d8078a3cb0ddc16351e38ed61aaa8f0c00101320a548c240019aa6378406b807d000206a40d281a11d5e36646dc816d01e6017c8d781250d061a1432086450d321a440d8850502a9000604c8de11aa609dc1ae8363000205a40b691c31b71000606b91af00fa06bc34c869b0c821914341866701220004001803d006a04946b88d21026636628efc76d0d21477631591db85420a948ecc0890fc1475e15287e1838609d237ac09901860d74169838083af1db4338409981322a4c71e80811bc246bc0eb80c3018e06a40d281a11d5e36646dc919b233e03cc3f080d701b6354c6908045014e101c20b84211d3a3a04266838702aa0fb434a87470de91f86079805f010218a43f080bd04b2096c0a98bfd0d1e141432091d58d3206c23f0c0f300be1f828e5c081054e0ddc8e2c0df2399075e6f081d7238a46128dbd1b70ced075e5498e3d06c2075c1888e25055e06fc0308de1235e472c069835d06c60e040d780e70d323484320822d0d5608128e5ca931c7a02643c5836103ae0c4471282af00c237848d791bf0102472c8e8478b8c5a021404381830f3609743c551d380c208a41bb8205035e1aac3b58698a3a30d740688363239f10b48e6c1af017a244c34c51cb83ae378431680d701b6354c6908085008a469c05191c9826606020ebc3611bc246bc8df85f30bce366402f831b06ba0d8c1c081d7024a1a0c3208699238a06bc06980d701b6354c690823f238f011403c51c582d2470c6dc919f02da038c6a951c38c5247060438162a33f467c0b680851aa546fe2f985e700ce01a418d9196a32b190432d8072a27303cc05e87e18cde19c433986410c8a192434c86910d0e06c40aa8501024d1f7e0d08a968fbb08143d2c6890e8e1ac233ec12500e6194e341864d8ed6196a12fc76d0cf9026604c822104be07e47038233045e34847598e5901ce09862e882e084bf097c04c82210be6179c2ef8303060a014c0fd81c11c4a0d8418d822d0266)) (q (ReplayFast.packedGroup 6 0x17cc2f3835d034a0c6c1ae81a91b6606946b98189018e367411c823f22fe1bd46cf8ced0002368c90484390566244a535d1f325be369c1a991f325be369c53582cf25ca0b442f985e7234e4b9e1098316a34f16c462d8db894d74b7c2f985e7234e29aa972c35316e14b7e4d1837d0be6179c18c92df16e14b8e1208e6aa5bf0cec8f9ca7d05a20b3c5eb91f325c54b4e2b28569089616d28f9cc1506b60d7406781a50b6a0004972859d04263042606c5f30bce0cfc96f92d3181a268c96a81a106ba0c6c16d8213182a30442d887a2981b09dc54992df067e214c4288da3181a368415781bf04d647cc35e4c0d8bbe17cc11c8d9f0606303457052e58be6179c18d8b5ca5a74b7c19f92e504ee215497182711b4617cc2f38b5d25a608e418b52e38bbe17cc2f38b5d062e08e412083030c422b841918c16a5bf0cfc96f92e525c530360ef8c0ca5cb268c2f985e706322d72971c33f25be369c6d2837b25c30dac5eb52dfa48e17cc2f3838106b60d748bf81a506354b760d0918499af167466b52db8c1a142431e52d99cc610cc73652d7810e09c296ac1a106c14b4e2f985e71b3e09e46d29187234f0c5c8c4c2411b6d461e1be8b70950f09e46cf49a3833e469a3d3c0870c521e9a4c9c0870c5200d401b8d3d1ac21e9e07b817902c91e8e2ce80008ee317142da46598ee61dc48ba414f95260aec31485f30bde179c04c8a870002001c1569189132a26744d187a70f4619642cb85a50aca15b42219187029e4b440d091a70636264a0a7c14f250a468a968cda30b0636ba8c3c9950bbe17cc8c3923506060cf44c8518985762a1c0038099237e08a411782351bca33e40249188950f0aec5439184a58f08a470d524b84523682911d12919d92a1e15d80cf034a06a42dc8381248a15749118629150e2a142858eaa81330aec04c92c7057617cc2f3924b06354b3e2f785e70b7216d42b88568a59b110406852cb854e0aa470452c985fa078a963c2bb258b491c1c0917f86b6084c8bf5295886a10c494a52c384623792960c0e124b94afe07b87dea33b030c063919c9a474afc9608d2302d6349a960c17302da355295fcd571b3a05c469552bd81be34aa95dc5b10b7216ec21682caa573375c0c68d8ea5074a0c6b9818b1aed4ade0c48dc5031606346d191a71af94ad609280f301de35522d4c0610cea1ac405e85a90419075e13280bd03ae1aea950c76b0d714a0695092811a694ace21b8433085a01949438d49008a2a72958c6291c66110c71752af80c20ab48fb52ad8c5210049438407255700d404952a980c246ac105854f1c5d4a9e3ae86aea54b04946be52a3844608ac67a52a1850e09f46f3529f8d3a4a763ae865ea53718a468884431a1947a6030822b23d1490603d807f0102368470481a124814a662c18e1aa52f18a42198437252b386c2218e16a527017c095c0bd243604aa945c0ed01e64a2a948c6290942148470f528f8b2e0b32946c54f1d1d4a2e3ef8da0a513033c1b052878c52022c2218401082e3512942c0df01ba33c262dcc590b3a316a941c18d03263672940c2791a5d2f165e2859d177d49fe70d854f1d0549f63b68666a347468c164527b8c5236846d7854f088636aa93cc0df1b8149de886872ca4eb0cdc5fe527381ca49c602780a2a4df472492e526d810201840df924d04ca1ab4935c76d0d7549a621e80d0a42f485c357526780c24932932c4490aad498e0c5816d017a024c930c66f0ed6199292fc0d9050e0b2292ec085008a028a92dc5971821472631691c8a4b318b4022804703092a9621d8aa4a4af10cc21b8e828c93192492ac6730179494e03080631c2d49462228520a49f06e413a524d837e081a923d247249706948c24aa5810a18a45525219a4321ac2924c6b101e64862923c007248b17cc2f3831b0131490e1c484a10785490654b923f805609d291ec629086610dc91dce4b08863922913c583071213341f951a7810e469a322c03501aa1f52056c4431d15001e00391dd1526000432280ad1a69481602f9202a35f03b407987df1b4502b671380d900fa0ab41c08dc506b60d741888189035206846be8e37015a368a322c001000e47743168081056646bc1c0835b06ba0c440c481a90342060c902827d244e10e406c827d0c8a35dc6b983772475489e6ed8db3244e48ee0b6890a8c8b017c1598081017a19cc3248687024a19140798db28c8b017c31481250252003407984a10c8a48e66d584431b5d48166958d251a9a4814693464180be037411a80bd0cde19cc32086490cb61a1c91bc0730006049291ac049225d0b2e16580bca467024416392318cce48be3b686c4a35f000400391af1a7148b60799202a43f022c908c43b01a146be1598081070237241ad835d01ae0c440c481a9034236047288da5015b10e40b69138800f02b402780850dea00048d79185031206a40d281a12422001c11d823d1b2e3aac21c920900be487c6e48da51c4e340407982b301b6480a912d21b0179487e02f9209010a0ab490f922b04ee028c71d81692395487e02f8d9d19e203cc06e9202a4271d743434c5b98be168462d4007a422021437a92090382013c034821924260ab490f92250abe07ec13b800700be48b46ed8e8b086e48aa916c43900be0ab4904922b19e203741b891a4a457037c1bb91a4800f) (q (ReplayFast.packedGroup 6 0x2da499782db0b6a378299fc1a103460624063805d0c52264c6e58e6701b601cc32d865f0ed61d74341869d024a04a4076850926994cf60d0822126a24cfc99e8e6aa67f4cfc061822126a20b941139345134606842f985e704060c7c0a392f103460624067805d26864cb43a3935726aa068c9ac934f1d5e171c75553599bbe171c6f053578c520d4c5aa53558442068c061935105ca18dc2e88eaaa6a7375c2218dd2a69f1a7c3448189018e01743148125025203b4280934d82ca05a40d85343a6a64c1c71b934f1c754cfe061822126a20b94113934503464cfc9a1934d26a7380470286370b8e381a9a8c221044e4d140d180cf06c64cfc9a1934d1bce380496b82d50b6a18dc703534d83464c1c71b8e3b269a4d3e2e3934aa69b4c1c06785b5269718dc71e53498e8e1b6a9a3cdc5260e36f29a2c0c301b603546de8ddf1a560a541305343828e4bc40d18189019e017499687470d121a7c9978ddb2683377c31b93131bc14cbe0c480c700ba18a4997533f828e4bc40d181a10312033c063805d0c52372c6f780db260e38a499687470d121a7c997c125035e03b4997533d81864cee2e882e4a5bb268c6bb81a11b060dbc0d18d932662062405e866f0ed61b0c16685bb25b94ce66068d98a66f0d8c13b82dea66b020403e8d7d26674c5c69253318c5210c421a8d8f0886362a997c16902c94cb615781bf010219d435880bd041a15342d185b923363aba995c0f32653064c0408339264f054c992d1ed2647484c3495321a2fe2f5a98fc71f0d814c762e385b0a63737ac8ec8e26a6334c646dc530783864c1a98cc3391c791b760ca807f0db94c5e042828b04e14c5621692971c4a4c4e2e385b48dbb0d540a986dd0e3e1a5a930d26101794c4633880bca61f036c6e0530d81e203bc6d089a31af54ad631492b5024a021c0768164a617389c19c8e40a613022437a530781120a241395305a53e06ba969c5ef0bce4b4a981c33902a54c0606182dea5ff4a7433444d188de140426852fd83420d7297dc33b15c1058e043862d0c520b7c06180e302c64be654b80f7030d461e043862d0c520064029804f230d4bc618187eb257f01b44d185f30bce04ec95f8318a5cb017406d818d035e04946aad2130d3923a63a386be8fd74bc46d288e91aaa1fac6ce92f919da04e4099924b070235cc1bb8db725ca30e297cc7eb25e208d46d252f191d235543f5822125e24bd6032804701ce01e2978c3030fd608843148ced00ba4bc41b192f5237e3674119822d01b6367c6d08db703820c4410c8d732506157c6d5814325f236cc250812919321a0c3b586990a0a06d297cc62925ef14c428b52f586fa4bc2979c5f30bce0c5a978c7eb044203ac595cb2b05c94bbe04892ed8d821c7c33652eb9b3e4ba6071829505bd4b960348db10932126c6d98dab089245d62af83cc965717446db48e982061fac3168b2b06420c948ba818111d20e04630896d098a041461548e98c5a040c3f58b2b064a45d40c082fd1b3e18a447484c70a2e36cc4c78d23130614144c2498f810a4b92474c62d030223a44c78d2325cb038c14a9270a2eb040c31685df0bce17c42478623192204140c0898e9657040c2f985df060a18b42f892e516922cac2478db1097a2c4a595c7eb25ca2d241938af30c522cac97484ab0c0a0df41a7910f22e94ba62858b20a5cb18a459585df0bce188c2638b210a2e142c6d952e18d82004c96fc71f0c9d4b764d180cf034616d46c991f38c6e36628d3c019008a461e0c3816486070c0c8bf8aa7228b0d3c1be4c0d8b9216d2416c5930ad9195e32b870a86072d74606882d0fd608842ef85f3067a2b2c1818305257e463c6d0822d19da0d8409c8133035236c46b98db309322e72606cc0d230d1c663b78718981b1fac1b1835b0bbe18a42f38327178e2ea431184c7173a145c2858e668ec71d943b14a9f8cee02f250fcda71346360a3f5c09913ce1fac1a78353153d1fae04c87eb0eea1dbc38c86290132289c50f846f0a161342517c7150e561dea382c76f0e091fae3148a27145e29043f59174945f177c2f38623098e287c96d8a2e953f0df44fd47eb8a16287a04cc629181a1e8c04c87eb153e268c8a28e411b06017c6e5818d234e033c0d18e6723e638a413a86f5005e383c20282a91cc6020c218922aa3e7037c04082a723e639b42da85b90b7615348d1926d086a383c2b08e5ea3e710e48f951a7934645146c18dcb031a017c72087eb0c5a18a40b381630056007c01680f7030e09d471491a71cda47cc2168433241f101473151f3854e020491551a788820394068518984ea38a28a2c9a3231245142f985e7063146262f985e7063245fe1b192e516b945161bd8aa6956f1ae48a282c6951b29f41a98a8c953f02643d18c0d156e2a7c6d04ab79b4e1fac37a8ab714fa0d4c1bd8a8c956f18ac907829e954f4b945eb4a9f8f460264101837b153d1fae3158089010a0a843f54a9f8f46369404c8da725c202646d385f30bce0c5c9724a6b80c246ac102924f1b4502663d192dd013236923d1cc0d0be6179c5358a9f13464b540d0835d06360b3c16d8213156e16c43d18ab4953f3034535862922fe0d6c1b082cf03522a9c6d9850b153d45fe6068a6b22fe0b3c16d8a93156e368c8c48da1055e49b42a6859d0b6208028bfcc0d14d6) (ReplayFast.packedGroup 6 0x8ac154867c8b4701740c491ed0d121d1c35886830ed6196c33291f301b6033c2d192eb0cfa01cc15b800500724894993c2090a9a16e2975c0db01860174110822705be0b9413b932725d60adc91285c71c764c1c702532780fe031c0dc800504ea34d4987c16d01214bae03f81890d62033c106854d0b7216a4912ce3d260e381a2d1c05d031247b434487470d7e1ac433a807f01b6033c06181bf055e02f433e820d0442153416f85b904ee0994131932d0b460ce40d48e6ca3e7036c0c480c300ba47cc03f91ed0d061a243b587470cb619d435886bf23fe088411582271be64c5c16f82e525d209dc6f38e05037e0abc2e38265017a08342d18e069be70624067931b037e0abc05e820d247a15342dc8e5886a30d8c12d862d03060d448f9807f0c5a096c0c1805d031247cc8f686830ed6196c34487470d6247fc113822b04421a1c3ae869301e605a46f9815502a61334912931b1ca2095c0d4930aa44b4c5c9748e011bce06a49958deea3ff036c0c480cf00ba19f403982a9055e0adc00280392636082498b854d0b7238f28f9c0db04b606248f9867d05520abc6d293171b4547ce12d82210456089c8ff4df382d2036c12d818900ba18a46f987470d121a7c8f68129036236bc29184430a2e36ac2508db29be718b412d818302d2036c091818900ba19848f98073044208ac11391ff1be603cc99351ffa5d636928f9c6b10c5a096c0c18aa5007200146fd91ff044208ac8f951ff81b60624067805d0cfa082415a82b70a9a398c2dc82009be718b412d818300ba01b403982210456089c6f98dfb23e74ba47254df3819e031c31484430802106c6f980a125d209c4922930a86a318b412d818302d2036c091818900ba368403f80f323da1a2434387470eba19d4349815302aa0d445528e1a86a301fc0c485f30bce133470f81a9063e383c8bf835107d202f212dc189019e031c31485f30bce268c0d081a3266a47cc12d831f261e383c70f8dc126d64da470492d704ea09dc015802f02ca10140b48e1b010647fc1b793571c1a4d3c98b87471a6619ac04851ffa6d64c3c0d792e50d3e4c343a38d5b0cd61e9c0488d3284b7033c984937513264d6412d4993810201f404186e59a6a199e5528e3284b74c248f981a10312017412d8e291b8a036c37280bd0ce6199c3ae800323fd1b9698480cf05720aac71e8c0d1c4d199e8f993091b8a036c0d08e2926ea062406180c700ba18a433786730ed61d74332865b0d321a1c0398125265e0884076836306de0594713816905be4dec13b809084b7199c8f981a10312017412d800313260494158922484b7199c9ba91f30342062406780cb018e0174314825b02ca00ac01680ed080a049434186890ed61d1c32d86750dca01cc05e822105620acc10c8e631cda15342b092431cbd199e03680db250a03549b18dc884b701b412d934d0342096c9be816926ea47cc0c4805d017a19bc339937b0ed61d7433386990d0e09f409493791b914df615882a71c81096e0b4937503420624067805d04b64d8c9bd80bd05620acc6068e6ca6f747cc0c4805d0cde19cc3b5875d0d321a1c092812901de4ddc9bcc50903614dde69587a71aad4d8e0a392f1019e036c6958aa526c6375a12dc169028e4bc40d0818900ba0354333827704b602f4337876b0cb601cc110837d02c5199e06a937523e606840c480cf0196017404886690cce1d743b686870ce204a405e84a105620acc72f8e6d0ac20f329bad30923e6068c0d0818900ba399c6ed8e3701b602041589375017a19bc339876b0eba1a64343836d265d4dd60d180cf018e18a49b893739d2e110c2028e8b071a0f4c73d5371819e10bc2198e8b1d5e4dbe2b085b8a6db160c74b5369a66a4a548f981a11c1e4c3c0a392f10312033c02e8081056202f4339875d0dc64da470d85831c4a16e42a692431c2e156c711536b806a00dc69987a71ab54da699a80cf018e18a422184051c2e0e341e98e12a52b18a494a5359887210d48cd93590b714d9e99e8e6aa6cb0ae471e53638b064d866068de0a6bf0dbc166535d819e031c03686291bf6110c202838d1be54d6e06780cb043e16e40e08e06a6b3158499e8e8ea3e7268c0d18d930342360c99a8d7b23e64d5699e8d96a67f0d8c172533d819e15742dc5335834606844d18189019e017499e8d771b06364c06d82b526624cfc99a80bd0ce61d743579351044e35e49838d7d037e08342a685b923e54d4606391ab040a493c6be533f9346068499e8d83056a35dc06d85f30bce080c18f805d06fe3604115836f10424b7299ec06d267a4cfc9a6c0db250a372299fd33d134606842f985e704060c7c0a392f103460624067805d267e08ac1138e411ca2372498d932d0e8e1a2434f934f26ae4cba99fc189267e0ad433e5341818e46ac102924f1b8919f602e92370e3e1acc102800d000a19f299ec1a30312031c02e933d267e0ad49a69341246e1c7c35991ab040a493c71b523780ba198c3459236a69b4cf499f82b50312017406d80d51a561e9c98b8d571b8a03bc9a2d21923554d0699e933f056a0624067805d26821d1c33a86b1040a082c005854d017a16e49a1c43923354d0699e933f26864d3c9a05217a42e082a9a0c0cf26814d0e34f8689267a4cfc4d181a10be6179c101831f019e18a44e493570c6e)))) (q (q (ReplayFast.packedGroup 6 0x368495692d1088610146d59383871a4dfe1e98da8a55b096c0c480cf0196031c02e8275262e4c1c01781b91a4e367c03e8227236615342a783c91b554a5e21c93510312017403f80bd0cde1dac32d806f252e370493d9346a52f10e49a8818900ba01fc05e806f0cde1dac3329331034a18dc03f80c71c5209c498b8277252e34f26a0c6371c5101be21c93510312017403f80bd0ce61d74357866f0ed6199499881a5019e031c314937f088610042028407071a2a949c18d4100de35140b692ac9a8301fc7098d33007605b4049406f80fe01742a7924d00de0f4c9318d40a707374c9c0c3d31b9d4dfe314863726fe398a999c6292666372a9bdc58317f94d4699881a52672096c31480db01ba03546ce8dcb1bb637846e48d2b262e2a946e293339bae0ce42c184cd17f94cc699c82bd04b60624063805d1ae635ec6c9807f26a24cc49bd8d7d04ea00bc0e18d79044e4e046cc82b7270646cc06e80d5266636029c1c0cf019615342a783c91b154e0615e825b1ae64ce46c980c7019e4dec6be82751af6070c6bc822726624d4403f818900ba16e42da854d270a46cc1549382a36746cc103537b857a4ce46c993311af64d4412d8d7300fe0624067805d055e4dec6cc85b90b6a15349c082070d661c7c33b80bd270b03749c1c5c91b014e061158d812626365a9bdc2bd2672364c12d8d730c524dec6c7937f899a49d62c19274a6f7033c0638629088610146c59379871a0f4c6c35339857a096c2f985e70352069c18f8d831ae635ec99c822b044e36046bc8d97260e35f419c93131b324de42d08b5ca6f30af40d38d7b267208ac6c08d972626096c6b981a91b06089c6bc93071afa0ce49a8807f056a35dc06d818900ba4de46cc86290bde179c1358c110d7615b43b684430ce2363c21980bca6f3069c15e8d7b267208ac6c08d972626366412d8d730352360c1138d79260e35f419c93790b2e17446095313819e4c4a9bcc6290bde179c6cc856d0b06110c6c75339857a069c0d48d831aee0db499c5351818e06e40df82751af94ce602e82bd034e06a46c1825b1ae635ec6bb80db00fe0ad40c480cf018e18a49a886b30d561abc38f876b0eba19dc36186d9017a0d5419c8d7d04ea09c40178277080a0b1c6c78d8108664ce29bac629086610dc9a9536984ee09c28a3c0cf0b7216d42a685bb228e082a9b1c5831c514d8615b805d01ba02f433786730ed61d7436186af059a081c2dd85950a9a316a9a7c2a9019e16e42da854d0b76081c8a3d1470599490613a8dc4857b0af412d92411b394d360d48dcaa4834904116934c8eb31dbc3ac85daa69b490415e80cf269a0aa415b93611b914d3602e818924924d0299ac0dd0cf94cb61a989c0a62b09dc13152958eba4a2e34391eca4830af46e051f38c522da26f9c50b1799168e31b8e0e8b33033c2da85c71c450af66f982bd0b32168c0d48e1f252a4a2c920825b1b42036c0c480cf00ba47b4972868902da1d1c6998675262e02f470482b3181a38926f9c599024649122d1c0db04b6062497585a323e636946cf93071b460abc116867c8b47062497580db00ba01fc07991ed25ca1a0c344816d0ed61d1c32d86750d6249ec2d18df2a4f7017411391ff807201ca2d1c0db0312168c6979307045a34d4157867c8b4708b48ff4599857a096c2cc8da701e64b940b492aa8b33062498a92eb057a036c063805d056a19f411082270b3209c493d80f323da4b94343816902da1d742d186d906fe0d5419c8d35131e379a93dc25b018636941308db68b334c540c480db056a19f411392eb024617cc2f3831f057a096c06786290bde16649788da51b3e4c1c6d185a305aa16d46dc92d10b06110c93d856d0b2e2f022ccc18901b60ad433e8227019e0174314807f01e647b497286890d0e1d1c3ae85a30cea1b641bf82d5017a0d542da8339029a48945d4859917554c56091825b03560af406d818900ba368470780f323da4c5497286871a6605a40b5875d1ab61b648ce932d1c120ac4997c33906a94cb613b805d262e0a3c7068de5055608c401c82c700e64c9e94e86c6a62b096c6d0807f057a036c0c480c702da06bc97b869f06721d1c704866b04e209dc01a8090a5ef03cc03f8b2b02a5462606381b9037e4622955c12304b606ac31492ab1cba0f5c97b8e64a557096c6d380f300fe048c0d580db0312033c061805d262a049c341876b0cca1a6499381b10a46117c2038421255634f2993c0c3018e05ac0b68d611a7a013421080a4a62b033c06586290a2e14c4732849b1cbe4c3e1c583c6965718a4348876d0d360d460d885230a2d0af61b180db0246096c0c4805d06a2168c6d0807f23da1a0c344876b0e8e199432d8675165602f415e8de5259700e41198072857b036c06180c700ba0af40398033006a34cc4c780a31c1a0a3c96542bd84b6368403f836301b6030c11082bd1c1a263c16f8d3304ee4a5e01a930e9657033c31485f30bde179c94b92951c4a387c2dc81a9063e383c9ab836f22fe0fa47068e1b262a110c2b445a381b6096c0c480c325d6168c6d291f31b3e4c1c6d182af0cfa088459551f381b6096c0c480cf00ba089c0dd867d246e0adc38f8db90d664c9a2d1c18925d647cc06d805d00fe47b434186890ed61d1c32d86750d62168c69c8df3006a089c03952eb81b6) (ReplayFast.packedGroup 6 0x354c19c8de11b3205b497b49d7a55a05422ccd34d1bb5054603781510b3239044eb80068b3301bc0a88599247a39644ebd33d1ca9166e1588339001e00440ac83eb04d5166612d806f261248240a88e270562062402e80bd1caa19cc3ae868704b605446d2806f0312017499e8e590c6e39440d391ed1b010b0e31b8e5082a30b0c037933d02a2377a161c15100de001c6e5859900de4c24003815104b637846ce8dc506fe0ce45eb8583058516660378151000e0dac6e542c3819e031c3148dd7088610146e9838d27010b062218e96857b01bc9848e2904b6482406780c700ba18a401c81bd002609941c18583241d05461bb82bd00de033c2da800706fe054416093092672096c904818900ba18a43158599058636e471e9319258a2f3c5eb82a1046a46941f48aa51d390b0e12d806f261248240c4805d0585166612d806f261248240c4805d1cda0b0e2cf823523490b0606785b500de4c2416182c10b3239b4714922104f239ac11e8dee8b330b0416180cf0b6a01bc984825b0b322f5c4fd8aa72632084c62d459985820b0c06785b500de4c242cc89d70b2e38f413c8e07047a3aca2ccc2c10586033c2da825b00de4c24904818900ba4c6412e859b244219bc71d823d0ed6379c32d91fe82a301bc06782bd0b6a001c1bf930904b618a42cc8377188e2f6462f825d1c7a368c714863702a2053471b81a725ca35f22ccc06f2612033c15e85b5000e4ce41bf825b031201741bb920905962f6462f85a5263239b215ec25b00de4c2490481890196017431585bb0b320af400385d306fe4ce45468277053e0a840e0823d154a08642af8d59017a0b2c339836f0eba369c9458d2e9ab3495c749842f1d3934be73381a71b052a362dd825b00de4c24904818900ba18b46ac915d1a5e069c0468183242a09f454692ab1b052a361b792c5151a0b2c2d28db8a42b096c0d3806f2612368c7148d7d02da0dbc07992e49ab3017401c823100e6197c3ae86c705924d7c13c8e289a5f01bc984825b0312030c8ae81a7242a35e46f78d9f1a5e35646f3833925ed485603780cb0be6179c0e0823d23430c6410b515d9c0208f48ae4e8f8cde02f215ec06f267a01b490a82bd26a609f4037933d019e16e42b085bb04b64c24904818900ba3a3c8d08d51085e2a9474d5355954a398a9a9c06f267a4c2471d42bd80de4cf49848e3b0c5601bc984935505422a9406785b90ac216642dd825b2412062402e82a7057a06a49a9935906de36ac6d7842f05950af603780cf0b72158499e825b261248240c4805d057a3a2c74b842f23454d66153862b00de4cf4984935505422a942dd825b2412062402e862906fe4d4c1b7833905962f3c5eb83e91d354d56037933d2612096c0a7837f26a636dc9628e3aa6a74d9c03752c586de0ce4538459980de033c9ac85bb04b601bc9849209031201749628007267208d42cc515d8bbe17cc0e0915d03f14b1612d806f261248240c4805d267a0af4962859926734df41558e28a58b01bc06785b90ac2069499e82bd26124b141c09339054e35f471784a106ee27c299cc25b00de4c2490481890c824d528d0d3091c760a9c2ccc0bd0cde1dac361837705990af6036921480df033c03785b5057a171471142bd80de4ce4063805d057a16646ed80db27124ab4728836f269e06e40df91a0a6274c4c75551a184ea38da2ccc599019e01bc2dc854d04b60624063805d0c524e248d08d9d01b648e49a98275005e06e420291b3010636ba9a9d2091b4606fc8d952398c5210c421a9238a3434e242cc80cf00de16e42a685b503120174314807f234249049b991b3086210d49a9537381ba17246e45241818e06e40df9240a32b465433751a181b601fc9c482bd0b32033c03785b50b76062402e92ad271a4dcc05e836f23420b329c6c0cf0b72031c218843527160dbc9a781b9037e09d4958538b9caa156c724538984564dca9c3cda5270b4c4c6db5373819e01bc2da92ad2663171472a52ad819e303215ec599019e01bc2dc854d2662069499c82bd0312017450f8dcb2312399c03f80db26a246cc11592aca6a318a421884351cc6110c72f459980de4cc40d28599056a0aa4956ce41252f4c4c735459980de4cc40d28e0f05561664706406fa6620694037919ba3360adc15c8e0ea337389415a8e6c80df4d4499881a52672096c0c480c700ba01bc7128db91bc239b4757919b00fe02f4337876b0cb64a5c71e8275038649ec703529784b636e403f818900ba466c05e86710eda1aec34880cf0186031c3148339037e098c13b919f02ae133474e8443080a3a4c1c685a387a63a02037d3512662069499c825b0c5201bc70f8e671b66168c71b8339252e10cc21b80ad815a3a5a94bc5a31c6e06fc12d8db300fe062406780c700ba18a405e86710eda1aec135858326e5168e12d8db300fe062406780cb018e01743148275005e06e40e184051c023a5c1138433236615342a783c91d1501be9a89331034a4a5c03792ad0b464e1c9c2822b044e4c6a9c3c1a50c6e46229c2c4390312017403f80bd0cde1dac36181a5236618dc0638e291c8209c413b859d05914d862668e4aa55b4cc40d2825b0c6e369a037d331034a4a5c1bf843904b60624040806f1b42369c6ce8da5037e08ac1b79360a52f10e49a8825b019e031c314929725e2)) (q (ReplayFast.packedGroup 6 0x6a415e825b00de4c2490481891ba62cac1f051fba61238bc9b7915ca33b467415882b31cbe4dbc736519da61238a4717936f1b0d0d460b78c5f034e06a415e825b00de4c249048189019e017431480bd0ce21db434886bb07c2110c9b78e8106a2054c00680f304d6482c6cc435198be05bc740866f0ed61a640d481890c520ce41a88dca9d0319cc3ae86871d010f866c58e2f1cbe03cc981416f82de275c1f08d69a6ea37821f0c06f26120af48ae80bb029605340b4815104b6482406780c3019601740b5816d07c210cc9438d691a923a0c4c7919d1bf609dc01c81bd04c61af43ae864700260f1e1c183c687c305b405d814b029a316c8cf8d5307d20f8413b829517c2099c70391fb0d7a1d74323515da56210cc71e416f98be06a4037930913ae05bc72acd87271105be62f81a713ae05340b482bd02a2096c03793092412062406180c700ba18a405e86710eda1a4435d86f11ad6359c221816f1bc24d346eb859b0b060fbc1338407011e09dc0548d2a9acf05a46e9816b02da359c6a2898f233a47fc6fb4d6b84b601bc98492090312017405e86730eba1a1c72a4c5f857a054412d806f261248240c4805d151a466462f81ab13ae000415980bd0ce61d743438d6b1b2f47b46c94d6b9ad601bc98482bd151a096c62f81ab13ae00041598151233248240c48629099a365c2218dd72272363a6cbc2bd04b601bc98492090312374c89c8d8a9ad7096c03793092412054415e9199031201745468c5f0356275c00082b3017a19c43b686bb0c5205a40a68d971ad63a2a6cbc14d02d2096c03793092412054415e9199031201745468c5f0356275c00082b3017a19cc3ae86870ce21db435d8629099a365c2218dd702d605b46b48d49131e4d748ce4d97829606246c5850b22b9317e0378151057a46649848a8d04b648240c4805d0c5206945ff8339056202f46cb86710eda1a4435d89d702a600341358c5f1d163abc221936c98bf0af462f5199819e18a460693431d164dc41604d9782d201bc98482bd151a06945ff82b10672096c904818900ba18a405e86710eda1aec4eb8d971d163abc6b5cddb088605ac0b68e971ad635342c1919d04ee099a6cbcbff18bf133431b8c5b8c5246625ffc6291cbe399c22184cd1cc52a3695884cd1c6d0af699e8c5b13ae01bc98486291b2e0af45fe8a8d035238a473693810b06398a546c6291b2e0af45fe922713ae0eec0a8825b0bde179c0d580010b42165c5fd8bff0ba2158a15ecd97244e316c0c482bd151a06a49a692f71b052a369138a8d13ae096c03793092412062402e936518be02f29b2d379057b489c4eb814b057a06a462f93649b2f4dfc9138c5b151a275c12d806f261248240c4805d271e365c05e938d0c5206ac9b380009b2f489c0a8825b00de4c249048189019e030c33786710ed61db434c869102aa03cc6bb81b10a4611942e88d96a71f4dfc9138c5b151a275c12d806f261248240c4805d26f202f462f938d83524e2671482b31cd9317e037930904b6033c0638629035600041598e37099a38cc202838d18bd4de662d81890c5219bc3b5869926f20d449a653798ce61d74343818900ba47b491380cf018e18a46c984cd1b1e4de4202522798b62a344eb825b00de4c24904818900ba048c0d28d2f1c5239b415980bd0ce21db43789381244e398a9c0cc5b019e031c314840507a60e3472e537f829a052415e81a913ae0af400081a500de4c24314936526cf0acc6be8e370942169c64c5365857a06940a8806f02d2316c546825b261248240c4805d017a19bc339876b0eba196c343936502da34948ae84a11a9a263c70092cb8466244a692c05d1a4a263c9658d78a6cb062402e859923ca35da15ec16918b62a344eb815104b601bc9849209031201747148e6d1b960acc0b5816d017a358469e8671131e46743b68def04ee190c35d82bca6bb09dc12d806f261248241318267037a381c2c1935ca6b338ac71e535384720c648c7533d93ae096c06780c70c524ab49c18404a633101c20053159b8a05ac6ae51ff837a4c528aec05d024d316e12d806f26124824546818900ba275c6c380bd0ce61d743438c5b22ba38f262dc9d718b64ab412d806f26124824546818900ba361c05e86710eda1aec19c91ff04c609dc98c51ff93ae316c956833904b601bc9849209151a062402e8d87017a19d43a386db0cde1dac32d83bb02a2030c06581b923fe4c246c385ef0bce08642b185d1267e0d5298cc9d718b64ab419c825b00de4c249048a8d031201746c380bd0cea1d1c36d866f0ed6196c0a880c3263247fe02e8221047209048ff8e04a6330b7c1b18354a55b01bc984825b25174bc492bd2d11b7148866a48d53099a48562c183f2a41f18dc74e4e8184b601bc9848da303120174740515d80de4c2412d8da30312017431b8e371d03069c72ad1ed1af938ae31b8e369b0f0ac49b24c5b80de4c2406780c70c5210042088aa5080e316c62fc3d31c55316e4eb8c5b07a618dc7404c5ba7020ac4546825b00de4c24904805d18b6069c6d98e7b18be353262dc2b1151a096c03793092412017462d8d871a4a35cc62fc03b24c5316e12d806f26124824546818900ba0ac405e86730eba1a1c8f6937e951b275c1dd806f2612096c0c48437086a35646dc8e3d00023abc5528e6d034e) (q (ReplayFast.packedGroup 6 0x65c03f8e131b9e18dc9a182b100ba02f4337876b0cca396404586290cce467e13e843b22bb4c648d74e1381aa18dc33344039bf601bc2018bf32421100e3248eab080639b415986291bf6110c9a1819700fe017405e86730eba46548cf82b3011601bc3148505223a10ec8ae8401080a008c0688e1308ae16842ce8ccca33f39b470b919f1c9146566e78dfa97e7022c3148bf288073aac6fd8649032e01fc19c86370805457621d915c8807100c06a8666880738940df82b10c52110c045934300ba02f4338876d0d76098c6e78e590b4609f41c68d530836100a6e7c629011601bc5f9c43b01d62a366e784048c9337ec7559343032e01fc03791951cda19249848a8d1c520d841ae91b706220d8c6be8dc501e612849729293029a169c5f946498c9237ec045862904ea00bc3d452ab8b2e167492d814d131139b60008e6c8c9318a46fd84431d564d0c0cb807f00ba38f470482b7236e192435782b7045a4aa2908caa51c89168e2d18e92a32b37ec75591b7232a4c249a551b7811601bc06980d5057a09d40109210a32b3aac1a7919b1bf64d0c0cb807f00ba02f4337876b0cca18dc8ca51af806a02528cac08b00fe18a471e827104ea09dc01781c30806381c2038417007202546a94dfb9d56133474e8dfb1c660acc9a1819700fe01748ca80bd233b036c6eb51959d56133474e8dfb1c660acc0cb806f00ba19cc3ae86870d5e483c8ce8e629bf73aac2668e9d2686065c03f91af232a37ea8d7c0dd01aa392c98b8d48a33f08ac9574dfb80ba022437a82751c36008401781b903860adc6fd8227236615341e4927ea33b0d848cf919d1c35467e02e822d235546560648eab099a3a749a1819700fe017437a82751c36070c15b8dfb017a089c01c9194a333022c2238629080a008c6a2cd450b693aae22091990b6a1714755519d862247b46b44e4581ba035469c4e1380ba1abc1e98e131c8a06fc1158206a333133403784410b6a171474d915d8c5245728aad1bf22a94576045840500463512740c4410b6a171474d4d25811209d40108d249bef35241508ddf84fa4b126a2c629011635142004d258c560224138827501a2070c6924dcf804603426b5c279029d359e0df822d236d351622c80d09a4b03941524be1811209d40178629088e101212dc4410bde179c04486f502a316d42dc85c50ad101be067825b02a2037406a806f1b4a349c5528c0d25592cae2e88e6a93af16d49b785c91c911bbe75784a11b31199e5528d5287c347fc74e43c79cce34f42669354857b38dc69a84cd0ccd05be2e48d391ca22a949b0406f82a2035406e80db00de4c243148dc91b8a34ac5528dd702de37842c182bd069e16642668071144e09046ef42bd82a2036c06a8d2b154a375c03793091b8a05bc6f085830c52372c15e8339070e2ff46e783e508422f8215ec15101b603546958aa51bae01bc9848dc502de37842c180dd1b9202c412d9209019617cc2f38dcb26660ce46ed81a71aee03cc15e93531b790af602e8039037a4b84135416f82a2036c06793730b690546037825b019e18a415e81511b56110c9b792ac82a305bc15e825b00de4c249048189019e017431483c70352069c8ce89d702a20f8422186ef1a4a1a443b68671017a2cac96c833917fa4bdc2d28de09a4b05540ab80f30672360a377c0cf00de0af40d4919d04b64c24904818900ba457474080bc82a3275c1e381a7035205bc15e825b00de4c249048189019e017431486ef02a234942218b2b25b203cc19c932502b134966e98d5902da4a1a0a8c1690dde275c067806f057a0f1c0d4919d034e05bc0a8825b261248240c480c300ba18a405e86710eda1a4435d86f1233e34942218d4501e6056419c92ab1b9535166c18d8f0b364852692ce5f0672359a377c9d7019e01bc15e83c7035246740d3930922ba35aa1e3c16f057a096c037930924120624067805d13ae0f1c8ce81a500020acc6be91af0dde4c940aa46ef80de4c241e389d7019e0af48ce8001056637140a892b1233205bc12d92090186031c02e8169262a05b469a898f009a379c05280390466101c039865b0ed61bbc2d383f0878f275c0378151057a46640b7825b261248240c4805d0c5202f4338876d0d221bc498181a500020f1c0aa800f01e6362c6be8443242a363a1e3c6291a8a110c0a8933d04b601bc98492090312017405e86710eda1bc40b78d251bae0f1c90a4d258c52110c0b4825b00de4c24904818900ba02f4338876d0de219bc3b5865b02de05440b68d25078e48546a4898f259637ea1e3c0cf01960f1a6a2c169057a054412d806f261248240c48dd31b1605b46a2898f259637da99ec16904b601bc9849209031237146be816d1a6a263c9658de6a60719c43b686f10d761a4490481890c524c0c0ab8155001e482c19c8e5f1cda110c90a8e62a607062406180c70c5205a4905919f2606397c6e5844302d605b47318d611a7a160c02683f1080e0292981c6290672359c5fe8443244f18dc9b6519f9bc239b48cf833904ee05640068262a4174d6471446798cf202f28ffc6371d2d47ee19c8583069a099a6b4cd93099a363a62fceaf099a316a1a8ce930c6e3a2a0b7c2bd00de0624067862918be06a40d3816f233a0d448fd83e108864dbc96c833916564bdc6b44b2b9b3210cc6c743e1834e) (ReplayFast.packedGroup 6 0x48ae85a7087e052a64ccc99017945768aa808f00de0d841889309000e01fc02e8d7d17e60acc6c780bd24ea32669c586708b4f01fc31480f3094232642d39292a2ab023c984800700fe01bc02e9155181a395405e86710eda1bc49bf915d236e359a8aec07f00ba023c9849155181a395405e8069000e01bc314915d27030ce442280eb01a14556047930900fe01748aa84411caa02f4338876d0de211040479309087e359a8aac08f2612001c03f806f00ba110472a80bd0ce21db4378915526ff38a47368bf324ea398a8aac07f00ba02f4338876d0d761a44003915d067245529b6c19526d94dee984800700de18a429093638c523a2c71b8eaf08860ce49bd8e969acf001c03f8eaf1c6e359c93a8e96a68f47b46c55275871248520a5c14b1c6d32de65b85091931493e93a8e62a2bb18dc8ae515582ae0564006938e8f7b06540cb8e66811f01bc04787bd223b493c000934308662fcc6ac92651d2d1ef6047806f237e001c314911d0f7a03ac5f98c0d01a2386c0008089117e160c70447bda23a01bc31487bd0a420f923dec08f000e44743de937f00011ef6037835d0c5216d48aa82db045a1ef288ed11d087e0f9288ec08f0882000403f911d26c610f470b521780ba4d1a88ec08f08820004064806f06ba001c0a3862d0c5244746e08bf31c360e2490b82b31c124c1c98b82711bca34cc0c182cf046605b447d511d8882023c88e8000a6ff01fc9b1c05d056e02f433786730ed61d7432d86af268f08b4039800504094ab602e822d040a46ac0dd9346a42f023c6e0806f0882000406280c9237e001c03f805d017a4744338816d0eda34cc3789317242a382288ec07f00ba0adc2a7822d1d0f485c05e43e5832e0f92160c2af2355023e04780eb000e01bc31482c1181a39b41a88e5f00d6110c595ce631177034445bc62901124d8c45f43519cda383c31485ef0bce0eec2a7856d116e22ec06842c1811e383c00386290bde179c21e84411cbe15b4736854f197e165c5958cc0811f01bc047842d05824ab41a88e77a4ca39c6314842d00de14746ac911d0a6239c41eb8e8686a318a4216806f0a3a0eec6ac911d1ced0b06314924f26863abc21b843305820d42927c42d1819023e8db808e8b370b54138408fa49e30349bf819500fe01749278c0d233602f4003862927020eec221808f0b360ce49138bfc8b3701ac03786371c6e03ac9c4408f832a01fc02e80bd0ce21db437886bb0d22001c314915d18b603ac19c81bf0b360fb4422815704c6101c047816904ee02a46a95381a336001c03786290bde179c2b683512722153c45b8cbf17f60ce431b85971c6e4e0466053918ce21db435d8691032a001c03f9390a49f11048cd924f087a0d42927c5ef0bce0eec2b6937f032a01fc02e80bd0ce61d7435780c9000e18a49c9854f17f60ce431b8e37249e08329c9c19500fe017405e86710eda1aec34880072723457419c81bf02ae4e3e1a68262a71b1b849c5c76d0de14e2604480d08803022c20043c9879215341065381811209c416b80d0a6ff387c31b8e24a6f334f498b8e28a6eb0c5c09853738d3206d28c2c06f23094db60a3818b2506372c9b3c31106c14d960719324a6c318a49aec08b08094d568df80d0982716ec2ce8c12a6a728f42d08a3ea67b28ec2cb8a3ca4b7304c2ce8c149827496c60953338b062d72992c06901a14c666e293171a554abe2f785e7255d4b2e34886bb259539de29883d507a639da98ac34f1c92374c1bf930386de2f5a956c5ef0bce16d42dc926525594b869708520a5ef01742a691b304564e2a970c449089a3a4a965c3390562065403f858304d6099c006834d02a54abe2da85b9255b171c2b44d97888a0f7c958806f0c5214741ea8d96800f46dc003522580de18a43f28e16a4230014039520d811219bc3b5865b00ba09d40e18de5007208c403951fb80ba153c11391b2a36f01bc8cfc629232b10fc290515d8cde1dac32d8e3d01121bd4712927b24493aae2dc855d1c7539ee115867c9c6b0eec217825b1c6537ee15582b51c191926314806f0c91365e2988e348c931134290414b9d5e0acc21b807f00de017405e86730eba1a1c0a58e1f06c20c446cb414b856610dc3244007800e052c6b3c62908863a2c1e9911d1cf5052e003814b01b6376a333ce1f1d5e17bc2f38e8b0ada100e2a78c1082973aac0038eaf1d2e10cc03f814700de01740a58e67080638dc15986671c3e0d84188920d245a35a2333ceab000e3abc2018e370566192603f805d1bb6062c6b3440380fe017404486f51c3e09d415b81b90386380411382050d661c7c33b80bd07cb062c6ed414b9d56001c757843300fe01740ca82b9017a19c43b686910d76052c9848e370b060ce48fd83c784d600340a9414b9d56001c757843300fe065402e82b9017a19c43b686bb1c3e052c71b8583067206fc135414b800e387c7558eaf086601fc0ca805d057202f40a58e5104560224037805d04ea34940dc843d2366153c745414b811219c43b686430cde1dac332800700fe017498b827104ea353413b81b9006a46bc04883e50296004a003ceab00de37ec32484030cce457406a83c717e6001a8aec6491d5637ec20186671cda0acc0459343032e01fc02e8629017a19bc3b58665232a001c720919f078d384e13e915c8ccf))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4069800700fe01bc02e8bf306c2375c6958085262e46fc0688dc5087a11046e9800124ea1bcc3ae86870d5e4ab46e0831123da35da008c00f01ba036c6e483e300de001c0088629011e2fcc4ef8e6d1cc6160c12d92e3144d277e0378007001e023c5f983e301a618a419c8bfd108a4c9421f9227000e0044047862904b646f44ef408f87c6001c00780d5002218a40478d3d1cda2a9492748419c1e39b431485ef0bce15b472f84598a9e32fa047c00707c60ce404743e3801e037406d8dc9001e035406d9318802301bc2208c0d001e03740088e410672001c31480d31c8a021442080d084b701c4007408f8c5217cc2f3831716a9003e0479185001e023c003862904b60f8c161845906722ff42d2837f1bc222de1b78bce88b3003c1f193430c524b647368e67088610dc73843e384b6003c216806f116e01a49b7919907c6397c2178e6287c710b42da806f2332001c31483391d022ff442283e301a211645ef48b7801e10b40378629116e4d444ebc5211ccd22de003808f0c934bcc1bd85a3a6ae47ca12dc00f011e001c037825b26860b0c1c38437086639dc05643f186de47ca056c62901590e1e2f985e71cda38f404486f506fe37841b7831723e50b0e91e8e5884b7003c047806f0152096c95884310c9238da12dc4351c6a365c71b40a9885a3492008cd251c4d003e007808f2309003e161808f000e01fc037805d0c524d1c12d9309267202f4338876d0d221aec37883870b46275c5fd8e6d1cbe110c73188b70b0648541f8800f0022101c0aa826502d209dc13e8d3d01ca02a25fdd38f26724d1c03f862906722ff4422815902ae0034078816904c609dc13e8279250e2fec31b858326c6499474149d78b460e1c9a3807f00ba0b0c047825b26124ce405e86710eda1bc4337876b0cca001c31489d71cda49d4731808b154a10ec7098d3c93af168c1c3934700fe0174161808f04b64c2499c80bd0ce21db437886bb0d22001c0378629067221140ac8157001e0034078816904c609dc13e827913ae2fec31b85211acd2fee6b88d531c0e014c90649d78c52001c19c884500fe031421f843b1ace488431b80a31ae2014c70345a3870e4d1c03f805d0586023c12d9309267202f4337876b0d86001c2d18e3c8b5f01a48ba45a39c524ce4314837b06d608d49478c44870f4d1c03f805d0586023c12d9309267202f4338876d0d761a441c385a3088216e42ae8e6a8b4701a4003807f00de18a419c884502b20034131827d088216e4068855d01ca35421c3d30908823aaa12dd3470586001c03f805d0c52096c8cd80bd0cde19c4339876b0eda1d7432d86910d761bc435785a30b5e275c72f8e0f1cda110c1158e63249a48542a68387224e39724ebc00704ae4e3c8cd934700fe18a419c8bfd02b20034131827d250e275c94c8e2493af4d1c03f800706720564001805d045601ca2d7c5a3011e01bc2d7915d270116be2d1825b0b5e38949128cc08b5f4d1c12d919b0b5e168c12d80071c7a46dc9bf45af8112275c16145a3a68e01fc02e825b233602f4339875d0d5e19c43b686bb0d220b0c1dd85af0b460ce47078e6d0456153c92645a38bce17bc2b6800700fe18a45fe884502b2055c5fd800d01e205a42d082631ae2168c13b827d00aa354c906c0e501452cae1398277234516be12d934700fe01748cd80bd058616bc9068e088b5f023c12d934700fe01748cd80bd0ce61d7435782c300de08ac2d78d2507764aa471e45af84b64d1c03f805d233602f4338876d0de20b0c064843f0b5e275e59582748b5f38f46a08d6684b74d1c047807f04b611044eb937d26da383c0df92f70b5e4e462e28e6aa6db01fc02e80bd0ce21db435d86910586001c3148339108a05640ab800d02d2098c13b827d04f24db4998c05d017a19cc3ae86af2661275e220808f00de275c9c0cd251c51275e9a384410586023c003807f00ba17cc2f382ab017a19bc3b586c313ae3824115937b0b760b3418b9356a6f711042da5347832a062c6e5425b84b6023c9be82c3000e01fc02e8629017a19c43b686910d764d1c7078339108a05640ab800d02d2098c13b827d04f24db669992731bc94d1e339875d0d5e0174998c22b2355096e1dd844104b61dc63b88e3a965706e459542c3811e0b0c99892468587023c99891b705854cc60478441266216d291dc33916a93526314923a998709c47144cc18c6e387a595c07f00ba02f4339875d0d5e08ac10249d780de3492161ce410586396245fce51094236020a5c62919861684660408f800e01bc31482bb011e01a4984814b085a2cac4eb8d491cda03ac06885a5117d35269a1800700de39dc9b14b2b885a0eec5f98c0d1ab1052e047806f26da023c98480690576001c0a3806f0c5a18a40a58b2b06ba0d841b18311268e275c000937b01d62fcc0688085117e060c2c187931bae05b46a4537b80de37146be80eb01e60344972808502da34d29a3c07f00ba169c8aa82b3017a19cc3ae8687087a4d1a595c14b011e4c2403482bb000e01bc9c789d716564dec9c09390965739b40758bf316554e063149380a723350471e538f887e11048aa915d26ff18dc9b1515d887a397a8aac441087a3a4a2d3c43d1c5d052e0479309000e01bc314915526fe3034000915d0b4e14840a5537fa2aa023c98480070882) (ReplayFast.packedGroup 6 0xd741b1930900d2017412d8d67018a10b404091d1017a0a3c6bb43c9801e023c037836106224c240038daf0b4e48246b9819d1b4a1904216842f26de36aa047c00f0be6179c0478151070f268c18d92d482a3036c0038d9c811f003c03785f30bce023c1b0815113460c6a0a8c0071b420aa415b8da5033a36e2047c08f01674614007408f801e001c037805d0be6179c1b0831b134636bc6d08083011e447405e408f8cde19cc3b5875d0cb61abc90b400f800e01bc314800f1b4e021c0b3802d0f52001c0078a1f1b4e18a4043806f02ce03b40598d9725e2020c0478e0f261238a41f185831cda0b240a8805d051e02f2164c42d085e4dbc72f408f800e003c50f808f02a306346e5408f8166003c72080071b4e18a4043806f02ce03dc6b08d9723d2196c3b5866f0552020c02e80bd085a10c44eb400f80de023c00782c90c52110c04583df000e01bc0a88c5b1b56059c0168405088a02b20a8c629011601bc4888150859301a42238d44801f18a4047800700de0b24928800e859302cc6fd8629011e110c1ef8007059235246d58e1701ba268c71a42c9811e18a4045806f122204ac0a8c00702a24e0c9b04151888a1bca095c6290886001c037844726c200b41c68a971b520f4c6d5408f800e4bc40a8808f2612169c4d18aa502a2023c98485a70c52021c037816701da02cc6cb89a31b0e01740958d8f1c66020414780bd085a4d0c161c5211d2d0a3e02e92008257054404793090b4e18a4043806f02ce03b401680b31b2e268c6c3812b00ba020c14780bd085a10c421991a8851f001c978930900ba19cc3ae8687051e160c952428f80d23a4c759855f0795023e09581510166466c45f89a3011e06640c78d76811f02cc0a8812b233622fc6cb89a3011e384c6a4408f82a2466c059812b117e021c4d18d970c5201bc0b3802b01da023c00392f10792095c14782c308660fa41c3428fa5ae09dc0418629010e01bc0b380ed238605a46cb89a300ba02f433786730ed61d74332865b0d0e330459582c926d602446998073051e4b0a164c08300ba02f4339875d0d5e19bc3b586c304ee001c978822b059216541054b2b80ba04946c043c98c52021c037816701da00b400f89a317f60f2245fc00700de36e42d38da51b5e36ac6d08083086622fc932800e917f08ac06e8089000e4bc402e80bd0ce61d743578e87040a16540dc8b2a82570544059800725e222fc98485a71346365c5528d87236e169c314808700de059c07689a30776356400392f100ba04ac04180bd0ce61d743438a271a4a160c37781269a4b01748f28e36944f289c6cc412b80ba38cc6c78e97010212840954bf39c96389c2c18e58917f001c45f800f087e374a45fc0b302a2466c6928629010e01bc0b380ed0056268c6cb808f0a4205448cd80b31a4a021c4d18d970c5201bc0b3802b01da023c1dd8d5900ba389405e86730eba1a1c6b881510166466c69289a31c4a18a4043806f02ce03b46cb83bb1ab22fcc45f4e258bce0eec2f7856d01063a746c78e9724fe12844544bf3845601745f9854f1d0d22fe7258d81117e020c949408f84ea023a692c3bb1ab2001c6dc8daf1b4234940c78d9c9a4b153c04180071b4a08ac06e805d1d0d0546003806f0c5211040a88d2500d24dbc6d580872386059c06880f71c49349605984411a4a021c03791c30c52059c00f80f700de38940684e359cf6362a712c62d1c4934966fd800700de18a46d78da10a42001c0378d251b46020c6d280dd001e36cc91c933082a31104037862d0c52054404391c302ce007c07b80d11c4b03940c34e139c3639ec6c74dd3800e01bc3148521001d365e06d80dd1b9135c66bd9291024d0546220800702a216e46a8c55d1b6d05461dd85ef0bce05421f1d37d2672389a059c00725e201bc314819d07c6369c736808702ce00b405985830f531ea473140b387c602ca1e4c05d1b3238f47128e93033206fc66086890e8e1ac41e44bfb8c52021c037816701da268c00392f100ba020c21985831afa049434487470cea02f406d8dc487c70f8c314806f0a4206741f1806f04b61bca5f9c629010e01bc0b380ed1346001c0078d990dde4a4c06d8de084b718b4314825a8b4f001c94543e3800e4bc40378d5126120f8c2d3915487c703340ce930917e6268c31480c900de059c01583e30be617bc2f383bb17f5359e6be92e51b892fce00392f100de36e45f992d09aa3001c21f80c925e201bc3148d5122aa359c0b3802b04ea169e2d3858317e610f47414d67887a36aa6a8c06f17e6001c007819d23360324978806f0c5235444d18167005603b413a808f01b64d646f085831bad354621680c9000e4bc46dc8da11b5e4b440419307262e09d46cf8d27037203548fd40ad8c6e02b2047c42d000e4bc402e808f010202f4339875d0d0e33042c181251b1d330602e81251b31023e21680c900ba023c04180bd24364a925fdc56304824682552c1991b32363c513c5831af9277e71e854f1c111bce0038db90c6e36ca1f1c5f30bce0c6410f425b810e470c0b3801f01ee03440718186833b110460640b3800e01bc3148da71c5200460438010811f001c03786291b5e38cc008d23f02cd003e0cc819d1b26268c6d9400780de003c0698011000e3914042924708824d52003c011001e035406d80b3015e)) (q (ReplayFast.packedGroup 6 0x39440b684cd12ad16663148e271a6a371471b816d06de13344b34405800e18a467e8d0119e2488c19c88b686a3387c12dc4cd0c9102ce070926e811f023c06380c3019e06240598da71b5e36840418061056a4e142018db9260e4c5c13882750866367c6938277003600fc12d80ad01ae367212dc00719da101c89182d108c102ce04780c7000e096c68280b31c52211413a40b384b60d44736808f1cc6001c68280b30776030c06585f30bce160c2cc831f0b364d343778045080a39aa377c62d1a7a060c0b6894a8b3718a45ff8ba88b33001c68280c3034e01bc33343c9803601e21a8c25b252e023a12dc08f018e001c2f985e7033a096c6888351063e0f2471982750dde3a6a1e4ce9d0bde179c19c8b5d0b2e16845af8b5b0ba215921a8c19d04b63a741e4808e84b706748cd80b3011e031c31685f30bde179c1a8831f04b64c1c98b8275030600bc2cd807f000e18a467c8d2119e233d46728061086600fc0b680d71296498c1f3894284b7023c2f985e706a20c7c0ce80b3019e030c06585ef04b6210402285989223160c99048bf80c24caa420c5f30bce0c7c316818310820ce445f858322fe0df45eb48bf9bc2354c45dc16d1271210669a8dc502da0cd449c459b8dde159488f4351833a02cc1dd808f018e069c32091c90b36006c022827506a1166e06780c3019617bc2f3859980f2092c2b283cc86a318a49ac83390b324d8c31b895706a237822ccc4cd18be376c6a6858302da2572147c62916ba2d541f38b4e816701fc0478189019e494c9578d59233602cc7318e0f1cda397c8c483890a9e0a3c6c180f30b36160c7149379260e37bc01f80130c861db433886e1017a490c06b85988b370a3c2f985e7063e383c06792af1cda397c2a785ef0ada2efa147ce0f019e4abc7368e5f0a9e179c2f7856d0c5a18a40918d2f1b96133442085831c524de498b816d03062602059c5e7011e033c95785ef0ada031c2f9859b011e033c95785e70bde15b431685f301660c7c45d828f262e060c00388bf19f2054471148bf922222fc0a8928c922318a45ad8ba7029a252245fc0071a1a3394678854f02da252245dc5e70bde15b40038d2102a23aca059c5e7011e033c95785ef0ada17cc0d3864102a20c5c1be85a3099a02cc70f459b9d3a49fc1e4831f16b62efc19c83530b2e38cc5b7859b17810f260d391fe851f0a3c19c933284b7001c67e833904b5023e047808904ea008400383c919da039c068819d1b72369c31b843f1b650f26047808904ea001c1e48d05108b1bbc73543c9811e022413a802107c20f223f2c5a117891bbe073802100361012161c5ef0bce0b0a1f0c0eb24d10f26047808904ea0084379819d07c2023c0448275004206743f285e70bde15b40a883c90be60c7c2f385ef0ada388c31480b3174e2e5494686ef1d2502ce2668eaf251a02ca3f2c6f30c811ea649c835312751bce07591ba8793023c04483c904e919060038d210b4f18dc68c43c9805600842f985e726e902b69308094811f17cc2f3808f063e067420183c9015a169c7318e6d0b061902333c0071a0a0eec035862917fe01e4023804524b2348c4c14641877618a45d487e517fd169e31485a71d3a18dc3f28e968b4f17cc2f3831f07760ce43148b5516ba13342c192e11d5d02b61e4819d0be6179c047831f0bde15b40568e631c1e397c736854f0b062efa056c5e7033a17bc2b683c9080617cc047831f067202b474e927f16b502b61e4819d0806023c8cf80ac880b092c03c425b800e4ccc69040ad84b602b21e4c19d080617cc2f3808f063e18a47148e3d051e1f9471542c380f2092c2b2428f8bde179c717856d13be02ce19a8b5a815b17cc2f3831f000e18a468292232475023e047819d08060a3c1619265077602cc0738067015a398c5ff88bb1cd902b693283bb08060f24056833901ce019c2c1885501a10f2619c92650776039c033862918be2114068435182da354a161c5e70bde15b405980e70586398c7078e5f1cda0d442a7858307910b0e31484051d3a18dc16144058c52148412dc33904b6160c31b866684b7179c2f7856d1d5e054412d4403a4ae1faa147c08f033a02cc21f828e879330440a691c913110a3e21e85ef0bce15b40a8828f07c2398a147c28f1cce3abc19c85830ccd0a3e266825b1082160c736425b8c6e3aca0a8c24b0ba215ea059c0070c5217bc2f38cf91a0a344469083390b062ff491192650ada100c686408f833a023c31485212415023e71e8d41087e38da037c24b1cd5003e96985b0800f01bc007808f02a20d741b083630622001c0599283051e111412d4007801e01bc1ae83810792003c0a8806f06c20c441ae83632612096c003828f089a00021e4c00f02a201bc1b083112506023a003c08f000e4bc495b858325710a3e314808700de059c07691c302d2268c047828f25ca066c6ed428f9aee06446c94151811e003c003806f0c5217cc2f383610636268c6ce8191232a36ca095c44d255d023e0478dcf001e04ac923408f801e001c978806f0c52023c984835d06c20d8c188828f233a054404391c302ce365c0b480ed033a359c2c18000851f023c984828f079201bc00792bf06c10f2600385a71b460a9c0ce8da4851f003c047806f06ba0f241c08629010e01bc0b380ed238605a400783610622) (q (ReplayFast.packedGroup 6 0x372406c8d2a8db7037c06b8d388ce310bc1f493148ccf018c41992291c9116660748629010a029c22a8516880b02f4337876b0cca10146e48deb1a7205b401f82810121101694091a2859718b4314862b008e011492c804b1a4610ac4ab895d07ce25420b7c4410b6a16ec074825b032a0dfc98483e3241201a42cc808d010a03440d5812f0b4613340b78ddb1d164dc41b780df00c60b2c13b926e857b4c240038d01080a0af422685b50b8a34721e4c08f00d2001c2f785e7033a0f243338d04879306740478069000e17bc2f383c91a22199e11f86db0ce217442b182190aaf006c89143c9811e155c0ce8667047e01a436d80e7047e0f242e886708db7039c03c801d22350f2603485ef0bce158c1e482188ce3039c11f837d05c9199e9848069000e348467e858306722154965876d0dc21bcc0d38ceb0cce34343388007261233f419c8583182a304c2af8d1c8ccf10cc00383890cce19c62e88d1c8ccf21440038629182a16741e1849b225614c468a4641800e34722abc08f2612482403480070c521ef42ab8d051cc638a46e58e67047e039c21884cd033a39b472a8583117a199c72f92750de21db433880bd01ae471c69e45578aae3a5c0ce920e8aaf023c984819d06fa0d461a88ddb1c6e0ce41b688ba86a34d2c19c863711760db46f0425b88964dba047c25b1b4201846d78083011e369c6fd8da50fd636740c7836f01be155c32084031b72022421980bd0cde1dac3618351234a4d7c13b859504e606e48d9464181be369c1b78da100c219042178dab06a2451c93246418106190406f818f00c202f433a87470db60dbc16582770fca2a4c6d147e58fd609741aa4557811e096c6d28d9d01be369c1b7818f06fe36840308daf010637ec2f985e71b6648e405e86730eba1abc18b924b104629aa1a8c00719da03a41118d9f246a36da12dc25b1c1e023c72082a900c2398c03f86291b96062c06f855725b202f4337876b0d321b0c3f2837704520b342dd835122551f966e5818b00fe390406f8e0f00c20aa496c80bd0cde1dac3618e6d06fe398c0038d050c52399c26680e91cd648d43f28def03760ddc8d982cd0b2a31122abce411b96037c0c5837f1c1e0aa40308377045221a4733844d0aae06fc8c493808aaf113406f8061269e155a434c07f0c5210c426691a510d22f3c622827704ba330a3f2c0071a0a0194110822300f201246f74641889a16ec2da428f86a60a3a2cfc3391221098e3f28bc084b7098c0478dfb032a01fc2f985e706fe167c063825b1c36392c74e8dd700c20dbc06f920f1d2e069c18f8aa7169a0ce42d285971c664da4165425b8b3e023c1bf85f30bce096c0d3831f12ce37241b5864092cf17cc2f3831f06d219022cdcbf326164c8212dc08f04b6166a45dc629179e2f5c26686ef8b063aba2cfc08f04c637ec0ca807f000e18a43778d111c36392c74e8dd700c20dbc06f88bb241e3a5c138808d087e14741a8869f0e8e19d436480bd2566167c110935e9177392c6eb836f000e3444032837f1c66210419c808501c246ec42246ef811e1bbc8cf825a8c830cd45a643518a4606d212dc08f04c622ec320896706a203840228981032a01fc06f80611bf610cc05e866f0ed61b0c34c837f04b60dbc032898900f208840da935f0a4616ec89249898bde179c2b68e8b0a9e0cd45ea498184b63aba45dc37f0c5a060c45d896784b6376a45dc36f04b635343b8c16d066a253a377c62904b646547284271811218ac8eb82708d970cfc4a742bd800e348467e8cf10b060ce49814263811e098c0448275038606e4010801b057a030c06785b90b6a1b2c37788b7049e01e2377c00719f233c494292a300c20dbc9a746cb805e008400d80070bde179c68088b7223615a215ec62b011209c413a81c3054a008413b80a91bf6065403f86cb057a001c67c8cf1250a4a8c030836f23491b2e0038d01057b03849664263811e1bbc13180071a22033c2da85b90186032c1bf8dd71082259c74d42638dde033c2da85bb0b72153406180cb011e37ec0ca807f0be6179c1bf82bd034e0c7c2d188bb0ee20ce44c0804500f208844c482631b8249e46bd836f26be017c5eb86cb07d246c2131c339032a01fc03081bf249a1acc357871f0eba19dc35e826b04c60fa413b80bd24ba037c0b4932b1aed26266fd81951c1a36040309249249926060038d0119e20dbc5a64967808a22da3b8c0cf0ee122ee047837f0be6179c37780cf0b7216d415e81a7063e168c2a68dfb032a01fc316862b0542060c2e28e3b067222ec4b38dc11bbe34ca4b3c061037e08340df80610d661abc38f875d0cee1af4135826307d209f495e80bc917717cc2f3831f1b9222ec69c42bd811e0af41a848b78ae201e2377c08f0be6179c3778e4b1c660ce418b837b06d62d32422c629179e37cc74b48419c66392c3158df68ddf11040478dfb032a01fc314837f0dde38247068dc106720dbc06f883317ae2f3c1f484cd017a387c337851d0ed6148c9b946ef888218a429082bc8c9319d405e42bd80c2023c1bf8dfb032a01fc2cc82bd0672166c32484cd1bb60dbc06f8bd707d202f433a87470db64cba2cdc25b1ca10af604682bd0c911666316862b0542060c2cc83390b361bbc2668ddb1bbe3532377c629179e29dc1b7827d1a55166e3148dc91a72) (ReplayFast.packedGroup 6 0x17cc2f389a306320c0c1bd862b0b460fa41f38099261208ec1f1829f02ce09c412d8dbd1b8a0dac13c8a5e84b7066402f83e3028e17cc2f389a306320c0c1bd86db0f4e096a138cdc90792389a12dc19900be0faa0b3c083134635dc6c083f106de096a04cc08f028e17cc2f389a306320c0c037837b0b460fa415e822102c6020c04382431bf60a3c04c81d50492059c0678189063e0ccc13885990fc20faa2ccc1891b82355c9a080ef24310fae06f836f234a02f45a6867304ba1d746ae8687024909c603285f30bce023c4d1831900de18b431587a704e210ac33392cf0716446a199cdc926360db41998b4c863f268c6bb8d8101be4b720b3c14706060a3c2cc80870c5a177c31485f32386059c01580f7030e0c1405081fe857b023c0378163011e166403282bd018601e215ec08f0b320194043862d0c52470c0b380f7153a061a0b1c5f30bce268c18c837b010e001c6828d01057a0aac1b5816313861bd41148cf884c701f406c8287007e024204cc37f1346090c2f985e7063e0af40418221028e02646fd85a307d20fac1f383f1033219d406186711b9237046de924126821acc38f86770c9e02f406c937701de098a338c1991bf6268c12186db0f4e19c406f836f017a469433782770ed6497434c8169035d1b6e36d82710dc60dbc94091a48dc734e46f58e27050200fc05646759346090c6fd83f1010e18a40b380ed01ee19d46e08dbd1aae06ec020820500264b7c35946758c52021c0b380f7238605a40cc8dfb1346090c33880df06de4732338c2431c1a357c6f581bb0fba04921f8c9a31aee36046bc818f01be0dbc8d2827704f24b5c6be42bd810608840a380991346021c00385f30bce34146808ceb0556017c0cc837f250a33c40b1836f25ae1bd413b831f234a0fa41f8425ba612018c4388d8b04b6289a0b1c0831346001c680928519d633c402f819906de058c67380ef057a068c68c843124050af600389a319d6017c0418629238605a40d7869f0e8e19d405e842d0862148468c4163800e33f4680862b0f4e3394150827d066629c2092c0ef024901be047814700de058c11087a3047e0af20b1c06f261201a404789a3028e17cc2f3862b06fa0c640b18303231e085c15182bd0036038c03c42bd80de4c240038d1119fa0af42c18d208b4f1bbc71b4405810e068c37942638082004a0b7c02d00320eda037c08f000e05bc6828e6300de001c6828dcb134617cc2f3831f010e18b42ef862904c64c5c13a802b152e05940d181871cce0df409c8e650c4614d48818525176d098e0a389a30be6179c18f83031c52160c0ce8e6c82df023c4d185f30bce0c7c043862d0c5205bc07385a704c64b5c98b827505a200ac54b8165019e068c0c381390a6a1192131c5df011e268c2f985e7063e05bc2d3824b0c420674122837d0442466c1318667027e3a6c4d18147060618b42ef85f1144e0a3c20284550ce2061c21084930991199e0a3830301ee2a5c0d193591d66160c74d42638bde179c0b7824b0aca091411081470606199c1318e9c8ccf039c33389a3028e0c0c3168a27051e1014338818701420b8a338c1991346090c8e192b503461a243a393590d6246aa333c62b0f4e0a8c17145a7811e268c2f985e7063e05bc2cc859f81ce166e03280788b33011c043862d0c52469a131c59704c50a3e14785a2880b06646e08d5b1bca4c341b6920687930db45a6825d14bd0a3e1f3828f16c50b2e02491308487017c0308d7a82df051c1818087000e34440ce8d210b0633f413a802b152e068c2d3408f811e4c240b78daf0806096c6d5842f0712090c1654351867a29c2165cda504b636ac0318da72612368c158800719da48246ce818f01be0dbc165822104762a1c8d242cba61248246d38d9d031e096c6d580631b460ac46d280df017a19cc3ae86e30cde1dac34c836f000e33b403485f30bce0b2c0e0821704320c642a681b5026e0f0c2598db08597369412d8dab00c64c246d192091b3e09e46a892ba848705bc04793090806090c6db42bd800e3474121c55d263905be047930900d2001c31583c902de34147318e411c520af4736858301d2090c03c80470092011492c829f2502348c48c4243800e34141218e6a857b11049c885b482df0f241bf808f261201a4003862b02de34447258dd71c6621041b78339008a03845eb8845057a3a742cb85a117b22f5445b85d2857b011498480690c5611342da8599224208ec14f416f87920dfc047930900d217cc2f3862b057a05bc074867106720b2c1a8843d00f2090c11d85d3053e1184202925d23920c642cd859f1bc21dc47034405a61218b431586f10856167c109912686a3023c1e4930907c60dfc15e816f0ce20ce41658d59080a03a4315866704760a7c92e8351087e17bc2f382430ac618a42f991c9063214842cd859f26b637843b8c2792589199e15e833905961dc2202c339032a4c2490485ef0bce1dc411082430476158c33384050de11dc6074921c8de318ac1508e591bc24a0496246e1838207ea338c0e906fe4c240348e271b8a0dbc338804500f2090c71d46719b8a18b40c187711a691016609840482df023c1e4837f057a065498483e3241201a4315825b088216d42dc85bb0b8a05bc71d83390596448411082130476168c14f86670ce21664202c4050db6)))) (q (q (ReplayFast.packedGroup 6 0xfc6357875d05850fae35e875d0d5e018415591aa87d3037c1b782c682cf02040ca833902ce054a1e7c2ab20be3f74040819506723ff406f83c91e8e09f40b682670d821c7c3368697079d0f261b780df0672065415580e1079209dc92e816907cb06bc1e3c0810d3e1a6c3a3876d0d7e1a441e343c985560ce406f836f032a020413386bb0eda1a6c09981af02d63e1218fd22f0d750b269778266801f003c164906f216242547de8fe501e6064c154806104524d12164c2c91fc641948488fbb00fe0ce415a81bf04d61af43ae868705790b2618f83c905923f847da8f5101b240141b7816d07c7065415e8d55035d0f3e048800302a50b260df808100c20aac15f8f3304fa099416486bc87930aac82f8fdd1f5e3d1c0408195067203cc13e82670d821c7c34b8153070f05b47fe431f82560c7c7f08fb501c20af434487470d6201841558229040a06ec81a923521450cce1638277214609240fb431f857e3e6418f80df1fa90c7e0cc81bf00c20aac7ea830386de0b0c164c75d0d5e47ba161c08101c21a7435e81af04ca05a413b925c857f06fc04082ab067209ac35e875d0d5e018415591ee857b065403091ec82573f747d7805f032a417c19c80e1055604ac0b48201252a1af2095cfaf01e6017c994400f801e04ac7f2428f81ba01cc01d90cb04e3021413b8421014d097601781fe84b701cc01d930f2195003e007906520be3b9c7ee80a91f5d0806040808504d6099c0de827724e240b2054c19501ba017419c8081055647b434186890d0e1dac3a3875d0cb602a435f86d904ce0afc99740a980ba020491b871f0d824844135400f856a02a47668fe31f320374115800e81530ad4030807f032a080419c81bf04d61af435d875d0eda1abc36b91ab01524cba100c2012121090e03583ce84030ad40ca8fb51de20676115933482cf09ac0b1c8e90d2902ce15a8061032a4cbc05991aa811f08a4047412ba0de42c47848fbd0552037411581930cf902ce357875d0db102a61b5808f845a3bea03cc36b06da4022007c1990cf9000603785f30bce0e1c03780830c5a003c1b09193232e0d6c06380cf031206940d48079260e4c5c5498275030609dc16a801b0b6a000405482c3011e04ac3f5408f80de003c8c9919706c2033c1ad807915260b542da80c704ea006c0418189034a06a4983931704ee02a41618001011e09c2054c007015233aa047c06f001e0d841ad80791526031c13a801b059e06a40039123244501e6007862900f22ea403c87eb00de003c1b081a5048606a40c480070c5a177c2f392231ad2133470f8e37055e47b45ae8689029a1d1c4a586b10302044c8d581391596188c1928bc680f301bc00783610352033c1ad91972326023c059804502ce058c20185b505b601e20b3c06f001e0d8404780cf06b617bc2f3816700de003c04780b3008a465c8c9807882c7133498985a6816701bc0078361057602cc9c38402816701bc0078361011e033c1ad85ef0bce02cc0b1816785b6092c2da828e82c7003c316806f030602cc04791930402096c6e2414b8a122a6a059c06f06c206a4266819d0b4d003e03785f30bce0c6c0d2835d02c6003c0448a9304ea0b3c2ab400f82c6179c2f9831b0166003c0a5412b8c5204ac92d814d255626320a5c62d0306177c2f98133060a348c4ae833d126504ae0a5859d197d02ce03785e70be60c6c8df80b300de0694073804523ea0d72007c06f0bce17cc18d81a5237e18b42f78183001e4994095856d0002100c2c18e091b8a34d4717816d0a9e1e64379400f801e0674201400f8c5a01bc0c181630bce17cc18d81a506ba18a4007816704ba376a0b3c62d030618a40b3825d899a1e4c0998d2282cf032471b85a702ce3532007c06f001e08046e2423b8dbe1bda007c06f02c6179c2f9831b034a0d748df85ef0476097416d824b001e0a3e2b2800104e3165c0a5425d80de058c073862d0306096c100c583033a080212dc6291c1234d40b688fb044a38ec91a8de68477039c1f28083099a387c71b8d4d00c20abc0b680d723a1058e03785e70be60c6c0d2835d237e001c316862919da33c467c823b01124c1c98b8a9319ea060c6728163059e0b54169822502da034447d89032446165c2268d20847701bc2f385f3063606948df808f02c602140ce86f300de00040038cf90c5217bc2f3922307c234342b6845882c7001c6788ced0c5a060c672816302da488c3cd86f282cf16d40b682d50f161e120b1c00719e21fac3168629030633940b689828153001c6768cf1244633d467280f3007e05b406b809102aa199404cc76b0d1d023e0038cfd0b060674690406f800e17cc2f3862b011e051c4d1806f06f60c6418180991a22398c725806506d62d3405493091c6609740b182a1053e011407091e6815302646eb809900de392c9638e1b06f617cc2f3808f13460c646c78e6306d62d34410819900be0aac2d181470606037c0b38e3325ae09dc915850d1d2e068c0544167a35609748f8416394be0d4c52e40998106023c0a385f30bce268c18c830300de0dec0b182bd0442026450f8dcb1c82017c0c681671c1e4c2411d83e31c5237bc2c182791cda0b24915416786ee051c50f818d00be020c181862905522da45a683e9245609dc12e92d71c51026615e8221011e01bc0b18083028e) (ReplayFast.packedGroup 6 0x46d40338663153e10b409a825b21a60f548674315837e0aa418a822b1da63b341b783390d7209ac93586d6862b06fc15482c10d5a1ac4935869f0d7609ac19c8ecd1faa0374327836f0e66063c7be8f99026a06d428e8ff0801f02a40078079a16201e47f1400f8152003c18a9005212a08a406f8fe103160dbc154804502663e240b580f10e8e06bc0dc800503761a7435090350cfe194408382f506650c5615481bf062a3f947ea836f031e037c11483f105810c561148314863b03c40b34315837e0aa416086ad24d609ac132833904ee4044960818b04cf05a43a3412b862a17b418e40a99fba41bc82f906506720ac40548f4704fa099c35f934906d61ae2054cfdd20de065482f82b106724194042812b1dce03740548faf00ce3ff41b783550c461b6436b8f850da249ac02680f504d6099c0dc81bd04ee00c4816825d05ea08d4194412b9fba41bc82f906502560f247fe46238316188a3a3c0df23a51d0e0cb913886eb0a9c1ba44038562100a12ec01d04b91cf603e9232815b01f405645a9856e16a239dc18d12251ce608b912c82cf0ac40b3473785564d7a092c18d02490f8603583e08e670634975473180fa46ba395c2af24d91ca600392228e43001c894407380ba01ca0a9c07f02a508160308204812b01f404a4269810209a2132c08104c9055603f8154812301f404843ef81060fba1e1c0630785055e03f815684130184104420d80c20832103c061040d082e030820a824f017c093412980be04a21f6c08307d9024e03e809284d7020413543f381060fca133c08104cd1c7e3b287388e231d9438846e98eca1ba238ac7650e611bee3b786fa8c8f1d7432346d18eba1b42353c75d0d4d19fe3ae867e8e171dac747463f8ed618fa380c72b0e511bfe39587148def1cac38546f58e561c02376c72b0dd91bc63a987428ddf1d4c39d46eb8ea61bfa371c7530dd51b7e3a987328c971dcc32546db8ee61cf2369c7730e6d1b1636f87488d831b7c39046a98e3e1aa235dc7470da51a7e3a3869e8c871db432146a58eda1a922edc75b0bb5192e3ab85da8027192c00946478c8e004a321c643002518fe31f80128aaf036c02e85568d730ce40ca82b106a91ace02e818b01ba08ac01b816b0aad0b0603082c08d5f03cc02f91ea8d5713e48b145df8316177a2d7c43d0b5d18962fe86248d2f01ac88d469581d24492053c085014d0c1e3008306842f01a410b43ff81160ffa10fc069043d086e034821a843301a410c421d80d2087213ac08904e909ce0448272891f17fc24744e18c521382271c62909c5139631484e489bf18a426f413180ce04c2052c0850149028e04280a2892b17fc24a44918bfe1242246c5ff0919124e2ff8492860b180418243098c020c22310c5fd0c410586043816082bf021c0af4165810e0592273c62909cd0f2e03583ca879b01ac1e6400187be0002348c0072535187e308861e87270e4c89d468f81d248d2344c0071a411a1e0038d188d07001c68a467d800e344233bc0071a1919d60038d088ce7001c6804671800e33f2337c00719f119b60038cf48ccf001c675465f800e3392286c00719d90fae0038d048593109431a428fa05a44bc84240bd801e02f483790b11fca4254154807f037e404406f828f1eba09f4114837706e90a3e858901101be3f940c59095037e01fc1548061010a0b24784822b063e3e34026837706ea09dc072828f0146197c0b4875d0d3a06ba1bacab704c90c7e0c583750a190b2604290b12022037c7f2818b212a06fc03f82a901c201140998f8d06ee05ac0d7869f0e8e1afc132827724ba029c15fc4fb030102f615f80bd0cce0aac1648fdd1d9a3ccc7f08fd5045601f413e81bf04ca0c7c1f442c9832a0b2403083eb1de23d4480280dd045600d41b7816d0aaf4c1403943eb80fe0aac19c81bf04d6155c11583ea8aaf0aac76985571d710b2603f82ab20be3b9c7fe8f47067203740b6803504fa0b2205ec2bf017a199e7f1906502b3424403f8339056a06fc0ac45df80fe03c40b58152817b02f4802836f06f22dc22d1c42108c1143606e816b260a47a205ec2ab057e003c05e850d1d9a3f5406e822b031e0dbc3278f7d026a3fc42d186b30d561c7c3b586a10d9a06d428ec4bf065d14360df808105560ce40acc26b0d7a1d742ef40bd85563b9c7ee8ffd01ba065419c836f0c463e1409a9081017a030c0d390830a4a06d434f83c70e8e05a435f8200817b08d415580dd032a0ce41b7805d0102199c135800d000a01cc32d865f0ed61d74337868f0d3a02f40ac81b5085a132c28685230a3a420a333c36f05561aec3b686d706a9193e1b7818f01ba06fc04082ab010a47a432d865f0ed61d7435c869d04ca06bc13b827902d249cc7eb462382d60f922efc6af0b47018404791aa879f03748f442bf857e3f8c8328079a1220ad403f81bf067209ac35d876d0dae065403c932e857f003c1e782bf0b45169e099817e8b4740141b780df1fc2065415583790452270c0998f8902d6474c0dd90350b33092485143038b1e0a7a15fc2ab010206fc18182bf1e663f5413e82650d761db4362822907d1155e06c827d02da100a22cc45902da05ac79444599e7e05c47c0440381020ce413586c10e3e19b40b3800301210fa615583e8860706fc03082ab057e3f540c780df0605)) (q (ReplayFast.packedGroup 6 0x342100c18b00fe017c916408f85620ce41b6808f1e8e05b406b83e4811f0db419c82b101ce08040478f8502663ebc07986dc811f011419c80f10bbe0a3c0b38693205a06e4002867f048a023a100c36d06720ac40b482010d7e4d2435c43e583160f9215fc03d057d1e1617285c721091dc6165902c8ecb091497446538b1618d2147c1bd056203c402081670ca601e2054c1a92105023e083829505ea07da007c0a91fc6424483282af001e0a3c77d808f0c463eec80480db0eca3d6401a87848ecb039404280db03160694033807f055e01843b8870b0cb620cc03946a181ea04c2345c43d079919460d2806725990a3e0549065051e0894345428f815240248329091037e3f8c03f82af00c2003c3118fbb051e034c06b8f59008a04cc7c580f102d6194485e868b008201e413c82770cf6029c31f8421070a42e2328cfe320123e2c0b580f1212201fc21e86510d1740e434790c28ca306fc1578061008209e433d91e30c7e499c1c1854d04850a3e8328fe30c463eec804818b00fe0abc0998f8b02d619447ac86d7207203a4147859b0492430a328c1a500ca021407082af079f01843b891f6871f49f434d43758092166a15fc28100f10a3e02380491f1640e40b886d684f3010417e810682b30e3c1db40a9851e02a41148fe1200a062c1bb82791de205647a88271806a05b42ab4159855208a406f818b06ee042406f80e502b205a40d785570d4200ec328909904e20b1a0acc0e50146029413b8421058e4264363803b02b109e68028fe1055208a41bb82790d5e3ed40c580df02663e240b581af0d361a848ef86510bbe0cfc16342798316037c34591e10ca21a6416381af04ee05a40b692c11ea1099e22487dc83cf11241e6410980fe0184019804d009e01440398f89206a426432e80f103760bf412f86a50c8604241cf81e684171abc3d2820a81530a3c0df826704fa036404080a904520dd41bb8fd484cf0a3c05482291e6606fc040887101be0ddc13c83751fae09dc0278267031a3e6415f8ecd079e03946d68daf0146029c0be82c8879f08a47be8855079d0afe099808106ea09dc96082791fae013c07082be84cf037c114837704f23f5c02781bf01020dd413b8daf04ce3b343b28f7d01ca21123b2c0370ec9099e11481bf01be02041bb837504ee0aa413392c0916f069406848719faa02a614780a904520ddc06f81bf010209ec1ba48698266116242ac65b10a3478c160484586ee013411580a3014e05a40be8557007610842128e730c691e663cc82c09083484c35746d785021b5a361c03501aa1b0a147cfdd051e417a419c0e5055e06fc0308033007642e421080a704ee0994395926b0a9a4c4489383bf2179004e093913f0025208e2e586348fcb0abc3c2c78500e51f86072817d084602923c2c7850cb51f761c591408f7b00bc1da47a78bfa18d218fc525093206c46aa8126863b141c281812726460552054c28f045202a2153cf450d1e3dc2054c28f037e0a9c05480dd063e0c7479f4785837e478c102431d84fa00d418e431f81520a3c3d380e5063e3fec027878504ee028c0be831f1ff6013c3c28277014e375400382c88f0b06fc153878482c7054c0b1826a8f4f02a414781bf054e3e041e7865b254209ec13240a9851e3b4c05487a39ff61a3c81140a98c4602a47d081331f011e6e21280a68edb188c3b647998d621aec19447938c463cb23c5c2770f0b099435e8773a54e08123b8c42d01a11dbe3118fa08edb36346c786348ebb363c6c682c88c470b043d286ae851f3ff4147875d0c451dae37f85da8ebb0884117902d00920ddc06f818b054e1b647a3816d035e1a6c93e926b04fa1d5e048800504c91b66070859a8b4703cc0c5866924260782147cffd01be0a3c77386d901be062c1bb8279205a013c3ab82770eca00ec839875d06ee017406f82a7239606bc21686a10ca20b342dd85a28ecb155c3aec1690eb703940514757854e020416383750d8e00140ac4753831605ac01b85568e9303943a3c421014d1cf61c583b68b4703942d14733837a00e418e428f9ffa037c14786d99e8e05b41bb827d054e020439e800506e91b5e01f81bd0d8702449768264851f3ff406f80e1008a0ddc13c828e8d6709dc353d2c1057f0afc053465384ee05a49604279810209e40de83748c9f1abc7d74623846a3b9a1c8c29b0c690e3e1c8838f0bf50a6e027829b0852029a2ccc29b0c69147603986530d5d0fc617d8106863f0374153803904f206f418ec2650d7a056694e807281530a9c13c804100f306f417e826503c61a9c35e400f8152003c03c40bd82e20c72007c00f015202f40ac8fe1212a3d44802819506de05b4095837904520c7c77883c9806a155a18fc2291ea240141b78fe102da0c7c81a813302fe166447943338e02149a18fc2a904460c5606c803f050e1cf20acc0a90552003c0df81591e6609f418a826482b306fc1548159062b1af495382290409096e95382c082b309ac132833904fa3d72007c0a9001e096c85881591fc5096e00780a904b63f8484a8ef1032a08ac06e900506de1acc7c4804d01ca0c54002855700e605a4331831f01450c5615482050e8e478c0b486c3062a028a18fc651062b09dc1f4425b81520aa4007806101020c547848fe5202208ac06e873303160c7c1608fbd1f1a) (q (ReplayFast.packedGroup 6 0x49ac132827708060b7c8fc8fa08a070b2c1cf43c78f06049c0bf439f8c463eaa0aac08d02da11647d08047073d05260a48155078e055479f818b034a019443482c3026605fc3c1824b1ee105560d28065055e06fc0408061010a034421685110442140c0c58155153e19240b4931f0d3e06bc99b82648a2301940d2808501a210b415785110316065c81091370892409480e854f0e56499c13b86b50d8a16ac2dd82e10496408a288c065034a0f3e04282c2829305243c983c7844a0b2c7a2414983ae0f1c0a485111b1a363c14783ce8a23140c0428065055e020420181a90a221d0c079831d0362210434e45119d2e3a54112828f20a9140e6ea8dd7051e08947fd4403855e020403080d1085a48b20a4c2af037e05a40a4898f04ee099435e92130d5e0f3e1128faa878f02140eb8065055e02040308623058647dc0d48fcb019e10e421a8fcf1f8a172434a846109e61d72161c2af01020f3a0ebc18b03263e820abc27704c905560328081010a4b040688277085a075a05ec00f01d6023c15781bf0102018400780bd1fca3b347ea818f02ae3ccc0aa8f9905860db40d7869d0d321a7c953870b041a10b42a685a91fea3fdc2e385b6858705cc141c1331ef905560ab8f331faa0abc03081551efa05cc092868524fa49ac141875682ab055c799804702ce0552100c2c10d6244fc34f86bb025206d425a832e82cf0abc0df828104ca1af495383870581055e7ea818f055e06fc1b682c3254e08040aacfd70d1e3fd205ec08f037e003c0aa8157017a3c241418402817b0abc36b80bd0596410205ec1bf017a22fc31f4157811a0abc0df816d08b23b4c808833904d61af490982bd02663e820aac08f055e06fc040806102aa05340b38f091d723b4c19c88bf010a0f1c1358ec303621afc935806723fa4c440ab842d0a063c640d380d082cf059c7ae85111e7d059e047800f02ce01142d1859a82cf06fc0b388bf01e218fe31f81330a223e0231fc5111f41168e12590d4873f188c1c3c2210b350556007808f055e06fc0408061029a05547848eb90672021413586bd24d6484c98882bd085a3b0c03380d1034e3c6421c8c0d1e39055615781bf02aa05a49608277008a166c0df82af04ca1af495382210581080611282c082ab3d7422c833904d61af490982bd02663cb20a6c195031640420a4c1692582028c769804d02d63aea047c00f1fba417c0478ee702923d1c1c38ffd073e053407582b3210e035401a82010cba49f41418090829b003c7ee905f011e3b9c0a48f47029a3ff41cf81550a4b030c1ae4155a0be003c7ee808f1dce05247a3838701aa3ff40c5803500ba01fc0aa865b0cba1984385927d0d3e10b404981b1080e148c22f4155873e062c1c380d5006a017403f80730402088484382df04ee1b0c048800d0cca19ac04c870b0d3e055421c84370362132c84190790a46450c2d18fae873f062c1c380d5006a017403f83630aae06bc110869b0d3e49f48428091012609dc1cf86490566421c2e383e581d60b821cfc407085a03ac2e884608563173c31a420180e608843c2414d811e3b9c0a48f4701aa00d482f8fdd001e41bc15883390402053400186650442024413b80eb1ffa0f941b182de84033f740a483871e8d05260478ee71c36386400780e302920884119902d131e013c10042698ba211920a4c00f01c602140478ee71fba386c82f8e191ffa036c0a4800320de09a401c803b006e40b48398f85131e0a6e14d817d0c6909a606d818b00ba01fc039865b253a47843278067034a034421692550566194484341e589ee18d2001c14d0cb601cc001800502cd053619c82b101324a84292800d04d5052606d80e300ba01fc0b4816b131e3e14816804d037a00e405180a500e609dc32d865d0e66478495086a5056209a40f2906f029a052431f839f06ba0694327439f8532386c70c82cf0c6a13dc276842714120e7c839468d8ca60b8a292c339032a054a12cc2990c69023e007905f01ce023c12c8f471fba3ff40c5816d0a4a1dc2334c6690cd619fc34f8107064206ba292c0d7044200fc14086d701224214159866b210e1a7c2e3933f035d1446158833906da0f92164c58d054509660478221001e02a607380450b35023e7ee905f1ffa023c7a3800f01521dc2093c0270f06044c0fe40a981ae05b401f82810dae024412c86691f0a484c099864e811f003c7ee905f1ffa023c837818b01ce019470d8e19010a0114147902d037a02a405880bb2106144409981390fc23ebc84080f30932049c342926b04ca09dc16480a68a23386470d828f205a01140738f8500821acc03c40bb83521bca054ce191c360a3c81680850316039c03280bb01520acc84382591f0a04cc09c8faf210203cc18f852484b306f4078804105fa09e433d868101321aa42ef825903c50a3e02280e7048a263c100c29505c2029c2c59118815302ec042818b01ce01941478f85026604e47d7908101e6080418f842d01510a3e0de818b01ce03c4020827900f219fc13b82c306c60b7c1259084817702140c580e700ca01fc0b4816b2582263c7c28277205a04cc09c81bd1f5e4204079828f01760acc84385110a4b420c0d491368a2303cc0c584990a4a049c342868d24d61b04134814d0a210a3e02f82650d7a49ac9099311024e10b424c80a98152) (ReplayFast.packedGroup 6 0x36b41478fd71efa010405880d300f209dc05c40a99e66035c7ea400d8006023c007800d021202a409381330179042600681091a1e19f402680d302af1f840198634821301340a981330211054e06983868213034c02687e10eda00ce14c879a801b00340df80af0162116401980f10211049e09380d7044a0a9a093c2250f4502f63c980d70edd00360df80af016202f475d80f1001a042619b8162817b034c022838701a602c40df878b0173011435340a99d72035c76940339f02035c794400d9d7605ac7694003811e003c0018fe10066003411680a91ea240140c5837304e102a60548f89045a3f847198e31010a038c05c817d200a02f493d8073206a00ec1c89098817b062c03f80610cb64a748f086af1f6a05242169255056e194485240b981523e241168fe11c6638c40718109131e028c052903504ee0a640dd803924f6196c32e91e10d4a1abc0f18fb505ea03d40f28120815308b47f080f1006e01cc32e825f07e208b401b80730cba1a940b481711ea2038c084898f014640d413b81bb2591003601980031fc2023c0079095056a065411680a91ea200d4039865b0132478c102800d02ce0cd40a940a9856a08b40549035131e05a4802836d0aae06bc00287730d3902a60dd927b0c9a0812019c003011e003c778803301723bc407380651fc202a47a880bd02ae0b7c172858d02ce0a8c0248197026604e4093900503ae3ed484f80f3063e02ec85041979fc23d44281816782da40120abcfe11ea20d8c802818b02da06bc34e867f24261abc7da81330a223e2405990348253112c12140a9825202a4778415585d6452a094cef1017b092c8514033801e000c778808f006602e611280b88067000c84a800f1de23f8404780bd1ea200cc81a82450252003c001808f1fc2425401990351ea20d8c802816d07c614447da4129a00a05b41b683e311e6169c7da40bd9de242547f0837d00661d9481a403380660db480240b9859640d2059c0f104f100ce15a81bb040a1ac489f86bb057a0ca47da82fd02663e22001c08f001e02e4001803301663ccc1168035055e06fc039865b254209ac19f8264816708b407180331b5a001c428865b24f601cc7eb803b006e263c7f4829b1ef900ce1168033031602cc0948f3e816700cc04281970316075c8108067017500ce11680bd01d606fc15780b304ca09dc42a8032829b06941b04033800e01cc0a68033007600d401b8f631a8e3ca47b8824705c207ec2e6802f076e122c31a414da4f601cc01a8f44817b08b442a80bc8293019c45b40bd845a49ec071800700e600cc01d8149017a263c14a80a705c213ec2c586350c0207e20a4c0e30292263c14a8247014e13ec00390df1d320e420a4c0e3017b02141cf8067034a0b0a001c0b90006003c04780bd045a3ccc094c0350fc902f67f280bd031e3f5205ecfe51faa08b407182af037e0db416086ad0d6246d4935869f0cc609940d7807304ee05a401980a28007003c07580b9011e08b40a6800f011e02e415781bf0102018400180b304d60ce47ae803500e6196c32e86610e1649f434f842d202205b404981b1080e148c23185d121a902ce157808100c21af4935929d254e4c440399267085a00ec01a83bf0a9a3d8c28d8f688007003c04780b90166001c15780031cc204a405e8f8d009a028c053817d0d1902f601b87e481670d8c05e80b31eba09c480840bd86c60abc00190110ea63e3409480bc80070abc0df808100c20ce4001826b02d21af4935898f253a4a9c988927b00e6499c216803b077e1534823851b209d04a613b82950e66410205ece61000e013405180a702d205f42ab8635007610a486540b9811e003c05e81491d9a05540948f9902ae02e40d280e700ca0abc7ea81911fe60804099816701a244dc2248ff71fde153c395926704ee1ad420182e08403092c7fa4157834a039c032815702660b0c0b3cf7d1faa0214799817f02e61e0a0abc0e7034a019415782451fae0b0c0428f33057e0a0a094c12902ab08941658fd6825304a40c68fd48253039c03282af037e0204030815502ae3f5416086ad0d6246d4935913f0d3e2a7c1328129036209dc28382df1fe609140d48fd705860a040428f3282af0d8c7ea81af04b61a720aac0e7055e06fc0b481571e6608047ea81731efa011c16081670d5a3f5c935824502a908060b481571e660d8c7ea81731efa080409c8ff082af0abc0df878b2581052607582af037e02040308149063a3b0c03381a51da6062c1e38221044a3b7478d83cf1d7205b40ab81af06c64cea0abc1570d350f3e04292e9131e03441b18169239d0f1e0a48ed303160abc18e8ec3034a019c1e78eb902da1b5c1618edd002e0f1c1238f1a879f062c1e744038d8a16ec2d5431d855e06fc35786230d0a088478d8157a4d6168c132415582ae0b7a0a4c2af029202340aa831d0dae100c09985a903160b2c7fd45a9855e1b5c16582211ff63e0c078803d20ae19a404885a384ee0982201c5111ff6062c2014511848a04cc281c17f1201100e0d28065058604cc0bf87830496415a18ec08d10d1055615781d702aa1b5c20181a9063a3eac3478fcc863b0b2c07982af01023fec82a86af0e860c748f091d488070abc0aa86d70a0608840328403002e166a201c1d7055e06fc040806101a210b438593110d32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ae4332848b0c260d0c5a6448b8cca026428381030c26180c245811506fa0e041a782bb06c206a42d3866905aa1a1434686510d272b6c1a48a788d1b29d41a48ad68d0b2b541a48a728cd319a45fa8beb0ca23022245c6650c26122c1a589388cff184c33f448b8cca0264081861315ae24841a68a4509162b543288adb0cff0df41c082d305aa0d8406781a90cfe1a0626386268cff187433dc53509e61182245c0990cca2b5c3fb87f30a0e180c2ee85e7098a161c56d8509091618d4335c58d0ca62b8a245cad715b6142427584f70916145c5698add09660e8c87046658132184c1a0833d0cca045448f458789e2161a332c099067a0d04309891f0a0e0264332833f067a040c309860306fa0e041a782bb06c206a42d3867b05aa19ac55f85a9158119ee5288a4d0b52292a335cb350cd316743a84665867a0cec3098aba8ca716748a940998c2617b41f180990c9b193419d83411275193649c83471699190e284917289a7254c1a38bca813317b48a5811b0a0e040c30184d3069a0d0404c86430c9a29d4328d1450b5119363018507023617b48a584d3069a0d0404c864303aa0e0408182bb05aa45142d48bf10c9a193e29c85468c9b1cd439786f70e9a191c5fa86498b3a16fa323c46b095a1202321c1d517ca29cc2848be90a72151c396910d25b618e41a7859d06f60b545f540998c06184c28385ed229607542698341069a02645ac853906fa0e042a3834f05aa1cb45af910d0b3a18ea04cca79098e189c1be838106c2030c04c44d38bda452c08d83e30206184c1be8361034a134c4a08945069e16a449f44d3898e134c31345a988d616a22d5c46b095a14248b584808a0f184c30885ed0a0e0d042d583e3129118fe25685df8a1216de96d85290b671c043bd45ab867a2b222d4c4ad25b6120438387768b4f131c2d1c4f50a69141e30884d68a070df41c082d3059e0d840d081a502fe04ec04d859a89af184c5ad44d38d1e050a1f1c1130609078627c81e0878f046c182433789e218d219ac0f702bd0b0e2cb863a837f0cd40df82c311720cdc47283c7098e23221e3c4ab00fe020c28283bf84d60ef638c8280835f1d1437a81ae863b11cc24642c389de18a419b88e50bfa0c7447086350b1a0b0a18ec4ef0c520cdc47285fd0c6a0c740d783e310fd0c7604180810df21b6c18e41bf80fe020c03e84d311920ef40df889509ee13ac43f83bf11710ef626b833711ca140c26983bd0fce0cdc47285fd078e22e431486350b1e163422e44d38efe01ec28384d30fce0d1443785878a6a14461c080bb06f9134e4698507066e23942fe808300fa134c31a858f10fe237c201c3a30805134e26b85f109a612341d288948a0f13c40df88948a07225424685eb22bd135e469839d09a7237c29d817d0a8a116638a8740878f01fc04183c702cd0ef61de834910210ef61de834d02261e5a1dcc05507690ec61d8801d077110ce20b845c881719542e1440388160a3c0be43f181ca029a1e7c41b071a0eca1dec3bd112a06fc19b88e50bfa01fc04183cf02ce22e43148635077a2254041807d08060f8e2c782c2879f0ef444a83c7878e0fc438d41bf879e23240df84f30e3621fc38383a107c50f3e03f808300fa0f3c0b388b909da100e43f83a108161bf41f8c70707c7453c45443cf810601f438e86eb079e22e4276887f0742102a1e7c71b0e0e12e4236847f078f0e9446943bd80fe020c03e839f11720ef427b84f110fe23241dfc26b0e3a1bac20643bd891e17ac19b915f11c90cde19b84b711510e7e2758473091d0cde19b83978ec245a219bc8d30e7e0cda1c8c7050e5e15142ec847e871f142c26b438788e6124a1c2c0a1030d0cde0be88de866b1e5c1a0884e863f180431a431d8536237a161c7e7067e213a15fc481057b1bdc153c7690c350a6e2cb8586851f1b6c37c42838e0a1424140c7250a4d09ae28284d284c31d8430d425b83de055208ec11d0925090e25d84810206061a100c47309bd079608f830683c3045424741bf80fe020c27484f1037d075e16a8380837f22e40b3889483631bac38e41af810601f4206417d810602040be4197859e0dea0bec53b0b11059e23684d482c7020c219870a82af13b42724153835e0e3c0484127a3c21992084c60103f903c627a8186817b02f476980d51e7d02f606d80d71d7102e62e484410b6502ce0cf80f902bd02be2c7842a8133091c130408f8ca60b8203cc0ff02bd01061b7818f0aad00ce0fc81fb05da0c12007c4f90c6900361cb83950bf5000e001800d001e3bc406d9004801f0034001808f001e401402080d71ea238c40698045006638cc0574041a00a3f847c482cb02d640d402080b305fa19ec34080990d52177c11281bb067e078a006c003001a036c03c8fd4815f1f8431a40ab8f4a078203cc003001a035406d80791e7d02a611682c080f3000c00680db000e034c0078079009a37540ab407980060034047800f00f208b404280db037e02ac05880d300c23e0407880370ede069432883e1204a40742a792670e561ab413b8643070a4064028874680f3000c00680db011e06fc05580af0162018400790111f020ce4078803704d6058c35e8169254e191c4c783831ff6089c93383bd0a9a0f2c80e400d8006003c0068ecd015236b46d780d3008a055c02281531b5e) (ReplayFast.packedGroup 6 0x1c541428546902b020c03e8aa7102a162c3ffc8130ffe100c4054aa790262a9c409873f0e9a2d762cb85be96ab14e43c54b2b8ae61d4a55bc53b0f152a9e0be880a8383070410d4aa58bee15a254fc5f906352a7611c919091071a840a242058376089410244a788d6129a269c4d306760d044b146c586760d044b244a7894e12c436244a7896211ac25347a1903623743d08883020a0ea46b14a9b89e2123a54bc61507952a1e7b38f0f012300d404844d98ede16fa080c10109b10ad60dd82b5040929ae0e181fa944f15040184a1f8c0a443c31c49ff87161a5a0e4c1c904e5024606a809100e5137608084dd1511277e06d8072917b13d445e49d7834a0d7a4d1c9a3111a12d444249a3897612c444f498d89f6061a4c4c4f709252606236847e8833008c00a84190769259e3b08705229d25262ff84c8928b14cc31a415381ae054a489c3a5095e436a488c06b1d19024e0b980d7012519e603e82a901b219e2474c4ff019a032c03380650046007c314866726c22a5c25087291135239600f80150986048204ac287012923860dd820491bf16742a848d3a1ba0f5c87648d187a60f5487148c9855e499a45fcf1707a23c3a45ec58d0c6922ee0c681b4917317fc1db48b79ad619c245ac0010cf9215642a8eec9153180488c48958f3e06b443c456b8b9a16022b3c56b0bd2159a43fc6050c710fb61c483ec81e7064c079484f83be152a419c3a508d6213c8b9482b8c8e040c09d48118a7215123e0c4ed063d1876309884084d31874035806700ca1f041348f1f1d8a3c5424d916d104d09a630e915f0c3a1f04309862704d21eb4407c5750f8909a606680c100d208b411a826920d11f0606680cb0a3d1d1e31480cd0182117c8b080cd018211942c5845e8c3b187441980cd019601ac03480650a3e1f142ba87471dd641f42e89069046a20423a3c8330c3a1f142ba854d09561d1c2e884c50f811f1606680c108c91876419861d019a032c06084c50a3e11940118015004215d42b787c51056224c46883b710820e940fe880f03ba412a419c4c5095621a43a98833105521c631e886f86661dea434c6130c4121561118f0090a313bc31a484fa2ae11fa422c2d503f52106034806705d60c6a419c829104e1c8c412481187821eda3e0c023002a0edc03287c1112623443e283a5045208b477b47c180ca1f042a783c10f6e08a41168f028f8320443db87b30f8211ac1d2917307b21b8c389481180d60194114822d1df10a063c282808ed7183c3b591728e4711ac8b985270e1a1c8a3a3c0cd01821d1a3f9c10905451f9e00d82168fcb17d42fc81d2856f06ec15b820689b3136454441cd839a085a07ec0fd02611f8630091348f9f060c07880f715111e96033806502791e8e0348219004e03423cdc47507691e5e1d287938a7615123c5c3a30a891e1625c8783874a0e4223ec5d908fa15223bfc1830302013405346f58dea1cd23b9c58f01420a823b8c4c3073d1dbe38a874e8edb0b3c1c047658bf2452a3aec70d09491d5e2e8838084e3062c13847538c2218823a8c5090a1622d23a3c5c508c91d16263915e8c77443431d4743875215122edc5db0e671bdc23f471d85b60d841bd46fd874a11fa379c0c70dd70d841be46dd810a022416a86be899f0f9c26746d788da1202361c08b010e13ac36146c5a2ae1202361c47309c91b0601a80728d7f163415046bd8dbe151234dc53b0a8d05c60f782a282d71a6c0b58f7f02e23cf234dc69b1fa51ae616583808d6b009400b86010bfe0482359cfe7202605b47af46a7810a021c27a81828d373dec0b98f3082d705ac0b68f268d2b072410c4693838208e410c468d80a2029a0e8ca0d074627fa0e7c1cf03a217ea1e1c42f07120f0c9c683f281e703cc9494685844e06ec0f1467f822e0c22335c60b0c7519a622583cc8ccb174421e84608cb31964780822d20d5196611482351dd9194632c875e8c9314ec2a44507899a0fb2281c561043d024697f809089af14fc30a85fa891703142da40f9833e03e4098435983420d621c2c0e3014d053627d83848133184c04c85ed060a053419d833d15760cfc19e834109161924482448b86820cf4281891e829b053426b8506829b184c04c848b029a17b418284d715b50536263813f029a0df2283c48b0bda026418286130696141c281867f12b1141e1a4834b0f9e1f4c34989090a22169a26bc48b0132184c26b834b0692141c484864986fa0d8406181a1034a06040bf813b09f60114053450789ae0d2c24580990c26140c49c44d78916184404c84d70bda0c143018ad70a1219943288921069a2914334837b05aa1924571874b0b3a141a334c921069a29141a792db0ef219541c0864985760b543248ae28ca314241be834f25b61dec38086508ccb17b404c830515ae1424245861109ae184c30185dd0bce18d43358a45069a24841be8653a5aa0602245c0990bda0c14309848b06862ae2328c4f90ca22b52245c5ed01320c14568865309162f42329c34914e20d2c4a78bcd0c22135c30185dd0bce142433486390ef61c0433286350b1a194c5ec46698b422f5a332c4f9179619462568526891717b404c830515a20d24538834b129e184426b85dd0bce13d431a858d0915141e886863889172f642ce834b129e180c2d384ff22a5026604c86650c26)) (q (ReplayFast.packedGroup 6 0x367a719c6550b7938c60a58349163138be96d83690a51116602986e084f714ec2df827b050a11642c24a8f951e2bd264dc5050a12326a0a5c505029538ae08a84c5091d2a3e1a48a8e9b7b14146de45858a761612714c76f0b85389e3c28c129c4b12e41d2846d08fd12162428cc10f25388e660854a9c3f040c25584809c37031428f4e19819e117a704ce090a4d118e0678462888b11142004e1788761002709c4b905070a0c8a74e0f874212e48b389809c1b14246084e098e021d52703c6d30e9537ee30482bd229d35c61d0914e95232a446b88af69bef269c1938aba9be712e45db4def897e30926f5cde51bcf2cdc25c8b169bcb12fc25e8b0c9bc327546efc323064a270a6edc323064a27ba653c0bf01921192642c06500ce050a63ccc85097212fc63c4c85990a12f46534dd7830203e409f4c8598e212dc6424da5a282159a653c4af194d31e62598c7889a313e408a84c51b4a123a1dec4d10a020ef26eaca4d068a2baa6e9c5b50ac52c6628485051631373e4d583451321372e0438085030937263048b6693ab27541908b749a0b34142154da189f23682199c4b306653716308917a9b8304540c34dbd8a1230c26dcc61525cd36de220846490ff142c43f4db38b3a16f26d8cbb706462daa6d7c5690aca112c8a044d5828e13526d0c4c51b4136b62b986249b571c1c3a74da9a08a12847d347e987821fa26d3c5390c9e1cb436f910d0da61d9c60887e9092e45da6d2c5eb22f5368e15691a49b43045424a4d9f8b161e9a545c349151534062828d00933f077c0ee899e9b3b18542a085fa9b33013407180a29b2f142c2828ca69b0717d42f58d829b270c9c4d84d8f95e20d1452a4d45869635126c6c3251399362e27c81150925361e88b861a933b077c4ce4d83842a15b264fc50b193d0ee627584730771161e2618586877312341cf838d0771360616882a49afb11ac6bdc3a508fd1cce39987349af3077c0ee89968dfb12e437e4d77874a37c2548c343152135ce2d0860b0c7135561d4839088ff3554384847e95230d245484d71868a296a6b5c34318a535a61a18c569acf0c8c4fb4d618bba17842b1492794960d344934d2f9a5e1cd26afc34d125d34e62588d388aa3142431c453d8a7a16842a84d5d896e31d26adc7010a12149a6acc615063534ce69987969aaf184c6a84d558dbe1e4a6a9c32312d535462ba86209a9b03ac16f4d498692243a6a3c34306922a0a6a2c349122d33ae5c98ceb157d350619289f49a3b0c8c68e4c159a82305449b4d41868e0d2c57b4d3d81ca029269cc5451a67445c8b44d2f8dee121a499c323126528161908a0493db0c944f64d2b864e26b2693d15b16810ffe21d83fe9a4b0c8c60f4d23998e12b46554d218752453268ec32114652d7e0338b5e8feb3cc479b86371e691e1e3c3834b067a1e223c3c78706821fd268cc4b70c35345621d84649a2318442b64d0d864a274a684c32513a1341621d935c9483290463044678a52119c30d4d018a12325208ec4f7075e047267ec4c509192f6619e8bd898bf033c62f4cf1868633c267ccadb06762bb25f6c33d17d933d619389ae99e30cf45ed4ced803a07f2675c32316c9339e1918b6c99cb0b3c1524cc38a162c6a4a7c5d50c35090e27d87610e0a090a495c341125521f64a7887c8aa708942a94cc18dee1cd265fc44718bf09d4017935c98b716748c14c45864630a260ac34312dd0d9e1b385be97a32f44240492d888e16d2469c8d31259304e3a685bc9823182c2ce86389813193c2df82230aa53016282850918dd2ffe2858ca097f7015c1db4bf3869624ea520c3210646290209ec4c90279220e441814297d7193c6024bcb97d60cf41a18bca97d72b5419d8ae897d312dc8c14551878215422dbc1ad0b6d2f86082864697ab0e948a74bd18dee1da48b44bcfa28215b25e2c12309490a9e37b8609054d2f061918b70977f0c8c61a4ba9864630e25afc065027519ae2ce866a954f333c1918c4e93f70c8c625494f867a0d2c4ae4935926a0d04571445988b2151a499c32513f5234e1a5834312d9220644088d2925b24cc1a38af2924712cc63948e9896631d2473c8e706960cf44ac48e795b60d04496479590120d2c3ca48df924e0d0456a48d9867a0d2c1a1894e91a7248c1a08ad091a32b741a0892e91030d1c19d892090fb2b841a089328f9f13d43e747ff834e04c2253c609094d1fce31787f28fd3182c46f419d8552067204ac03f012919e603086788e6f2344469468580721a12332c0eb0cc90e3e237838e8127037c39b403d807a024a3f1c1a526cd049602f81248e630354398474180fe18a40418daf088636ac0408da3261236845f08db90bde179c3a047cb8c52059401691c1019e4d740d0806e8cef032c032806b0cee18a406688e90a421a1a080c1a302011b6602286d88807013c0ff41af835e100c3e547418a9e15b40df440386921fa43a0808300fa1ffc20187e28fff1d04041807d0b1a100c46c47e991ce16343f441af8f9606bc19e885288fb0aec1bf42ff890e11fc17f847c835f1ffc0d787418e8221f42c783490fc51ffe041808105351d061a487ff0b1e1d043f448158b86204e15d83808fff22043a0c17d0a761d0438a82f90a8d1f2e40a87ff0f96202c409817d0a762a9c3a047ff810601f42c787fe954f) (q (ReplayFast.packedGroup 6 0x18644048617111a1eb2404c809108d226e02d84bf083122360358069111a159c2c98a1e911b03340608da8803f032c0338065003e057c42cc1150275211e0348067025514de29b882b8a12016a29bc4a70f7e10640338065104e0c943db8537028520a627584e08a6f01a4033812b069e185445384190c3217740328015004212ac62d88ad05b6093426481ff09d6163429b44a388d6128a407c12b10130d3c32847bf80b620142848419096a01a403387958ca20d3c09587ee8833016c20c8817100a1df628482688e8f01ac034877c8833016c20c87470f2a0334065851f112e22bc7c5806b00d21efc3bed08921d61df431cc6030c72153c417861511c51efe20c874709911df603380650eea1c14415474784d2129c2ee8746894f016c2848505113510662f5805b019a032c28f84a70c661df43ca85090a0a226c26f841919f91e5628488ae8efb09a434c44a7894e1a6619e88588a6f19dc31a450f89d618d2253c05b04d219dc2848505113613ac3d3449f8a12209a160c105090d016e44f805b118e203c466806b00d2019c4148615025605041a7856d0b262fa20a0c06900ce17dc2f4831a80b70504404805b108d0506414880f119a05540ea88c30a72151c36f8767096e45da02dc82900d2019c095834f00b6203c466860905d2230c25b853922ee19443b0849f0eb1016e034806700b60b04404882902560d3c42382e90281127612882cf03fd05060a084ab0f7e203c466860900d601a430d865123061d7c24e85930a9e192c46385371f190b060a0880f00ce019409d811b0991016e03380650276019c40788cd00d6040c7cf805b0646202408d84a71119016e035806700ca3b0406d87bf18121df406680cb00b6147c7e381910a1e06d434e8699253a4a9c385927b05820aa47d48fb3260e3ee20a0c80f119a182403380650282040c3ca89a311191e5603380650282046c08a87948f7f019c03580691f5a30243df80cd01820f047d888c71b5315c4232480f901e21a4414480f9812203c3df4c09905230244668269044201ac0338023002a008430e916d101207f446181dd098a227c44683b7074a36a2604cc09118e181c192880910520bac1e38305111a040c44f89a393463e9e23582be9f431cbc39f864f1f3316140ea8257053d302619288091052210630a88408eef14e43ba87770ef21cbc38f865518113e3630a856c9f17268c44b84ad11993e2655881fc815f02840574e2b89f238aa04ac0d901290c76275831c9f0b184c3a246b18d621984002c073000a081a0e2c04903893e0e16980d09f0307bc8a546578cae35c21d9c05507653dfe2618a9a9efb130c29a4f7b835a14a2328c65122d13dc6028805502fd3d9606785b49e7b0214045842a9e6f1cdc7904f35825a0c6a798c615042636ba070c0e1014d3b0e76190b306ee404a6d8cdb11589372e2fb85e90631365e30a856888ef11cc23b8a88997713e408a8dca993b0bcc5444b099b2e327465d445f8182033422f4ae784ea0a8a502ca05161127b64f68ae69e530bac26b4e8b8676291232fc4bd1d15053e339814f0cbd3c560458f14916f19cc03788b70cd9138e2718f27887e147a16fc0bf05bd3c7e31a92f90305386628f84e284fb030c70c414f9526053c13e86709e3306845444f15871a00c253cc349067a29e245bca93116d09962c182648fbf00bc015862915121f7c067936100dd3c262fc83049e0711541f840f3894203ca428c62910a1056e0ad84e09e0304bc0d54a33942a12e45194efb8c2a3a5c2fd4eaf9d5e2dd277cc50917ed376e99689c29a3b3474575832513e133d66ed8cf515d13b1e17682ef00613a5e1788ec6955b01a474b474980a21d2254ccaad09722a620d3c1a702853b1e17980309d7710fc22f4d939d8e128478b4d1d8646364a64ec509193930166028eba95db34745764ef782b6060276ec46f0a1645ca629cdeb0646314a759ceb3185d3b4e08983089d9b0d4c5a94df39bd6314c1918df31725314e6f78c2f0972314a6f7c4bd1bdd3b0e1b5836d20153aee638850b18f53ace50a8321162d3abe1a98b609d57056c2724e9d89ea1e9a736c6051cd902be27d80ae9a8313bc26f4d1d9a3a35046294aed966e26d41938aec9d3714147074e9780ce032c74ac35d025527566ef89d5159d37de57b8b4b058a26fa6efcddf1bed3a4e2cb91529cef39dc6164e8f896e2c8254ac4bd096e2a526aec4bd1ab93a2e25b8c2298df12f425b8c6e9d0f03e40c0458984ae0f7c2c44e8381860d7a520ca4116913a060ef81dd13492a362f6915e888f111c546447d869e11f25e0cbc106462b2a5e0cbc115e539ee30a85649cef0c8c58a4e739c96452a609c72f182539c67b290489cdb18345d04813902616fa735c457089e0342673cce7158d09fe13f91689ccf11d46d74a278a7e289a108c541042215a2732cd9d0061398e25b8b1a9cc30eb42494e5f805e07ea517ca2f094939760ed8e409cb3451496d4e5586e614a2728c12302551d763ae875e9c9707ac0f9803084f7165c13d49fb93f62cba724c323161d39165b48323158509fe6aa876084f709ec3a6872f0e7e1a6c13f85849c83186c88b869a836306c42044e3d864228aa31dc63b0e9538ee04e898c951b022c546499d83ba2672140c4b9050138de37687349c6b49dc34d4d9f89f6) (ReplayFast.packedGroup 6 0x3ff411682251dc5056e28a815a84e700bc13950478b16444a6c0c58d03e23602820c4751e6140e61d7898890b321640aa4cb58b1e0a92200c43b082e100264bcc970a1232d265ccc9b19711dbe2f585f90631133e2c6858f08c10f9e29c876e83630f9c0d884ce9a4311cc302839f092612ac1ce8d868b2b16542de4adb89623482528ca51067e2b6a743ce87027540d6018910b075a2fa218ac5f70bd20c5a0b9c17306291aa60d0817e8cc71aa43314e3981d238e2816c46109e61192812c0eb2599360e1788d831b3909961598264a047172423241cf839e09d2810c0cf01861192364c0dd0d91407e2af8218a03b0a241705019824604ea094c561025140460d281309faf08fc1bc4e39a23e00742cd4207837a0abc11382069b6b019407380d08fcf063c155870a87d308fc3f3859a86df0fa40d9c36f031e06ca04bc097030d2b461a8833f068a2b426b3cb6d06a62d625adcb6f06a62d6a4cfc5390aa91d76617896f020a2bda0adc4ef02b50d461a1834906a110d63ae916881e710d404082b301e524466b389b6879f01442ff83ce8fe717fc7d6412180aa048228ec5dd0bca0c6a21cc5d10871012e025859a887310e473e851d05a217fc1d88aaf08aa252468d8e8d07aa3a8228ec4390b1a39f47cf90090036015c57344399fae172475883d31d1a0b54168899f122217742f287f31b2a0c6428e808505160a5405d8e391c0637747548081056608cc21c873a8fe710f4097914100520f8228ecfd71a9e035416a82d1133e0f4c746843d122200ec2ee85e505ae365418c851d0fe61a5a28ec2892712380c0d082330a3a36d27ebc5e10bba179416882d50b1a346c4cf85c900921b64808856305463a3434a83d11fad1fce017801d0fe5404616882d72017166c00e8696a01301447cf5005871a0eda7fed03304663bb27fdc35316ad26ae4d58d7913ed1fde26385168fa7006c01783b68f9b0c8c3d546bf8fa61fdc19f87cc894f0b2425386be9fef11ac258848082e3021404481708fa70cf41a487d28593021404482c8894f005c01384a703f9386606480c70116021c70c4ff58b1e44627f9c5ed0bee158a7f8c21304a51afe04280890d7d2a962f68aa49fdf07bc7694fe98b1a1e9a44fc6091b0d055e016847902ae227c26f4d879b0e1e4a471c11502990fde1fb851309bd038e07180a4836f238c0db4fe58db204ea7ebcfd706353f8e2fe85ff099205127eec5e10bba17f42c08577048215b27ebc1371d413f5616786d89f9f0a2c9604fcda5fe1cc27e5c5fd0b02084c2bb4fc58ada15da4a4c5fd12913ef61e98e749f77171c2c042cda64e0b32554c4bf1415267e2fe860113a91bd64da8b2f03b629420ecc99f1552076451541c3881e1bd42a540498c0201240fe81c303f218bc36c82cb05413ee62e885809f6b105c072843b08c13ece0dd82a9040d3ebe1ea8e6e9f5b10841d84fab81c205127d4c631035214d2691c5fd0bfe31e254cc6010bfa17fc6f58a9903be348c6454f9f8bfe1cf271ac6d902891a6671a82c286170aec34c400f8bfe003a0e6c56d039a0c2c2fd41cb842e072c8a54f99872209823dec01b0f793e5e176914a9d8308cc11a8e299c52152a42acec110aa3b8a760cec10456089c81e4ec1a06608c4835405f80ba017a45bc62b053e22da02fc05f00c63b027c5c19303163afa18ac36f05560c52797c6330305245636482311229143e2ff86290a1d28be304850122a118f63068a2f0c793ca6235860d25b614242568a2e9b5318cc15040e1808a038267ec797097a361a609d14d181311ac8ac44cf88de133a5f4c4f9092509b62ce826c97a315d431349a5947226fc0ef89a4918f07640ed8b3e8d9300e446341b383661a7c36449a38bfe0cda4acc0290769245699382c691c74a7c03948cd831e3e5a463c23100e5230e0758460915f030c0678460915b130c0a2488d8032223244fc1a302bd226e1888378912b020403f8f2e911b00b41da487981ce0e02431c1f90dc2216617580530609211e21c8526907b2d8c1918abc905f015c0ff482b9d8e00c40868304905311ac2588bd0902718a427787a6901f180479448098b2e304c34d476f8b7a1dbc2a2480582360c223e0c3a5097a1efe6c3854a89b3167426c864e8f2b0e4c2b6477d92d223f43be82cf122a0cfc4ac477d870225a23a3c35706f11bc637787788d3314ec36f86f11f32151a31cc5970c0a0df41a782c30ef2195440941278c521f0201ec03d024e0492253c2d103fd127e033806510b109a638286e6803f007c134805b08331824284917c803f09a464284190c3212ac06680cb0a3e01a403384c9104e04ac18d801f069e17e43288829094d09a6134849f100909a641582690d32205a29bc77d00b5127e19e883c883310642558c8488331efc20c8537093e09a431c84c90e8e106429b849f019a032c28f826900b601ac0338065203e216444a47478a6e127c3df8269105e18541e088e28c730334065851f04d2016c3ca85eb00d601a43a390eb2112225c31c877b0e023dec0f0879e8f7f14dc24f8269115d127e29b805b105622bc309849e8f2b016c43c87bf04d114de20c87950a6e016c3dfc50910c51e56191853700b614244024537883201a4033853706461e5229bc06900ce203c40f44a581de11c42524419913614dc3df8419064a)))) (q (q (ReplayFast.packedGroup 6 0x12ac0e181d521360cfc1a0890d0746245a84dc33f06821efc48b4c0f859604ea600d061045a3bd25fcc11b06120f1c177838105962ac409d8be3a0220df25a9c1d70b0128be08d8ab10de51e9608d87a50611247611e8fc48f4b0e04165814489230d0419f891c8387046c55886f30386161c26187a483870f1c2fc811b0386124c27584910956262484f85ed22f60c240ea8ab1145e303c5f18bf718020e8c0d88c16945f2d4c5fc8a2f17e12d4e5a98609145e2f7c424c3a30f7d070e08d8ab10de60f1c18482ef0bf2426c02b81c310922d04850c1d708b9212640e80308387046c184805715621bcc1e382ef2136070c85088490061428608d83c70bf22d045a7907394f60d344ad41c382360c2455886f3078e0bbc2fc909b03852d3e08d8ab109f206040c380f920e5070e02b839d03aa20740188b41169e42840e184f9011a061a850ca5d069a24e284fc11b15622d5a84dc2ed078d0f6e29c83da8deb13e424a41d983b21bd284cc633030d330e984829e964f2c3c1d08b0096332c646618b26a12b0d5c1be50918bfe31e47505089808e448a843ca4b14e70cf45394f3380fa020c7995083818e0d72835c08100fa020c7a8505f89e21252829d10b0925408e4e38ba1064e2d9a7e9c2eb06313ede1b683771f6d0e66304906a8117022c1cc90829f4b18a42fd847b88f611e40184f95868e0d045a64f8b977a27341938b6c9d7b23bc49d832712990e661cc880e940b28146104969896212ec50c49658466277a49bcf8512d225944668963126e384a6c9c5390e120f6e36f86e30dde15241ed82270aa924de1d2896a919b184c8bd419986820cf449b41959b263c8a0c9cf8b1d92063475e418b8316064c0c681991fa5062e466818b032a3e72466c8cd1f293e660f7830880f3068403c4c6b81ba017415684370fa9319663283a518d53df65d883c1172d3db629c81dd0a913d3e873909b0b06437a77bc19103363e92484c33d12113a3e188821e9cc30d345394e45834a0df4980417f82fe061c2778f189c6f03ac2324d9d810201f47a74d5b8ae2174a134c4af229e09a41ec4d39896611bc280876a9a57164c2a84d27895604fa692c0952462497a4acc01712b134660f481f100611b0606a86c0999f34945804c579472315c1908b3e93db27b41918d2a9707332c6b98cce907b20f45c14c138bda17946094935926a0cf41a5895e81f703ec8084c138be617e40e74bcfa0be139207fc0ff02c924a656b83411251119e600833d16590da6328836908cd06c628081b0978b043c08c8030969312bc6ad45518c1a15420abc3f902ad267e303899e87db10bc1f64b4781d6408a093c58f024d0fa607383e895a309dc5684b4189ee39820a7d1dd029d0fde27483f6967702149b242b5844a0ad2599c069271108062758200912b01f444a4b21833e46b20e2c06503891e8630087a0962716345734b058c222f3a579c4ef1ded2b861788d9c872b0e2c1ca8492959739145d6441b80a20e3420d83b4953f06849c44a578bd62a7a4a7c5391a711e2e1d484bb1f311d8e25f85270e4a1c9c3978763129e1e2a121c46b048526ee15d85c290e338dc8804007800e4bec57947578a1221c2199c58d001d001e1998b49000e2ccc20c8b2086672c840038b330a121d5c19948d385b20e023bbc3a518251dbe1e0850918251d5e0eb89ba8c77167431d46a188d22f143b74333968e001c59983330ef638345a084c1098a2cec1408b128667001c1998b3283a708540e945cb8b3a1ddc60845158a2a2f5207ec0fd0d42123a19bc4c303c1001e5908acb000e2d1c7c28b49054e1d9c32a92fb102a2bca153c60d1a31024e1538d70800f024c0038b488127131c04987570c4d024e04985a711a5001e00384f109e62c4c58284bd066d001e0498535095645a43b386e30b962cec22a8b05074609fc1ee8b13000e268a2e5c58b16762c145708633012614d228accc10a891306308915e88b713c47be409388aa2c140498b130982116c5a4833784fe2cea049c5ff08aa024c2e585150352385c03783368b97024c229850f0a41130622d8e8f1691116e7c28aca812713fc2c5858d16762c1452b8b210c1a024c5a483a30982187c2e7845b0b962d040f383c121ba430434687bd1eda20bc143905289830e8c25584c11626304c1e08d2681272c842c58b051676024c570c4ab04fe130c58940938c1a2cec2c68a570b162c1429185bb0b9e172c1d184b7069a1efc32890c5204e076c06f8092948312f413f49bb94ae0cfc5704933948224cc4dd832715e533865668b7306462f2266fd08719be168467050878b2e167466e464580fa017432250238882408a841c859105542060c8818f0ca141f62a082748c7718ec2de43e78b3a0f9a83cc4f709192a36546914a8e8714e43a1507381c204ea0bac1750a5141be5588155022e1b82835c4b51c8141a61ce889e98cf0d4c96d41b389f2061a049c1b30125242e1d283a318cd0afe2358609057d1b2e365890b06762422365c3450d9541961a683411501417e0af81650346137a82ad05503a2280282bc00d228107461d081d0a0ab0e940e8504f8ae621a2824d2770f25141e11f8218859b03744ef8377059910c62188506809b060c02681809faf3f5c0954e6585d6203c732416181ee058269ec04d1a793b367668b669ffb) (ReplayFast.packedGroup 6 0x61a4b4cfd70275137e23d84de81770df405d853492ab030c170494f93720cf44f2492f864a2d0a486c969155123962458db691b727d41a189b4902f0d5c40b48d78a123dea46ac32316211f963f2801491570d0c6c7463d88d6142431e88ab0b5122b62d48f291157040c80c46cb86462c7a1ffc6cb07fe0d041a68a70914f006405348a5993e32ca44bc13f2112050a448c13f028604442cd484190820d2419e8994809704ec025849289cb11cc2758bcf01ee1392442cdcb0ac521064d4833f132120e64ce89b29057030c70d4827868e2552412c5ff0c5211cc2fd481d835a23e240bc12f0255125627b8495091e12341d6871c892b13dc23a830b0e3a0ebc24a45138a82144a2fac51f03461392289c5f50a7e1c7424743ff868e1b2a08ec11502390fee07b816485e70bcc79a43f78a26137c1fb83fb07fd20065df8b1c8fdf354c49747ed868e0d2c57747db825a00c222fc2eb1562117c8a547d998aa0c8c59c479f8b2e16f2026c4f506fa075c1b081a108aa060c02683f08b47028427d818283671e7c05081b280cf165c03345118d4e14442d140c189f603023e4c4f30fc11f1608a8187030203843dbcb2102751b6e16c80d08b0b1cb436d85848f67046c55847ada07200c23cfc4f9091e125423a879e83cb0b9414e411f89f2047c0f286f51536015c3cd411d823a161a3cfc3b500a301440c347918bea41023c7c1a103011e2e27c8337022a130c29a81010301005600a90528f0300547d2447b802a11ea045c01501151ce600a8d188e3b00545e2470b802a2a7a288c0150a2119de00a8a268cb30054732461d802a487a2ebc0152049161e00a90348ad7005477d4537802a3e0a299c0151055147600a8f1489ab005476344cf802a39aa24fc0151d2d127600a85868177005405d4405802a101222fc0150e71034600a80d080630054018430b802a442a15fc3a9129d0986159870a83ff0054812838083ef195440a41c3822605320c2c58f0f4d05061bb852c827b18041759056819b0ea43c585d50bae1ccc2a240cb9aaa0982060c0a1015e06141ef84d480d745b470f8ab080d3163c05082a280cf195418585be80cb0394230405b802a39ca011d1651ef500861d69078803f085473d4015802a243400f80150c3a209c00a890d0a6e0056010806900b6008c00a87b7096a182430d87610e0a019408181f711490196034802300ce01940e1813c802b01a400a806b048e03040a080cb03ee03343c7414180d20502060c06b002a091c38e82cf00d200840608141903a007a060c05b097645a43b087050182040c065c309003d030632387db069a1e42034c01500d61c740658069048e211406040cd868220e2060c021190a12ac8b4806b0e3a01a41678b5f020622b4060880106921f62060c7610e0a121c1d2871d05b61c7446b863911a901a6011802116be040c64284ab115a1edc15f87b2804301ac01187c90e3a0b3c3f680cd0692205a00ac0c100d61c7401187c9059e01a40328251002a00840ff80cd80d61c7401187c9059e1fb440e834d0f3d0306642871d06fa12ac060919715620554420810302362242060c49f00d61c740348065002a008422f8533093a01ac0118677019a03043d681410c6a0ac426782e088bf1c7403580230cee03340608e3708be0b6c16a84fb011e05043d6449f80ce019409d88e5003d0716279831e83871c7424f801f038607141a08780838b071438e41f78236007a035c3810e39008e38e83810442008c2e8865880471f1401181f700460334060902c804701ac011879f0e3a0d340eb87ec80471c7403582210cee008c00a802109ea0e040fb81d70fda236c0fd865903b615ac4d18635112e0edc6bb41f7844201a40328015004216047fe851d03f901ae38e8a2f1156019c0328885064a321409d806b06fa0d3c0fb88271082229a0fbc8ab00ca019c09d8103110a18240fb8fa7104907de5178325190a0194033813b00d608840aa85330a3901ae38e86770fde23940a084f50c6a0e040fb858d00d528be455806700ca13240a148ab915a019c032801f023604ea453c8a72306168445541e5823e07942fc848e8a3b1c7433b80150042147418f484582aa1baa2bcc22319ed14761c0829703f507de11080c100d2019400a802105c207dc2e68ffc828301a4033851c80d7050411080cd00d601a403282970b6a3ff47c68578903b019c032881c8cb31c740348065002a008432c88451ff914561d285390a2924362638c84915b130c642438789d60e1a42ac57910a9224e0508cb48d7b14e435e481d822604ea38ecaad103a0cec38e48919122229c4148892912345dc3b0872f0e0a2242452c7b71fee1eca448c1d50c9e22947fb8890910b12f425b8884905b08a476c481f8b021e96260857a8f3b163418f471d819601a40338e95103d0f1e6a28d5f14a507160e28065115a007a0e2c5ff078e0c240e187a5145e2ac47cc85f90be617b42fb82ef095613144868e4b038a1a5c24f8491019620b438e879c905b427c30d80690b76426c4168e32a13f18244134e339c661d9a84dc0690aee094c15d909b0f3b0d043ce509b969e45dc30d8609114d2d3e2058766921b3e641e385f916822d3c3d284c5038612447cc83c70bf22d045a78ab1121a1824531834d128124361848f99078e17e45a08b4f0f4a)) (q (ReplayFast.packedGroup 6 0x10c62bd8205937610c2058c0db036901ce19886cd0d76478c33089df00e61b040588f39040a3cea2f4ceef1e22160c78640d783260cc436691e116c626ac06b81b480ab015402b8308886310c4595892111a6211443486210de617ac2f4805b20421a2c30e839a977f2a3409c8308908b40841c0824710892ece01d8f4293573ad43578eb688630ec4110836305ea0cc4367938b086218842f389aa96ff3c6c77a85831e4910c6218824b070110c61d8841d08611f2e1238380886324841db838d0706234c1d88407083e44cc3d386870f961434218867c96c73afc3578ec8917f1cdc45f4b13887e14d256ed0ff2152160c87b49e7a1e643a42c1909c8ecb326c3b249c18bee0e6a3cbc3a51a5e1e5a4ddc3811f0a131c54682cb148926ae20f841d0f4d070e4c185c30e9a1cbc382869b00d6070a4c2ce3707011d96652850b19710736300856d039a2a743b249839c12170a4aaca13146e35f451045cb990631d45088c8d190e14242e5494b895e32c2474c8e9097212bc65148e991d2320a4a0c74b1946320c6648515198924fe6668caf0b52323a49dc3a51c462f523a5c5c30e9a1d2c88692db18ea1e14654482788ba1a2c209839a8c9b209c1a089850c9a260a413cc0717fa1936282828089af0e041be895506c109a61d08268866f045419b44b182ae127a1cbc4d70cee15aa1b4c6070c1230da0e1c50918e5024e1b48b7101260d1c4a540938126070c326409386d22dfc1cb8b9d13562e3c25880928c9b0da45e0439786d22e7420c8bb285af1b6474340a585ae02945894369872e0da45b683451382299a1b4c397104e0da432684f502263b4c0c081d501f2349c72041c383862a3a25dc34712810e5e1cb861919d6339c3028cfc872f0da45df8ce706d224ec261811513ea2f4c37a4369951e0e5c1b4893f13822dac25d89ba93830cec193864d1fde27024ddcd3316d924fe5b28347064e24fc7f789c4872f0da4413910513ce2a3a1b4c6191b6212fc1b483970e7e1cbc56e83510a761e4c34d839d03aa162449d48278c121864413493b92362fcc55d436986d21932483c90712750da64dd836906762a3c7f7832713810da64dd860506862b0456284b50a120da24ddcb6316da2dac5b38dc9096a26ea5ffc5bd0a5a149c2e18847055a06448e24bcf8962032a5e6c2431855030636b8981020603025a0c089010a0a8a54acf951d79291e5ff8a4694fb12f425b8b0a92e312dc4b84a5f896e31da529c4bf096e3282523c6010b1a3e640f782d11f02411c08b82a505ae0292413c8272045279e08d86191f3220145e78f8a93770e8c6c3479b871a350219bc4f5030e026c0a6833709861e6c37a49ab89ea04542618dd692db30746aa8c228f3b18a4274879c89ab13548a542d78b1a0b5c609829e92cb35e44d581db148d25764dd889292370d1c1a1891e921f0d1c1a2890e920f0d1c1a289068d6b17f435a491789861442066c4bb0199172e30585ca922b0cfc4f3401f8a82007a3f3c03912c9055e2768156861b01fc79940fb861a03ea3eac47516811e8602e87d48cb3180432c41b781b606da35ac6b50f410b3611a82cc83a3101c0e840df81be1f9a1b7c0df06dd227e25b889e8d33037448a465394a62f0a2c4c0690b1202ba122c827048a1854175821304b605548b8831703aa246448b834f22f2246c3028698848b09144138bf90c3225743298c7892bb09144138bf922f21db44a9cbc5123509164138bf90c32254c1f181131da6194c2648145027e091407d83788ca7044c1be84f50ca5254e4138bf912ba24644a98d33122d25763b6882692a7254c1a08e6092a7254c19f890e923324641a6833f12b9246653e83411231209e4b684ab104e0ffc1f185f903c2197c1a28a94904f07bc7f78805097a134a362c6c5104e2f324b6c96d07fe45c4547496d83de3fbc402896d09a634cc4b5493b92760d3452f4bcd8d8a2f325ebcc4f1856191c61c496395060d344b1496d992e2f5c1a0896c992f0d1c19d895c990b439487883d31e452ffe2f98f8097b30e945bb4bd3896e41a25e7c1d51c812f1631c8d5c977f046c7848f7e95c7429c3cc908a80b7135402d4ad5937a0cf44f44a8b867e0d2457149979b9e0d241a1899694e729cc525833f15a929ce1a48a72915722ac5458d8e96bf351c525834515d12b765b68ad186862b1a53fcb1d068630d2060c39d0181245e839833f0682245a4b5c96b12b60d1c5e94a5995c60cfc52c495f92be2f6457a495f86760d0c571491b94fe257c19f891a94ff0d041a68a7e92d70cec1a0896a955b3434566405b8a6600ac02d4aa983520d821c2c295070929161be81a5910606940a1492183e619fa482ca45120a0cfc4904a9fa29a25fa54dc1051fed297651884b51441289e0a280f50285229668088a4833f067c0bc813a91b3026c6c0488191b22202479cc970a0a2ffa475ca2711e60d144754a5396de0c8c564433580f2068419a83049487294c19f833d1485294e52e83491571268e4d18add067e294a547ca8f068a0cec52e4a8f969a0cfc52f435186a22b447458a46948b0d341a08a4494f700b42994a7189ca0e7a517ca8f068a0d0c52c4a27869a0d1c4cb49f596ce0c8c56049e7869a0d24490490193ce0d0448049b3896e12f463949a3867a0d2453d49958cee15924c8c04f00a6) (q (ReplayFast.packedGroup 6 0xc0413a8193084d05661db838d098e18440ac87eb0fee1c8465b868681170e041f281c30c3213241c0808b0409070e0ea8073038632c4648893b19b1070e04580db80e6131c3a986210bda0c14081837d07020d3c15d8941127d022e06d808b0b0215ec30884d715620bac43181350635022e2c0857b0116131c2ac41a5899a32da0c9c37d2022303a05ec10d06fa0e041b084fd039a031c33b408b898e18440fa81ed04ee0bd4039836315620bac195813506fa1b3c366831b07020cd49c5927d23c215742af9309131e022c11b87ea81172ac408680730116017c44a845d130a101c216913d07060fbc05e81a503263bc41308f1c834b1cc47b183d31ed102c63458f36811f015c1d883b70f92397a039c073011e07ac35c914b02aa0c24176811710f2166c12280b1043e093a058c6b90612045c0aa88790b36088409c861906c60bd411f82cf15262b8c0e18c78811f01cc058914b02aa0bb40f5808f048a087c128408f80e602c40f58309022e452c176815506c60e0410b808f1ffa0ec4071905506fa406c7b38f0f00f209c47f6408fa2960bb42f981550c32180410b81a50f9213cc075808e834b31e42648f21204e416484581a50fce436432d91e3056907ae06d8072838b09bc188828881f706942f48378800b037415482c70d8e4a749538004816301cc06d82f501f609140f581ef0162050c0f98953038907ce1298e8f06f10716110836304721e52058c0fb03de07ac0f9807301b6190430c84c907020df44c789ab04de0c040e2861909920df44d5810d11a6091411080db0c0202c41f04415928a133c2c843e18c82185c2d8800d128a164420a81c996fe04f67a783d313cd02c630c84c906fa26ac09a80db06c60bd41ab85b106521aec33086d10d3a148c298861d15ba3bdc05840fb80e6036c32086010392050c0a28a2702060c0402980fb07020df4522831302b20f94522838101b619040f687c9052e04f418f84e91e6e26cc5e28c6f14be242c236848481f707240a2805300e6036c30c836305ea31e479080fb14d61b84144d0a70f2e422a07dc07301b6186463c8f21144e05140a1836305ea07b407d8379218a069411a889b04ea2b8a07dc07301b6186463c8053060219043008289214e03ec0ac900521ea0f842c180b921f90f8630a8be2839301cc1c083e50c3213241c0820501b718642bb82450b0101ce06d830902aa072409c887900e6070e1be8361251206a433d407381b6452c1848117039221e42cd8139038601cc63c8381044217b42f985f906c6180417a823f039e2b8a0e4c36301b605540e18309022e452c176807305ea0f84110825504a20cc416c82cf03921b4435d821f01461a7433086b7044217dc2f683630a460df41b0928909fa374c0c48393016302c45bf43e182aa0c24081914b05da291425582171ffa1cda06dc07303860d8c30086af044207cc0f581ef0f32234c1c0837d01460b2c11c89ab04de0c0408680db148a050c189937b01660f8466f90291ef23c941388ff887c3107c8c0853f0f95036e1b1837d1356148c17a822106621b4434e8073038604d41f08cdf0b6240a47e88f2501b622ea1f0c37d135604341c088d3014601cc20f807307c1107e89e91410b6a159a1f0c6410a4608841b1860105ea14fc3e583e1038b0ec420f81c487c317ac01483310d761984368869d0fc64dec1c983e116fe0624058c6c101623d023ccc6b90f311f8e29f8567125a0e6a3e5c00d0ad11e660e184c90d5e01cc0a1879904a60de444d81a48f33070c2648c7906c60bd4357822106621aec3308073131e3c843608f748d5f070c039836305ea1ae435783810d264c1c66f85b12156423c7928797845a1e623cad30715c51abe35783808e6f28543cb8a388d5f01cc0e185fb153a1adc1be8a451356014c10281fb05c200bc062848b1b4908163208601040917ee3208601156221641758615021a056407d837d0bf6050c9bd87e3003e04f42b345fb8c820bac30088590c2a2ac409a831b0dc2081614b894481f731e42648f210e6e035e21e8e3680e70e0435781c30bf60b3c49082d901460904125857704420d8c17a83310d761984368869d02aa452c2fb85ed0d6e148c1be833501f613f406b856d00e61b0439e82048d6f132452246af8f9617ea333c8790b3517ee0e18580801b003489e9056827b0bac300813d001a44f22f4c1431c8a220a0e1c50d038621a44dd855986fa40841b0450d8d722efa218c235046608b4815420580722eca0e1c1c306fa26ec0aa92891309070e1be83811356045c0868431040a070c05f80c505a619dc37081fb005e122c58241c3886218448af89ab026a0c040e1855d063613f694485b483870e0410282e103ea0a5c0f6901d06c626ac08684310c22457c09a83010206263c0ea82f50f2a0c6c19583350ab21b3c366927d23c2070c28682378d5e199a0e1c20304ee0aec4dd861122be12ac300831f02b2022c2fd8469130a180406487810a2e13f420381c30d6e1d3411b873116ba1d947b78f770b063d4a11bc5e9046e21120e1c72f0e0a1a6c2408c89038631fa422c955038621123cac2e103ea07b43089191145617bc3ca88b4945718443008a2b20ae344433b80c706c128ae30080c9227a19dc00681cc93570c1407d813a908b28ac1d28a0a884f0ec43f084271b51) (ReplayFast.packedGroup 6 0x1b2c1b445d58c32314a2e7c1351b95172e6f78327121916d667a8dfb1a3916465458aa08b0b3e4c17e905c8acf08fc0a14559822a3eac2a2c4f91b81143627c87c489cf229c3e744e589ea1dfa266c905122a0d2c48441d385e2074a248c24d113604ea243cb15161638345864485867a29da231c34b067a24e21bcc4bd08b106a629a83790352148222cc927069635221a6c34d06962922228c4bf1cc510d67e686c0885b197c1918a7c884f3b341e08b5a883f068c0684413897a2602202c1890cf10ffe061846287f30c6c09a8ab087e7182421a43e588f619620f2c089010a02fc0f243e1899215fc86243858b0a1a6a177c9db13c6278406689d882ff0f8c089830905de0e041be817f009e0e1215fca37057e280a048cf2101223dd21dcc8ff11fa23dc06688f4870723f41a089e086572f9413f8bdc8383016c10d81c11f2d0afe5098a21057e28f212dc32b12de0d045ed405b80b6096a1b0c4fb08f60fe46a08eab1e4d0cd697e818280b745c402d433198ce32c212dc05b04b6087a195c34706762582188c01706210c4e1e0899e862300a41db8f3c86074bf48b784e08603186463c42ed9ff62daa163c3b914e10ad66b985a11f421dd20adc15b01a10ac621e88c285133f0c76283d31f8d00d601a82cc847313145e841cd851208e40e6429d88220ee2144d0c91e0a0f5486641a7834e220a11cc3d707a23c1a0f7d00f06ee42ba0f1cd150855070e2fc89c082e3367c2f38d5080b7016c7f78003151d02962578c8a80b7087c7c085ed014a35440e1892103c6163c0b8805b03de06f42f987e10bee17e420e88268387248410f81e30b1e05c402d8f991f020bb40f780a5037a070c1fd80030bda35441ad85731b5a304c09c81350fee0c0c151825103562cec1e288e51fe5078e10f81ef1f0217b40528d5108ba06f62638a8c81c740541bb90b4814b087c0528f810be61f2407140a981520952071c0a5043e291c10f8f99020607bc402800306b60ec411c8093046e038c2bb8cdf0b62439a071cf8105da17b42f985f91f3207bc490860105ea15340de80e3207d06f669e816081c709dc11080e304ea3d6c849803f037a078c35186a523c6197446486c120da0fa478240a5843e3e04052800312420bb40e181ef100a3e64081835b0472024c2648c790a2e2c2486b426f87221d3211ccd671d5e098413783a5090e1c2437b86df0ed2186c2ea8544814b087c0f78f8105da2484052845c846f08dc11c8c8a84e3131c5e8426f9d5e12f4130cb6506a62d420e1c1c302ae009429942458c9e192466e423987420e94636423787460e94634421f80060ffa102c90f12c507ce6658509195907ae1dc84e4839b3c2c1e990d08387055c2768e1900610696305863a832b011c1844161839e0a720acc5810c8104f6248906512c103ee12a855f049903ce30287be81b70314170400d917e3cda001c003001a1ae418440038226000a06ac3a51c2502f627c84fb0761003600181130019000e5fc800281531574126408b817e0b8203ccf23045a4232038c6630d0901565ec8b7c800701540e681c300aa18040068003022e05548a585ed05da18842f9836303ae45e41c0837d01f60b7410b80790992028c7fe90470762415402fd01b1fda3d9c1388f0e800701540069179000500364d5837c80070c040868053038601541b1860103ae0e041be826f05ba000c0a180fb1c8a003402f80b90c4e1a2c0c9861d13ce0f545bf405f85ea02f2006c313062217242b285ef0ace007c00640038c0201541c0800303ae116422a85cf128a18a470b88b4800704d426480550702070c3a9869310d218644c782dd06fa075c137836305ea000c0d081610996021c068842d0b92101434584510c3a017c03883b30706022c5bf81951739022e045822d06621b3435d91e30cc21b040548f54811741ac7a5908d20024214830908f01aa06442c183f305663262038c07116fe3bb45c78f0f1e2e3c941d0808a80e301c411690551e9e4374873854f147501c683b83d320fd000e02a838103861d4c34986210bce21a430c898f06fa075c137836102b20df494485b915520d8c30082f5056209f42768413083a01c406d8b7f000632140d28ed081b708b409e890080e3036c0388b7f1dd60694773407180e20cc435d86610d823d2a038cc0100e232147d8908f01e641fa0e6c6b90612011c8bc8666838b10741d841c38702174402a4159a5120f3206dcfdb1fb20f4c765408b8a9e3192039c073045208b477e40739dd208d4833405580aa01cc1b182f50a1a064c1c082cb01ce05548a5830918260fa402381390b3608841258ae280ab01543b6808a80ab01541f28380817b0714790405580aa02f40aa8a44817b036c02a80bd00e616040a281030c8205643e483b10162064e6ae894b192105662d8858111d243f466f86050c361d8438280b1073a121c2e58c8e81b7015405e8a450b0217ec1c040bd8f4a189a045c0731231015602a830922960554045805522960bb40aa8073042e3ff44e8408b8bda17cc2fc857b0b020df403c838105760df41a78073098e045c081893f155202f41c984e70e96320c3268cc480ab022c02a80db1cbe0eda06dc15901160ec406d84c90c821f2206dc0db02b3022c02a80730c0215ec2c083b1076e00bc01681fb024e05940ac85f305d6))))) (q (q (q (ReplayFast.packedGroup 6 0x5f45eb85e918e905f636b8ff7142e0c9c61840d3801e0bbc06981d71a3a03fe1a68cf481a7003c17786cb0c321b1430a83c303ae347457685fb0732182430d8509143e1d843af86510e7e1c341a782b90d4224cc29d889f02fa16941ce898920f2046409a81390b9e0c6409582e705e2127c80f8759073611c41fa8589096203fc28b818b051206ac90280d301a10e660ea86191a3a2bb41cc89328787075c30c86af1a3a0f0c57646cb8dba17e2362c619001e15f2177c00f054718642c042438e62186468e8aed19ea1824121861a810f021c04480851e5e0a8a10fc2ef064a087a34ec027002e07f2269c4d310521b12007c76d001d0d8678c83610061003e00787a500b61864471842d0492115430c800f0f4a163c471879500b610b412480a109f615dc1098335866a133a124c8e304920284203822104ee13243418ff51a9610d46894249849609244494335825e0cd4095400f8eda1e9402d800f0d0b0cdc21691690ec21c14397805b0d962adc3cf400f80b617ec00791690ec21c1439785fb0d0a0c8c34e87930f3d1a761d283a3183503ce1d186ca801f1efc02d85fb04261e9408a84f9197603cc3c787c90f3609348b4800f0ec20a3414c872f0d3a0e742a5879305f2001a3cdc21300ea1e3c65d8115036604dc6ac812b14ae1aac24f916f1b161e6c64e47c98be60d746dc478f89f20454097878f025503ce0ea81e903e200541ce80f28f8b13e408a80968f7f1efc02d80cb86d210b436580cb17951efe3d286190aee0b442c6878b0dea08f410787ad84ea0a7a37ac05b0bf604541b486e91c82361c0ea839d049a362c37a813714ad1ba62fd91690dd21d7a3d2c76d08c512fe25f806780ce21f225fc4bf11cd1ba637480068f3f001c2fb832317aa30aa3ccc2131ab2050c03a849e8e3b18a42ff847302ae2b8438e87ac80b3027c08c83af00b11ba6386910d064617ec1b48619154e17dc62c92db0a120f041a78e51095103366f2864918b60334581432b8c0a186c3af910d0ec21cbc19e82f906564b6c5f544e789ce0c8c59a8b2304862c52273cc51185a090c61d414186d2175430d87690e021d7c88687670caa1d84382864909ce05040658afb1c1a2c0a0a0cae902821ba23cbcc291b4e308a3b1c05b06d2175430d87610e0a0c8c4b6876305f63fda3b1cc290ec630b22a3c2f90a8d05d65988b1f162224c428481750c8d176630d87610e5e193c498834115bd151e382872f0c9e151c2ec834b05f612044ba479589f6021c0148f3d1ee20eda3bfc13902991df600186388067016c0898ed30e6e0534019463994860e040eb82cf0c722ab20cbc4fb0142060c96a81968ee306843754763a2d21d9c32a8db28eaf13ec4c6818302163c62214c4fb022a15140c0842908ee26223a5cf650bad1cde0888e3a8e6324341928de48e433ef47424715805e33b2374c5c30c91139e58d8b0d15b62bfa272c4e509ce2a22342c72f000e2adc3c18af88c7318e4684800688131ba430c868508111ba6001840880cf45a43b3806712691b8602d84cc88c7016c440440988c61022209c3a508250ee63de882e819b2cc40668b1083d707ac0aa83b88da318245e746cb8d960c8c60d834d18391b2e57c834d15f51b1e55b893283d707ac30c83b90d0b016c54a43b9910207ae0f583b902aa18ea1bcc9b7069623fa0f5c379077205540f586c7064a1a12363c9ad069623d21e1c5090ec507ae1dc81550d9607ac36386d1126a1b8438a874d0e9e1d5439786fb0dd21c041e14715926a1e7c43e46e18c0a154e6d9859d0aa51b460aa88e68d970ee41bc867902aa1a4a363c3b902aa075c26643c7936a0d2c47e43b980060f1a177c3b906820bba1e3c3c7064a10222a9c5530e9d0f1e1bc83c70d2723b41a089a88aa714e438a871f0aa6193a204cab90682247a1bcc37900b618ea1bcc379097e10240f5822106c619361a5877c8c3b2bfc1d1840e88130de40f5805b08a10de61bc834b067a25440f5822106c60de41a5877d22d21da438087670dc61d8437d872f08110de602d868522d21d8402d864c843f1a4c46f41eb843e116c21f81eb0a42031c24e41eb898607ac3b8421f86f2087c0aa861d0cc70c9433c461d91a21506494860914fa186c3b0878311bd0de610f876d02aa13321a6c3a50c3909fe29c87e8843f087c1a6800304fe0de419283c7869623ba1bcc27f06f22afc5208abc86f33634563427f843e09fc1a6c4c308b610fc2a081a684ff016c3b683c708b20de413f834d127918ee33188d08b2b165455b8b028a8303a4230421f83ae087c2a086f3093915061bc83c722d218ec3b0447594f229420e9c54103a5008623a80208d8724742c046b989d634820ffc6a703fd1ade2fe90908d5f27b450246a38c1a1d5a34ec49300b21f9207bc6330532060c0c380f71e311a4e34280cd11cd19263248b068d0b24941a08ad28cf30d2c19e88f08ccf0e7400a415b8d4e13d41fb815a8cc70d2c19e895a8cb31a5442a464d8e5e2adc0034649966a033458a440996aa0f0e25f852707462adc282850908120f0c1ec463b8f06116230ec4bd1bf515ae31486c308e615aa30bcc451621137e28e84de80a30444028460793f20c9457845fba20e0c8c22845f98bf20c9c3e645f98ffa0c943d845f79752001a2f4cc8311ae25da1b4c6090c0e) (ReplayFast.packedGroup 6 0x2462ff8545022a1aac04d82951f121f7c3a3847715c1019e08780910e62087c2c7808503ae019a048c069021e021400781d70c3203340f5858f09ee2d0407980ff0122055c0ac8119013e0ebc1c38d0482b3185424f8317063208543ed41578c2a00b43ea83ad02ae059409a85171e020c6429b83f5078a070a048c4f70bfe18d42f881590122463207fc58f054a0a7c36c86410bfe185483e81cf2612399a079c02109ee185407940cd810a075c08e8297097d032e1d28a1280d3032c087800f010a075c30c8c79099206ac07f80cd02ee181430d82d302fa064c3b3875f112214e4034814d0dde4434386813303161a547fe40ff8196186463c800f099206ac82c810f010a075c1b181eb0b1e181430d87610ece1c143778203057603fc0be8175064a08941898b22840731e4264905904ee0f84152829f0db21a54790908b05521a620d5c6190196132463c810f001e1c545fd811d059602c20c9c649064a0afa0bbc0cd0576043c30280cb0e622d3c30d40cd810a043c065873103ae0dfc449834f065603320bac903137a288454d8a1281ff1814398861b0ece19542df859d0c0a1cc430d87690e0203fc3b0411d87020212065c5ff021e021400780cb0a8a13e436c864104b20e02065c0cb021e02140eb81eb0c0a047415d817502ee186c3b3875f0dde4434386817d0a72062c1928b230a7a001a0c5ca2114620f0496d85090aaa0d3c25482031ca105f64978a3c82ef11441928a5c82eb18140ba861b0ece19542df859d02fa0c9450e8177145905f658f8b3102ef14244c141758c0a12ac2288a530b3a136429c85bf05ee1d343ac872f08d220441ce9078823b021406581eb0c0a043c0eb858f0c320a9414f86d90cb2047430d875f221a05d45108a3126a615420bac277001e02141b180cb021e07ac2c782a50db20a7c34a861903ae1964302811d0c361d843978175010a07ac302861b0ebe443430c81d70b1e0a9436c829f0cb2253c17c83c71c1a24a20bad03d1dc640cc3278004823b19e422840cb821e075408e82950a8a032a08ec10f0e2a02143a3811d11c613e43558991076a050623b8d8a823b043c0ea80cb8c0a02140eb80cb0cc61762065c45114a6032c192834b1b4e23e2087c76d010903fe382854702e9032e228834b096e25fa048c0472071022610781e9049d021604486191a3a18240488085096e0a243c5818a810b022430c85f9012202140078d1d0c12185457684b50a12186c50f86510ec21d7c2c9834f0e5e1c3400f86a1019633d42ff83c309ee12544998793073a362c24981190272043c2e78641072e158c60984b10726145c56e40cb8c12186c3af870d0c2a11ac25183f30776048c4424091811234742fc8085001e024406580ff09e61854261802101e7144c6d782150929032e25b86090c321abc368884919ea075419b81ea8123022468e80ff01123474304861915da12d404888e31101024630d87690e021d9c32a87610df61864357852d0746212417c840f02ee0dcc03e8af50ff22ffa044c00f010a084c0448029018e02447984089810a0224168800f0c2a084c179824f03aa07c412980cb08a601dc068812f1ab204ac92285e5117a2202065c6190bf645a43b0875f0e5e443434d85f7000e0c8c55388751a562652044c0850c2a084c179800f0112118c353833701961cdc33b8d9707261cf405740cb81121a14231409186ba0c52044c0850c2a084c179800f0c32118c2fd845d194e022426486b71d463fd2044c6150f22362c08e89ff0421021604481411a3a0214007868b096e0f0487684c319ea0e942da4089810a003c04482d10b1a114c2dc85d28113021444080891a3a0cdc07f4089810a22040b4800f04ee088419b842d0196163c05091690ec21d9c39786550112075444980f301221dfc54387d315cd024611086a709ea05a4048823f0669032e0428881066e032a0a0c60706460c9c4dc40f3874a185c6d98e7681130da43e08e770c9e23543cb405983e20162042c36901e6022404285f9110232ec25385d50282186c3b9876709ce0aec20540f38c3203cc5768d1d096a0da40be88810142238c121417d8c32186c3b0872f0d8e1aba079c3690c3205f42ea888103260b4407980a1112607548b48e410bee001c1918bcd154d03ce0be85d5001e186426483b101e6438a0c9c88102fa17541b4861b0ec21d9c397865502820284273895d03aa170c32783711c8231620a0c763028105f61b48881022a13e40c982d111b217ec30d87610e5e05f437a8793041e199a0c9c11506d217ec30d87610ece1d7c397873f0caa05f429d869b0f2607541ce8589073a0e8c2a18be908d2192c17b80070b2a2c1a0bec5fb22d21d9c37786e90bee001c10183230626316202cc07500b1014e34e8b40801f06ac00182ef00a606ac3ce815503aa2ac408d810322e2003c0c986051c820af40be41938c32197c63781930d361cd41a386f7082625c20bec17d18560c9c50841ab801e18645a9800f0c32347430481ab051333d467e89328357003c68e860900a60a8c3c584b70317062c22a81ea831718640ea8e411265034e8c5831a80a7034c558811b22e2040c17780530dba134a029c0d31562043408d917105d6452c0f681d500a6040c300800f0d8a185433b80030f0218142e5861b1c821d843b487050e02)) (q (ReplayFast.packedGroup 6 0xe945af4141874a043a02cc01500b20e9402d8bca804309fc377871f0ef21d3c01040ed8e4a1dd40ae409f8e72050202cc01501da016c0c3904f02ae09dc02c83e7013d061e02d895e82fb12e40bbc60b0edd05963818705221a1c940aec5091c5d05665988ca11556077c49d414b872627fc2154141849e094403a8b47132904b6408872d0e5e44343a680218b3a0082092ce0d24ee2042076c01500b6003c076810f024a04b209ec12d021e04f46f3914d164904f617d83430c8e30f2096cd6b166d049602d8a9104ee0884092834310320222092c87b0111047662e83431689043e6178343162d03b663183431695027e02d8221037e022462683431661022614087851c4e12e437387250e9a211c1ee852d0b86017406e83730322368a02cc05910221cb488686d3090e09fc1a18c2280b330a41a18b1080a312e4018c46b0c8500861b3866a802b005427884c30042144404f811c8043003c00a80211f0a016c19b8c148043003c00a8f8500a1005600a80ed027a00c407688cd001e08841b1832f0d76198400a810f059e117401085b119be15dc04484950272122479290e7205200ec4ef4021859e016409c813300421e6202cc21300b6093443e893503aa2022018c0ed002a04f407688cd001e08841b1832f0d9a478c8f086cf0d4a005408782cf08ba1f5402c81410aee16c466f80891f2600c40968fd1024a40a20a0c0590faa09dc110854d0c2a084c179871d0e7200c428b8b09037208247c391b9206104f60eb86e0821f003c00a88cd027903b600a805b001e233460a4067898a36b200ac0670eda019c4718014813b045426281b2802b019c04e81e903e20c2c0f084ab022a38ac0ea80ed08ba0b442c684f9002a0e7400782450e5a1cd4886870102822c245c18e55021d050644684df09fe2e0c0be82b502c903b608a84f90bfe084c3c787c90b32061a04ec4d100ce003c0768517161202740a0858d05a20a7c08a81b326121e3c126835d02b905062bb8cdf0b6243fa04ecb090a2e045427c85ff04261e6c343809c821f30f46108c6103623122076c067022a13e402d800f073e11cc076810f060605dc0a5814102e9052e2c682d1198505062d88cdf0b09043e1c387bd0aee163416887ac81db045431484f90bfe084c3cd809d849a18d414c818680cf04542ff805b0442003c0ac836309a215148bc832f0d9e4e2c0a084070faa027424f8067080600ac0e3810f104a15ac2658387152e337c2d88577083643cc1f690f880cf04540a087d502b2151404e849f001e08841b1832f0d9e097c8bc84d102d2052c28b8b09021e03b409680670aee416c13c8f908297045427c85ff0c522bcc21486348283016c0a0814b0a1905060ac84f9022a06042a280e1033e124416c868d028105f60f9852682ef0574128417595ee0cec572416598c20cc460b415d826e04aa0acc05b001e2a442628da11b5a2f441ce8157945e0f9c455414b822a0ee41c3405180b62a42007c14b001e014400b802703f6055435f414b80a2003c02d86be80cf084c6ac405180ce000c028411d8a6a10fc08e4051801e0144266411d8352148440b812f0acd027e261831d053a29c2028c067001e027c028838106fa0d5c07580d108a60b82083c50f020d014604f805109561cc408a8e350a8901468b4876100a2027c0078841064a04743c18a4a823b210419286051cba001a028c09f001e0144083c4f9022a06042a286d90f6d027e033800f013e0df44698357020e133c272410791a6034428884f522f218a41fb85e30829027e04f830100ce45e404f822122d21d7c38687610c0a05a41b1800f08ea047484383910756052c1948a4d0d9e20a4284825f094a041a0a5c33d05f620a453a411d95160d2413d8006813f003c033849d013e12ac08a8051023a1434087812d12d211d41a7814b0ca104760078067093a027c255805122d21da438087610df61514046811504420d8c1a4833f06522c643668a1f0ca21b5415c834f06aa25a4840812d0a52043c30e409f822a156424a839f0056043a028d1690ec21cbc30284f9022a06042a285ff0c520e1c35c8af302ba0e74028841b10220804415851f04ce1a3422685871b06027c55a410f822a1cdc27c81810b0e083c40b8a8881ff185410985711329033602d906e810b1cbc38282fe80cf019c042860522e203fc32f80cc81ff003c033805b22e20c9c47540cd8c361d8400787830409027e30d87610e5e361c4278006810b1ecc033c351001f003c001806680d318a41f24067801e2ac408d91710206134a007c085001e019c3b6838106fa0b4c1ab80cd00d2027c0f586a7066e03cc14c828d01ee42640e9815b022211ea066c08500ce1db40eb8381057601a406681eb0a220cdc25586050c361d843b3872f0caa170c0be890b102103ce1d884f501361b6432086351cfa380c68d823320a90336034808500ce0df41ab809f8b1e2d042674069810a019c1be835707020b4c3b6869d052e0a5424e8069013713d43e78f1f0bc6056a034c6630a81019e04f810f001e02140eb806700d218640258731099211742c784fb010f3a8c75086348097021c2ff88e30a8a04543e284f901360e0414581d30616005436c804b111a0ed43208397072a0c3c552409f810a043c03480670d3a003c0eb811d21421cdc0fe874b003d) (q (ReplayFast.packedGroup 6 0x8c08e4015810a0224013878b001e005401181931d6502260078023182a009e0428023002a003c01381d7093a0e041be82d306ae00a42c0808901160a5c14a809a81130774044408b9c06381488a823707624132042c00f004602140ba8085001e008c6784085810a008c00781d700e9014e1c082dd03ae13e408a8545020e06042c580530d1a362a042c023002a003c0428b4b137e024406580cd162e022c59b40cd8046003c08a8b25001e008c5a58b37002a37dc2e187550e022bdc1b9852d0a5612ac280839f1659032e011800f182a0246011800f010a00540138b4b166e26fc0ec8b450052012c58b808b9bd6074a025c0910b02012a042c027005202140078023067a04bc6058ef90046003c1408c0a81130cf44f5408591c61172029d11108ed00a6011800f0281009e00780750047184c8af80270046000c3098ab1026a420c7e94027804602fc00b8027002a1a740148053010a456c2cd821903560b2416f4085802a00a4011869d03ca23347c281bf02ad014e0118029002a1ec41a187aa8053233400a80230d3a02fc00b802710d2166c042802922b608642e881aa80533e1401180150052022402986331c31022635f80228053008c4668f85002a021401481eb111e228c09e88ca8053031c0648519002e00a41db80bf0b361a7404581b9036206cc3a883a5111102163da87bb027a1f1a011cf85004501a62fe8ff4804700540428ab102aa01a40118155000607543d991710112078449d834712f50226612834712e501a6309915b22be04d406540238c26457c066808502aa117c0178ab1022e043408182770c26005409a81391fa6032c1a780690956000c3d99171002a1fdc076808919361a1c40784690256034c240802312fd04ae4bc85b718ed022609581d3011104ae602834711ee0b144c140ed9b7a0a043518c2281a716a41b685aa81970bac0694085819a184c00a88cd0196456c8af84ab010a075c076812b074a076c58d8b3117aa0f043078d9283b70e941908c4d18663db46608bd4825728b428a8a1881db078c505408583e2076c04280cb0c26457c25580cd22b604ac0768aeb06762b5a076cbd50e061c14386805101da2bc2095c3a50c26457c255858d22b60c8406a8c370a72182c7b6812b0e6a30c437b82c1102624da0f8c1db119a2f2a0edc0cb03ae0332042c0cd119a032c8ad861322be12ac0eb81fb002a0e9404289b102fa26e2042c3a5010a1c3c1a189f900a227c2065c8cd019a00540f880cb11b6076c0ee8cf88197032c5e580ff01aa30ec1908b2281ff12e40e940cb84ee00540fd80898972022406589fd01fe28820fdc015135e0d0c4f741f1919a033400a81eb03e2080c0fd420583ba24ea101c203163604f4003420383ba24ec19e8bee83f72c3419e8be683e3278419e89b483d745b4255827703e207ac0fd820301aa2c8a101c201067a2fd2100cb490ef639620fdd16d0956074a0f5d16d095607ec0f58b0a83f70cf40f58be483e71424351847d130507c600a81f11426032c7098a2083e300540f88089874a384c3dc808883e3281c0f5d1450d45078e586832118490766305855283a70e943c286e71d820f7206dc74d1029033606d8613019a457a0e1cd9317a903361758613019a0fe206dc0db0386233400a899703b2074c5af893b06922baa0abc01502ae076e0ed81e306422c6c49d8b0c83c730940f0c93b1865076e505893b1431055e4cb815703b30c841a28a4d1276292a0abc1d302ae2d7c1a48e131ba9074e541893b1509073e1d289ee8387036c46681bf802a07644b2834316be0dcc1b2863f1ba9067e41c899d03b6293a0acc1e308b9036e30985fd002a21a48b684ab22f6000c0fc81bf07020df484a81c301b6456c2e68851039e067c0ac864f0e6a1bdc1d2893b1302324a0cfcbe7190231c45868c7b05d214e4602819e839f000c28b8a731c620e94700904b1b3e0ec206dc34f0576000c06d8db508ea071c001863d0b220e9471441c7800629ca0e1c37d069e42541c0916d0006184c8bd84ab002a071c8ad81d914e6210417c81db074a070a0e3c1d901b636d4539884105f2076c31e8a4c838729340be8a54837f000c26641b983b2076c117823303ba293c2828efe836740ec11a8ee0836340dc11a8eda835706ac218882d1dad06ae117822504663b920d4c33b067a2bda0cfc46f0ed506661d28af8825711b42ed898105ee1c2436f8548821f0e940be4059874621c45aa401580b6005435f876d00b6005435f84a7019202fc44086a708c9005602c8f8500b6003c00a876d00e90056007805b00b23e1400a812b021d064e17c8343127630f2095c12b02e9062e82482c2827b11ac2578d7a80b3005402c813d22da12ac4348d570eda016c23a838106fa092c1a78a730f0618f43a688150b2104f6007805b027905060cc8ae50696258209ec075025e075c02d807504ee088409e833d10322cdc0448b4a827b3064605885b011104be5f68b1681130e94044412b85f20cf449d8bf680eb01d408eca5b067e2b9203ac349067a2a0202cc00f00b6005402c8d5702822a4416884c918f204f403a87090d7a047207fc165229901d6110854d0c2a084c2b88ff105e601d403b80ff0cee16b42b480d10e7a04bc83a90bb1f8204ac154820b25fa3faa0c3c4fb014209240a590ec82af) (ReplayFast.packedGroup 6 0x4aa045c59d04fe381c2de4089801e20f2029c621017500ce0078acf00662534045800f011100ce019800f16c205fc029410d93a6016c56640c19582016c4e340b396de05f45b34073801e085a038c00f19c1011e23680c08047044c023818500e6376c83880711e1604cc0b690131f7e270c47781ad021a272c059815f07f6008c3ce930081673f9c35986231f9e425a038c04700e604fc0368047030a01cc6ed907105ea404c038818d0c323af40a180b30d6506360398ddb008e0bd40c29071202601c47af86c10cc21aec1964071931e3664821827700e21f9a0b6c047027f3b0c4e14073830a42240c68185008e422409f8193022601cc3d481a51dd208cc817898f02863d24059816d1fbd0696112822d169a3b7c9838ef306723b3c05981428327011c76192f5008e061409f836d031b3ffc1168ed4827f41c41168f0a808f3a0c0c6859b0032011c808813e831b275c0a14185830a46440e589d4830b130410e4175895e070a0aec00f1711056e2fa851682b30a1c21a41579ade35b431a4155801e18e20a9c74b112647643b9414f895e041a0a6c00f1785050600786ea827b003c675412f801e339a095c50910de1542094c3251581041e00789f5174103de281802f025103ce0078aa881db07e4701802d934a00b44638e8114b500b651c88c71565000600e802f2246000410b802d00de22d41ad827500061c5445b402d8cde18a42f785e707be110c34884010c8217442e2814f0d1215b41f5854f06fe2d6a000c02f042e007489186290bde179c016802f01da03cc45a800108861474348856d0cea0f44075843b08ca190434184c70afd03ce00e91230cde03b4344802f0ce608a4079806f0cfa0d3c1ad8275000619c445b85831d4e28fc13b81a50e5503ce344866f0c5217bc2f383df08861a442b6854f267903b631484fd1eca122c223806e819b131c3a286270c2215ea065c4c70a21031e007835a817b003c6ef40bb801e2752058c2a90446238204ec00f0efa024a04dc00f0125025e007865281170d1c5ba408980062b3a029c33b16e9012e2ad86688047030c172401f839e27da007c01f0046016c02580891f0a003c02940898046003c00f805b0096014c044801f019202fc8ad84648113007c06480c70046012c84182eb00b602fc00787a3062e184c02d80538f8621b419388dc8097000c011c01f001e203419e884c803f003c00f802322e225aa011c003003f003c0258f85013a007c09e8c56803f003c04e80230096075c7c28053093a0df41ab834f07020b4c2c080890c66163c14c828d01760ec431d80f701e23cbc0ad8111027207fc23c84dd08f61a5c0e4801f034a3342044c1d7001e16041be835705a618ec04d80a1052a03ca029c12f19b5012e0588157013a008c007804b027a022c0448c5722b623340768053017a021e1d08e1280a711ac04584b30b1e028427d85091c26149c1ce87250e0a05642408103012d012e0ab809d0046012c02984c918f2075c2c0808708ba163c05084fb029a052c44b81330019014e007916d09560df41a781ab0d462c7419e8bf0809702c40ab809d00462334029804a817b307c5008321160102c604e800f016204f4045808918ae12cc46680ed019603341908091146902c60ab8169013a008c13b800f06c604ac2be8141099231e40839027010e02c487186d9074e3dd40a99081031a063c6558f29198d021e1d880bd0b1e021a0a0c1570046238c850412b90d2075c2bd410782aa322a076c0ed1419027e31484ed03090276011809f02ba04ac6ab800f032605d404e8ccf096e163416891690ec21d7c382910d0e1a35c408384c30f160b1c0a0887f1dba164c6ad81b083271db4011415d8256003c04f8d57032605d420c815c8327027c0eb80228257027c6ab800f167e008c6ab800f03ae35a2085c1a919e22b92052c5090255027e01181930eda3e14052809d001e05d4085809f030e45a432b8cce814b064c0118f850eda0cdc00780a48327027422e410b820e322a014c4b3005102760858023013a0534081800f1f0a1db40ba8337032620a40834193801e1db47c281879ad22cfa085c00f004602743b68f85014b30543f687ee813f26cc052409d801e008c0ab810b0b1e13ec050814b013a05740ba84b30492064c26481870c2a084c2b482f30a7e027a0c3c00f02ea0574259858f030e0f040d8c7d919a9064e4718022821713ec050858f059e0dfc39b8ce5029a060c0f4810b06c102760ab8023001e064c53f800f013a06ae597833d18050276011815703260274827800f004e1a8c1b280ca832702842c782cf23b505d64008caa82bb27ec6634157801e18ea0aaca0d064a2c3a0a0cc4106462ca209ec911064e0c94577412f946e0c9459e412b8c1a35cc378853c823b0f34875411796921dec63340299dba1bfc01441079c92309a076cb0f0642309a048c4b9012103365878b3900a32d2401480508197315461380918a121c8a045cb2f1c7a312a042c5090109022658e8c350642286a042c5270b663042014c77b0e221c9c0ae40278972248a011c00f1345005611490c6801f00548b88023004e003c12d4027800600560078023002a206c19e885c802b008c007801502ea00540078023004e02140148337162e0e941be81d7069e2d2c592860d0316001a013c015001e)))) (q (q (ReplayFast.packedGroup 6 0x2edc0408b92808f088400a8151017a00cc0078047172601fc040c11908b501fe00a8151044202f403c800f176e140403f851721f501fe00a81510442020a023c221002a054405e8033001e020200ac0790956005426284c7008e076c0d44047801e01fc0238b99173e03fc5c240478a0202ac05a8b8b1c1e0d242938b7d14ce1c943828047020a1b5a05ac0b5172204ac5c740b58a020a02055cabf05022b1a03fc00f22b601fc28080ab157e2b244198ac68157003c8ad807f01562e345c585391a720ba45a840ab801e456c03f820501222ee203fcb9917362b045c281dd074a14e423687330a910056110807f002a020e2c0800f0692075c0e94081840a2ef203fc221017a00ca00ac221017a01fc0eb8015005a003c5de8081002a01fc0078221017a2edc0eb802d03f201e403285010a2e416a00ac079001e131c3a987f700f6005203fc07900fe131c3a987f7002a22943b281d911e50056110800f043a005203fc221017a061411080bd001e2ef401981dd00fe2edc040c4c3172624ec032407f844202f40078bbd006612ac07f8b9300ca0ef41a581470d56253203ecd7103ee1c2203dc5050a162e5a00ad08d044a005482d407980f2003c03d8bad02a22e940018ac303ba13145ca893b170d01ee0078079064a000c5614079801e2da4193815500f62e8c03c874480f7003c5b4832702aa01f48ad807b06422b0c03f85ed172a0c14081811b01a62e1a03fc00f174a45ec5c383a502fa2e5203ec00f174a2da41938155175607645d386110e8a45ec5d180ff170d01e62f6800f16d20c8456183e3068e250a00ac079211a0b2c00a407b801e2e9a035c00f175501a61a4848480cb003c09489c6802304bc1d2813c801b10fc20f4009801e00340048323064e1fc402d87ae801b0034007877d0011003600788208013059c004800d0f1a0d0441a400d868e00240b3878906761e32004c1f102ce003400480110fae0cec3e84011867e0d1441a400b882e0fc2004c07b00ca0044186807d010602047a880091eba149438540098106004403e8065001201fc7b9400980ca01f40418011061a4bf47ae806916423cb40b08f6f00d612847b4866900fa020c0058009016a02dc2a685611e8e02ac106407f82c2038203dc06900ca00440b0807d01060c345908f2d1ede4bf47ae807b0896047c7b4407b810601f4080401182c201a4032801100fe225403e80811a6a01ec97e8f4d02da367c0a9416d810201f444a8b211e563d4c1fe8d9d023f1284035407f80ca225497e806502c2047a008c069197e05b41ae801102c2019403f807d0fe905b60348c5e82c301a428b411f80fa02047ab8f530c6e3d32080cf7301c318dc7b740698c5201a431484ef1fd20402035c86506a620fa032c0e10b1a204c0328741066602840b6811f0e0605840bd883510c20cf423687fb00d620820bdc33b106e3a6c41d40e1814205ec0b6808300fa047c37c840d01c105ee03280a109de10cc1ff84e282db21ac19d816c823f047c0b0c8670676210a08fc71700fe020c135410181c2040443b833b10ad04060f58853067621ca070c85f067620da032c17902f617f403286350b320c240d7400d8bfa059c03f8083010213d400680651d3a03842cc829302023f840bc8065030d040603284f51fd23ed2070c5fd00ca3fd4080889520d6038470b906a8203131c27a853500fa020c08f830d00ca3a741488f45051a3d6413b81011eba0c340d1807d010613d4291816902c23d1c79f8b1306de2ccc11880e91d7105862918169010601f4111836f1e7d04062fe810106b2184c0b0411f89ea047c0c141878612061a08fc01101c3136c2d3401198be0042032c7410fbe09d44c9400d810601f4040800d0e824b5c372400d9d3a07ec006842501e100362638187023e0ec40ff80e109ea17f4032861f001a3c0c00e83ca83ff07ec078406589ea2c4c03241fb8226061a0b3c16703f607f62638150830f06bc74e416783fa07fc0b388b103fe07f40b38201010601fc4608187113212b41df420183fa07fc0b385051181061e0fe81ff02ce2fe40c341678006059c0a884c51116080444e416782a213140b3833d0405059e0b3871b0e0e201c401846f0dfa202a101c1670e361c1c41d846d0dfa212a0b3c07f0106059c884888683ff07f446788b31142054403f8083071e1c6c38384c502ba2f5446241fd83f607f4001878683fb17f44288003035d07ee0018187830e20620f8c00f106107ae041807d01021034147829a830f0cf442d412f825e061a0f4c409182902c606e82a9229202c20f2c77d1545078e30789ce801b208c00641518982189c8b6838102a22912082cac7020a251a08cc1a7155e417c08c9122805727141d289cc804b003c4e54019826200ac012801914f507860a6800f0efa025a0edc33d02d9074e3be8a6e839f003c5d24129801e04a45d041cb801e2d920e4cecd0399070e56a800313fa0cec4f4418189f606044c680f91fc905561908032817b055405e41bf801e37820dcc7df230e07f20d9c00f159506c60078df2800b08ac00241ab898e3e1429a81a72246225c00c87fe8353003c56240478e0a1c6402341a5801e36c20c9c8db031b003c5b58321158906160078bc882ff36ac2df416d801e2d5a0afc3a507b5050e68d813f9d1a0f4c73e412b8b2e) (q (ReplayFast.packedGroup 6 0x91c120824b0ae2004c68f8cf319ee0e4c0dd82b71a1e1ab4935826519f6028c005814b05160382051c00f016e17f4049809b859e074a046c0d300e501fe00783e880e700242f085dd0aca3584039807f1a35002e00485fd0bfe002a03fc0e7201501ce004804b847e346a005c3b1046e341a004c0090c6218bc039814b20120e4c00580af0c02012c167888080170024317863100e6052c34b808d0096180412e800a80e70024158804b00c317f4300843905b6026c548404b801217842ee80eb01a61a5c345843d005e012c23085c900e61592025c5ff0bfa00244ff80d3008a3a8426480eb08aa0b84004869701a617f42ff89ff008a3a8426484550bc200bc21e868b01d602fc2ee80df0156003c29b82171eca1592004c00901a600540254009816e02fc2fe82210096091c12080611bea38542e885771fba15342eb88af080e374421a87e70012350c32d828b23c6081c716406187a60f54110804b048e02dc05f82bb0bfa17fc30085d11fba164c2eb88af080e10d400482cf025e01c409e826f0b81012e05b85ff027e0ec42038421086a353a021c421086a350a005c0090d2e00744ff80eb044217f42ff80430016011475084c90a62353c7548ddd01463c0c0c8816901660d8c2ab404587ae39f2005c68b0a9a1a5c00e843d01d618c431782410ba2012c33280d704e6052c05181690a4603ac11080bf008a02cc1be86db02920684005404581d606dc1b182e2808700ec01c8df08017370c6df807f1aea082c6cd40098012002c2e8937b1fb9002e6a7874902850026125823f01da00246a780450015002631885fd0bfe18bc7018d4f1c423a3474c874900c206ec1c48e7d07a2010c00440ed847e092c2f085dd087a1a2c6068564812f0f0404b40e184e61a5a004cea1099204e4298813702ae3aa46ee8d95032203bc2508008816f027413b80b68193027411b40bf817e180435f40bf819217fc3178631062202fc21c8460805b00b46fe40ab815610e417240df8c0202f2069c5fd1f7102de2fe860100e902d62fe8a6e816703ac17140ab8bfa180407640a58b42335a047ccd10b2e334a043ccf71a16153c68f408389e60c42040c1ef06d60db4803407f855e0acc801407b89661a8a03cc00f1735004e2f08fc4801300240094059801231aa02ac00901bd013600487a0808f002439d4033801248aa014c3810175009e01384d503da14ca013c1f50cfd008e1d18198802b088400a8047004613d40d54023801e008c00a8523008e0134263815112362aea011c00f05ea000c01180930065008e00a80030442003c3a284c701321844014802717362e3425780230289009e110801500521d142f685e70132131c001800f004e0eec1e0835b0392023c8a54027802a1d142f683e30006003c01384bb16cd009e00a80290e8a184400781c1004d00a6340868f0379009e00a87450c221a2c00a86810442009c11a822d20c617440664027802a02642638003001e3c4c257835b04c23c1a00ac0470102003c04c8015176a05748ad8bb10c162ebc1d28b971efa05d200ac0470132020c040800f002a2dcc5b28b6d22b60e940594015808e005404c802901060204007802717222eec0288b9e804f0264007915b004e2ee45cd8b8d00a312cc0b28bd4804f02640078055004e2e2c0288b9880ab026403c8907024e015402c84ba80ab2ddc5bc805502f901e631484ef1fd22a3a014c079008e0204007809900522ed40ae915b001e2ec43058baf172e3df403d807e8053011c04c80790102003c2828029172212e42368bbb22ce1bf2014c079008e020c8ad8099001e00a45cc8b851c4a2e72014c00f096611bc0148bb916de2e340b286fc80531834259800f07823b74014871316ca057c5b640158106011c30c80150102003c0c68acd001e456c5648ac1014a001a041c0470c320054040800f000605440d48acd098a456c5608abf1592043c5634047810e0c9402340818442003c0418003017a005456780650101020e1108083013f06fc043c09d0065020e00780870132020a040c0810351021e0438099813245ea043c00f010e12e45b2809186762d42043c00f010d020e041808796d60cec5ab4083801e020c5b68b991716045c5ac4083801e03fc5c28b6506ca1a8a040c00f157e03fc5634015808e01340408065002a456c00781d701060d245344083801e0d24531809114c1005602682f501020054032800f01062e645c58349010e384c533809f00a9020e040804d05ea0054032800f03ba020c07f8809171d020e5cf8b910692021c536809f170102060268321001e2db40408b7303b203fc5b78dc5039502060078321009a456c5b78b67014a2dc2026c2f5044201340c9808109d206aa040c321001e013417a822103262d9c3a2861116de0f0403c850b0c062db403f81cb09e206aa03fc4af0eed013617a801502a2003c263804d06922992026c151098e01940ae800f172e027c5bd800f03ae01f45da40478442003c0df804d001e08840df834914de0bd400a8047172601fc16a818501fe2ef203fc221070206fa026cbb7001e01341a5894c809b003c48b837d17260d3c736807f009a2f2203fc00f178e2ef41d2818a80cb13140a8404789d60884007834b129a151408a82d6802b00540a8822100ca00540a88221001e02f402384b3095e) (ReplayFast.packedGroup 6 0x8c4014855f1c05002e00483810bfe002c01c8061007e0ec40048e431cf218c42fe85ff0c0237340c883770066358c09a8535036239d2019c6010bfa005400785ff006e155c0b48032807f001400485fd0bfe180422a81b1007e1324726403f8bfe17f4300800508aa06c4005803900c2005401f80f5026a39d474f8dd9084204840c883771a9605a41e4403f800a11547f140398016001401c803f1d3e010474485fd0bfe13241e98455076239e2020c00f001217f42ff89ff099239e422a8381012608da01fc03900160f5474489ff07ae39e201cc00b008200e401f83d51b1100fe4ff83d71b0900e6020800b000a17f42ff80391b2200fc26483d308aa0ec46c2404180160014004862f033600e424c84a1001e00fc7268e85033a387407b85af0ba500fe2fe85ff099200242fe85ff0c0211541c0808904d204f201cc009070217f43008106801718c42fe85ff0016344c29a8c788017001400485fd0bfe132422a83b11a0e0e04005403388121d72014c029006633cc1158de2806708c42bc4029801233fc6f482271c15004600a81c2800b004400280090bfa00a401985770b0200e4689803f1a0e0f4407d8d0a807f33cc68980090c6217fc31783b108420c44152804d089e115c7d480d0807317f4002802900661604004857701f6088400485ff00e201cc726807f1d0900ce68d8e031d42010c0394029800a002431885fd0bfe18bc014805d006616047298e031bba08c406e8039007e04fc73e905503a21a2c18889df0a9a10f40048e530cb619748f1927d1f6602547108d4f0ac203947da8eb101a23a64156818902c500fe0048e53046217fc1d88421080e05646a74033802200a41108005001217f42ff8601001e09541c0824d0aee04bc09e855d0abe00cc14081a50a6237fc7278e891d5a00e41af818900b100ce00786310bfa18042f184ff06be068408384e10a1606ca014c0110bfa346c2bb89490a62345c0148fcb0abe342c00485fd0c020e0408389d7094233a2014c5fd1a3616040028009049900460088d1b0bfa16040028cf3001200a4126800919de340c0c78cff04420aac68d855d0abe347c685843700c60a140194011801217743008011007e0dec029403f8022001400482548023011401480050bfa160401f813b001203ec004837f044217f42ff86010152004400480471c8e010473740478012015471f8dc71cae35fc21b82b9008d015602e86c90cb6010472d8dcd1cfe10dc02a40418bfe18041d8816f084204840b486c90cba49f401c82631a760104694403f8bfa16041108045007200fc0148005001217946dc813506f603ec0548087012602341e98e5b1c8639fc6e6818f00b10236004837b0bfa18040408d6505fa2bda043c00906f617f42ff8601076210844c681e8808b00a400280090bfa17fc6f48e031bda16041558221008a37d41e98df1076210442108df91a5a10bc322818f1b75011600480fa807f011400280090bfe01c401f8d131c9a3a14118807f87a639d41d88421080e05646a5403f801217fc0398cff1a06342c155806307a2341c1d884110842101c6878ce3085e00fc06c8287015a063c6774073801217fc1eb83d51cde391c1d884210462101c0ac8d4280e333cc6fa83d51bf901160048029000a01142fe80fb0b01015e0048cff07ae390a026c5ff06022a62022cd1b1d42010e21e87dd008900a60218e690d16346c0028e031d1a00a409f40438bfa15da014cd1b007200247298231055618c42ff862f1bba063c014842f1d320f3c1c684111a9e0ecc0b981568053346c0048e5301ba0132002c1d500c200a40028d0700860eec00985fd0bfe1804097813d0a961cd4376814f07b1010e0048e4301ba180400a85e10bba17f42ff813f1cde08f42bb86c307aa38442a685931cea0aa435883811b9a1a7c038812f027a0ddc71381a5036a14c40c88e78800b17fc30080571f3e0014685807f04ba09dc1d88015080e010a002c00500ae01cc6878389085e002467f8f9f0052075431885e10bba17f42ff862f0c020ec45fd84070622108412e82a119c6095c68d823d0d8633dc2c9801300e204bc09e8e27070a06941f784cf04761012002c5ff07621804014807f04ba09dc00a80090bfa101c21084351a6e353c11e85771a6215346948377000901fe02b88b880e717fc80240298c0200242fe802880c317f42ff860100260042025c5fd0bfe1804008401380120e02005c5fd0bfe1804097813d07520222004c00b0bfa004c00482411f750026009800900fe346a009c00b016e17f43008013009619a40308e8d001e01cc16781e507820782039c5fd0c02025c0834061801617f42e385768097004c00480b70bfa012c123824b0ae233cc007809b001e002c2c982bb0bfa17fc3008071025e04f4083846b074a12bc4b382a7159e0bf40bf84828097004c2f085dd0bfa17fc30085691b5e0e2c73e806100960b3c008404b801e002468d80e7016e17f40e982e2802700242f085dd0026034c6d78d1b003a167a009c0b9001700242fe86010016004c2be8d1b1d62039c2cd801b003a141c1e58e211d1a153c05e814c8027002400982410095004e005868b0026092c00585fd0c023a347588e210a9e0782009c0a3001600242fe814d0d16021a005c009016e18c42ee85fd0c5e1534039808d0442))) (q (ReplayFast.packedGroup 6 0x46cf8a58800318ac000918d0019006600c800311a1007e0fe801a803300648bc8003001e00544d340198036000c0fe81a90032007400d8003000a2c2c0a884ab03e5007600d815109560e941c880da8033006c001800502a212ac5918b1508d60e9423f8006801b006c3d3928915521dc400e93610e510016032801a8007003c022801b0092026402380f90246000c00a800d000a016c021801f009a006406783cd039a04d4184902104fa162c4548041009e108c014875a80830034002805b02d6010447c8f2911ed013600d8099008e01340b78130809b006c02d80030086007c04c804d0762162c00d80990762107418f404d800a4082024c01b000a456c81080198032011e023801b000a016c00a809900060034021813b0206044c1c1805b009216a440e802e8093072c0d688f6808f001402d8015001a011c00d805b002a026400289c7139612b44e240479396177c4e3404580060d6a002c00d0036010c00187450c22131c007835b002a179c04c805b019a00141d89055219a3c141ea868b2191010e02d80e906ea06542cd4041801e000c1ad805b05da05ac00a88fc801b000c007805b001900f600d856f079900e604083d11d8500de04c801a806b457c00d402b8c4a006e01580350006006a01ac03500561db400a833d008100d617a8044805b00e4016402b808e016c04f4027a2ca453200fc015018e003c6ed83ea801713a4005401d8c52002a00dc00f0085002604c8aaf001e005c8ad8e39003a174434791230036007c10d86d9004e00542dd802b0782002425984af1332057422a90550069002682890db20f642fc7b581d1001100ae51a89a1141e0e942578e70804f2abc007801722b638e400e85d1003e00540a88026803f131400a8381003d009e01783451335007e1ad8ddb003e009c0178a07006e286a013c3c1139d007e040801f2191007600b80e9003a005431086270bda04e41ba8307132d007600a8151001e456c71c84c5098e1b6409b8139002e2abc00e8407004e279419f89a0804f005401383c11f9200ac80b8f8f007a3d82013c99b067e277200ec27d0dd5005e0eb804d001e03a42cd8017003a189c2638027009101362c685d10d1e1b64152404b9d9a109c13089131acd012600a81931bb601ec4e34035806a42da023c09d0215011604e8074808702745674041813a27aa01fc0a5011d00ee54f897880730e0401d8629001600fc0508041008600e42008728808700ec7ea803e8083003c96a837c807f18b43158ae70fbe060a01dc62d0be61db41f18381052a06e40c140398c521114079806e806f0e940194035a08a0a1c7b04033a15a0ddc806402f801e2d9a002c005208d00b60028ff4805300142cc40138006268a006c0151bb5002e005802d188200a4623802d0016004c006800b005a09c411c8c3f186203540e54029801600b46208c310052310c017800d001600b42b980670d02072c06a8c3e805f00b400580128053002c016808b1861002e0178029001600cc65e8c7d00fa3252019c00b002a45e4512400b80520054005803522f200cc5114035805e101c005845c8067005450480d5142d002e00680cb001500be0178033006a002c007837d03021d5c26b81790b4500d6005800f0006065c0078a428067000c57e833d17bd00be001800d02a2002c007917903ae07e45d2819f005e06046cf81390cd900be0348afc805b0034005800f002a272401684c70b4e09c46d684ff00d609b45d3402d801e00a45c381cf174601445ca4029801e00544e4800d039e002c6d0878b00ce08e45ca839d17462e9c092806a801b0034007877d002a003c0d9805b139100360068466802700544f9400d80b60054514400b801a0054005805b13e60d1c47d400d8006002e005833d1255002e4ab834b15b100261548d24800b001403680090bfa17fc3008381009604f400584bd22d21d9c37183dc8017001430085fd0012002c1c080bb00ee17fc09e804b0c6200a4016802f027214d400987f3001a060a017c00b005a00241c0804b01e21fcc009402d8c0217f40048381001e07a2014c5ff0c5e020c35389590d69002e2ff85fd0992002a009c00f001217f47218dcd06ee2dd2005c5fd0bfe31e404e800b002617fc0258fad1ce9002e0048005001601dc3178d4b005a00a4152402d80123934007802d1bfa0a1c05a402d800a00a691a8ea08017005400280090bfa17fc31786010db2012405e82a5146600b2002c00b000a16ec2fe8601005200d41eb80330892010c13381e7228216bc02b8571005e00747088109013a08ac6f889bf1472077c0584033806e00a401a83d7000a115401940379a4600a201ac029000a00d422a8d22806b17f42ff83b10192341a014c00b0bfa17fc01480391a2500a600580090bfe00dc2248035007e393473a83b120120e2c28d84071a962fec01481591bf900d600580090bfa17fc01a80391c9900d601d800b006e00142dd80411d4237642e280351d49010622486310bc60e4c298815a806f00142dd80090bfe00dc1d8813f006600ec1e98e470b8a37447488035855a0b32019c5ff076200cc09f800b000a16ec0048e430a623aec2e28dcd01ca39fc69f82ad006900de01b8033007f17fc00585fd007314c426440378016001431885e3087e1154208815a80671c841eb8fae8053) (q (ReplayFast.packedGroup 5 0x3e72002c05700a601940028ec28003014c3458065007200dc0e280010065012e02b80530d1601940408ec30072012c031849b092e3edc7d1404b80ae14d4810805301fa012c031406780ae069c44180c3019e19ec810406580ae0194457804d0496220a032c06504960132032c05700ca4084441406589e6069c29a402d80ae00b41108343021900b602b802c80434a24554811c800f00840174005800e018c5cc83a50009018e0178079173e04b45cc405180f20e741f34007895e001a025c4af09660572015c02b0076014440f401b8cf21a4a004c0090035005e00b801a8003000402540618002064a02fc1ab003501763a2801a80b700046ed40598002353202bcbd1003501560008d6680a736b400d40518c3e006a027c4c700350136313801a8093184400d40478002270a022c00118b100be000802e808700040e540418002315201dc573003500c60008b6e805b00045b9402980022daa013c4c50035009600a800f1389008e000835a804300042598b6a803f006c0008003019a064a00ec6210035004e1e0857b21d90046066801a800f00040e58b91171a00845c54005801e2e12000c001000a0e94011876d00250016011876d000a071a000c00500461db4001800108b2007c003834b00360094002801100020544255801d1316009c01d401d803600440008151095600744c3808512f9009e38487030dbe1c34018881112f9007e003800106c6008c00f82210c9900968bc8023803600540fe80250036006400a80110002001c0a884ab000a003c4e289cf11de078c28483c118122f8200cc015001e271a008c01b1656456c008801b165600040038005002a006400e834b11ed006600d8b2b000200540018378801b182c30680788003006c00081fd20420502000c01b001a13ec0b88d9f001e0df439b8000801b075c00d800d0aea00540018840801b006c43486f306fa0e0416e92890292006c434837d0702075c16e917922b6087400181f9001a3ff4002905507620d8c09d8111014e1dc402f400d80360df4434917902a21b6409c86a90dd5001e0018005000e45e40068b0b1646007458e400d800e45e400d800303fa06a40068007165600140a884ab00322c540bb8b428033006c00181fd035200340038b2b000a05442558509010a149c0138b10800f005400d800d000a001c0a884ab000626b44d889af136e453438486df0032456c3a189b88033001400189af003a070a006c007000600140118b26800f001c0018019000a00b4539801d1345001e003800f0019001e00d80050006001c0a884ab22f22c545918d7d1679003600d80190e6e0df4016800309f6) (ReplayFast.packedGroup 4 0x3c00580090002003400284ab000600bc014850905060e9402083c109461bfc3bd805525b5000e003800b000a08840018011074a0d0c0d48e13018100460018ad0801700dc048804280130124003803b0039001e00380050006000400c8027004a018400a805b1159001e0038005000204e400486d9131a1172003c003002a006a002c04f000300ac345800f000e0004001801900220f04005801300320014257845b0049001600290ea80270004297805e8017006400883c1002a018425985090042011c02c8ec2800f003c000802b002a006400380110016013401e83c1006e0094257802300b64342005c00100560044003801900160f340094011802a273a005c001003212cc00f40078002033c00380171105001e00a800100b64a2406280110006000400c80610966142489990d68003003c00080530062015c0059021000200bc029868b005a0f042ce888301d21194220800721dd002e00580350c060004017802d00a60014749804480170004017802d04da001627f850b001614d2000c02300ce03a4029868b00ca0204761802d00ae000402584ff226601742f58005091a123c09980330072126c136807880733edc1b58f9a806716c4345808101c600fc028849b1f6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37407 : (runProg 6 (evenMask 217) (s37407,get4 s37407 0) p37407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h87 h93 h94 h100 h104 h107 h114 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have good : Claims4 f s37407 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4274,(R (R Z7421 u52 52) u80 80),(R u1 Z3 1)⟩,⟨(R Z916 u114 114),(R Z5142 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1921 u117 117),(R Z5564 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6392,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4539 u117 117),Z7619,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5233 u93 93),Z1082,Z1082⟩,⟨(R (R Z2159 u46 46) u58 58),Z5769,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3418,Z6628,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z431 65),(R Z4917 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,(R Z5367 u114 114),Z1322,Z1322⟩,⟨Z2402,Z5988,Z2402,Z2402⟩,⟨Z3677,(R Z6837 u52 52),Z3677,Z3677⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5031,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5461 u27 27),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6192,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z4050,(R Z7076 u80 80),Z4050,Z4050⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4319 u27 27),(R Z7476 u80 80),(R u65 Z26 65)⟩,⟨Z970,(R Z5162 u107 107),Z970,Z970⟩,⟨(R u104 Z1963 104),Z5606,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z6442 u52 52),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z293,(R Z4595 u107 107),Z7675,Z293⟩,⟨(R Z1126 u94 94),(R Z5282 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2207,(R Z5797 u107 107),Z2207,Z2207⟩,⟨Z3473,(R Z6694 u52 52),Z3473,Z3473⟩⟩,⟨⟨Z491,(R Z4938 u93 93),Z491,Z491⟩,⟨(R u28 Z1405 28),(R (R Z5386 u107 107) u117 117),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6028,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3757,(R Z6879 u52 52),Z3757,Z3757⟩⟩,⟨⟨(R u71 Z745 71),Z5068,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1723 36),(R (R Z5479 u27 27) u107 107),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u63 Z2836 63),Z6244,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4116,(R Z7196 u80 80),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4390 u93 93),Z7533,(R u1 Z43 1)⟩,⟨Z1003,(R Z5188 u117 117),Z1003,Z1003⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5626 u114 114),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3318,Z6500,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z319 71),Z4643,(R Z7716 u52 52),(R u71 Z319 71)⟩,⟨Z1195,(R (R Z5318 u27 27) u107 107),Z1195,Z1195⟩,⟨Z2280,Z5829,Z2280,Z2280⟩,⟨Z3524,Z6757,Z3524,Z3524⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z4957 u27 27) u107 107),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5408 u117 117),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u121 Z2548 121),Z6072,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3805,(R (R Z6944 u52 52) u80 80),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5088 u27 27) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1773 36),(R Z5500 u27 27),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),(R Z6300 u80 80),(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩,⟨(R Z4166 u114 114),Z7268,(R Z4166 u114 114),(R Z4166 u114 114)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4431,(R Z7576 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,(R Z5212 u27 27),Z1041,Z1041⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z5648 u117 117),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3355,Z6578,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z361 71),Z4699,Z7812,(R u71 Z361 71)⟩,⟨(R Z1231 u87 87),(R (R Z5336 u93 93) u117 117),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2344,(R Z5869 u117 117),Z2344,Z2344⟩,⟨Z3644,Z6803,Z3644,Z3644⟩⟩,⟨⟨Z647,(R Z4977 u93 93),Z647,Z647⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5429 u27 27) u93 93),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2658,Z6136,Z2658,Z2658⟩,⟨Z3859,Z7009,Z3859,Z3859⟩⟩,⟨⟨Z884,(R Z5108 u93 93),Z884,Z884⟩,⟨Z1873,(R (R Z5538 u93 93) u117 117),Z1873,Z1873⟩,⟨(R u121 Z2951 121),(R Z6348 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4224,Z7337,Z4224,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4286,(R Z7438 u80 80),(R u1 Z12 1)⟩,⟨(R Z941 u27 27),Z5149,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5569 u93 93),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z6404,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4556 u107 107),Z7627,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R Z5241 u114 114),Z1103,Z1103⟩,⟨Z2177,(R Z5776 u114 114),Z2177,Z2177⟩,⟨Z3427,Z6642,Z3427,Z3427⟩⟩,⟨⟨(R Z464 u12 12),(R Z4923 u93 93),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5371,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u63 Z2407 63),Z6000,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3712,Z6850,Z3712,Z3712⟩⟩,⟨⟨Z705,(R Z5047 u117 117),Z705,Z705⟩,⟨(R u1 Z1672 1),(R Z5466 u27 27),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6206,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4067 u93 93),Z7112,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4342 u27 27),(R (R Z7488 u52 52) u80 80),(R u65 Z30 65)⟩,⟨(R u28 Z975 28),Z5170,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1969,Z5612,Z1969,Z1969⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6460,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z297,(R Z4603 u107 107),(R Z7685 u52 52),Z297⟩,⟨(R u7 Z1135 7),(R Z5292 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2214,(R (R (R Z5803 u107 107) u114 114) u117 117),Z2214,Z2214⟩,⟨Z3495,(R Z6702 u52 52),Z3495,Z3495⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4943 u107 107),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z5391 u114 114),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6042 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3762,Z6895,Z3762,Z3762⟩⟩,⟨⟨(R u71 Z751 71),(R Z5074 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R (R Z5484 u27 27) u117 117),Z1729,Z1729⟩,⟨(R u63 Z2842 63),Z6264,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z4124,Z7208,Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4398 u93 93) u114 114),Z7542,(R u65 Z64 65)⟩,⟨Z1012,Z5197,Z1012,Z1012⟩,⟨(R u71 Z2021 71),Z5630,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3322,Z6508,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z326 71),Z4655,Z7769,(R u71 Z326 71)⟩,⟨Z1205,(R Z5322 u27 27),Z1205,Z1205⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5843 u117 117),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3548,(R Z6764 u80 80),Z3548,Z3548⟩⟩,⟨⟨Z605,(R Z4961 u27 27),Z605,Z605⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5413 u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6080,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3825,Z6967,Z3825,Z3825⟩⟩,⟨⟨(R u65 Z849 65),(R Z5094 u27 27),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1814 u100 100),(R Z5506 u27 27),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u104 Z2914 104),(R Z6308 u80 80),(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨Z4182,(R Z7276 u52 52),Z4182,Z4182⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4440,Z7585,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1048,(R Z5217 u27 27),Z1048,Z1048⟩,⟨Z2083,Z5715,Z2083,Z2083⟩,⟨Z3375,(R Z6594 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4716 u117 117),(R Z7821 u52 52),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1242 57),Z5342,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2377 126),Z5962,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3654,Z6814,Z3654,Z3654⟩⟩,⟨⟨Z652,Z4984,Z652,Z652⟩,⟨(R u30 Z1609 30),(R Z5435 u27 27),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2663,Z6148,Z2663,Z2663⟩,⟨Z3863,Z7016,Z3863,Z3863⟩⟩,⟨⟨Z891,(R Z5112 u93 93),Z891,Z891⟩,⟨Z1885,(R (R Z5545 u93 93) u114 114),Z1885,Z1885⟩,⟨(R u121 Z2955 121),Z6358,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4239 u117 117),Z7371,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4295,(R Z7455 u80 80),(R u1 Z17 1)⟩,⟨Z947,(R Z5153 u117 117),Z947,Z947⟩,⟨(R u104 Z1951 104),(R (R Z5577 u93 93) u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z3046 121),Z6418,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z268,(R Z4566 u114 114),Z7637,Z268⟩,⟨Z1109,Z5245,Z1109,Z1109⟩,⟨Z2186,(R Z5784 u117 117),Z2186,Z2186⟩,⟨Z3443,Z6650,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z477 76),(R Z4928 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1384,Z5377,Z1384,Z1384⟩,⟨Z2423,Z6008,Z2423,Z2423⟩,⟨Z3719,Z6862,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z714 7),Z5057,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R Z5470 u27 27),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6218,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨(R Z4086 u107 107),(R Z7170 u52 52),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4363 u27 27),Z7498,(R u65 Z34 65)⟩,⟨Z982,Z5175,Z982,Z982⟩,⟨(R u7 Z1992 7),(R Z5617 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3205 126),Z6470,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4615 u107 107),Z7699,(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R (R Z5299 u114 114) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2245,(R (R Z5812 u107 107) u117 117),Z2245,Z2245⟩,⟨Z3503,(R Z6710 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R Z545 u107 107),Z4947,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5398,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u104 Z2485 104),Z6050,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3778,Z6923,Z3778,Z3778⟩⟩,⟨⟨(R Z780 u12 12),(R Z5079 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5489 u27 27),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6280,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z4140,(R Z7225 u52 52),Z4140,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4405 u93 93) u117 117),Z7548,(R u65 Z68 65)⟩,⟨(R Z1020 u92 92),Z5201,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u104 Z2059 104),Z5635,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3326,Z6524,Z3326,Z3326⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4674 u114 114),Z7778,(R (R u71 Z333 71) u87 87)⟩,⟨Z1221,(R Z5327 u93 93),Z1221,Z1221⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5853 u114 114) u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3583,(R Z6777 u52 52),Z3583,Z3583⟩⟩,⟨⟨Z618,(R Z4968 u93 93),Z618,Z618⟩,⟨Z1555,(R (R Z5421 u27 27) u93 93),Z1555,Z1555⟩,⟨(R Z2634 u52 52),(R Z6096 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3829,Z6976,Z3829,Z3829⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5098 u27 27) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1820 36),(R Z5514 u93 93),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u104 Z2923 104),(R Z6322 u80 80),(R u104 Z2923 104),(R u104 Z2923 104)⟩,⟨(R Z4199 u93 93),(R Z7292 u52 52),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4453 u117 117),Z7601,(R u36 Z160 36)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5222 u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u57 Z2099 57),(R Z5754 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3384,Z6604,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z392 1),(R Z4907 u93 93),(R Z7830 u52 52),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),Z5347,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),(R Z5972 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3663,Z6823,Z3663,Z3663⟩⟩,⟨⟨Z657,(R Z5012 u107 107),Z657,Z657⟩,⟨(R u30 (R u28 Z1617 28) 30),(R (R Z5439 u27 27) u117 117),(R u30 (R u28 Z1617 28) 30),(R u30 (R u28 Z1617 28) 30)⟩,⟨Z2699,Z6168,Z2699,Z2699⟩,⟨Z3880,(R Z7025 u52 52),Z3880,Z3880⟩⟩,⟨⟨Z902,(R Z5118 u107 107),Z902,Z902⟩,⟨Z1895,(R (R (R Z5553 u93 93) u107 107) u114 114),Z1895,Z1895⟩,⟨(R u121 Z2959 121),Z6370,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4255 u27 27),Z7384,(R Z4255 u27 27),(R Z4255 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4307,(R Z7462 u80 80),(R u65 Z21 65)⟩,⟨(R Z966 u87 87),(R Z5158 u107 107),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1956,(R Z5584 u93 93),Z1956,Z1956⟩,⟨Z3071,Z6426,Z3071,Z3071⟩⟩,⟨⟨Z288,Z4583,Z7661,Z288⟩,⟨Z1118,Z5275,Z1118,Z1118⟩,⟨Z2196,(R (R Z5792 u107 107) u117 117),Z2196,Z2196⟩,⟨Z3469,(R Z6666 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z481 76),(R Z4933 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1390 u92 92),(R Z5382 u107 107),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2449 u107 107),Z6020,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3735,Z6871,Z3735,Z3735⟩⟩,⟨⟨(R u7 Z722 7),Z5063,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5475 u27 27) u107 107) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2828,Z6232,Z2828,Z2828⟩,⟨Z4104,Z7182,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4382 u93 93),Z7516,(R u1 Z38 1)⟩,⟨Z997,(R Z5181 u114 114),Z997,Z997⟩,⟨(R u7 Z1997 7),(R (R Z5621 u107 107) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6486 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4631,Z7706,(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R (R Z5313 u27 27) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2253 36),Z5820,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3517,Z6725,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4952 u27 27) u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1461,(R Z5403 u114 114),Z1461,Z1461⟩,⟨(R u57 Z2509 57),Z6060,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3787,(R Z6932 u80 80),Z3787,Z3787⟩⟩,⟨⟨Z811,Z5083,Z811,Z811⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5494 u27 27) u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6292,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R Z4155 u107 107),Z7241,(R Z4155 u107 107),(R Z4155 u107 107)⟩⟩⟩,⟨⟨⟨Z87,(R Z4414 u93 93),(R Z7562 u52 52),Z87⟩,⟨Z1025,Z5205,Z1025,Z1025⟩,⟨(R u104 Z2072 104),(R Z5643 u117 117),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3341,Z6532,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z337 7),(R Z4683 u114 114),(R Z7792 u52 52),(R u7 Z337 7)⟩,⟨Z1225,(R Z5332 u93 93),Z1225,Z1225⟩,⟨Z2334,(R (R Z5858 u114 114) u117 117),Z2334,Z2334⟩,⟨Z3609,Z6795,Z3609,Z3609⟩⟩,⟨⟨Z625,(R Z4972 u93 93),Z625,Z625⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R (R Z5425 u27 27) u93 93) u114 114),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2643,Z6116,Z2643,Z2643⟩,⟨Z3835,Z6986,Z3835,Z3835⟩⟩,⟨⟨Z875,(R Z5104 u93 93),Z875,Z875⟩,⟨(R (R (R u36 Z1839 36) u40 40) u52 52),(R Z5518 u93 93),(R (R (R u36 Z1839 36) u40 40) u52 52),(R (R (R u36 Z1839 36) u40 40) u52 52)⟩,⟨(R u57 Z2945 57),(R Z6334 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4214,Z7324,Z4214,Z4214⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4462,Z7612,(R Z190 u100 100)⟩,⟨Z1077,(R Z5228 u93 93),Z1077,Z1077⟩,⟨(R u121 Z2126 121),(R Z5759 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3390,Z6618,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z424 65),(R Z4912 u107 107),(R Z7842 u52 52),(R u65 Z424 65)⟩,⟨(R u30 (R u28 Z1299 28) 30),Z5363,(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,⟨(R u126 Z2393 126),Z5980,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3671,Z6832,Z3671,Z3671⟩⟩,⟨⟨Z683,Z5018,Z683,Z683⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5455 u27 27) u107 107),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R Z2714 u114 114),Z6180,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3884,(R Z7036 u52 52),Z3884,Z3884⟩⟩,⟨⟨(R Z912 u114 114),Z5122,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1902,(R (R Z5560 u93 93) u114 114),Z1902,Z1902⟩,⟨(R u121 Z2963 121),Z6378,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4261,(R Z7397 u52 52),Z4261,Z4261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4275,(R Z7422 u80 80),(R u1 Z5 1)⟩,⟨Z917,Z5145,Z917,Z917⟩,⟨(R Z1922 u117 117),(R (R Z5566 u93 93) u114 114),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3018,(R Z6394 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4548,Z7620,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1084 30),Z5237,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2160 u58 58),(R Z5770 u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3422,Z6632,Z3422,Z3422⟩⟩,⟨⟨Z440,Z4918,Z440,Z440⟩,⟨(R (R Z1336 u92 92) u94 94),Z5368,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2403,Z5994,Z2403,Z2403⟩,⟨Z3707,Z6838,Z3707,Z3707⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5032 u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1659,(R Z5462 u27 27),Z1659,Z1659⟩,⟨Z2735,Z6200,Z2735,Z2735⟩,⟨Z4052,Z7089,Z4052,Z4052⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4320 u27 27),(R (R Z7477 u52 52) u80 80),(R u65 Z27 65)⟩,⟨Z971,Z5165,Z971,Z971⟩,⟨(R u104 Z1965 104),(R Z5608 u107 107),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z6444 u52 52),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z294,(R Z4596 u107 107),(R Z7676 u52 52),Z294⟩,⟨(R Z1127 u94 94),(R Z5283 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2210,(R (R Z5798 u107 107) u117 117),Z2210,Z2210⟩,⟨Z3488,(R Z6696 u52 52),Z3488,Z3488⟩⟩,⟨⟨Z493,Z4939,Z493,Z493⟩,⟨(R u28 Z1407 28),(R Z5387 u107 107),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2454,Z6032,Z2454,Z2454⟩,⟨Z3758,(R Z6881 u52 52),Z3758,Z3758⟩⟩,⟨⟨(R u71 Z746 71),(R Z5069 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1724 36),(R Z5481 u27 27),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2837,Z6248,Z2837,Z2837⟩,⟨Z4121,(R Z7199 u80 80),Z4121,Z4121⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4391 u93 93),Z7535,(R u1 Z45 1)⟩,⟨Z1006,(R Z5193 u27 27),Z1006,Z1006⟩,⟨(R u71 Z2016 71),Z5627,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3319,Z6502,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z320 71),(R Z4650 u114 114),(R Z7721 u52 52),(R u71 Z320 71)⟩,⟨Z1197,(R Z5319 u27 27),Z1197,Z1197⟩,⟨(R u76 Z2281 76),(R Z5832 u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3545,Z6758,Z3545,Z3545⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z4958 u27 27),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5409,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2570,Z6074,Z2570,Z2570⟩,⟨Z3806,Z6951,Z3806,Z3806⟩⟩,⟨⟨(R u65 Z843 65),(R Z5089 u27 27),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,(R Z5501 u27 27),Z1791,Z1791⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z6302 u80 80),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,⟨(R Z4168 u114 114),Z7269,(R Z4168 u114 114),(R Z4168 u114 114)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4434 u107 107),Z7581,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R (R Z5213 u27 27) u107 107),Z1044,Z1044⟩,⟨(R u104 Z2080 104),Z5650,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3357,Z6580,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z363 71),Z4702,(R Z7813 u52 52),(R u71 Z363 71)⟩,⟨(R Z1232 u87 87),(R Z5337 u93 93),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2345,Z5954,Z2345,Z2345⟩,⟨Z3645,(R Z6804 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R Z649 u93 93),Z4981,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1606,(R Z5432 u27 27),Z1606,Z1606⟩,⟨Z2660,Z6138,Z2660,Z2660⟩,⟨Z3860,Z7010,Z3860,Z3860⟩⟩,⟨⟨Z885,(R (R Z5109 u93 93) u114 114),Z885,Z885⟩,⟨Z1874,(R Z5540 u93 93),Z1874,Z1874⟩,⟨(R u121 Z2952 121),Z6350,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4231 u114 114),Z7347,(R Z4231 u114 114),(R Z4231 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4291 u114 114),(R Z7440 u80 80),(R u1 Z13 1)⟩,⟨(R Z942 u27 27),Z5150,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5570 u93 93),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6406,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4559,(R Z7628 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,Z5242,Z1105,Z1105⟩,⟨Z2180,(R Z5777 u114 114),Z2180,Z2180⟩,⟨Z3428,Z6644,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z467 76),Z4924,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1378,(R Z5373 u107 107),Z1378,Z1378⟩,⟨(R u63 Z2413 63),Z6002,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3713,Z6852,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z707 7),Z5048,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),(R (R Z5467 u27 27) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2812 126),Z6208,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4068 u93 93),Z7122,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4350 u27 27),Z7490,(R u65 Z31 65)⟩,⟨Z976,(R Z5172 u114 114),Z976,Z976⟩,⟨Z1975,(R Z5613 u117 117),Z1975,Z1975⟩,⟨(R u126 Z3197 126),Z6464,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4606 u107 107) u117 117),(R Z7687 u52 52),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),Z5293,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,(R (R Z5805 u107 107) u114 114),Z2242,Z2242⟩,⟨Z3498,(R Z6704 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R Z519 u27 27),Z4944,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),(R Z5393 u117 117),(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6044 u80 80),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3763,Z6905,Z3763,Z3763⟩⟩,⟨⟨(R Z754 u80 80),Z5075,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1732,(R Z5485 u27 27),Z1732,Z1732⟩,⟨Z2848,Z6268,Z2848,Z2848⟩,⟨Z4128,Z7209,Z4128,Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4399 u93 93) u114 114),Z7543,(R u65 Z65 65)⟩,⟨Z1015,Z5198,Z1015,Z1015⟩,⟨(R u71 Z2022 71),(R Z5632 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,Z6512,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z327 71),(R Z4660 u117 117),Z7770,(R u71 Z327 71)⟩,⟨Z1206,(R (R Z5323 u27 27) u117 117),Z1206,Z1206⟩,⟨Z2295,Z5845,Z2295,Z2295⟩,⟨Z3550,Z6766,Z3550,Z3550⟩⟩,⟨⟨Z606,(R (R Z4962 u27 27) u117 117),Z606,Z606⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5415,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6086,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3826,(R Z6969 u52 52),Z3826,Z3826⟩⟩,⟨⟨(R u65 Z851 65),(R Z5095 u27 27),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5511 u93 93),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u104 Z2916 104),(R Z6316 u80 80),(R u104 Z2916 104),(R u104 Z2916 104)⟩,⟨Z4191,Z7280,Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4443,(R Z7586 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R (R Z5218 u27 27) u117 117),Z1049,Z1049⟩,⟨(R u57 Z2086 57),(R Z5738 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3376,(R Z6596 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4904,Z7827,(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1265 121),(R Z5343 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2380 126),Z5964,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3656,Z6815,Z3656,Z3656⟩⟩,⟨⟨Z653,(R Z4985 u114 114),Z653,Z653⟩,⟨(R u28 Z1611 28),(R Z5436 u27 27),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2664,Z6160,Z2664,Z2664⟩,⟨Z3866,Z7018,Z3866,Z3866⟩⟩,⟨⟨Z892,(R Z5113 u93 93),Z892,Z892⟩,⟨Z1888,(R Z5548 u93 93),Z1888,Z1888⟩,⟨(R u121 Z2956 121),Z6360,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4240 u117 117),Z7373,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4299 u117 117),(R Z7457 u80 80),(R u1 Z18 1)⟩,⟨Z952,Z5154,Z952,Z952⟩,⟨(R u104 Z1952 104),(R Z5578 u93 93),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z3048 121),Z6420,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z269,Z4570,Z7652,Z269⟩,⟨Z1112,(R Z5264 u117 117),Z1112,Z1112⟩,⟨Z2187,(R Z5789 u107 107),Z2187,Z2187⟩,⟨Z3445,Z6652,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z478 76),Z4929,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1386,(R Z5378 u117 117),Z1386,Z1386⟩,⟨Z2429,Z6014,Z2429,Z2429⟩,⟨Z3721,Z6865,Z3721,Z3721⟩⟩,⟨⟨(R u7 Z716 7),(R Z5058 u27 27),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R Z5471 u27 27),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2825,Z6224,Z2825,Z2825⟩,⟨Z4092,(R Z7172 u52 52),Z4092,Z4092⟩⟩⟩,⟨⟨⟨Z35,(R Z4369 u93 93),(R Z7499 u52 52),Z35⟩,⟨(R u28 Z984 28),Z5176,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1993 7),(R Z5618 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3207 126),Z6472,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4623,Z7701,(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R Z5301 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2247 36),(R Z5817 u114 114),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3505,(R Z6712 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z574 76),(R Z4948 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u30 Z1449 30),(R Z5399 u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u104 Z2491 104),Z6052,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3780,Z6926,Z3780,Z3780⟩⟩,⟨⟨Z782,Z5080,Z782,Z782⟩,⟨(R Z1760 u100 100),(R (R Z5490 u27 27) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6284,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨Z4150,Z7231,Z4150,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4407 u93 93) u117 117),(R Z7550 u52 52),(R u65 Z69 65)⟩,⟨(R Z1021 u92 92),(R Z5202 u114 114),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u104 Z2064 104),Z5636,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3333,(R Z6526 u52 52),Z3333,Z3333⟩⟩,⟨⟨Z334,(R Z4675 u114 114),Z7783,Z334⟩,⟨Z1222,(R Z5329 u93 93),Z1222,Z1222⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5854 u114 114),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3585,(R Z6787 u80 80),Z3585,Z3585⟩⟩,⟨⟨Z620,(R Z4969 u93 93),Z620,Z620⟩,⟨(R u63 Z1557 63),(R (R (R Z5422 u27 27) u93 93) u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2635 u52 52),Z6100,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3830,Z6979,Z3830,Z3830⟩⟩,⟨⟨Z859,(R Z5099 u27 27),Z859,Z859⟩,⟨(R u36 Z1822 36),(R (R Z5515 u93 93) u114 114),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2926 u128 128),(R Z6324 u80 80),(R Z2926 u128 128),(R Z2926 u128 128)⟩,⟨(R Z4200 u93 93),(R Z7298 u80 80),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4455 u117 117),Z7606,(R Z162 u12 12)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5225 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2115 121),(R (R Z5755 u107 107) u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3385,Z6606,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z398 1),Z4908,(R Z7832 u52 52),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5348 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2388 126),Z5974,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3665,Z6825,Z3665,Z3665⟩⟩,⟨⟨Z663,Z5014,Z663,Z663⟩,⟨(R u30 (R u28 Z1618 28) 30),(R Z5440 u27 27),(R u30 (R u28 Z1618 28) 30),(R u30 (R u28 Z1618 28) 30)⟩,⟨Z2701,Z6172,Z2701,Z2701⟩,⟨Z3881,Z7026,Z3881,Z3881⟩⟩,⟨⟨Z904,Z5119,Z904,Z904⟩,⟨Z1897,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1897,Z1897⟩,⟨(R u121 Z2960 121),Z6372,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4258 u93 93),Z7385,(R Z4258 u93 93),(R Z4258 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4308,(R (R Z7466 u52 52) u80 80),(R u65 Z22 65)⟩,⟨Z967,(R (R Z5159 u107 107) u114 114),Z967,Z967⟩,⟨Z1957,Z5598,Z1957,Z1957⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6428,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z290,(R Z4590 u107 107),(R Z7665 u52 52),Z290⟩,⟨Z1121,(R Z5277 u107 107),Z1121,Z1121⟩,⟨Z2198,(R Z5793 u107 107),Z2198,Z2198⟩,⟨Z3470,(R Z6668 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z482 76),Z4934,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1391 u92 92),(R Z5383 u107 107),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6022 u52 52),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3737,(R Z6872 u52 52),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z723 7),(R Z5064 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,(R (R Z5476 u27 27) u107 107),Z1706,Z1706⟩,⟨Z2829,(R Z6234 u80 80),Z2829,Z2829⟩,⟨(R Z4108 u117 117),(R Z7191 u80 80),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4383 u93 93),Z7519,(R u1 Z39 1)⟩,⟨Z999,(R Z5183 u117 117),Z999,Z999⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5622 u107 107),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6488 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4632,Z7708,(R u7 Z316 7)⟩,⟨Z1182,(R Z5314 u27 27),Z1182,Z1182⟩,⟨Z2254,Z5821,Z2254,Z2254⟩,⟨Z3519,Z6742,Z3519,Z3519⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z4953 u27 27),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5404 u114 114) u117 117),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u57 Z2512 57),Z6066,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3789,(R Z6933 u80 80),Z3789,Z3789⟩⟩,⟨⟨(R u1 Z814 1),(R Z5084 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R (R Z5496 u27 27) u114 114),Z1765,Z1765⟩,⟨Z2878,(R Z6294 u80 80),Z2878,Z2878⟩,⟨(R Z4156 u107 107),Z7242,(R Z4156 u107 107),(R Z4156 u107 107)⟩⟩⟩,⟨⟨⟨Z88,(R Z4415 u93 93),(R Z7564 u52 52),Z88⟩,⟨Z1027,Z5206,Z1027,Z1027⟩,⟨(R u104 Z2076 104),Z5644,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3351,Z6570,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z339 7),(R Z4686 u114 114),Z7799,(R u7 Z339 7)⟩,⟨Z1226,(R Z5333 u93 93),Z1226,Z1226⟩,⟨Z2336,(R Z5860 u114 114),Z2336,Z2336⟩,⟨Z3610,Z6798,Z3610,Z3610⟩⟩,⟨⟨Z629,(R (R Z4973 u93 93) u114 114),Z629,Z629⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5426 u27 27) u93 93),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2645,Z6120,Z2645,Z2645⟩,⟨Z3840,Z7001,Z3840,Z3840⟩⟩,⟨⟨Z877,(R Z5105 u93 93),Z877,Z877⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5519 u93 93),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6340 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4218 u107 107),Z7325,(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨Z194,Z4463,Z7614,Z194⟩,⟨(R u30 Z1078 30),(R (R Z5229 u93 93) u114 114),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2128 121),Z5761,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3412,Z6620,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z427 65),Z4913,(R Z7849 u52 52),(R u65 Z427 65)⟩,⟨(R u30 (R u28 Z1300 28) 30),(R Z5364 u107 107),(R u30 (R u28 Z1300 28) 30),(R u30 (R u28 Z1300 28) 30)⟩,⟨(R u126 Z2394 126),Z5982,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3672,Z6833,Z3672,Z3672⟩⟩,⟨⟨Z687,(R Z5022 u107 107),Z687,Z687⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5457 u27 27),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6184,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3885,Z7059,Z3885,Z3885⟩⟩,⟨⟨(R Z913 u114 114),(R Z5123 u117 117),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1908,(R Z5561 u93 93),Z1908,Z1908⟩,⟨(R u121 Z2964 121),Z6380,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4263,(R Z7405 u80 80),Z4263,Z4263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4278 u107 107),(R Z7428 u80 80),(R u1 Z6 1)⟩,⟨(R Z938 u27 27),Z5146,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1923 u117 117),(R Z5567 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6396 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4554 u107 107),(R Z7621 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u30 Z1087 30),(R Z5238 u107 107),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5772,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3424,Z6638,Z3424,Z3424⟩⟩,⟨⟨Z459,Z4921,Z459,Z459⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5369 u117 117),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u63 Z2404 63),Z5996,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3708,Z6848,Z3708,Z3708⟩⟩,⟨⟨(R Z703 u94 94),(R Z5038 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1663 1),(R (R Z5464 u27 27) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6202,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4056,Z7101,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4330 u27 27),(R Z7478 u80 80),(R u65 Z28 65)⟩,⟨(R u28 Z972 28),(R Z5166 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u104 Z1966 104),Z5610,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z3121 u92 92),Z6448,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z295,(R (R Z4598 u107 107) u114 114),Z7677,Z295⟩,⟨(R Z1128 u94 94),(R Z5286 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2212,(R Z5799 u107 107),Z2212,Z2212⟩,⟨Z3489,Z6698,Z3489,Z3489⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4941,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u28 Z1409 28),(R Z5388 u107 107),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2461,Z6036,Z2461,Z2461⟩,⟨Z3759,(R Z6883 u52 52),Z3759,Z3759⟩⟩,⟨⟨(R u71 Z748 71),Z5071,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1726 36),(R (R Z5482 u27 27) u114 114),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u63 Z2839 63),Z6252,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4122,(R (R Z7200 u52 52) u80 80),Z4122,Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4392 u93 93),Z7539,(R u65 Z62 65)⟩,⟨Z1008,(R Z5194 u93 93),Z1008,Z1008⟩,⟨(R u71 Z2018 71),(R Z5628 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3320,Z6504,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z322 71),(R Z4651 u114 114),(R Z7728 u52 52),(R u71 Z322 71)⟩,⟨Z1200,(R Z5320 u27 27),Z1200,Z1200⟩,⟨(R u76 Z2284 76),(R (R Z5839 u114 114) u117 117),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3546,Z6761,Z3546,Z3546⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z4959 u27 27),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5410,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6076,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3808,Z6953,Z3808,Z3808⟩⟩,⟨⟨(R u65 Z845 65),(R Z5092 u27 27),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,(R (R Z5503 u27 27) u117 117),Z1803,Z1803⟩,⟨(R u104 Z2910 104),(R Z6304 u80 80),(R u104 Z2910 104),(R u104 Z2910 104)⟩,⟨Z4170,Z7272,Z4170,Z4170⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4435 u107 107),Z7582,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,(R Z5215 u27 27),Z1046,Z1046⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5712,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z3372,Z6588,Z3372,Z3372⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4703,(R Z7815 u52 52),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1233 u87 87),(R Z5338 u93 93),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2346,Z5956,Z2346,Z2346⟩,⟨Z3647,Z6807,Z3647,Z3647⟩⟩,⟨⟨(R Z650 u93 93),(R Z4982 u107 107),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u30 (R u28 Z1607 28) 30),(R Z5433 u27 27),(R u30 (R u28 Z1607 28) 30),(R u30 (R u28 Z1607 28) 30)⟩,⟨Z2661,Z6142,Z2661,Z2661⟩,⟨Z3861,Z7012,Z3861,Z3861⟩⟩,⟨⟨Z887,(R Z5110 u93 93),Z887,Z887⟩,⟨Z1876,(R (R Z5542 u93 93) u107 107),Z1876,Z1876⟩,⟨(R u121 Z2953 121),Z6352,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4232 u114 114),Z7364,(R Z4232 u114 114),(R Z4232 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4292 u114 114),(R Z7453 u80 80),(R u1 Z15 1)⟩,⟨(R Z943 u27 27),(R Z5151 u114 114),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z5573 u93 93) u114 114) u117 117),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6408,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z247,Z4562,(R Z7630 u52 52),Z247⟩,⟨Z1106,(R Z5243 u117 117),Z1106,Z1106⟩,⟨Z2183,(R Z5779 u117 117),Z2183,Z2183⟩,⟨Z3430,(R Z6646 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z469 76),Z4926,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1379,Z5375,Z1379,Z1379⟩,⟨(R u63 Z2415 63),Z6004,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3716,Z6857,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z710 7),(R Z5051 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R Z5468 u27 27),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2813 126),Z6210,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4071,Z7139,Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4354 u27 27) u117 117),Z7495,(R u65 Z32 65)⟩,⟨(R u28 Z978 28),Z5173,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1977,Z5614,Z1977,Z1977⟩,⟨(R u126 Z3198 126),Z6466,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4610 u107 107),Z7697,(R u7 Z303 7)⟩,⟨(R u7 Z1139 7),Z5296,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2243,(R Z5809 u107 107),Z2243,Z2243⟩,⟨Z3500,Z6706,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z522 76),Z4945,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 (R (R Z1418 u12 12) u27 27) 28),Z5395,(R u28 (R (R Z1418 u12 12) u27 27) 28),(R u28 (R (R Z1418 u12 12) u27 27) 28)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6046,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3775,Z6911,Z3775,Z3775⟩⟩,⟨⟨Z774,Z5077,Z774,Z774⟩,⟨Z1743,(R Z5486 u27 27),Z1743,Z1743⟩,⟨Z2857,Z6270,Z2857,Z2857⟩,⟨(R Z4130 u27 27),Z7220,(R Z4130 u27 27),(R Z4130 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4400 u93 93) u114 114),(R Z7544 u52 52),(R u65 Z66 65)⟩,⟨(R Z1017 u92 92),(R Z5199 u107 107),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2023 71),Z5633,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3324,Z6518,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z329 71),Z4666,Z7772,(R u71 Z329 71)⟩,⟨Z1207,(R Z5324 u27 27),Z1207,Z1207⟩,⟨Z2310,(R Z5847 u117 117),Z2310,Z2310⟩,⟨Z3581,Z6773,Z3581,Z3581⟩⟩,⟨⟨Z609,(R Z4964 u27 27),Z609,Z609⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5418 u27 27) u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2613,Z6092,Z2613,Z2613⟩,⟨Z3827,Z6973,Z3827,Z3827⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5096 u27 27) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5512 u93 93) u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2917,(R Z6318 u80 80),Z2917,Z2917⟩,⟨Z4192,(R Z7281 u52 52),Z4192,Z4192⟩⟩⟩,⟨⟨⟨Z141,(R Z4448 u114 114),Z7597,Z141⟩,⟨(R (R (R Z1071 u87 87) u93 93) u117 117),(R Z5219 u27 27),(R (R (R Z1071 u87 87) u93 93) u117 117),(R (R (R Z1071 u87 87) u93 93) u117 117)⟩,⟨(R u57 Z2089 57),(R Z5741 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3378,Z6600,Z3378,Z3378⟩⟩,⟨⟨Z387,Z4905,(R Z7828 u52 52),Z387⟩,⟨(R u121 Z1270 121),Z5345,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2382 126),Z5968,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3658,(R Z6816 u52 52),Z3658,Z3658⟩⟩,⟨⟨Z654,(R Z4987 u117 117),Z654,Z654⟩,⟨(R u28 Z1612 28),(R (R Z5437 u27 27) u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2665,(R Z6162 u52 52),Z2665,Z2665⟩,⟨Z3868,(R Z7020 u52 52),Z3868,Z3868⟩⟩,⟨⟨Z895,Z5116,Z895,Z895⟩,⟨Z1893,(R Z5549 u93 93),Z1893,Z1893⟩,⟨(R u121 Z2957 121),Z6366,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4246,(R Z7375 u52 52),Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4303,(R Z7460 u80 80),(R u65 Z19 65)⟩,⟨Z958,Z5155,Z958,Z958⟩,⟨(R u104 Z1953 104),(R (R Z5581 u93 93) u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z3059 121),Z6422,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z270,Z4571,Z7654,Z270⟩,⟨Z1114,(R Z5268 u107 107),Z1114,Z1114⟩,⟨Z2188,(R (R Z5790 u107 107) u114 114),Z2188,Z2188⟩,⟨Z3446,Z6662,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z479 76),Z4930,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1388 u92 92),Z5379,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2431,Z6016,Z2431,Z2431⟩,⟨Z3722,Z6866,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z719 7),(R Z5059 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R (R Z5473 u27 27) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2826,(R Z6226 u52 52),Z2826,Z2826⟩,⟨Z4094,(R Z7173 u80 80),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4371 u93 93),Z7506,(R u1 Z36 1)⟩,⟨(R u28 Z987 28),(R Z5178 u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1995 7),(R (R Z5619 u107 107) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6480,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),Z4624,Z7704,(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R Z5303 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2248,Z5818,Z2248,Z2248⟩,⟨Z3506,Z6714,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z576 76),Z4949,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u30 Z1450 30),Z5400,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6056,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3782,Z6929,Z3782,Z3782⟩⟩,⟨⟨(R Z783 u12 12),Z5081,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5491 u27 27),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z6286 u52 52),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨Z4152,Z7232,Z4152,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4408 u93 93) u117 117),Z7554,(R u65 Z70 65)⟩,⟨(R Z1022 u92 92),Z5203,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u104 Z2070 104),(R Z5638 u114 114),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3335,(R Z6528 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4678 u114 114) u117 117),(R Z7785 u52 52),(R u7 Z335 7)⟩,⟨Z1223,(R Z5330 u93 93),Z1223,Z1223⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5855 u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3606,(R Z6789 u80 80),Z3606,Z3606⟩⟩,⟨⟨Z621,(R (R Z4970 u93 93) u107 107),Z621,Z621⟩,⟨(R Z1574 u27 27),(R (R Z5423 u27 27) u93 93),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2637 u52 52),Z6108,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3831,(R Z6980 u52 52),Z3831,Z3831⟩⟩,⟨⟨Z864,(R Z5100 u27 27),Z864,Z864⟩,⟨(R u36 Z1827 36),(R Z5516 u93 93),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u57 Z2939 57),(R Z6326 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4201,(R Z7301 u80 80),Z4201,Z4201⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4456 u117 117),Z7608,(R u76 Z181 76)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5226 u93 93) u107 107),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2117 121),(R (R Z5757 u107 107) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3386,Z6614,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z415 65),Z4910,(R Z7838 u52 52),(R u65 Z415 65)⟩,⟨Z1288,Z5349,Z1288,Z1288⟩,⟨(R u126 Z2390 126),Z5976,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3666,(R Z6827 u52 52),Z3666,Z3666⟩⟩,⟨⟨(R u30 Z664 30),Z5016,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u30 Z1620 30),(R Z5441 u27 27),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2710,(R Z6174 u80 80),Z2710,Z2710⟩,⟨Z3882,(R Z7032 u52 52),Z3882,Z3882⟩⟩,⟨⟨Z907,Z5120,Z907,Z907⟩,⟨Z1898,(R (R Z5556 u93 93) u107 107),Z1898,Z1898⟩,⟨(R u121 Z2961 121),Z6374,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4259 u93 93),(R Z7386 u52 52),(R Z4259 u93 93),(R Z4259 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4314 u27 27) u93 93),(R Z7468 u80 80),(R u65 Z23 65)⟩,⟨(R Z968 u87 87),(R Z5160 u107 107),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u104 Z1961 104),(R Z5599 u107 107),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3105,Z6434,Z3105,Z3105⟩⟩,⟨⟨Z291,(R Z4591 u107 107),(R Z7671 u52 52),Z291⟩,⟨(R Z1123 u94 94),(R (R Z5279 u107 107) u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2200,(R Z5794 u107 107),Z2200,Z2200⟩,⟨Z3471,Z6672,Z3471,Z3471⟩⟩,⟨⟨Z484,Z4935,Z484,Z484⟩,⟨(R Z1392 u92 92),(R (R Z5384 u107 107) u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2451 u127 127),(R Z6024 u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3738,Z6873,Z3738,Z3738⟩⟩,⟨⟨(R u7 Z725 7),Z5065,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R (R (R Z5477 u27 27) u107 107) u117 117),Z1712,Z1712⟩,⟨(R u63 Z2830 63),(R Z6236 u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4110,(R Z7193 u80 80),Z4110,Z4110⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4386 u93 93) u107 107),(R Z7520 u52 52),(R u1 Z40 1)⟩,⟨Z1000,Z5184,Z1000,Z1000⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5623 u107 107),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6492,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4633 u117 117),Z7712,(R u7 Z317 7)⟩,⟨Z1187,(R Z5316 u27 27),Z1187,Z1187⟩,⟨(R u36 Z2256 36),(R Z5825 u114 114),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3521,Z6748,Z3521,Z3521⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4955 u27 27),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5405 u114 114),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u57 Z2518 57),Z6068,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3801,(R Z6937 u80 80),Z3801,Z3801⟩⟩,⟨⟨(R u1 Z817 1),Z5085,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1768 36),(R (R Z5497 u27 27) u114 114),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z6296 u80 80),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,⟨Z4160,Z7259,Z4160,Z4160⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4416 u93 93),(R Z7566 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R (R Z5208 u27 27) u93 93),Z1032,Z1032⟩,⟨(R u104 (R Z2077 u100 100) 104),Z5645,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z3352,Z6572,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z340 7),(R Z4688 u114 114),(R Z7801 u52 52),(R u7 Z340 7)⟩,⟨Z1228,(R (R Z5334 u93 93) u114 114),Z1228,Z1228⟩,⟨Z2339,(R Z5864 u117 117),Z2339,Z2339⟩,⟨Z3611,Z6800,Z3611,Z3611⟩⟩,⟨⟨Z632,(R (R Z4975 u93 93) u117 117),Z632,Z632⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z5427 u27 27) u93 93) u117 117),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2646,Z6124,Z2646,Z2646⟩,⟨Z3854,Z7003,Z3854,Z3854⟩⟩,⟨⟨Z879,(R (R Z5106 u93 93) u107 107),Z879,Z879⟩,⟨(R (R (R u36 Z1844 36) u40 40) u52 52),(R (R Z5533 u93 93) u107 107),(R (R (R u36 Z1844 36) u40 40) u52 52),(R (R (R u36 Z1844 36) u40 40) u52 52)⟩,⟨(R u121 Z2949 121),(R (R Z6342 u52 52) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4221,Z7326,Z4221,Z4221⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4531 u114 114),Z7615,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R (R Z5231 u93 93) u117 117),Z1079,Z1079⟩,⟨Z2145,(R Z5762 u114 114),Z2145,Z2145⟩,⟨Z3413,(R Z6622 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z428 65),Z4914,(R Z7851 u52 52),(R u65 Z428 65)⟩,⟨(R u28 Z1302 28),Z5365,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2396,Z5984,Z2396,Z2396⟩,⟨Z3674,Z6835,Z3674,Z3674⟩⟩,⟨⟨Z696,(R (R Z5023 u107 107) u114 114),Z696,Z696⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5458 u27 27) u114 114),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6188,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3947,Z7062,Z3947,Z3947⟩⟩,⟨⟨(R Z914 u114 114),Z5124,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1919,(R (R Z5562 u93 93) u117 117),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6386,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4264,(R Z7417 u80 80),Z4264,Z4264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4279 u107 107),(R Z7437 u80 80),(R u1 Z10 1)⟩,⟨Z940,(R Z5148 u107 107),Z940,Z940⟩,⟨Z1924,(R (R Z5568 u93 93) u117 117),Z1924,Z1924⟩,⟨(R u57 Z3020 57),Z6400,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4555 u107 107),Z7622,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,Z5239,Z1088,Z1088⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5775 u114 114) u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3425,Z6640,Z3425,Z3425⟩⟩,⟨⟨(R Z461 u12 12),(R Z4922 u27 27),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1339 u94 94),Z5370,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2406,Z5998,Z2406,Z2406⟩,⟨Z3710,Z6849,Z3710,Z3710⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5042 u114 114),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u1 Z1666 1),(R Z5465 u27 27),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6204,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4059,Z7104,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4334 u27 27) u107 107),(R (R Z7484 u52 52) u80 80),(R u65 Z29 65)⟩,⟨Z973,(R Z5168 u117 117),Z973,Z973⟩,⟨Z1968,(R Z5611 u114 114),Z1968,Z1968⟩,⟨(R (R Z3123 u92 92) u128 128),Z6452,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z296,(R Z4602 u107 107),(R Z7683 u52 52),Z296⟩,⟨(R u7 Z1132 7),(R Z5288 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2213,(R Z5800 u107 107),Z2213,Z2213⟩,⟨Z3491,Z6700,Z3491,Z3491⟩⟩,⟨⟨(R Z515 u12 12),Z4942,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1412 28),Z5390,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6040,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3760,Z6892,Z3760,Z3760⟩⟩,⟨⟨(R u71 Z749 71),(R Z5073 u27 27),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1727 36),(R Z5483 u27 27),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u63 Z2840 63),Z6260,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z4123,Z7207,Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4394 u93 93),Z7540,(R u65 Z63 65)⟩,⟨Z1009,Z5195,Z1009,Z1009⟩,⟨(R u71 Z2019 71),Z5629,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,Z6506,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z324 71),Z4654,(R Z7730 u52 52),(R u71 Z324 71)⟩,⟨Z1203,(R (R Z5321 u27 27) u114 114),Z1203,Z1203⟩,⟨(R u76 Z2287 76),(R Z5841 u114 114),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3547,(R Z6762 u52 52),Z3547,Z3547⟩⟩,⟨⟨Z599,(R (R Z4960 u27 27) u114 114),Z599,Z599⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5412 u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6078,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3823,Z6965,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5093 u27 27) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5504 u27 27) u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2911,(R Z6306 u80 80),Z2911,Z2911⟩,⟨(R Z4176 u117 117),Z7275,(R Z4176 u117 117),(R Z4176 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4439,Z7584,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1047,(R (R Z5216 u27 27) u114 114),Z1047,Z1047⟩,⟨(R u104 (R Z2082 u100 100) 104),Z5714,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨Z3373,Z6592,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z366 71),(R Z4711 u117 117),(R Z7817 u52 52),(R u71 Z366 71)⟩,⟨Z1235,Z5341,Z1235,Z1235⟩,⟨Z2347,Z5960,Z2347,Z2347⟩,⟨Z3653,Z6812,Z3653,Z3653⟩⟩,⟨⟨(R Z651 u93 93),Z4983,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u30 Z1608 30),(R (R Z5434 u27 27) u107 107),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2662,Z6144,Z2662,Z2662⟩,⟨Z3862,(R Z7014 u52 52),Z3862,Z3862⟩⟩,⟨⟨Z888,(R (R Z5111 u93 93) u117 117),Z888,Z888⟩,⟨Z1879,(R Z5544 u93 93),Z1879,Z1879⟩,⟨(R u121 Z2954 121),Z6356,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4235,Z7366,Z4235,Z4235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4294,(R Z7454 u80 80),(R u1 Z16 1)⟩,⟨Z945,Z5152,Z945,Z945⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5575 u93 93) u114 114),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3032 57),Z6416,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z267,Z4564,(R Z7632 u52 52),Z267⟩,⟨Z1108,Z5244,Z1108,Z1108⟩,⟨Z2185,(R Z5783 u117 117),Z2185,Z2185⟩,⟨Z3441,(R Z6648 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z470 76),Z4927,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1381,(R Z5376 u114 114),Z1381,Z1381⟩,⟨(R u63 Z2418 63),Z6006,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3718,(R Z6861 u52 52),Z3718,Z3718⟩⟩,⟨⟨(R u7 Z713 7),(R Z5052 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R (R Z5469 u27 27) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2818 126),Z6212,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4082,Z7145,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4362 u27 27),Z7497,(R u65 Z33 65)⟩,⟨(R u28 Z981 28),(R Z5174 u117 117),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1990 7),Z5615,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3204 126),Z6468,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4614 u107 107),Z7698,(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R Z5298 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2244 36),(R (R Z5811 u107 107) u117 117),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3501,Z6708,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z525 76),(R Z4946 u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z5397 u114 114),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R u104 Z2482 104),Z6048,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3776,Z6920,Z3776,Z3776⟩⟩,⟨⟨(R Z779 u12 12),Z5078,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1756,(R (R Z5488 u27 27) u114 114),Z1756,Z1756⟩,⟨(R (R Z2872 u117 117) u127 127),Z6272,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z4131 u27 27),Z7221,(R Z4131 u27 27),(R Z4131 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4403 u93 93),Z7546,(R u65 Z67 65)⟩,⟨(R Z1018 u92 92),Z5200,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u104 Z2058 104),(R Z5634 u117 117),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3325,Z6522,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z331 71),Z4667,Z7776,(R u71 Z331 71)⟩,⟨Z1219,(R Z5325 u27 27),Z1219,Z1219⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5848 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3582,Z6775,Z3582,Z3582⟩⟩,⟨⟨Z615,(R Z4966 u93 93),Z615,Z615⟩,⟨Z1553,(R (R Z5420 u27 27) u93 93),Z1553,Z1553⟩,⟨Z2632,(R Z6094 u52 52),Z2632,Z2632⟩,⟨Z3828,Z6975,Z3828,Z3828⟩⟩,⟨⟨(R u65 Z854 65),(R Z5097 u27 27),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1817 u107 107),(R Z5513 u93 93),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u104 Z2920 104),(R Z6320 u80 80),(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R Z4198 u93 93),Z7282,(R Z4198 u93 93),(R Z4198 u93 93)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4451,Z7599,(R u36 Z157 36)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5220 u27 27),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u57 Z2095 57),(R Z5753 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3382,Z6602,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z389 1),(R Z4906 u27 27),Z7829,(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5346 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2384 126),(R Z5970 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3661,Z6821,Z3661,Z3661⟩⟩,⟨⟨(R u30 Z655 30),Z4989,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1614,(R Z5438 u27 27),Z1614,Z1614⟩,⟨Z2697,(R Z6164 u52 52),Z2697,Z2697⟩,⟨Z3875,Z7024,Z3875,Z3875⟩⟩,⟨⟨Z901,Z5117,Z901,Z901⟩,⟨Z1894,(R (R Z5552 u93 93) u107 107),Z1894,Z1894⟩,⟨(R u121 Z2958 121),Z6368,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4254 u27 27),Z7377,(R Z4254 u27 27),(R Z4254 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4306,(R Z7461 u80 80),(R u65 Z20 65)⟩,⟨(R Z964 u87 87),(R Z5157 u107 107),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u104 Z1954 104),(R (R Z5582 u93 93) u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6424,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z287,Z4582,Z7656,Z287⟩,⟨Z1115,(R Z5271 u114 114),Z1115,Z1115⟩,⟨Z2194,(R Z5791 u107 107),Z2194,Z2194⟩,⟨Z3447,Z6664,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z480 76),(R Z4931 u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1389 u92 92),Z5380,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6018,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3733,(R Z6867 u52 52),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z720 7),Z5060,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R (R Z5474 u27 27) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2827 63),(R Z6228 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4103,Z7179,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4379 u93 93),Z7514,(R u1 Z37 1)⟩,⟨(R Z993 u52 52),(R Z5180 u114 114),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u7 Z1996 7),(R Z5620 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z3231 63),Z6484,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z309 7),Z4630,Z7705,(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),(R Z5307 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2250 36),(R Z5819 u117 117),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3509,Z6715,Z3509,Z3509⟩⟩,⟨⟨(R u76 Z581 76),Z4950,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u30 Z1455 30),Z5401,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2507,Z6058,Z2507,Z2507⟩,⟨Z3784,Z6931,Z3784,Z3784⟩⟩,⟨⟨(R Z784 u12 12),(R Z5082 u114 114),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5492 u27 27),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6288 u52 52),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R Z4154 u107 107),Z7239,(R Z4154 u107 107),(R Z4154 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4411 u93 93),(R Z7555 u52 52),(R u65 Z71 65)⟩,⟨Z1023,(R Z5204 u117 117),Z1023,Z1023⟩,⟨(R u104 Z2071 104),(R Z5641 u114 114),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3337,Z6530,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z336 7),(R Z4682 u114 114),Z7791,(R u7 Z336 7)⟩,⟨Z1224,(R (R Z5331 u93 93) u107 107),Z1224,Z1224⟩,⟨(R Z2321 u61 61),(R (R Z5857 u114 114) u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3608,Z6793,Z3608,Z3608⟩⟩,⟨⟨Z623,(R Z4971 u93 93),Z623,Z623⟩,⟨Z1585,(R (R Z5424 u27 27) u93 93),Z1585,Z1585⟩,⟨(R Z2638 u52 52),(R Z6112 u80 80),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3833,Z6981,Z3833,Z3833⟩⟩,⟨⟨Z873,(R Z5102 u93 93),Z873,Z873⟩,⟨(R u36 Z1833 36),(R (R Z5517 u93 93) u117 117),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u57 Z2940 57),(R Z6328 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4203,Z7314,Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4459,(R Z7610 u52 52),(R u76 Z184 76)⟩,⟨Z1076,(R Z5227 u93 93),Z1076,Z1076⟩,⟨(R u121 Z2119 121),(R Z5758 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3388,Z6616,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z418 65),Z4911,(R Z7840 u52 52),(R u65 Z418 65)⟩,⟨(R u28 Z1290 28),Z5350,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u126 Z2391 126),Z5978,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3670,Z6831,Z3670,Z3670⟩⟩,⟨⟨(R u30 Z666 30),(R Z5017 u117 117),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u28 Z1623 28),(R Z5454 u27 27),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z6176 u80 80),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3883,Z7035,Z3883,Z3883⟩⟩,⟨⟨Z911,(R Z5121 u114 114),Z911,Z911⟩,⟨Z1899,(R (R Z5557 u93 93) u107 107),Z1899,Z1899⟩,⟨(R u121 Z2962 121),Z6376,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4260 u93 93),Z7387,(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4318 u27 27),(R Z7471 u80 80),(R u65 Z25 65)⟩,⟨(R Z969 u87 87),(R (R Z5161 u107 107) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 Z1962 104),(R Z5602 u114 114),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z3118 u128 128),Z6440,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z292,(R Z4594 u107 107),Z7674,Z292⟩,⟨(R Z1124 u94 94),(R (R Z5281 u107 107) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2202,(R (R Z5796 u107 107) u114 114),Z2202,Z2202⟩,⟨Z3472,Z6690,Z3472,Z3472⟩⟩,⟨⟨Z485,(R Z4937 u27 27),Z485,Z485⟩,⟨Z1393,(R Z5385 u107 107),Z1393,Z1393⟩,⟨(R (R Z2452 u107 107) u127 127),Z6026,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3756,Z6878,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z742 71),Z5066,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1720,(R (R Z5478 u27 27) u107 107),Z1720,Z1720⟩,⟨(R u63 Z2833 63),Z6240,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z4114,(R Z7195 u80 80),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4387 u93 93) u107 107),Z7531,(R u1 Z41 1)⟩,⟨Z1002,(R Z5187 u117 117),Z1002,Z1002⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5625,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3317,Z6498,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z318 71),(R Z4636 u117 117),Z7714,(R u71 Z318 71)⟩,⟨Z1193,(R Z5317 u27 27),Z1193,Z1193⟩,⟨(R u36 Z2259 36),(R Z5828 u117 117),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3522,(R Z6749 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z4956 u27 27),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5406 u114 114),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u121 Z2547 121),Z6070,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3803,(R Z6940 u80 80),Z3803,Z3803⟩⟩,⟨⟨(R u1 Z823 1),Z5086,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1771 36),(R (R Z5499 u27 27) u117 117),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6298 u80 80),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z4162,Z7261,Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4427,Z7572,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,(R Z5209 u27 27),Z1038,Z1038⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z5647 u117 117),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3353,Z6576,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z342 7),(R Z4695 u117 117),(R Z7806 u52 52),(R u7 Z342 7)⟩,⟨(R Z1229 u87 87),(R Z5335 u93 93),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2342,Z5866,Z2342,Z2342⟩,⟨Z3613,Z6802,Z3613,Z3613⟩⟩,⟨⟨(R Z646 u93 93),(R Z4976 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5428 u27 27) u93 93),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2649,Z6128,Z2649,Z2649⟩,⟨Z3858,Z7005,Z3858,Z3858⟩⟩,⟨⟨Z882,(R Z5107 u93 93),Z882,Z882⟩,⟨Z1871,(R Z5534 u93 93),Z1871,Z1871⟩,⟨(R u121 Z2950 121),(R (R Z6344 u52 52) u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4222,Z7328,Z4222,Z4222⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4535,(R Z7616 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1081 30),(R Z5232 u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5768 u114 114),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3415,Z6626,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z430 65),(R Z4915 u114 114),(R Z7852 u52 52),(R u65 Z430 65)⟩,⟨(R u30 Z1305 30),Z5366,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2401,Z5986,Z2401,Z2401⟩,⟨Z3675,Z6836,Z3675,Z3675⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5026 u107 107),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5460 u27 27) u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2717 u100 100),Z6190,(R Z2717 u100 100),(R Z2717 u100 100)⟩,⟨Z3955,(R Z7073 u80 80),Z3955,Z3955⟩⟩,⟨⟨(R Z915 u114 114),Z5138,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1920 u117 117),(R Z5563 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6390,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4271,(R Z7419 u80 80),Z4271,Z4271⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37407 ok37407)
