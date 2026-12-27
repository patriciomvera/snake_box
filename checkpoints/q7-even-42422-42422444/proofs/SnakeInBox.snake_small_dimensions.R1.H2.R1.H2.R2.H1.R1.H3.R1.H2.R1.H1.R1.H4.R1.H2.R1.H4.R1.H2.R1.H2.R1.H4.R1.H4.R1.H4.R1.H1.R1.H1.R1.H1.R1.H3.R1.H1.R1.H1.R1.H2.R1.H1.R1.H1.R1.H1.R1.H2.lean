import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s21571 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3892740136) (lf 90117) (lf 90117)) (node (lf 26940786647049) (lf 7010429357724455305228) (lf 26940786647049) (lf 26940786647049)) (lf 48934106488855) (lf 3277083)) (node (node (lf 95118293049477) (lf 7114014772) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512784544503578646) (lf 972859988789952534) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101321431) (lf 3473755)) (node (node (lf 116558702747780) (lf 15435874362) (lf 116558702747780) (lf 116558702747780)) (node (lf 15235326147) (lf 1071957878195994672) (lf 15235326147) (lf 15235326147)) (lf 16712081637) (lf 9329000500)) (node (node (lf 6375596055) (lf 9150593983432754987092) (lf 6375596055) (lf 6375596055)) (lf 990904631520952460) (lf 2040055) (lf 1035944469373550616))) (node (node (node (lf 1204359) (lf 864785690750517292) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 101164465258508) (lf 97318390243469) (lf 97318390243469)) (lf 122609976533143) (lf 3195179)) (node (node (lf 1302673) (lf 16107044916) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925158) (lf 909811792090497050) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101313240) (lf 3408231)) (node (node (lf 7896026205551422750854) (lf 131948912263226) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 125908377247941) (lf 15906676909) (lf 112159514902604)) (node (node (lf 87046201075363972919787536) (lf 81369229328392) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 13893198023) (lf 16711884985) (lf 85765799706652))) (node (node (node (lf 2483200005) (lf 963864884029112364) (lf 2483200005) (lf 2483200005)) (node (lf 4228243495) (lf 7305604288900155785236) (lf 4228243495) (lf 4228243495)) (lf 53332287332377) (lf 3547567)) (node (node (lf 5436219409) (lf 125351037190196) (lf 5436219409) (lf 5436219409)) (node (lf 483373) (lf 999906875724562464) (lf 483373) (lf 483373)) (lf 15369789637) (lf 3391859)) (node (node (lf 85232590957989897410068490) (lf 126457528238156) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 127008023044291) (lf 1974385) (lf 94561490010136)) (node (node (lf 29139809902627) (lf 12348293128) (lf 29139809902627) (lf 29139809902627)) (lf 5704933443) (lf 3252619) (lf 864776894657544220))) (node (node (node (lf 106507) (lf 954863182198259764) (lf 106507) (lf 106507)) (node (lf 131954281685164) (lf 6494001592850987663380) (lf 131954281685164) (lf 131954281685164)) (lf 1558297154224275482) (lf 3211601)) (node (node (lf 12013756563) (lf 125356540198966) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 828759099599880230) (lf 1581121) (lf 1581121)) (lf 16577847527) (lf 85771235524636)) (node (node (lf 121506572230797) (lf 15435874394) (lf 121506572230797) (lf 121506572230797)) (lf 113263322349706) (lf 2023635) (lf 475160)) (node (node (lf 30239724216359) (lf 891809487940616200) (lf 30239724216359) (lf 30239724216359)) (lf 119311307530437) (lf 3326221) (lf 10469720092)))) (node (node (node (node (lf 155659) (lf 475176) (lf 155659) (lf 155659)) (node (lf 90068884478223274941366282) (lf 666609716033650700) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 103367511432038939215151126) (lf 3277089)) (node (node (lf 6346382602072256233604) (lf 954868679756480564) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101717107957911) (lf 6494001593950499291158) (lf 101717107957911) (lf 101717107957911)) (lf 14967038111) (lf 3342687)) (node (node (lf 10256632915856673923090) (lf 954875276826345530) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 14161633475) (lf 111063023091786) (lf 14161633475) (lf 14161633475)) (lf 16644882660) (lf 1138746)) (node (node (lf 14966579355) (lf 1103463281961631756) (lf 14966579355) (lf 14966579355)) (lf 1062970472097415308) (lf 2023655) (lf 1117015860944044056))) (node (node (node (lf 1597579) (lf 963864884029063212) (lf 1597579) (lf 1597579)) (node (lf 792728653582860428) (lf 828753600296828940) (lf 792728653582860428) (lf 792728653582860428)) (lf 9076798002144061571222) (lf 3244337)) (node (node (lf 1302663) (lf 112156226453556) (lf 1302663) (lf 1302663)) (node (lf 9076653868811560468630) (lf 747687700647411744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7181475939) (lf 3391851)) (node (node (lf 18143619768329) (lf 1080989262411497530) (lf 18143619768329) (lf 18143619768329)) (lf 1026937276964839618) (lf 62129856929895) (lf 85765396856856)) (node (node (lf 2886000675) (lf 738672804676943880) (lf 2886000675) (lf 2886000675)) (lf 16040714439) (lf 16577847487) (lf 954848888547082268))) (node (node (node (lf 13221601413) (lf 1035922479140782124) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446959) (lf 747678904554356756) (lf 62126769446959) (lf 62126769446959)) (lf 123709622509781) (lf 3162439)) (node (node (lf 1543675923) (lf 12214288438) (lf 1543675923) (lf 1543675923)) (node (lf 532509) (lf 828753601907441700) (lf 532509) (lf 532509)) (lf 15906676933) (lf 3375481)) (node (node (lf 85772310036618) (lf 125358553464916) (lf 85772310036618) (lf 85772310036618)) (lf 1035945575395639430) (lf 202317723467824) (lf 100059182432280)) (node (node (lf 55528894341157) (lf 118753161641992) (lf 55528894341157) (lf 55528894341157)) (lf 14430150867) (lf 3514795) (lf 963856087936090140))) (node (node (node (lf 1155211) (lf 1026920777309929524) (lf 1155211) (lf 1155211)) (node (lf 3691421747) (lf 747678907372978196) (lf 3691421747) (lf 3691421747)) (lf 15101304989) (lf 3342673)) (node (node (lf 29139004497941) (lf 8486466144289054965814) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115624272048) (lf 882806693175001126) (lf 106115624272048) (lf 106115624272048)) (lf 16577781927) (lf 1116978478823964700)) (node (node (lf 120956816408716) (lf 126458870415456) (lf 120956816408716) (lf 120956816408716)) (lf 42336231399437) (lf 1728691) (lf 963875879145439256)) (node (node (lf 10846928735012546469922) (lf 130854232637448) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 121510599237829) (lf 3260687) (lf 136349911810076)))) (node (node (node (node (lf 548883) (lf 15033172008) (lf 548883) (lf 548883)) (node (lf 11476942986) (lf 6051225687487578062860) (lf 11476942986) (lf 11476942986)) (lf 122610110881943) (lf 3211559)) (node (node (lf 7527046286980775231620) (lf 13690830900) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101717107859607) (lf 972878684648833046) (lf 101717107859607) (lf 101717107859607)) (lf 53332689952801) (lf 3514795)) (node (node (lf 10256777044239291965458) (lf 1008922871206674490) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 55531042086981) (lf 1071975465952673872) (lf 55531042086981) (lf 55531042086981)) (lf 58830516477995) (lf 9329000506)) (node (node (lf 53330676293663) (lf 76967961526280) (lf 53330676293663) (lf 53330676293663)) (lf 6376005711) (lf 16577781943) (lf 10469310492))) (node (node (node (lf 7158066364012550996100) (lf 1035922479140732972) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693858444) (lf 972878683977744396) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1777753) (lf 3473717)) (node (node (lf 1140957193) (lf 963886874261880884) (lf 1140957193) (lf 1140957193)) (node (lf 16644513974) (lf 792724797103849504) (lf 16644513974) (lf 16644513974)) (lf 15369789603) (lf 3244399)) (node (node (lf 48930482233365) (lf 123158187999296) (lf 48930482233365) (lf 48930482233365)) (lf 8412670172895966150788) (lf 110620845065368920025317422) (lf 1026906483658555416)) (node (node (lf 15235063971) (lf 882787994900283400) (lf 15235063971) (lf 15235063971)) (lf 12396644407632502292496) (lf 16510730430) (lf 1026906483658752028))) (node (node (node (lf 1237127) (lf 7822284272944942678060) (lf 1237127) (lf 1237127)) (node (lf 91882494582086001678942224) (lf 81369229426708) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1117015867454570708) (lf 3293511)) (node (node (lf 1812127763) (lf 1008906378532044854) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 7305703376888051138596) (lf 1564735) (lf 1564735)) (lf 9003074083391570215076) (lf 3473785)) (node (node (lf 18143888236557) (lf 136353669906516) (lf 18143888236557) (lf 18143888236557)) (lf 99739700883462732043010058) (lf 811091) (lf 123151745187864)) (node (node (lf 94569074278532) (lf 90165322481672) (lf 94569074278532) (lf 94569074278532)) (lf 14430134419) (lf 3227913) (lf 85769020981276))) (node (node (node (lf 1155085) (lf 475188) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 972878684514615316) (lf 12282388627) (lf 12282388627)) (lf 1008927826794610844) (lf 3359063)) (node (node (lf 83417800140907063963435012) (lf 12885426234) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1597507) (lf 972878685722574886) (lf 1597507) (lf 1597507)) (lf 135805726941383) (lf 94567328546860)) (node (node (lf 2214846491) (lf 15301689444) (lf 2214846491) (lf 2214846491)) (lf 1495239061920055308) (lf 2007253) (lf 14362001432)) (node (node (lf 100066766635142) (lf 5534689831825006821388) (lf 100066766635142) (lf 100066766635142)) (lf 9003002018649834406084) (lf 3162391) (lf 8486457122796149047324)))) (node (node (node (node (lf 1138821) (lf 7114276904) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 7453178237092054122508) (lf 97318390292645) (lf 97318390292645)) (lf 122609976631495) (lf 3326247)) (node (node (lf 647215) (lf 15033172020) (lf 647215) (lf 647215)) (node (lf 100617327796375) (lf 738675003700281370) (lf 100617327796375) (lf 100617327796375)) (lf 1585320401054597152) (lf 3457381)) (node (node (lf 819742003734659206) (lf 117653784674362) (lf 819742003734659206) (lf 819742003734659206)) (lf 11953940565911115702276) (lf 16175177957) (lf 15033171979)) (node (node (lf 53330676293657) (lf 738671705165299720) (lf 53330676293657) (lf 53330676293657)) (lf 7449731147) (lf 25233924214) (lf 7822194192156302082076))) (node (node (node (lf 2483101701) (lf 8412535047308448284716) (lf 2483101701) (lf 2483101701)) (node (lf 7449485359) (lf 7969669061156398088212) (lf 7449485359) (lf 7449485359)) (lf 66526963769431) (lf 3522871)) (node (node (lf 3288473609) (lf 116555346772020) (lf 3288473609) (lf 3288473609)) (node (lf 34638576115755) (lf 107764488110112) (lf 34638576115755) (lf 34638576115755)) (lf 1876069) (lf 3408241)) (node (node (lf 50031738724379) (lf 136352327729216) (lf 50031738724379) (lf 50031738724379)) (lf 1468220762757849154) (lf 16175194343) (lf 1116978477548142616)) (node (node (lf 12013887651) (lf 84664543035400) (lf 12013887651) (lf 12013887651)) (lf 12396716473473078755344) (lf 3162371) (lf 1116978477548339228))) (node (node (node (lf 9740061028098951421956) (lf 8412724198492798189612) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 132504104607917) (lf 7231862348601457147924) (lf 132504104607917) (lf 132504104607917)) (lf 136354476007638) (lf 3244363)) (node (node (lf 14161191059) (lf 112162400469046) (lf 14161191059) (lf 14161191059)) (node (lf 12953575607) (lf 7969876235535350530084) (lf 12953575607) (lf 12953575607)) (lf 13208400242012121219110) (lf 3416479)) (node (node (lf 2214830101) (lf 14362165334) (lf 2214830101) (lf 2214830101)) (lf 927853687049044106) (lf 2023669) (lf 131948911951896)) (node (node (lf 1026915284114751620) (lf 891803990382395400) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1531272257522516036) (lf 3178765) (lf 8412580074508629049372))) (node (node (node (lf 86321394720901) (lf 6040272948) (lf 86321394720901) (lf 86321394720901)) (node (lf 1387137825643986964) (lf 972858889278717972) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 52232909938767) (lf 3277145)) (node (node (lf 954848892909928580) (lf 14362001466) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 6644359235) (lf 972868784883367974) (lf 6644359235) (lf 6644359235)) (lf 9076870067985174806694) (lf 1105972)) (node (node (lf 2080595991) (lf 963882476483821644) (lf 2080595991) (lf 2080595991)) (lf 130305886871693) (lf 8121147447) (lf 868376)) (node (node (lf 1035927981061849222) (lf 6124985642184786214924) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 9003002018649834291348) (lf 3293463) (lf 9150593952646429409308))))) (node (node (node (node (node (lf 155653) (lf 426024) (lf 155653) (lf 155653)) (node (lf 1333091880732491784) (lf 7231790286609372577804) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 52232641470535) (lf 3178785)) (node (node (lf 112710479093893) (lf 131948912001076) (lf 112710479093893) (lf 112710479093893)) (node (lf 11437512780695877238806) (lf 6125057705276382412822) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15101321423) (lf 3162463)) (node (node (lf 1237015) (lf 868410) (lf 1237015) (lf 1237015)) (node (lf 13624729795) (lf 909834889216999492) (lf 13624729795) (lf 13624729795)) (lf 136355549855972) (lf 136348770959412)) (node (node (lf 6375858207) (lf 9150621006130030886998) (lf 6375858207) (lf 6375858207)) (lf 1062962225558880396) (lf 16712130791) (lf 116555346771992))) (node (node (node (lf 1335431) (lf 11543150636) (lf 1335431) (lf 1335431)) (node (lf 130304007577765) (lf 891789696731185164) (lf 130304007577765) (lf 130304007577765)) (lf 135804653068439) (lf 3309867)) (node (node (lf 1695889) (lf 16643981364) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651925142) (lf 84667764310042) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101296856) (lf 3457383)) (node (node (lf 18143619768341) (lf 1026943867054456890) (lf 18143619768341) (lf 18143619768341)) (lf 117111747289221) (lf 15906480301) (lf 1117004867103031372)) (node (node (lf 1335331) (lf 972858889278226440) (lf 1335331) (lf 1335331)) (lf 14966972619) (lf 1121531563521802424) (lf 864776894657495068))) (node (node (node (lf 4630683653) (lf 94564040261676) (lf 4630683653) (lf 4630683653)) (node (lf 7449468967) (lf 7453178241490100633620) (lf 7449468967) (lf 7449468967)) (lf 66526426865689) (lf 3195205)) (node (node (lf 11879456909) (lf 131948912263220) (lf 11879456909) (lf 11879456909)) (node (lf 483357) (lf 972888576092618784) (lf 483357) (lf 483357)) (lf 15369789605) (lf 3424627)) (node (node (lf 711654513434574986) (lf 117661971955796) (lf 711654513434574986) (lf 711654513434574986)) (lf 127008023109831) (lf 62129856716849) (lf 11543085080)) (node (node (lf 29140078370853) (lf 107756703186952) (lf 29140078370853) (lf 29140078370853)) (lf 5704933395) (lf 3318163) (lf 10469457948))) (node (node (node (lf 221195) (lf 963870381587218484) (lf 221195) (lf 221195)) (node (lf 131953275011216) (lf 828753600833699860) (lf 131953275011216) (lf 131953275011216)) (lf 1558295504352788506) (lf 3244369)) (node (node (lf 14161240211) (lf 12214681654) (lf 14161240211) (lf 14161240211)) (node (lf 35738356162593) (lf 7305703377987562766374) (lf 35738356162593) (lf 35738356162593)) (lf 16040911047) (lf 819740903416971292)) (node (node (lf 121506572181645) (lf 868442) (lf 121506572181645) (lf 121506572181645)) (lf 1679437) (lf 2023603) (lf 116553870163992)) (node (node (lf 56628003282983) (lf 972874282441244680) (lf 56628003282983) (lf 56628003282983)) (lf 119311307530389) (lf 3162383) (lf 126454307012636)))) (node (node (node (node (lf 286731) (lf 963875879145439272) (lf 286731) (lf 286731)) (node (lf 90068884532267569981440010) (lf 7969660049559096819724) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 119311441748167) (lf 3326241)) (node (node (lf 7526974222789667537028) (lf 105559156588596) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015777091751) (lf 828753600967917590) (lf 105015777091751) (lf 105015777091751)) (lf 1008928926440472734) (lf 3408225)) (node (node (lf 10256777031044749778962) (lf 1026932871938015290) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 15235375299) (lf 8191327254005001420868) (lf 15235375299) (lf 15235375299)) (lf 16644964582) (lf 112159514787898)) (node (node (lf 12819095703) (lf 134702523793446) (lf 12819095703) (lf 12819095703)) (lf 1695823) (lf 2023639) (lf 774704900767809564))) (node (node (node (lf 1335443) (lf 94564040212524) (lf 1335443) (lf 1335443)) (node (lf 1062946280693907620) (lf 882806691430170636) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 9076770979996205891734) (lf 3260721)) (node (node (lf 1695903) (lf 1026932871938015284) (lf 1695903) (lf 1695903)) (node (lf 136902151184567) (lf 792723697592205344) (lf 136902151184567) (lf 136902151184567)) (lf 7181492323) (lf 3441003)) (node (node (lf 48930482233367) (lf 112163071557696) (lf 48930482233367) (lf 48930482233367)) (lf 954875284410613892) (lf 62129856897071) (lf 819740897712504856)) (node (node (lf 11208532131) (lf 747680004065902600) (lf 11208532131) (lf 11208532131)) (lf 16040845519) (lf 16577716415) (lf 963856087936040988))) (node (node (node (lf 11074183301) (lf 94565114003500) (lf 11074183301) (lf 11074183301)) (node (lf 62125695672361) (lf 101165002129428) (lf 62125695672361) (lf 62125695672361)) (lf 136903762043093) (lf 3211591)) (node (node (lf 1812111379) (lf 918834384642457654) (lf 1812111379) (lf 1812111379)) (node (lf 434221) (lf 7305658340891777351716) (lf 434221) (lf 434221)) (lf 15906676901) (lf 3408249)) (node (node (lf 86871821664394) (lf 126458065109076) (lf 86871821664394) (lf 86871821664394)) (lf 1035945575865442438) (lf 16175194289) (lf 3892740120)) (node (node (lf 88255274378863047984037892) (lf 792723697592205320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14295916739) (lf 3547567) (lf 85767947239452))) (node (node (node (lf 1269899) (lf 1035927976698888244) (lf 1269899) (lf 1269899)) (node (lf 3959857203) (lf 7969741118750436147220) (lf 3959857203) (lf 3959857203)) (lf 14832804045) (lf 3375445)) (node (node (lf 46731190542357) (lf 9150548930943806783542) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953567416) (lf 891813892429758502) (lf 12953567416) (lf 12953567416)) (lf 15503777959) (lf 100059182333963)) (node (node (lf 990878240020267148) (lf 15033253984) (lf 990878240020267148) (lf 990878240020267148)) (lf 44535388872717) (lf 1108019663920054450) (lf 1116998268757737496)) (node (node (lf 10847144907794660253730) (lf 972885277557686280) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 121510599237781) (lf 3293455) (lf 7896161312436369653788)))) (node (node (node (node (lf 548899) (lf 868392) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 6125012663782550487052) (lf 1417261) (lf 1417261)) (lf 135804250415303) (lf 3227943)) (node (node (lf 253963) (lf 14227767348) (lf 253963) (lf 253963)) (node (lf 135802102669479) (lf 7969876227838769135638) (lf 135802102669479) (lf 135802102669479)) (lf 53332287299617) (lf 3375461)) (node (node (lf 100615985488019) (lf 1035944469373550650) (lf 100615985488019) (lf 100615985488019)) (lf 46734412128261) (lf 1630363545429098570) (lf 12885426187)) (node (node (lf 35736342732825) (lf 675621309442588680) (lf 35736342732825) (lf 35736342732825)) (lf 7449747535) (lf 16577650871) (lf 1026906483658653724))) (node (node (node (lf 1089541) (lf 1080958476085526572) (lf 1089541) (lf 1089541)) (node (lf 3288719403) (lf 675621310113693716) (lf 3288719403) (lf 3288719403)) (lf 53332287348821) (lf 3359031)) (node (node (lf 2214731789) (lf 1008922871206674484) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261814) (lf 101166210138144) (lf 136352328261814) (lf 136352328261814)) (lf 15504007363) (lf 3285391)) (node (node (lf 48929945329673) (lf 125357211287616) (lf 48929945329673) (lf 48929945329673)) (lf 1026937276964839556) (lf 13503521126143666798638) (lf 1035913683047514136)) (node (node (lf 11476983971) (lf 909809593067159560) (lf 11476983971) (lf 11476983971)) (lf 12396716465226540220432) (lf 16510599358) (lf 1035913683047710748))) (node (node (node (lf 1368199) (lf 116559775957036) (lf 1368199) (lf 1368199)) (node (lf 91882494649641645491191824) (lf 972858889278324756) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 123159866687700) (lf 3342663)) (node (node (lf 10134659219) (lf 1035927976698921014) (lf 10134659219) (lf 10134659219)) (node (lf 35738356211759) (lf 7969786163542802956324) (lf 35738356211759) (lf 35738356211759)) (lf 1892455) (lf 3506553)) (node (node (lf 15944730714125) (lf 14362034262) (lf 15944730714125) (lf 15944730714125)) (lf 99740291179273090748661770) (lf 811059) (lf 125351036878872)) (node (node (lf 125355869642914) (lf 972867685371379720) (lf 125355869642914) (lf 125355869642914)) (lf 963886882651390098) (lf 3260681) (lf 1080949679992553500))) (node (node (node (lf 80999653353768227677749252) (lf 112155286782004) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100067571941522) (lf 7453367392674450538516) (lf 100067571941522) (lf 100067571941522)) (lf 1826911) (lf 3490135)) (node (node (lf 117108525670547) (lf 954868679756480570) (lf 117108525670547) (lf 117108525670547)) (node (lf 4765294659) (lf 999900283486847014) (lf 4765294659) (lf 4765294659)) (lf 135805726941351) (lf 94567328596012)) (node (node (lf 2214846487) (lf 136354743648356) (lf 2214846487) (lf 2214846487)) (lf 121509793849541) (lf 2023543) (lf 15033171992)) (node (node (lf 126455045701766) (lf 5682263784414951669772) (lf 126455045701766) (lf 126455045701766)) (lf 9003002018649834406036) (lf 3211543) (lf 954848890023739420)))) (node (node (node (node (lf 1204357) (lf 1026943867054456872) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 693631313797922828) (lf 97318390292621) (lf 97318390292621)) (lf 122609976631447) (lf 3408169)) (node (node (lf 9961593105864873607178) (lf 15301640244) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 105015642742935) (lf 747682203089240090) (lf 105015642742935) (lf 105015642742935)) (lf 123709958095064) (lf 3506533)) (node (node (lf 963857191810515078) (lf 1026938369496236090) (lf 963857191810515078) (lf 963857191810515078)) (lf 117111747289283) (lf 16175177933) (lf 15033524320)) (node (node (lf 87045020344130017658339344) (lf 747678904554258440) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 6375989319) (lf 206716307161176) (lf 8412490002516081475612))) (node (node (node (lf 4630585349) (lf 11543199788) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 6051225691885624573972) (lf 3154468903) (lf 3154468903)) (lf 53332287348761) (lf 3211583)) (node (node (lf 5435957257) (lf 1080980466318344244) (lf 5435957257) (lf 5435957257)) (node (lf 34638576050203) (lf 111063023042592) (lf 34638576050203) (lf 34638576050203)) (lf 195719848542276) (lf 3457393)) (node (node (lf 50031738740763) (lf 9150593972437638709312) (lf 50031738740763) (lf 50031738740763)) (lf 1468229558850871362) (lf 16175194319) (lf 94560953106456)) (node (node (lf 15235113123) (lf 90162369658888) (lf 15235113123) (lf 15235113123)) (lf 1728595) (lf 3187075) (lf 100066027552796))) (node (node (node (lf 1188963496839159812) (lf 100059450884148) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 132503030833297) (lf 7305649324896429572116) (lf 132503030833297) (lf 132503030833297)) (lf 136354476007636) (lf 3375437)) (node (node (lf 10403111059) (lf 116560447045686) (lf 10403111059) (lf 10403111059)) (node (lf 12953575583) (lf 828755801064947750) (lf 12953575583) (lf 12953575583)) (lf 16040911075) (lf 3383707)) (node (node (lf 2214830093) (lf 136353804124246) (lf 2214830093) (lf 2214830093)) (lf 927853687049044106) (lf 2007267) (lf 136347495333912)) (node (node (lf 125355869642884) (lf 972868784883023880) (lf 125355869642884) (lf 125355869642884)) (lf 1531272257522515988) (lf 3195149) (lf 9150449837458353291292))) (node (node (node (lf 95118293082253) (lf 123151745237044) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499191) (lf 738672804677025814) (lf 1499191) (lf 1499191)) (lf 12913153249393756454942) (lf 3359067)) (node (node (lf 116558702747794) (lf 737338) (lf 116558702747794) (lf 116558702747794)) (node (lf 13356277955) (lf 828759099868315690) (lf 13356277955) (lf 13356277955)) (lf 16175128805) (lf 1138740)) (node (node (lf 4228112411) (lf 1035940071327088716) (lf 4228112411) (lf 4228112411)) (lf 121509793800333) (lf 7986798679) (lf 16107044888)) (node (node (lf 26940786663461) (lf 6272559594774731063308) (lf 26940786663461) (lf 26940786663461)) (lf 1761367) (lf 3326231) (lf 94561490010152))))) (node (node (node (node (node (lf 286725) (lf 117653515960360) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 7305577262904345001996) (lf 1400875) (lf 1400875)) (lf 65427317907527) (lf 3211553)) (node (node (lf 112711552835717) (lf 12885426228) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091763) (lf 6493992586751244533782) (lf 105015777091763) (lf 105015777091763)) (lf 15101321375) (lf 3277151)) (node (node (lf 47832447000599) (lf 16107044922) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161600707) (lf 107764488208452) (lf 14161600707) (lf 14161600707)) (lf 136355549855972) (lf 105562444922938)) (node (node (lf 10671579287) (lf 1035951066443415642) (lf 10671579287) (lf 10671579287)) (lf 1062970472097464460) (lf 16712130775) (lf 1080980466318344216))) (node (node (node (lf 1204363) (lf 918828887084269612) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 909804095509102604) (lf 130304007577741) (lf 130304007577741)) (lf 9076798002144061571270) (lf 3326251)) (node (node (lf 1302667) (lf 954875276826345524) (lf 1302667) (lf 1302667)) (node (lf 9076626847213796245654) (lf 828753601236353050) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1859683) (lf 3539303)) (node (node (lf 13745439023113) (lf 1117015860944044090) (lf 13745439023113) (lf 13745439023113)) (lf 125907840311429) (lf 1080994217999302828) (lf 1117009265149542484)) (node (node (lf 2617548835) (lf 1071938082556772360) (lf 2617548835) (lf 2617548835)) (lf 16040714443) (lf 1941725) (lf 10469408796))) (node (node (node (lf 10000375941) (lf 1008900880973905964) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 693635711844433940) (lf 7449600047) (lf 7449600047)) (lf 66526963769369) (lf 3227973)) (node (node (lf 11812348044) (lf 1026943867054456884) (lf 11812348044) (lf 11812348044)) (node (lf 532533) (lf 999910174259494944) (lf 532533) (lf 532533)) (lf 130307497681061) (lf 3506547)) (node (node (lf 711654513434574986) (lf 14227816532) (lf 711654513434574986) (lf 711654513434574986)) (lf 963883583311200390) (lf 202317723713616) (lf 954857684640038936)) (node (node (lf 55528357437477) (lf 111055640723464) (lf 55528357437477) (lf 55528357437477)) (lf 6107619411) (lf 3350935) (lf 918820090991296540))) (node (node (node (lf 352267) (lf 100061598367796) (lf 352267) (lf 352267)) (node (lf 131954281685136) (lf 7231871355800711905300) (lf 131954281685136) (lf 131954281685136)) (lf 15101305045) (lf 3260753)) (node (node (lf 7748434236364146507923) (lf 136351656640566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691389105) (lf 7969786164642314584102) (lf 106115691389105) (lf 106115691389105)) (lf 16040911015) (lf 85771235573788)) (node (node (lf 86321998758028) (lf 16643981402) (lf 86321998758028) (lf 86321998758028)) (lf 44535388921925) (lf 1859795) (lf 123151745237016)) (node (node (lf 56628540153895) (lf 111063023042568) (lf 56628540153895) (lf 56628540153895)) (lf 121510330785989) (lf 3211535) (lf 10469851164)))) (node (node (node (node (lf 548875) (lf 105559156588584) (lf 548875) (lf 548875)) (node (lf 11544125578) (lf 8191020978444014092300) (lf 11544125578) (lf 11544125578)) (lf 119311441748119) (lf 3195173)) (node (node (lf 7527046280383705464964) (lf 1026926274868150324) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015777091735) (lf 7969741119849947774998) (lf 105015777091735) (lf 105015777091735)) (lf 1843297) (lf 3440993)) (node (node (lf 10256777044238889312274) (lf 1080976068271767610) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 8338874188302428700867) (lf 972886377069412422) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16644964580) (lf 117657073008698)) (node (node (lf 14966579351) (lf 666609712007053320) (lf 14966579351) (lf 14966579351)) (lf 5436465227) (lf 2023607) (lf 85765396955164))) (node (node (node (lf 1597587) (lf 1008900880973856812) (lf 1597587) (lf 1597587)) (node (lf 1062946280693907596) (lf 909828289194442764) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 9076798002144061472918) (lf 3309873)) (node (node (lf 927828394321723526) (lf 1035940071326974004) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12886417590) (lf 101166075904032) (lf 12886417590) (lf 12886417590)) (lf 15504023779) (lf 3457387)) (node (node (lf 48929945346057) (lf 116561118134336) (lf 48929945346057) (lf 48929945346057)) (lf 1026932878448541828) (lf 61030076833839) (lf 85765799510040)) (node (node (lf 11476967587) (lf 792716001010696200) (lf 11476967587) (lf 11476967587)) (lf 62128917192783) (lf 16040845503) (lf 85767947190300))) (node (node (node (lf 13221666949) (lf 1080958476085575724) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446953) (lf 891794094777696276) (lf 62126769446953) (lf 62126769446953)) (lf 136904298930391) (lf 3227975)) (node (node (lf 3422724115) (lf 954863182198292534) (lf 3422724115) (lf 3422724115)) (node (lf 434205) (lf 7969741127546529169444) (lf 434205) (lf 434205)) (lf 15369543845) (lf 3424633)) (node (node (lf 1286173) (lf 14227947604) (lf 1286173) (lf 1286173)) (lf 8486466157489704943750) (lf 16175177905) (lf 426008)) (node (node (lf 125905692565667) (lf 101166075904008) (lf 125905692565667) (lf 125905692565667)) (lf 14295916691) (lf 3178761) (lf 1008892084880883740))) (node (node (node (lf 1400971) (lf 1080963973643681844) (lf 1400971) (lf 1400971)) (node (lf 3959873587) (lf 8191102047635353419796) (lf 3959873587) (lf 3959873587)) (lf 14832803997) (lf 3391829)) (node (node (lf 46732801155093) (lf 8486529194683838267446) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953567408) (lf 909828290939273254) (lf 12953567408) (lf 12953567408)) (lf 131407143526599) (lf 126453166161960)) (node (node (lf 120956816359564) (lf 136354475212896) (lf 120956816359564) (lf 120956816359564)) (lf 1495239061920104460) (lf 2040053) (lf 13690830872)) (node (node (lf 10847144912193109418018) (lf 972888576092618760) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 119311307415701) (lf 3326223) (lf 954848888949997596)))) (node (node (node (node (lf 9518817198302440800260) (lf 16643981352) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 26941055131685) (lf 828747003226963980) (lf 26941055131685) (lf 26941055131685)) (lf 119311441649815) (lf 3260711)) (node (node (lf 385055) (lf 14362001460) (lf 385055) (lf 385055)) (node (lf 105015642841255) (lf 7969903249436533407766) (lf 105015642841255) (lf 105015642841255)) (lf 1585320401457315920) (lf 3391845)) (node (node (lf 118209782145171) (lf 116555346772026) (lf 118209782145171) (lf 118209782145171)) (lf 11953868503918561476612) (lf 1630363545429098538) (lf 13691347020)) (node (node (lf 53328528777241) (lf 693635708220506120) (lf 53328528777241) (lf 53328528777241)) (lf 5302214727) (lf 2039929) (lf 774704901304713244))) (node (node (node (lf 872488965) (lf 819749694074175532) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 6124994653782087483412) (lf 3288719399) (lf 3288719399)) (lf 66526426882133) (lf 3408183)) (node (node (lf 5435957261) (lf 1026937269984591924) (lf 5435957261) (lf 5435957261)) (node (lf 16644571321) (lf 91264834125856) (lf 16644571321) (lf 16644571321)) (lf 15504007331) (lf 3309935)) (node (node (lf 48930482233353) (lf 126456722931776) (lf 48930482233353) (lf 48930482233353)) (lf 1630279) (lf 13503521126143398363182) (lf 85769020735512)) (node (node (lf 12013854883) (lf 82468740972552) (lf 12013854883) (lf 12013854883)) (lf 101553901350691461298487312) (lf 15973728446) (lf 85769020932124))) (node (node (node (lf 1630343) (lf 11543593004) (lf 1630343) (lf 1630343)) (node (lf 91882494649641645491159056) (lf 6125057704176870785044) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 1117015867454570708) (lf 3162443)) (node (node (lf 10403094675) (lf 100062672142390) (lf 10403094675) (lf 10403094675)) (node (lf 34638576148527) (lf 882806693040783396) (lf 34638576148527) (lf 34638576148527)) (lf 61029808365639) (lf 3187075)) (node (node (lf 1946378261) (lf 123159664394326) (lf 1946378261) (lf 1946378261)) (lf 99740291233317385855918090) (lf 679987) (lf 126450682724376)) (node (node (lf 1026915284114751620) (lf 1071946878649925640) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1744981) (lf 3293449) (lf 1116978477548388380))) (node (node (node (lf 81000833945388945089052676) (lf 116553870164020) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557187605) (lf 882786896194338836) (lf 3557187605) (lf 3557187605)) (lf 53332690034775) (lf 3178841)) (node (node (lf 117108525670533) (lf 13690830906) (lf 117108525670533) (lf 117108525670533)) (node (lf 5033730115) (lf 1071957877524906022) (lf 5033730115) (lf 5033730115)) (lf 131407143297191) (lf 9328607284)) (node (node (lf 4228128799) (lf 15435907174) (lf 4228128799) (lf 4228128799)) (lf 112713566560397) (lf 8121147495) (lf 15301640216)) (node (node (lf 1035927981061849222) (lf 666609712812425228) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 9002984002601856041108) (lf 3227927) (lf 8855392004271011168284)))) (node (node (node (node (lf 1335429) (lf 819749693805723692) (lf 1335429) (lf 1335429)) (node (lf 130304007577771) (lf 738667307118886924) (lf 130304007577771) (lf 130304007577771)) (lf 118211661586583) (lf 3522857)) (node (node (lf 1187979) (lf 15435874356) (lf 1187979) (lf 1187979)) (node (lf 135802505322647) (lf 101165404782618) (lf 135802505322647) (lf 135802505322647)) (lf 123709958095064) (lf 3539301)) (node (node (lf 963870385950048390) (lf 1035945568885194810) (lf 963870385950048390) (lf 963870385950048390)) (lf 125907840311491) (lf 16175177901) (lf 1138794)) (node (node (lf 87046200935750735069642768) (lf 792714901499052040) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 7449731143) (lf 25233924184) (lf 9150359765465805717532))) (node (node (node (lf 1409392645) (lf 918828887084318764) (lf 1409392645) (lf 1409392645)) (node (lf 4228243499) (lf 6125012668180596998164) (lf 4228243499) (lf 4228243499)) (lf 66526426882073) (lf 3277119)) (node (node (lf 3288604689) (lf 1008923970718318644) (lf 3288604689) (lf 3288604689)) (node (lf 532539) (lf 118759604551712) (lf 532539) (lf 532539)) (lf 195719848542244) (lf 3482023)) (node (node (lf 85231410240267290920763402) (lf 116561923440716) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1468229559387799623) (lf 16040911055) (lf 3489988632)) (node (node (lf 8338730055520019054755) (lf 91262015504392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5839167571) (lf 3195139) (lf 7822239228152575868956))) (node (node (node (lf 1188972292932182020) (lf 12214255668) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 132504104607889) (lf 738671708118220820) (lf 132504104607889) (lf 132504104607889)) (lf 52232909840411) (lf 3391821)) (node (node (lf 12013723795) (lf 12214550582) (lf 12013723795) (lf 12013723795)) (node (lf 12819292319) (lf 7231889380094826070054) (lf 12819292319) (lf 12819292319)) (lf 15504007367) (lf 9060024331)) (node (node (lf 1946329101) (lf 15033172058) (lf 1946329101) (lf 1946329101)) (lf 113263389532298) (lf 2007219) (lf 12214255640)) (node (node (lf 1368103) (lf 101166478606344) (lf 1368103) (lf 1368103)) (lf 1531270608053633044) (lf 3244301) (lf 112160655638556))) (node (node (node (lf 112710479126669) (lf 125351036928052) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638307581975) (lf 792716001010778134) (lf 34638307581975) (lf 34638307581975)) (lf 12913153249393488019486) (lf 3391835)) (node (node (lf 116558232961156) (lf 15033172026) (lf 116558232961156) (lf 116558232961156)) (node (lf 13624713411) (lf 972878685991010346) (lf 13624713411) (lf 13624713411)) (lf 16711999717) (lf 112159514787892)) (node (node (lf 6375596059) (lf 112157300310092) (lf 6375596059) (lf 6375596059)) (lf 130305886822541) (lf 7986798647) (lf 16643981336)) (node (node (lf 22542605918217) (lf 6493920523659648335884) (lf 22542605918217) (lf 22542605918217)) (lf 52232775721031) (lf 3162395) (lf 94561892663336))))) (node (node (node (node (node (lf 548869) (lf 123151745187880) (lf 548869) (lf 548869)) (node (lf 90067113590792198824411146) (lf 7453151215494289850380) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 52232641372183) (lf 3244321)) (node (node (lf 112711552966797) (lf 918839882200645684) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957927) (lf 7969732112650693017622) (lf 101717107957927) (lf 101717107957927)) (lf 14967038159) (lf 3318163)) (node (node (lf 47830836371475) (lf 16643981370) (lf 47830836371475) (lf 47830836371475)) (node (lf 15235342531) (lf 1071964475802632260) (lf 15235342531) (lf 15235342531)) (lf 16108011748) (lf 1105978)) (node (node (lf 12819095707) (lf 123152416637018) (lf 12819095707) (lf 12819095707)) (lf 8707854107422429315212) (lf 16712130743) (lf 1117009263874179096))) (node (node (node (lf 1335435) (lf 954857684640104492) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 76971182915596) (lf 130303739076749) (lf 130303739076749)) (lf 8191327264458147414166) (lf 3178801)) (node (node (lf 1695883) (lf 963882476215304244) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651826838) (lf 972878684917268506) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6913040483) (lf 3359083)) (node (node (lf 48929945346069) (lf 125351439925306) (lf 48929945346069) (lf 48929945346069)) (lf 125908377182341) (lf 1957999) (lf 774704900767711256)) (node (node (lf 2885984291) (lf 82465519747080) (lf 2885984291) (lf 2885984291)) (lf 14966972615) (lf 16376496348) (lf 918820090991247388))) (node (node (node (lf 11074117765) (lf 1026915279751823404) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 738671705165398036) (lf 1450033) (lf 1450033)) (lf 12691792317210438565912) (lf 3342661)) (node (node (lf 1204243) (lf 1117015860944044084) (lf 1204243) (lf 1204243)) (node (lf 532525) (lf 118753162035232) (lf 532525) (lf 532525)) (lf 125909316706469) (lf 3252619)) (node (node (lf 86871888846986) (lf 123159530176596) (lf 86871888846986) (lf 86871888846986)) (lf 1035941177349128326) (lf 202317723713584) (lf 1026915279751708696)) (node (node (lf 55528894308389) (lf 5368971272) (lf 55528894308389) (lf 55528894308389)) (lf 5839151123) (lf 3482023) (lf 954848888547131420))) (node (node (node (lf 614411) (lf 1008906378532012084) (lf 614411) (lf 614411)) (node (lf 1466419) (lf 7453232284685629177876) (lf 1466419) (lf 1466419)) (lf 15101305037) (lf 3293521)) (node (node (lf 1220629) (lf 8412679167994082541622) (lf 1220629) (lf 1220629)) (node (lf 106115624272048) (lf 855785095410728998) (lf 106115624272048) (lf 106115624272048)) (lf 16577781959) (lf 10470121500)) (node (node (lf 120956816408724) (lf 125359358771296) (lf 120956816408724) (lf 120956816408724)) (lf 44535388921869) (lf 1859763) (lf 12885426200)) (node (node (lf 56628540203047) (lf 118759604551688) (lf 56628540203047) (lf 56628540203047)) (lf 117112149942421) (lf 3244303) (lf 131951865233436)))) (node (node (node (node (lf 286739) (lf 737320) (lf 286739) (lf 286739)) (node (lf 94569476931722) (lf 8781316788803793485836) (lf 94569476931722) (lf 94569476931722)) (lf 122610110881991) (lf 3162407)) (node (node (lf 7527046286980976582794) (lf 1116998268757737524) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 135802505339063) (lf 7969786155846221561878) (lf 135802505339063) (lf 135802505339063)) (lf 53332690018385) (lf 3490145)) (node (node (lf 10256777044239291973655) (lf 963886874261880890) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1613893) (lf 8191327257303536304202) (lf 1613893) (lf 1613893)) (lf 61030076604459) (lf 9328869434)) (node (node (lf 14966841503) (lf 693631310173929480) (lf 14966841503) (lf 14966841503)) (lf 5436465223) (lf 16577781975) (lf 85765799608348))) (node (node (node (lf 1597603) (lf 1026915279751774252) (lf 1597603) (lf 1597603)) (node (lf 1062944631225090188) (lf 101164465651724) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 9076798001593970114710) (lf 3391797)) (node (node (lf 1187857) (lf 1080976068271767604) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 972867685371379744) (lf 136352328261814) (lf 136352328261814)) (lf 15369789635) (lf 3162479)) (node (node (lf 18143619751945) (lf 12885639232) (lf 18143619751945) (lf 18143619751945)) (lf 1026937276495052932) (lf 13503521126143666995278) (lf 10469212184)) (node (node (lf 12013838499) (lf 101165136265224) (lf 12013838499) (lf 12013838499)) (lf 62128917192781) (lf 16510730462) (lf 1008892084880834588))) (node (node (node (lf 13221798021) (lf 105564659515436) (lf 13221798021) (lf 13221798021)) (node (lf 91880723694654925561987088) (lf 909808493555613716) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 136904298930389) (lf 3260743)) (node (node (lf 5570207763) (lf 100061598400566) (lf 5570207763) (lf 5570207763)) (node (lf 368669) (lf 828759099465662500) (lf 368669) (lf 368669)) (lf 130307497435301) (lf 3449251)) (node (node (lf 18143888236565) (lf 131955623329876) (lf 18143888236565) (lf 18143888236565)) (lf 58829979623499) (lf 132507124990128) (lf 117653515960344)) (node (node (lf 125905692565637) (lf 891802890870751240) (lf 125905692565637) (lf 125905692565637)) (lf 14430134467) (lf 3211529) (lf 1026906483658801180))) (node (node (node (lf 1663115) (lf 105557411708980) (lf 1663115) (lf 1663115)) (node (lf 12282388643) (lf 7969786154746709934100) (lf 12282388643) (lf 12282388643)) (lf 14832738461) (lf 3490133)) (node (node (lf 46732801187861) (lf 9150620988537844842550) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953518256) (lf 101166210482214) (lf 12953518256) (lf 12953518256)) (lf 127008828350631) (lf 9329000488)) (node (node (lf 1302559) (lf 126459138850916) (lf 1302559) (lf 1302559)) (lf 1495237412451287052) (lf 2007269) (lf 14227767320)) (node (node (lf 127005875298467) (lf 118753162035208) (lf 127005875298467) (lf 127005875298467)) (lf 121510330671253) (lf 3227925) (lf 8412670146501176623132)))) (node (node (node (node (lf 1106053) (lf 1117004865827602472) (lf 1106053) (lf 1106053)) (node (lf 3288703019) (lf 7305604284502109274124) (lf 3288703019) (lf 3288703019)) (lf 135804250415255) (lf 3309863)) (node (node (lf 647199) (lf 737332) (lf 647199) (lf 647199)) (node (lf 105015642841239) (lf 972859988790345750) (lf 105015642841239) (lf 105015642841239)) (lf 1585320401457315872) (lf 3424613)) (node (node (lf 118209782210711) (lf 1080980466318344250) (lf 118209782210711) (lf 118209782210711)) (lf 11953940561512599404548) (lf 1630361895557480490) (lf 14228217940)) (node (node (lf 53330676293661) (lf 81366008102920) (lf 53330676293661) (lf 53330676293661)) (lf 6375989323) (lf 206716307161176) (lf 774704901707366428))) (node (node (node (lf 1409359877) (lf 100067101294636) (lf 1409359877) (lf 1409359877)) (node (lf 4228259887) (lf 828744804740546580) (lf 4228259887) (lf 4228259887)) (lf 48934106603545) (lf 3473719)) (node (node (lf 2214731785) (lf 1035944469373550644) (lf 2214731785) (lf 2214731785)) (node (lf 3959775259) (lf 972868784883023904) (lf 3959775259) (lf 3959775259)) (lf 1035953273856082082) (lf 3342703)) (node (node (lf 1269787) (lf 12885770304) (lf 1269787) (lf 1269787)) (lf 56630687883331) (lf 13503516619794991923246) (lf 1080949679992307736)) (node (node (lf 15235080355) (lf 972859988789870600) (lf 15235080355) (lf 15235080355)) (lf 12396716473473078771728) (lf 135255903944894) (lf 1080949679992504348))) (node (node (node (lf 22541666164741) (lf 136350985551916) (lf 22541666164741) (lf 22541666164741)) (node (lf 106114751766673) (lf 6493992585651732906004) (lf 106114751766673) (lf 106114751766673)) (lf 136354006221012) (lf 3195211)) (node (node (lf 12013707411) (lf 1080963973643714614) (lf 12013707411) (lf 12013707411)) (node (lf 11732412989545260630046) (lf 972878685588357156) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 61029808136231) (lf 3219847)) (node (node (lf 18143888187405) (lf 125358687682646) (lf 18143888187405) (lf 18143888187405)) (lf 99740291233317385788735498) (lf 1666396739890462770) (lf 7113965592)) (node (node (lf 125355399856260) (lf 101166210138120) (lf 125355399856260) (lf 125355399856260)) (lf 46734814781461) (lf 3326217) (lf 105563585773596))) (node (node (node (lf 81000834017446539126980612) (lf 117653516009524) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557072917) (lf 909808493958610964) (lf 3557072917) (lf 3557072917)) (lf 53332690001951) (lf 3227993)) (node (node (lf 85771907383428) (lf 14227767354) (lf 85771907383428) (lf 85771907383428)) (node (lf 5033746499) (lf 7453367402570055188518) (lf 5033746499) (lf 5033746499)) (lf 135805189808295) (lf 105562444922932)) (node (node (lf 6375612447) (lf 16643981418) (lf 6375612447) (lf 6375612447)) (lf 121509793849485) (lf 8121147479) (lf 15435874328)) (node (node (lf 126456052375686) (lf 6051198665889813790732) (lf 126456052375686) (lf 126456052375686)) (lf 9003002017000365523092) (lf 3277079) (lf 963856088204754972)))) (node (node (node (node (lf 1597573) (lf 94561892728876) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 747674506507845644) (lf 95119232770189) (lf 95119232770189)) (lf 135804653068487) (lf 3162411)) (node (node (lf 1187975) (lf 868404) (lf 1187975) (lf 1187975)) (node (lf 7010591510958326464662) (lf 891797393312579610) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101313244) (lf 3359079)) (node (node (lf 963870386419851398) (lf 125351037190202) (lf 963870386419851398) (lf 963870386419851398)) (lf 125908377182403) (lf 15906676941) (lf 16644137080)) (node (node (lf 87046201075363972919820304) (lf 101165002031112) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 7449862223) (lf 16712130745) (lf 819740897712701468))) (node (node (node (lf 4630618117) (lf 954857684640153644) (lf 4630618117) (lf 4630618117)) (node (lf 7449468971) (lf 828747003763834900) (lf 7449468971) (lf 7449468971)) (lf 66526963769429) (lf 3350935)) (node (node (lf 5436088337) (lf 1035945568885194804) (lf 5436088337) (lf 5436088337)) (node (lf 483381) (lf 972885277557686304) (lf 483381) (lf 483381)) (lf 195719848296484) (lf 3359091)) (node (node (lf 85232590957989897477251082) (lf 13690945612) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 12027736550504854511682) (lf 131957436235982) (lf 125351036780568)) (node (node (lf 1351717) (lf 96760244731912) (lf 1351717) (lf 1351717)) (lf 6107603027) (lf 3227907) (lf 8486322014807327686684))) (node (node (node (lf 1188972293469110281) (lf 918834384642424884) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 105564995944592) (lf 7969732111551181389844) (lf 105564995944592) (lf 105564995944592)) (lf 1558297154224275530) (lf 3178833)) (node (node (lf 14161207443) (lf 123157516910646) (lf 14161207443) (lf 14161207443)) (node (lf 105565935550622) (lf 7969759143044550311974) (lf 105565935550622) (lf 105565935550622)) (lf 15504007335) (lf 1138712)) (node (node (lf 86322065875085) (lf 15301640282) (lf 86322065875085) (lf 86322065875085)) (lf 112163810721930) (lf 2023651) (lf 954863182198259736)) (node (node (lf 56627600613411) (lf 101166881308680) (lf 56627600613411) (lf 56627600613411)) (lf 1531272257522401300) (lf 3260685) (lf 116558702215196))) (node (node (node (lf 112711552868493) (lf 126450682773556) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544503578662) (lf 101165136347158) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 12913148743045081579550) (lf 3440987)) (node (node (lf 954848892909928580) (lf 15301640250) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161584323) (lf 909828291610361904) (lf 14161584323) (lf 14161584323)) (lf 16712081639) (lf 9328869428)) (node (node (lf 4228112407) (lf 9150548947436481200212) (lf 4228112407) (lf 4228112407)) (lf 1062970472097464516) (lf 7986667575) (lf 1026937269984591896)) (node (node (lf 26940786663433) (lf 828743704692031500) (lf 26940786663433) (lf 26940786663433)) (lf 52232775720983) (lf 3195163) (lf 1008900880973791272))))))
set_option maxRecDepth 524288 in
private def p21571 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4433746ad8d7a1ab2351c6bd0d451a6635e86988b7f1b6c2df46a78db61a9a34fc6db0d3d18fe31f86b68d1318fc34446698c7e19a2323c63f0c8d1a1e34386b48d0b1acc34246798d6619e2304c6b30c1116f636b85bc8c871b5c321460d8dae18322abc6c50aad16fe35f8556802b16fc00a45bd8b7a00522dcc5b900292dfe0688b7e819705c40654b578b0a2d5a59dc04b167502460348090811b01a404641f180a607c21adc06f06b50d7e037835e83eb014c0fa41f380a607ca0fbc05303ed083e036820e87e715c41f9434780aa0d1a08cc0510231047e028811e82430144090408b80d2022a044c0690111023e034808e823b014408e411b80a2046a268c56f09a10fe62b883f887eb15c41fa43f18ae20fc21fbc57107ed168e2b685a2828b01ac0a2414380d6050a0a4c06b02910d2602a8348869701541a5434580aa0d12108c06d04212cb61818b2c83f3014c0fc4be38c0e066a5b8c135033904f60288b708197018c065814f0279293e2498be2944b28940a8814f140d28965128153149d300611b80bd05c6093a5ffc52306fd18f6266832c88f311e431e82d68bfb011407b434d80aa0d322fac6d50bf917a602985f4813717a404d4bfd8a860eca5fdc1e9000a01722fac4e503e5179e04d81f10bce09ec2fa4bf980b60ce45fbc6490b992fd603385c517b11a8636086a097e7194c19c47d18fa206821abc2f706ad2fc6203810a96c708ec5b14bef8676004c0f646578dae195a5f6c06d01590d76037835c8bc7026c2f186d50b9a017400281da97d7096c0564b8d81362e34085464d8136178c2f386d50d8e17343268be980b62f9e003833886c301bc1b04be580a602b25f1c05f17c32e7c0d04bdf825a043a5eec27d001d2f6e17b833880ef00d403b4bd9871a0bdc19d4bd397a6026a5ebc09b0bc61b5432f83b297ab01b4108802f074a0d825e9c5e717a3174402e45ed8bda026a5e7c12902150d5e2878356885b12442164bcd8ba2198a2fac6c70be92f2e2f1809a979313ec0e94bc78352076e0ed81ea8c7b18f404d46c18db21b042ab4bc58cbe0ec25e1c04b01ed2f060fe803900b12efe5ae805e972700ec02d4b6f89220eda30bc2e104c9003e5c986870c2e07a4007800516dd2e4e2ea85f9172518f62f486b30c792ef6109825e8c471a1c3114bb1835a2ec2322c6c70c892eee0d6822c9773034c5b24bb785da0ad2329c63f0ca52ed62a5826497670afc3e145e58576026c2f2813c885b026c1db842d0bc52ec60368219041d2e060d58b80975f034c028818b02312eb62e885dc840f0aec1034461878a11d42304bab877e0f625d4c065040d2e9e15e893691732d6406a816c8fe70afc42547d1971e181a3c1c6690c7e17823abc2bf0fa1188603480c3044218822e1c5c30cd11cd639a8757117203ac3da47358e6a03a407687f28e6b1e0c0778734974b0efc22185c88cfb1b6433e468d857e227a24bc4970d1a166a366c6cf0d9917ae2f5809a8cdb1b64336414b830a052a5c1c18117052e8e06a8b728f2f0afc3cb4b6580a2062c5b2461f8daa187a5d0c1a909ae07b2309c6c70c252e7e30385d18d8e17425cec12903352e6604d8b8d0221176e36b85da96bf2d7c1284b698aae2da43494621808e0222307c6d70c41171632985c3813617142f645bb8c1e185c2dd85c30b9a19445cc4b9b8bce026a2e0c09b0bc6179c2dd85c10b9a19345cccb8900b92e5e363864c972b06a40f545f58bea04225c9c05900060422129c25301352e465c6809a97172e2c04d4b8f8d8e17d25c6c5f50d8e179a5c5c5e916660422129c5eb04a618b62e1862c9713001c19d45f18daa17c25c3c039016e04a45c2c05916bb026c5ae85cc9707101c0884b8180a60a2c0f846018d6618025b5cb6b0c1d2dfe0bc810896fb1b5430745ff8dae17fa5bdc23116f301b40d682108c931b5432445e58bfe1b5c2f24b778bca026a5bac6030339051e035814696e7061c5ac4b7181a604622fbc5f70d6618525b7c10900b22db62f88b6b8daa17325b4c6db0d7d0836036820c965701bc5954b678b86185a354c6d90d512d96146811883b7185c04d85c30bd5074e0e9801d03b5052e035814a96c706a40f4414b81b6052a5b0c24f16bf026c3138b5d8daa178a35dc053035607c22e3c5c70d752d6e00f802f03a12d66035814a8c7310a421583a71641172e2e5863896af15c422585a296ab06d40db856a8b930f6c337859b0b921b4a5a9c195092d18be36c862e8b0f161c2b682ab0b452d4659780308c671b6c3194b4f877e0f6a5a6c26903ca09fa361c6c30aad2d2e2c085b0969319ac33dc6db0cf519c636d8670968f09740564b4588d6147c190837e9687165c24a868d8d9a1b3c3464b41877a0f6259fc01b005a0caa59ec4210832039259dc0d701ed0d661818358967303dc01581d6966f0e9c0c6842109152cd63278b338d6617da598c34709bb1374273856a965f06bc0d8856a965b01541d0834496570e8c1b04b29875602b2593c55f0aca10a2341c6d50d052c962b685810b452c8e1d88649085b1b5432f435980de0e841ac4427885a15842134b2180aa0bec1a34b1f88de169a58ec599097a2c6e36586958db21a5258cc4670b4d118e1a78462828b038c0a24b178af2166a58ac3cb079a00c20fcc1b303f12c4e23a83c508bd) (ReplayFast.packedGroup 6 0x4c0028bf69a5f129c25d4d2d84b20bba383c2bf0e0d313e29085a6950710045414ae385e6313a565cacb04022b8a4f1c1fb03fa278a695ca8713a604a45574d2983fe04cc52b4d27935a049c4ce4ab7951a04a455b49af93ce04ac4d74a37824626ba2fbc5f7025204bc51b45f79496049453f411183da17dc08843eb87d6169a692c21904bd2b3e0ff81fd159d2f3e28d8bce97d3174c3278be88b7716ec0f541bd8aca15a40de4d23830a105408d4d21834a347e12181ea9a3b03f407b8d1b88da0fc268cc3b117a32f4433146598c8a196268bc3a9068d34562758cbe9a270dd4688c2fd06b5343e2c685b09a1b2d540f8414188ba0502685c1810bd534261e78d07861615aa682c23b03d9340e026832c9a03057c0804cff82fe044267ec7ef0ad522d60b48c5101aa2d623f7c3a50eff0c2c1ad46818d5a1a02398c8b50efe1cc407687ee8eff03a4077877e916b1d4c3d880eb1169014e02981f3004e02b267dc5390b1216ba67cc3c90b2615aa2a9c55304f133de25484ba99eb11a424f4cf38b1a0b642d94cf18b4a33be0b48167008a0232199c4a90666144a676c5290956144a675c04901212dae56d8aed0a1e2bd237ac0e704f11bce5b5805c8de31bc437a86f299d309cc2b546f185821bc21ecc66f07b1339e28c85a6947f292c51f815113fd1bc615f86f099cb01a4036822d045214846674ce38d3218c2668c06900da09646684ce18b4a08b266dc06900d6336a37ac2cb0de9337e523815113ed337625484bc99b711a40b44cc98db2332266cc52103ad335e1a7845e999b11045a74cc9999233343724cc98586332266ac3bd086e0f6a36cc069004a006403586d902c9334e2d281688503006401381d08207040c14044db89b615aa668c51d0459333e00c802703ad333615f86e099971c1416286f48b4716142d14a1b82ae053c50d4cc9859a1bd22e2c5c50671331e0d981f2998b2db40844cc3809202320ddc1b9037615aa660c065046617aa65fc1ab03e532f626b833c997703445c64cb980ce0e5c3484b0f8482060c5cd4b0b891e11f2560cb0b091e124c5604b0b9616124455f4ac5958a2c3c2488ac2958b123c2498ac4996f030c10d808c996b0ea41a54cb386ce0d945014cb18a8e32be2e386d0995b282c09689f099570ab42d14ca9875216ba653c03506ce01d2652c45d06a1189631f86249947012c07e4ca18a1e14ca64fc0c901a227ca64ec0e116b1326e0278c99899a075a64bc04f006132562598c938b2215aa648c2570a4601fc1164c8f8466069c10a8208991b150c12a4c8b830a036c0904c89881e321e1d3834a8d2f0e8434b4b9182e62e440874c85830e0b7a112c2251907030c0464c8188de021c0b64c7f90f60b2c4224c7d894e12f263dc4650b4d31e623283f0820303540a140fb8202006c07d469786060d1a199c4bb0d2e1aaa194c329003e0cca63bc2fd065515463368695097615441ec4c758ade169a639c593085d31c61e483f498df0f241f94c6d864213422e4c4350b9131ae321866098d31b2c2cd4c67896212bc0184c65887e0f64187838898c709641764c6184b2153a62fc1ad041d3176033806106d9316e2cb86cd0d550db61d7836c98b3019c1cc869098af006c0e846a185f60d12302c6a109b101ce0cd860500e53156024808a85af0aec16b4c538096075a5fbc33b17ee0172628c46902d9313e01d833b17ee016a626c18501b6050a625c523070d31262c585b0984b30941314c47830a0462278c17f04fa0422276c02d01ae03641a684ed09e215aa622c4b70ad5310e2358c418ae2169a0b5c06902d530fe23685a68937120424d4307860e0c142b545e580ca08f42f24b6b96d607aa61ec3c907e130ee357867f08bd30e629d85ae978306945e08b6b03d130de1c88690986b01440c580ac9867162c24085b2986300d41b5805b175b2eb403a4c2f831a0462616c2e505bd30ae0c582e5051a0b7a614c54b04c5309e11f8b9a984b146c2d34c238a3a08ba610c18f1651307e1798338983b0fec08d4c1b89a60d1a302c5db0c09306614e82970ad5305e5e683b0982b2e7c0ce4c13898615aa608c5410a0d303e1b58074981b11ac1f94c0b865a00bc0eb4c0989260672603cb2f03ad3016017832c97cf1a442f685cd0ca62f9c02e4c038ada169a5bac69116e92fd601181d0979f11ac2d34bcb87522c8233dc2f3067519ce2c585ae8aaf19cc2ab45df8cf6117a147c6bd167603dc26180d90ad60a3c2cf82b08bbb03440b885dd0bbe2e3c3048109033609ec17082de970f0bec19742ff86020bfc2b54b7f808e089c1be808c96df05f43484b3980b22db45bf4b318b1612042d746db8d1e125236cc0fd08da05a236bc12916fd1b562d0850a854f164c150429f853e158c15345e780a6179a367c05516611b1e1ca8bf48d8b05cc5c3420780ca081a361c0bb07611afe1c88b6e86af019c1ab46bd80962ce235bc173179d1ad61c7833a80ef018403b46b380960742104c06504110506031814080e70184039435380ce0d4a09fc063027d0d46033835086ab019c1aa407580c201d2105c06504151abe36786c28d2f1b3c34b465d8db2197200ac6c7002919de36386768bdf1b1c2f746918daa2f2a2dcc6d50b71195636a86ae8c831b5432a461d8c821872347c6910d1d19ce34886728cdf)) (q (ReplayFast.packedGroup 6 0x113424e4e118afe384270fc6570cc1384625481c904d2384249fc311127d387624185b49c3711b41f94e19968e0bba6b3c58f0ad612ce2598d669a830c6c1fb4b1d89522c723c1cd41097919063c183b08bb319042ec4d418d32350270bc4870b5d2c6e58d859c975308cc5d44e158b2e2c6e58d8cdc9c272d1c17645df8bbe1a4a708c5bf0d263372707c13702cd38362258c6e9bab11bc6ea4e0b88da377a547c125151d145625485148e7b071439e4e09895615f429484d983ca1362703c3a309151a0634085129c0b00bc1e94dc191360b14499484f9b82213c4424dc1858a3702655c5811955380e183834c9c030c445d5866f097d0f6618883d892ab011407e4943928610ec3b7443792aa10dc3b94dff8a4e11cc6df4dfd81be04726fdc5890b6137e61d1835c9bef0c3c698494f875e253a6fac4730a2637ce2938dbe9be30e8c1ad4c938af221aa4c0c5270b5d118e1df846292ff0074017832a911315bc2568c9290a322243be478790a21e1a444c44112d91e1e41382c711111d6e44c875b112510ce6f884331bce1e1c4c0897e9be3251c4b6843512a937be1d788909bdb0d741d183a51b7d37266e488249bd715e42bb88629bd311641f8474f8e9e1d4421e88bc8e9f111421c874e9bcf111421c87709bcb1dcc21e89549bc7028c245416b80d605aa6f0c0a304c5339e2b78ce69bbf0f2422583f09bbb0ea41a24ddb965e07426ecc51f163d33b61e48cec9baf01140444dd58a36300a3ffc1c9038e1ffa676c44b19d9374e2c88dd1896a15aa427c2cb109d373e58d85969b9b163c2b5481b8386206a6a8c04f00960fda630c5191aa11a6e28e8c6087b333dc1ec869a96272c4c2cb4dcb81da0f6a58ec1c51639222e44582c71055372616388869b8f1a7c3644dc58b220a926e1c0ed0e5d1ec616287b09b830b1c4114dbf8b0216ba6dec5af0a4e144a6ddc5750b31341e1848d069aa300bc00f8d5090a30b1416588509aa30c2c17e8d509b730cac2684db78b1a16ca6dac3bf1a6d366e2c5856a96271b2c33e8b12976736641668bb2911f0b0c3d247b9911e1ee2478cd9b058a0afc4784db380560842632c43f18ca16726d8c3cf00612e960768ba49b5f15e42cc4dad805a007c07e4c6588de1b2c3368c649a6f12ac2ba8d3699db1614212466f8cde1a6a62dc57518b633b2447c2cd058a1f6a3dcc7b90592223a684cd0906c11aa635486b90a8936262548d888f9b11043e64dab87a215aa2e4c3bd0b9136a600f81d69b4f095c11848f39b4e0afc16288f29b4f21d415e88888f6b1d5c3da45c981de15dc2e44da5839e13423e0c43f12e51e8e3e087a29b470ac41754da191060b0c3db4d9f8b0216ca219c43f0866256a3e6c4330ee11cb615f872c8f5f1ebc3e3c2cd057e1f323d7c87b05861eba3d4c7a9057e0b343e347a98f520b0c43a4757859a1d5a3e0c2c5059a0afc3e04d9d90fa0b0c3d847a38f46220616482bd0f411ed644082c30f691e8e3d182c310dd366e44282bd10e11d6e21f84410eb536663d282c310e1346605d8d18916b11a445a463d809e18f22f2c17b0bc9293e05d8a4e9b2f02ec6b74d95874a0d825f4c0bb17d132360608c8c96e302dc5b84b0b87222c2a6c9c18f19390b5e11e82d689db0ea427646c781761b1a0a0c17d028133e62b88cf8997b0e7465e4c0f816a303a618c0b51861081e11e82068d7f02fc35f4357872a0d5a5d0c23f174135f60da8d7c9ad7013c6b54351871a0d426c8c1890285357e0618d5e9a9300f46a44d2381b6348a623c0db188d01de05880769ae306246b8455b89be156a0a2c1890289363e26b85ba9b1b0e9c20786a09b170ebc24a4cd581da33526c4c1c70979361e2938d8585b2343a6c1c02b0036075a326c64d000200345fc4d8181a6006c0168d7f865e288c1964d7d850e07d26bdc1ab03e935e6348800d067135de5b6805a9aeb08546004bf7874a14fa2ddcbf70b7534160d48d049ae7012c07f4d7181c62d626b7c493076d35b60d2824103d135ae10c8d69899a06b40ea4d67896a00c21a8c2f506ca0d425fac4e31a2d2b2e56581ff17e91e6e06d8b648f271e4c6b38795038e1e6a6b3c1c3038a1ec23c9c78b0f2607243c64d6584be14741324d6388d234fa6b0c0d3051204622adc55f0ab61594308cb5503e5183630686109abf086c024808898d70dac01f80b5071e0bcc6358c1f0c962e5c3218663062a11041d84c6b86d600fc05a843708760c5463583b0930310dc21d843d130135765cb83389a6f34dc2cc4d1f89ae347a6adc46f02d9356623583f69aaf147c58cc56f163135562d0850c9aa705cc05e8b8c9aa307442684ba99752188c6604d4f84f63212039c0b300e535362b0856905512fc60c08bf09a97169c2a6826297eb07f45684017802e2fd26a4c157016601d26a3c5a108ad35162b283f69a8711ac1e483f69a831b442ce4a1786f6285a2e1c5c307692e5611d8b94978307f45e04d3f8a3a169a69ec61303d534ee04f82649a7314742864d378b7e1b2269ac64f172e2ccc5cd8009021534ce2b2855f085534c6286850b095a134265dc24117b92a7e26b8af8944711ac6374a1786fa169a4dcc9b9153e054c51149b982ae053c50b49958be204224c8c1791975263e4c78997131a05444ca498f931e26440a989b8931f055c0a7898e97ef) (q (ReplayFast.packedGroup 6 0x28ca5cec0b717391e6615f883c8e8b164c21447278e4e1d143cc80ed0f291d1607480eb104d1c9e3a2872701de1d0253accb314e929de7728a7706d22822772c36b06ca281a5e8c03b01762f447404ee38252043a2eec1510bb93b861d48c6d09ea00bc1a64d6f871e35ba76fc04501fd3b761b28e810a1e198432b83529db709ec5d04ed9809a03fa740c3651d013b5e05d83b7179a016a76accc7197e08ba650c23f19411fc600883388f671ccc3f880ed0f65337e070814286e70dcc74641d9865e00bc0ec46f7857a0afc37b4701813a01a40368265045912661d784988dff0ef421a83da8dfb147c66f46e18dfe1b8437e8701069e01bc034806b144a3b545508a1982ae286276ac06f00d201ac5128a4299bf11ac1908386984701a40368c22953311cc6794681869e1a0422f4a418a462c7a51dccdf1475287650e8a9902a6291a50fc153143d26e64dc8a409da705440ce4ed187da0cba767c69707093b36017802d04e53b2e28e8c029d9311b46734d4588d60c846a288809ba316246e84dcf9b9e33da63ac52118e9369629083271b49231611780c30115216625881cd1101206e2b78ec88e931d243afc75f01de1caa403c807118a071441647ff8ffe206c42c4ec98442074a5b4cb6909753b1e05d8b929d8b121c61c44d98afa1362761c07b046130fe2b88c3e9ca3103c596430986120d82150c57105420a940c58e5119f2046a2a8c55118d10a562b584f916aa0a526dec4a9069e33dc2ef869308e61a9c6de4c05803a301214ac29503e11d9629082308ea31d4415f87649d8311ac19083f09d7f162c24485b28e0f0794383419f8922067a75ec0b90466026a75dc40d1a192d0e2bb8475168539fe2368e7e8cb30bd41a98659062d3ae6423881f038e1ff22efc3bf09520c4425d834f0bbd3ad602683f0942b0f1466b48699d6a21a450a4bf78a962fda75bc46d07ed3ad60ab8a149427055c0a78a129b1f0e746c74eb382ea02fc2f64eb18a7e0eac2d94caf9ce216ca520ca411409293654e89f8948329340a88a40953b28f40a88a48942b28840a78a1490d3054c54e4839995e152240ec81d10d2070c41c481d838e071440e471d8a1e1c72757c03900b518ae0cf86090c5526be4d7813502522a425cfceaf026a2e7a757c9d3025626a2756c02b01ed3aae014832c81a303440854ea99c7603da753cb2f18a531062328c409d4b06ec1074ea38cd20ec224fc465093d3a860b9812903353a7e02680f69d3b16542864e9b899a355274cc60903413a5e01a805a9c7b006c71e484d857e213274ac18d023d38f6016832c8fa300bc0168e3c8c8f05cc3e881088bc3191c2f04c09817e3022749c1b303e1399606d8e649d230e84181834c9d1f0f242144e8d85fa37c2745c39f07261252744c51d04553a1e069811c9d0b062c08f4e838cda3352740c38d0765076602781d89cff2c541f84d2987a210aa356c4a90d321ab469484bc8d531aa42894bfd81822ff26becb5503e90a4e6be834d1c0600bc14981f497b70e545ed4e6185b20ac25cfc129150d118605c805c878f03241e38408827304e4230470784da09fa0cdc0b703362e7c02d46f98e0e1be224bc43f092d32be65785989a5314540df8205045532360dd821098db13d40f94be9871e2fa2625c23919190b5e0bd82d68c2b048c30a4bf9810e312a440c51f18d90b161628880870707f46944381870616941c0461582e639820f5c6150ba6016400281ea8d6f04a45f48b330d6e00440018bf89cfb095c0564e7b967e03f273cc04d06552b1e1b28ac69cef121424f4e758a7602b2739c2eb1ce30b6c0564da780f6369a1c3c06900de0e1a737c1150856379c214471b8ac2158c07246df8e36111436f4e6d91f639ae15f8896947312c451c430d879e0c3251bc211045d267e15f8a528bef17dc4e08a37133d39a618f83cb07ed36ae2c78daa9473146451c4e6798c20d6a732c1850235398e051825e981f00fc6074e59842208b262bc02b18ad31fe72c8c7e9b7321c4160882a94a723f421f88f6908b0b2c4224a39803a00bc6dc49a39cba294c4d1812914713986064810a9cbf09641184e5d939226dc0978a809393048c09289c89cb70964108822a9cb30afc160882c924b143c10448c7924a231a72bc30906b53956028818b01be36c40904e53854a0a840c5811a902b273440a47678ece0b143a64de7874e0d1a4c8c40713212b3e2c88e4b0ad5277e01b805a939b277c4e68acf159137966f38de4922322cc15f89109ca30a94727c0df0ad5392e1378e4a9c9b0a242b54e49882e10342b54845857e2112135c26b1a6d277e72489de9c9709c4018444388861dbc22289468887110c21f877292a32bc456b81fd13cd214642889509c9308040fd89d69c8f164c1e882710ad539162368b15006203cc1f94e43920e390615f88a29c7f24c4162875a928710fc4664931927224b421f89308f9b1f344a149df95c22b3c4ef4e3d84e60bfa07ec04d01f931ce08b8c729c77035c06c856a9c7309c41504c4b88de312a71bc2b5054138d65ac81649c6703540b44925857e2492718c0dd085538be056807b116938b623485a69c5701ec12b822c8ed324b421a892d08861da2714c2cb0e9925664a6843512b1389e2158c2f0849170e2a185c29c4b0bec1a44e23890233ea710c48108d2) (ReplayFast.packedGroup 6 0x263418289f5016e33145058d1517be34d659985d300bd2db62f489f5131a27c40948cc516da282a662c98d021e02dc0948cc5141e17a40d581b313ee27ec01c80590b9a17542f8862d1e1634d45004f0b82de061c7858c9f021533164c68129016e043c0b78f270d8a3314000800300722e2c4fb8239047e3cae4fe8d75976227ea662c129021e1b1405b816f1aea01640048cc49aeb0c14087816f016e1b1459c8b8513e609140c38a009a2b26341fd810f141611ec1ff8401141a28140c48ee113e627d450780b71a2a1b1459c803913ed043e087898d1aea27c41828a0f13fe3cac14886ba9aeb263408782af825227d2149c1890b65043e4c6810f197e07dc4fb8ef913e227fc1458292821f26340b780a109a6139427584e9141e28141ce810f13e2062c0c28a0113e627d41228063016e2b8c5bb85eb1406183c34385350a820abc0f88e93034627ec10382130496098c4fe42af815202944c481ef1df20a640898c9713ed043e2728a0f09d628141ce82af021e28340c78292855f263405081f1035627dc10089fd13fe35d413284ff055d35d64c689ff040227f41728293852627d2087ca05080e134c0b7827b021e17ec3298f2496db26340b781ab13ee00e47958d751402062c0c3818f13ea27c464f8a0d016e0ffc02c8b6d021535d64fa81b313f626340d58f2b13ee00e405b80590baa18b469acd751a693cae4fb82011a6b34d44fe4f2993ea04d44c64305860a11ee505813513e90c164fa8989025227c44ff830513f20a440fb8f1703e213a42068b54860b02ac794812913e227fc2d08305140a02dc0b7818b140209140c289f300c6026c3428b9b172e063465e83fb141a27cc0b780ab08b2115c246847b08ba281c1b0835d05fa0f2c6ac4305882a1a841a2845908ae0c1423283f69e530e7c7938a0d031a32b2793c39d073e0e645028a0d1ca2281a792c40706792e462a18a088d8b09ec74989fb047e01940f881ab13ee07dc4c686c5073a13ac5024293931a02dc500816f052609ec35d8e9303ee27dc4fd84eb09ca2814507839d067f3bec2e88eae8527263405b8a010156262479289f7040227f44ff8d35141e091419f8a0509d607cc663829313f60fec7728065141a0e7c5c84d358156152c272853e867f05bc122839d067e101c506818913e6327c0318b8a867f34d45c88065001a27ec19f84d3198d3c964c680b70356345465f8a0509a61394507839d15c6326c50146d78dae27ca791ce9300ca27ea6e8c21904c50c2613d81f0820f06cc4fd8065035627dc4f88f23080e28340c781a309a626247928309140e041c5044309814606d41848dd09e4b27dc4f88407141a068c0138023015a0e8c5048a07131a041e17b803917b21b1c32581070b793c2e27281b313f606ac4fb83fb005e009c011834d140a101c5068f0b18413c8e0d989fb035627dc1fd802f004e008c11f8a0f1e4230845068407140a13d41a6c3a906993c8611f8a0f09ca3c2a78fc18b02413c7674989fa9e330e8c506429b871e02ec14d8f19006600e401d89f7140606ac64c429b8b9a1744324833b09a6331c0f981f713f600ac14d8a011df605bc0bd8f1b96b227ca78cc0bb071e189473289f300c63c5426984e50676283c5cb8f1705362804122817b17353c5e0f8802b02393c5665f81f71df227da789c38d05ea0d4a088c00900160442788c65b141d3c3e14d8a009c9f03747274f0d94120e341c783910726281c5028a0d141e0c0c2108ddc9e1726344fa8a09015e3c2c4fc8f0f1e1a07ca787c0af131a28244fa8f0b13f23c445028f0f03e53c464fa898d025205cc0328a09015e1adc2038eaf141a17342e886911df608fc7848a009e1f00bc05183469e1b26241c6838f0722281c5028a0d1dca3a42785c065025205cc11d81fd0d8a32ec1c8839314022834784c5ad141d3c1e094811913e13c161fd84070ca93c0e0bb89f4885b0e442164b8193fe2e044fb4f01829a050a77fc175046e1a4277ec14313e53bee032823d17353be60fe8ef793fe0a444fc4c9785fe325a77ac9ff052227c2779c18d02353bc64fe8201018208e42a18cc704a208544fd401380260eda777c0390c491ac617289fe8cab04844f846258176017223bcc0113f2030432a865f0d622e5c1ce83b70026134c65f4253852227fa009c39d0d6a2f6419e8013140e11dc1298a0c841308fc10486250a6130e6132856106120e8c61c4eed851627fa5e3c065178d3bae13d8ee9990a27ca678ca09180326345fec0c1048607fc6c74bdd871e2822379c0c11411196e1c98a088c7b08d40ed8b5f034606a4109820f13f5145e000800b0de50dbe4f88cad17b90be64c485a684a70e3c12986b10caa2e5c32f833b17fa0bc41b18df084a708e42a1838f0a69004e1798a03001a0bc411c854301820e3c2f685eb17ae18fc3118363002614c426984d713f218f44fb8c8f042f331c4fd401385ee0bcc17c8013001a03041c7836f0cb61a9c28b821704a60af45d44ba1873a135c0328243067619445cb8b67174209ec600862b1735300605b89f48c57311c4f9817113e9138660082e302ea18aa26dc4e109b528fe2908d308a37146c678486f9cea153a428c44310a10b1e16082c710dd21a64348a3e9dcf104c205856a9dcb106420f8b5494ff2af44e0812d14fd28ce0968133026a)))) (q (q (ReplayFast.packedGroup 6 0x2f1c1cf42df815e363c4c640df8282009401080a5013602b405780df140213dc4fc80db13e6018c23f802d005616b4506817d06c2281c1cb8cb90bd6189c5b3821113f62f1c5b184d304f614fc16f854105c22d1c12a89fc856f07fc4c6409b8136050627b89f901be28044c681ff13fe30ac4fe409b9b6627ec06d89f3013628141d383a1075228345038a0f08ba143c40c409b941213dc4fc85b71b6627ec1c580db13e6018c23f80c70d0a283c1d583a5141a281c0be809b0c020adc0a0468583520e2c06d89f308fe347c26b8619178e194c0be86b5141a0bdc2f4c3a3140d082e146862a81bf082c06f80dd1312136c016820b0b6e036c4f9806308fe05ec27b89f90bd217ac31180c7005608444fd81a90bca0b3c10345e98bd228341cb8d95140d17a62f48bdd140917a6210834c8417082c2dbc10f14110e7e10889fa8417283c06d89f302f613dc4fc806308fe082c1cf809b17361a145cb85b707f617a465e8a048bd30fec06d89f302f6108420a8a0d14162c2c50445b781b627cc031847f02f613dc4fc839f0bd62d9c01685b709ae0d2450245b789ee27e401580a5042227ec682827b023d0e7e06e80db073e0e741cc8a0d140a281c59e8e9084170294105858f0b22047a105ca0f01b627cc0bd82d109ee27e423f802d005608444fd81a9057617a4105850f140e2cac2db45e980c611fc307865b16ed13de12985e889df13bc27b856a8f3700ac0f945e9805607c223fc47f005607c423f85e9141e091478545e988fe00ac2f4447f93f208ec6d989fa85670e4423980a50f360a344f9811f07f6105450282b3140e11745ed864f0d0a11fa159cb65005a0a3449289fd05ca36546df82b2924b08e46ca8a0e9113060c315828d14011b16052811a836f046c4f841b58d8a26247728a0d036a06dc7738a0b036600bc1a38a0f13f60e84503850f0dab123c598896a8d8b00bc1a4464782ee10b22ddce75015a09941d58cf289eb05fc2e8810f1df627ec2e6864900120044348824113f2331c26984f50d6a281210bc17f021e04a42e085e30b9a174432485f11dc604241fd8009002216ec5078ee1140a0e3c35a8efb09a6085a2f1c10f00b517060bf810f0002001c0018039021227dc2fd8b8f197e194c26986b5140a13d450785bb872609145cd4537940205fc4f8817b13e6036c0528b5888c307fc230429b85e60e3c0878ae3067604a432989ff13e2104414d8e951cca27e414689f3048628040318eb28a0b043c5038a77071a0ec2278c0b7026a016a02ecf03021e0e7411f806501361a442f68b330b9a194c278850509ae27e465f81f713ee09ec01c805d1e2a27c420387f117051416032823f073a13c408785eb16ce17b432980a50b823c9419e89f107f63c544fc8edb023d13c608785ed0ca6029426985c11e4a0cf44f883fb0236047c13880df1df222246c189f688f7098c1c783a303ce281c5ec86510d0e11ec4fd823f0a1e14da23dc2190366087451b43b9847e24920f3c4d303ce27e40fb826504c63b542908505055627fa0f3c4d309ae283c054c3ab0a7d029650480a9071a281c1c88a0d0b7628140528e511415029605289f9141202a41c88a0d031e28040c689f104fa27d40c48c9f0b7628141c68a07021e124c09584f10c8e17ec0f386690a820ee4182c36306b102a6054898c83cf028417082e304ca27f20b7c3fb068902a64fa8a09021e02944fc80a900c6000400489f3030a061c4f88a01025235dc27840a993ea282408785bb140a02944fc80ab03ce283c2718b21140602a41208235140227f40c786c517ee28345c98a770922305a054c0ab0b7628140f38a0f09c62c845018a09021e02a405289f902de2e6c2f185d103fe2e4c4fe89ff08f6152c36a41e79412043c05485bb140a02944fc816f01560c141218b9b0bc617440fe8b9300b627dc501803300060bec2668345170e0cb41fd8a23171a078e20a89f0821f02ec4c640a9931a134c2dd8a05141205bc05580a9068e1a5c17882fb140e280c0338cb30076043c5cd8bd70c8a150418b89ff09723552054c0a513f209040f381e314021b1469a80a8821f11ec05289f902de00ec5c9810f0b9a07942f8869100c600244f98109030a27c25c4cb8900b516ee05289f9198a27c40c58a01048205bc0c289f300c628244fa80bf031a28344c6842d0a820e3c5cd8b971e2e3c9c2dd833b03fa0bcc4fb89ff1d36280a793ca09198a27c44fa80bf030a27cc031816f014a27e40c58a0104820634506842d0a82134c6cf850a9e2f282466289f113ea0634506849109421dcc7948a0a998b28241c780a513f205bc4fa80bf198a101c506818f031228044f98c9f048209f40318b8b1d7704a44c64cc5941227d41c780bf18131adc4c64b6d971e181c60482c903411b5e5078a0706062fd2362c18b13ea04a44f844f384763caa087c47b014a27e40b78b8500c627cc0c2818706de2802054c18b030e27d436b89f0814b26343628989014a0c1423d8a0f13fe0a440fb8f1709e63aea052c0a50d8a27d405b818d141a062c500810f02de01642e880a91d2627ec77d811387222822054c2530d89029636280a9014a262401c803b13ee280c0d581f303e2164414c8113192d1b1608789f116da283c66286c513e93c2e7768a009a2b13ac0f94cc596da283c4f8810f02de) (q (ReplayFast.packedGroup 6 0x7b45068a07172e019c58782f98d62280215cc98d0486097c0fe89f713fe086417289fb0a6e017436382b884bf26340878d8e83db0e940f68a08843b082412c85a51daa1394507821d1411088e74986bb045d08764c6847b141a01744fd8e93042f0a2c4fa4209830630a41318a0f131a282408785411cc60e2c01080a5043a27e410489f713fe0b944fa8a01042e05d47498f07067e27ea10ec98d0716090c4ff82e513ea28040ba86c7140e0e8c50686bf0cce1a1c29a4209979232fa103c9891a960e2c4c68021014a084c17c8d65043a088c4fd89f700ca069c4ff82e513ea05b450080b702ea08f42f58623040e3bf20f1c209141a143c2f441839412060c5da8a0f080627e426b8a0509a61a5c503839900ce0154121898d0042029408781e317da097c1d38219141a27dc0fe81a500723c0c5cd8b850c2607a413d81e79e0e27d20f1c10f03062ed4507840313f2135c50284d30d2e281c1cc8067048626344fd81a90a1e079c50182fb16420d246f38e63141a084c1dc86d50c46282c68581e283cf143c1cc803b14ee0bd432c8edd097230420c1c40313f2134c0f385410a9609645078a090486135c502810f014a196c2028697074e281c50680670d6228040c185ed0c7e328410689fa83cf134c28584df140a079c3588d9e89bf134c28580a5080a0e9c6f983a9141d101602a80ad00520d1a201c4d30522263219bc23917350ae678c8a06842b008436241df871e19ea086ca0513f208d4087838b004202946008a0f074a0eac5038a0d00ce0bdc08685eb0d222e6c5b385cd172e0ce4782827b03bd043601080a5030227c4086898d17b619443298b670bae0cdc5fd41dd941e0e9450383ab141a0bdc03381a3021e0e2c01080a503ba06ac0d989f713f608cc10a8f030bd62e6c5d48623172e323c19c833b0a223c142028403080e18144f882b91e1d06d60da8d1488ff04a477a429183ee27d4504828b93fe085e13d8291051627c410b8a0086df00e427889f4866f09ec08c42df83fe08d437984d30a2e1a441c984e3141d0ade4f8817f06dd0a1e08d8119081a105c72640df82ea037a12ac4e500a505be17d8bf4821b00840528c1c81c705dc65c40df85c6068204dc28713fd00860718a0517ba28244fa85b70042038c502809b181227c2010c5b7013627c4010805782e627d2010c2df013627c406f89f9021a27fc082827b00ae280423f80a51736174412a8021056e05ba010c0df13f200844f9847f00562f1c0ed89fb034a083c64289f71762084c1708b6113f909560f2814180be2632086c05714020954506810d1e11015e0718a05013627c406f89f908fe031c13e814117362ddc5c585d10c26137c19b805703bf2fec4c6405781be27e406381df0b7a015c4c644df88fe2e6c3098b9701be27e40718bef1409043606f89f901c6281423f84d7021a0b7e12a8a0d005a019c5958a0681bf037c0718a05013627c4063802b0f36134c19e864f166607c413d8cff1e15037e04d89f10222263404d89f107f628242db847f018e00ac16f85e702fe280401580de85bf0954506802d014a019c0008a0700b60e8c1ad85d709160d8c334848d076109560a0825513e90506015814084ab16dc04d89f10302038c502840708fe031c75d8b8c828301941cf40218282283c01089f9013627c40bc806301c6281423f80c70b6e26344fa8a0902520e3c4c88b8b141a09f42d68a0083d716b450641418b6e038c502802113f2050467889fc8283026c4f8802113f207ac4ff827d140205040528c2c83db2f6450341eb81c628141ce809b13e205e423f80630bda194c2f58b67004227e426b8bee8283038c502839d004227e426b809b13e205e4031847f04f616dc086c5eb0bda2d9c3298bee80431e6c015802101bf3bb40f840218b6e137c27280df01c62814507839d013604dc38d89f102f2018c23f80c7005a006c0108025005626245cc83fb0802282c0f88271159e0a8c58a8d4681c7026c4f8802d131204340c08179141a27cc1d380e2821b026c4f8810d05be27e44ff827d140209ec052814102df30b44fe4141813627c44c6814109a611fc063802d0de607fc0f683a913ea04a40f58b3302dd07b623f86f303da0504269898d03fe026c4f8810d04fa280413d84ef0c7a095403182e11dd113be5c88a0e84ab1bcc31e8255001634f431442df89d605020f6c14109c63c420b7c16f021505060168347013627c423f80c707160e9c1d08a0d140e28240c08067021e05040888b8c828300b41fd8348821b04341d38a0d013627c41c581811412043c063847f0742281c0338b8b02230abc4c6410d941200b41a384d3068a026c23f810f02222834207898d021a32b42fc8b3302822d9c2e989f900b600140f64111821e00b41a384d3068a0f441fd809b13e211fc063898903020e445cc8063022227cc4fc80e109dd0506015814105bd0c260ff8461000a07a2086c09b13e2031c1fd840f195a043216fc09b13e211fc063802d004200940528989015a02bc4c689f5025205cc5c5806313e6038e07080e30d9d050632d8c6d141d037e0158308813727d406f8a0f0cb6036c4f9817105be05040128021014a026c05680af09ee27e423f802b0c010b7e16f8a05013600b460d42df81be283c0a080250042029404d80ad09ee27e423f82de8c03) (ReplayFast.packedGroup 6 0x5c4fc801316fa014c13d8b6313f61a0c002802313ea282410a83fb015e26345d889f7178235b478680950486280450785ad141a0156248847c80a708544c6805513f20a442c7805280ab00144fa821500aa28142108a0d02ee28241c884151416124c2508013015e204446f871903c21a4202ac0130c92008c504821507f60e3c65e8bdb067a283c50384d317ed014e0098649042a0fec4c689890522134c686841d140a3c3419e4013842a26344c4801313f20a442c78053141610345aa81f100263bda029c215000a263400989f90522163c2e689f5015e027c04e8021131204d41b78b9313ee280c35d81ab0532325a009c6750cbe1734002802313ea282410a83fb015e263400981fd13ee27fc0298a0b026a124c2788b93088e00cc50183d51ad613344fd8b87047628141c7864d041614da029c00513ea282410a80af014600840528989082a103420b8411050e28145978a0d071e326c24883b114060d8c3bf8504802700144fa8a09042a0fec057898d00a6282c20a8411140a28341c78177002609044ff82b31401014e09a805e804703140024013800a02bc4c680131411005e01080a504a60462009cbe700021892002c005140a004c00b83a71e06283200bc00500ba2812009c023000a281402a8017002627e411a898d03fe1bcc052805313f6026c501803b17a6019c50383a117d9026e0028a0505f6014c4fd806d000a281402a80a5015a28240118005140a263400b801313f207fc37983a90742283c503854300ce026c1a484d30c79026e1fd8017002627e411a86f3131a008c0028a050742281c03385ed0d1207fc50483a9141e150c5af8213074e283402989fb13122c2c505840b08263a92029ca09004600145028017002627e411a898d03fe1bcc0328bc719822e6c26986870ba2014450182fb0d2e345c5038a0f0a1e150c299405180761892011ca090226283400b801313f208d4379898d03fe014401182b714020014502805507260e345078a0700de3082011c023000a28146c6840f140628244c6803b012e00145028017002627e40ff838d0c4a281c2e682df1d2101460028a050042029408d84210047044c506400594120cd400b801313f208d44c681ff0de60294086838f004627ec03680ad00a227c402b86dd0d222e6c5e98be70b9a184c002805f020a07a2011c01313f2263400b81ff17fa283c19a810d00462804029805713e230d403589f302fa07aa029c01313f206a4032838f131a005c11a81ff0de60084052869117362f9c2e6861307f6017c0f48105036d008e00989f9035201941c7898d002e08d40ff86f3004202940118b9b17ce184c1fd81ed03d1008e1c7898d002e004c4fc823503fe0084052817f13e2008c0f4861916fa1734230800702360fec5f9402382fe081a009ca09002e26340118a05071e014c26984e5141e08e42a18013013608044fb84770a69026e379898d0c4a00cc003803b00721ad450189f70ca213340d5862d03aa084c12840138a860e3c37985cd0bae1924334801280a7008c5028017048e26340528cbf13ee00e410086250baa18b477881f303ba014a011c4eb036a13ac05283a900a5005e4c689fd002e008c4fc84eb0521008e01189fd002e017602a80a5199202b2011c02313f606a411d89ff1412043c4fe801703060e2c1d383a1075228345038a0f00ba22240c089f080bb143c03285ed0bd618fc31185310772150410982628047263401189ff03fa27dc504810f13fa005c02a80a517da374469283a707420ea42a082e5141a281c50789f51402019c12181750859008e504810f13fa005c02a8183014a27fc02e8bed00460e2c1d383a1075227dc5068a07141e06940338d2104862d9c04d81da80bb27fc504810f13fa005c02a8183014a27ec032823b172a2d9c02e80ad07160e9c2f58a0d0137222468589f080bb27ec03786ed140e138c507850f0ddd008e50489fd002e01544c680a517da37446b583a10a82280c5e88a06802f026c5028183131a0294504810f071e005c5038bd9172e198c01189fb00da2fb45f289f900ba078c2a0854b0766283c659824304be35ac0fe89f680bb01444f8898d00ae1b1c12082f8804728140c1898d1412005c5038bd90ca22d9c011813b13f208ec682805d0d8e081e13d862b13e104ee5028183131a282400b8a0717b2192c32b809b014a09545f28a0f00d608fc287835713e61b1c09d87108047005c5038a051412026c052802313f209545f2871d141d008e0c18bd90c96183c0d48bb5141e2ef41dc40179412005c011826483db09ec13e865483c7029469d8bec8047026c052806f17ca27e45028183015a008c02889f1073e01761c7810f13fe0b94500853704fa3bec3098d04802f026c052806f17ca27e45048a05131a152c507824304be07f44fb805d04b2005c5a3405d8a96283c504854d1312169c4c6824304be07f44fb8d2513f60174506838f021e060c1b98a0305e62b8c5d08cad053627d204dca05030626241c582070b4a08240f68bb504ca283c504854103c627e42ad8ed5044613a427d821d140e30e404d856a843b043c5ec8b970cc63a041d98a0306c60ca41f48a0b1ade27d20f1c21307162634121825f03fa27dc10c89fb00ba06a40f141ed84120e2c0c1898d043a27e44fa80b714120ae450783ab074a))) (q (ReplayFast.packedGroup 6 0x1cdc07787588a2f1f54160879c8a23052c0b2450580ca08cc5cd44f787f637944b6843b0ef913d66f2895a89e70e9468844ef9d82159444044e98e9a2264220889289bf06240a3442d8b160bec2168346897b0ebc2a444bb887e2d3a24bc0191d551256095899288ff00b400f80fe88fb379c69941a5834e069456f447b879231e223bc66d169d08a6132822884830a24215423d848208f456d44618ac615742b48c8c886f368415f82cd0fa510b62438ca88827037478f440b881621dc16187aa88170b3415f87c8881315c45e740b382e202ca0c1c0d3030510161cd8f248807019475e43a186ca3c4a1cfc38f183d0e662358d40870b02c474b437384b23a221b7c51d1cbd0d5e2c58ec4867f147472d428f80960a3a19bc51d146d0cd609a8a4e8647049c4e4431584de374a185cb2d07090c260258b50816702cc76940d182f20342009c22100250c0623384a285f3012417e837506590b7e07a80f30965048e253843502450ae6188843f0aa1082e225820b16ad0ade28e8c3e856715f438342af8a7236120f6c51d04b207b472f4287842238aa091c287168103c61de8577087e166c24b86cb0d921b4c33686710d1e1bfc5a08409078e12540218173024603c405f85ef17c50ab66588598853711a4251429181ce383a145cb2d17fd0a1e33784ba836306c42618c5284fb163472942618f9a10dc4a3425f88d60fc212ac04d1da1094e2568dcc84a33b34183424f8856034c7134243904608ee15f883a846b0794082828284470aac10a421d8c220a9210ccab3151604a44eb42178992141a10ac2d905d5082e1e48c6f07e20134196802d06020bec212842b031a04646b08cf8841309b4360403f807e0c542f08074840f10e470a41ed83a6075c28e8bba83d7104473241e9920a0afc45041e7871e1ada0f1c173033907867388ebf1ce9077627281f683b7162424181d58a7a16ba0dbc04d1b5a0cba0dac307068906ce44d88910622224a0d6c7b3035a03ac0778754835b1e0407488b683530d841c041839d0e2ee475f811883030e5c652417d82d201140b3414181b236c209dc0450115044e089813b137e07f4558413b840207ec4de4113955626ec0ff8aa88223147428d410f875e1512086c30b06bd041e34a862f0aa612f2052c3231ab1027e23284a281370b646194099805a007c07b4093812603ac07687b681271fd407488ba80bb0624703405983122d6202bc25905d1014e4d78a7e80471484268402188da37a200bc2c110f5004e0618047011a2c7c310400f817a0cda005c0bf186d00264288a70800b002c13d800f13f2004c4f88009000a1aec4fb8f211e39002e00280c5001e27e4004801313e2001400b8a01001627ec7908b808017003c4fc800b002627c44c689f5025200140578021014a06cc5ac89f3167200cc01c89f70432074200bc0051412003c4fc800b002627c44c689f50252002404c8095015e09142e08a0f00b2173427a8994801f27fc00989f1131a27d40948005015e003c4fb803900120904500823513fa0b940058021014a0ab413d8b391e35003e004823509e5002e004898d001627e411a8243048208ec0fe89fd141e28044fd89f713fe0b942a5821904c1002e4fa8009013226340058a0114120a2c029400b80120264007400980122f745028a0907260e3436b4009801600244fc800f9dda004c4f88005015e26340f881f709d628244fa8a05020e1ada004c01313e226341578009002627c400280af131a008c4fe800f05c2005c2e985d50c1218b44fa824f02e60b3c5ce401780120172007c0090016004c4f8800f00ae005a02ec005015e050200bc009002e0012007c01313e20014057898d00c6024c4f98d4f001d008e004800b002627c400280af131a27d40b9800f13fe09ec172802300c63ba2011c01313e200144fa8173002f02bc5df898c8013002c00989f1000a02bc051898d03fe07f44fe89f713fe0b9450489f5025205cc0048691173617345cb8b93002e280c003800317162e340f283fb0d6a1a845024009802627c44fa8173131a04a40318eeb0011005e00280af00b62632005c01313e20014057898d140205fc00589fd13ea04a400b89f904fa2f0401189f6802f005c5008053931a1aec4fb8039000a004c4f889f5025228240bf80af1d2627ec77d85d10bc5002e00b898d001608040ff809b13ee06ac4fc400b800a02bc4c6801313e228040bf800b1736184c34885cd00a627e413e830880a7005c4c6805300721aec4fb4053802e004c4f88a0102fe263400280af0016008405281e71709002e00b8a01002627c40328001001627ec02989f7035a026c02e85cd16fa027c35d89f8813f09f40f4409b931a07fc0f889f880bb0014057898d004202940f3805880a7005c00989f114022634100805313f209f437540539e46005e00b89f91412085c4c6401784f6004c4f88a0102fe0014057898d002e32ec5e081ff13ee27f4011c0090d222e2c2e6800300b50026002801313e202bc4c68065001227ec0848d6b1666280c2e98b92802f004c08889f080270014057898d0042029410a83fb13ea004c3248f0d002e3c1c09a847f13fe282c4fc828d082a28045028175048235e200bc01713f2014c7868013000a008c4fa80af131a01740fe89f713fe0a34500817504821a440328d7480bb) (q (ReplayFast.packedGroup 6 0x23c4286846d0252140c2b8807d1aaa30941774083825214342c0812308da15c42d3816b1ab6059c041837d02f60fdc01582eb9ae21da2113c7750e9a1dc43ae87791c221d0a095c2c1101104a6286858111e2048c236871901e60bac2c3870702521dfc0b44129824623c4286858105d60a6c38c85870e0e0f9c236820b1d0e141c36c80f50ae2169c11282ed05b614941ce848b0146023411384a70ec219543cb8129025a04ac4e289c306ca271a094c79b025227ac4f7836513d91e6e55f8ac715851e5e3cb879b136226d41b289b28f3704d453e820114f51e5e54b8a9306ca2a52292c5811b7e14f4292807b0d690bae09188f10e3203cc236879702d235545b982ea8f2f048c38c850d01ea23c423685710b4e08942d082ee8f031e043cb836706ca28aa3cbcb0306d628b23c0ca2f16120da458247198a1a23c4091846d0e320f340b3877f9ae22dcc6cf47618ec20afc3a647198b0211b42b885a71d6e05b4024832d044a1c623b4cb730b651d66242853f0b691d565b98b590e6f12142d941d58b16121c0ea471d88da0fcc1fc83cb065a01240b6471b85da3984177471985da0b643e84513857e144a383c46d0ae20fcc1f880f50fa20cb2253c4a710111bfe24286ef05d91bee13486f9859a1eea379c63b1b851bbe12e86ee83c30d5c0f046ef8cb61a3470e46ed859a1f7236ec6dd059a1bae16788228dbb14c43d2408f8186023a0bdc6f902f514de37c85368daf1be473943098df20c2216fc6f905bd050637c814089671be425946d58df2359a0f0c6f903c116ee37c85ba8d9b1be443746c58df22b3a35bc6f918cd1ad637c8cae8d5f1be473f46ab8df239f234fc6f91ce11a3637c8e748d131be472246858df2392a340c6f91c5d19fe37c8e128cf71be470c46718df22faa337c6f91841196e37c8b46815b1be405640318df200c232cc6f9162919463f482cd114518ee07780eb0e99177e16688848ae722742acc2cd0fc514ce15f8898851b0a347424513859620ea281c5231805048e09184d987b20ae2253c2bf10050f6616082bf10450ae641d82cb10e1048e15c856d024629041ec845f857e223a1ecc56d14820cce3e18311859a21c215cc68511e2048c1888e41024623c418882bf112e0b0c15f82c102460efc37d88230f4a148c0438a410ab20ae4632889885731be415c4311920e1be447d83bf0e1221c416582cd10761f0c2918087148231942ac88fd057322d405080ab090a32ba104c523010e08ba091c6550d0a048c1ec82b91bda0ca419982230412129c4b184a90b02203c188856d11ba13fc4b0845f03ca34bc1dd86931afa1a7c57b84d90a1e323456e44a7862218ec40984a711c60aac2c382d90862015c70081c510a9129e1df845f09fe25d2199c95f11fe25c41df834f094e11cc28184ab06661a046c388e08a0713fc4b744a799f633cc4b788e1066712ac19942b98cde0ae4479433384da15f43578c3b0d5637d215cc1231b820824338863b174d082647d863b1205048e32a83d902460ccc10485090a7236142538963128a259449f88dd095209b42bc82b916d225741de8e2312a5129e29c84a705821a6c42944a7894e14e46c285890a06238c2bc82b912d6388c4ac869b1c0221540e28812894f25dc25483bf062233dc28186930ae616342df826d11c9117e253826d0afa2da2104c95f129225cc1df8971069e08244b7853919f63614328847311c2117c33f86cd162d08261df8973095615d428985271b0a1944470820918d1144e1a786810a2611cc3558cf30d5e09b44704333824619c409183d90cb2196c1998cfb08e60af42ef893686670c4415e8939126e24d429989310ed21ad41a783328cb31964091465192e61f0421a89671662255a091c3d911fe23dc47d890706220efc481834f0246240429c8cfb0d1211cc5d58b4908bd048e188812311f2162c28143d98caa0f6435b8e6b07b21944346863b0cf61ada35dc94f128d1a361ec868d0d6d19461ec86510d6f240c47f88f711f618ee188834f0bbe37fc19943d98caa0f643424503869e0c4431d43d987b239ac28183d90ca20afc18885891b7a227a31dc5df0c760cca1ecc90311fe23ec483834f06220efc19983d90a4e1a2235ac52716611ac60158e048d1323dc5298435166223e2342c8f70cf70afc449466f8cde23d2338c2bd125d19be15e892a8cb70af44964659857a24ca32ac8f5057e2242329c8ff0ca30afc44d44f7898215aa27ac4f709e9193e18d825e8c9b034c08d463f9c9e046a31ecd8b021e18ee23989808c5710e45a1462994c226740fe8a568c4f092c41c462588e2169a311ca8f14dd18664d581fb1351184e0fe8a888c1f02340b246058a4230fa300c105150117fe0bb819c8bf30fb407e45ef8402276a2f6c8f5075e24122f5c46d07f117a616e8ebe83c307847388c488bcf10fc41345e38ffe201a2e0c5c11475054e2f1815302a229422f1c005029e289a2f0c50f15fd170650e8157029e28422dec2bf107d0e761d18e5681c7124407142d7873a0cf20bdcb1507ed04fe0bd82d7057618ec2ff813e840f15dc10345b78726150c1db455b9ae63b64268455386f631522a8c04703ad15261f680fa8a8b0e941ad453780da2ca229ac06316dd038e1c680bf01c62f12299c5751b9d11f623e8b268a630b2c3cb451b8126) (ReplayFast.packedGroup 6 0xb3427d8a3903ea165429882590f1e1e420aac22702aa0b3437687df02aa15e416687e1174a1cba0aac1550f4a0b3c16185951a62148440f41558e9615e43d2830f11221664365889f0cfa19b444b83bf08c605541ee474b8dda224a394c74b05861ca2255c86710da217c435889f09562192081c2d102051bb62ca87a30dba1bb41b98e9307b209643c746ed918a1be446286ed0af21664365865d0dba148446288c30f8e0b343f388c9875e0dc62ca8370918b217446183d90f461b742ca85790b321b2c32e88c5112214842ca88a10f0a0dc641c8247046201c46fb8370918b0dcc12c8e930f1f0ac44e642b985720afc3c746ef9cee1bba461c56f0dba148463d479587a2162c3ca488d84221e223b5c54b0ed508a60368069013a08a2444c58d05ba060a3f6c0a11bc51fae44684248fb72b2c4ec81fb13c11dae062868c825704ac66e46b9965e311235ac1290d691a2e34586b90c79088602382208d5314744444199919e232c0cc87db11a914a63548912895712ac29446a9922a245c3fc88cc8a5314a41a783af0d510f163b587eb078a1fb23fccdaf1b8e38223fbce8518c51f6e1a78c5a8ed70efc1de87f68eb311d407847398e7223ac2bd88ee8e7315f42bf898286670d3c23a8332854702ac16d8758852716341518ef30b65061e22d88511345051e0a3818705250506018814101a610a20ccc94311a1064e0c9873903321fe239cc76b03261f6a0cbc1970e7113d62188c3d09e91eae0b687ab01191e26462822a832706540c9893a832f1e240cb876a860f0c1c215471580de01a43c0871489cf139c5b5477b9bce0d1c2c7c77b085112ce2c784b309f1188e311898e917b34ac0fe8ab68e67079439948b794ee29d45394849933207ec4cd477b815604f23b6c77b0eda0ebc3b946238b8207f442445ef95e204b454545e18bc2278c4e981ff15a5178657285ef15990cbe026832e8a1f143c0ff86228a1f29ac0928a8c83b313340ec44e789ce07fc28744e795f6178458041b589ce06d2459c0b7034121666438cb51b7d0e267428e950b650a86034806f070107be0f782a085d71adc3428cf8811302246a2417b879a0baa044c6fd064211ac28f8e690712011c0bd88590112028c1b08b448d8b325425986c491631144578489b84d236d2447c06d00d208ba446ce55084d222661186711d8602b242dc90b1236247c42d8a148a1f27944f4850f13b921ee43d88b1087222ca00ac015001d22162378ce68f0b37bc44c451b88d2339a12dc51d04b6118411540938a36024c3c244898a52043a094c48902511bce31d86f30f491f066458e8702cd183e08f8c8b1d0e028430745b7895a1f0214cc5630531030606085b6885b10b47124055872201520cfc0bf033d079e05b81e688270a5c209439987960e62105c58504151d8e27d8a3e817b02f477f400b82ee002a02ac17700a9138605e84e0833f05dc0cf44358ec610d447c47638ec610f44874331809a0cc2441c53d0dad0f9e2b582ff07ce39e2426c02d0682213243fcc49090e1a7a43ec4691c66314243ac87d104f209c160887490fb0b2c2de42218442320a3d0c48109411e56718856a8dd71bac3ca82c10f4121ee21f843511791f6629f8b308f6315dc2bc88e68e3b1c743d887d890df15e42ba88ec90b7247c23a891a90ab0d5c0f080a10cf521265268a13143e2a6a41acebf0d1a312237fc5ad0dfd1e762ba88488f1b0efc66b478b8f3a1e2c165878c8cab195441a82cb10b5214e016884d879e389a417c2ed031e062c213480f901e21f4160882e909315dc2bc88e8908f0afc480483b8fea1ff21b6c34f06d920de2918c428faf1f5c418483390da0afc46b483190660b0444148199756230a409c5951c7d203e15f82cb108d20260698ef2900f120c05640f99c7603e2400c6ab05d91ffe023804b02d91dfe18f877e8ffb20c4160887e8feb0b2c15f88488faf0b2c42647d58142098a3bfc4ad064e1dfa3e9c0f70f9b164c73746258a3215bc31247c993ce29c40978abc8f8312bc23e47378b1a0b7439b47b780360232217c3c9085d1ece3d982bf05961ff23d9c80105821fea3d5c0a116b11e7616182cf0ff91e6e2b8856a8f2f1da4018477f8ae2196436242998ad20a64217477985f637721f9c46d0aca0b7c1f9477581d2064c5254551845615441164771822a03da3b4ceb507e51d7667983ab1b091c7616482cd11190a9606982a48e331a142b546bb8d7624f2383c08106591a9e1d7894088f7112423d45338a6623f232ac2c1106d177e218829a8a4b021c237816888bf1c74043865487b30ae43c84333878a30ea15cc2cd1005048e165883681070ae41ec80830572048c15b845e85730ccc0418123056e0ae2188c3110bbe0b241884515857e2322188c2c50246020c15b884e858b0b143eb42278f760b3442e408381060b0c18841839d6216c2041c08308be1f0a095c6930d4e1452094c4870159020e478812308da15c42d3850d0252140c0418587164a074c11386550306090c09585250ec11956236816c844f074c236837d1c1617ac1f88e8704860eec113812b0a4b0e74227cb9f02d62abc0968a7a873b070c0e2889a82d72e7c4dd40838a1a048c23681290896113c04183ed02d605a41ce805d07010e76091850d08da05ac0b480830b0203cc3b4416b8246))))) (q (q (q (ReplayFast.packedGroup 6 0x369432c43e18b1a15bc26083e089eb07cc3588610863b0c74192868487c30c9c1f0831f0e3112ae2c884aa838b071c0e288228393072439d81c70e810a4e015826f0525122e3ae848b19e50cb6606832d07e913ae0dd87888393072439e44b9825233ca255cdc501a6394a251c06b00da01a4669822e893316546d142cf805e36a2148c291059e2d62244c1d3002d118e3d682bf0f95015e158805688af12e40414445857e1f121e0c3c1146d0f5e00b87a28797111439443338aea15e43df42e98796193a136c0bf0c8d004e40d8012840b08140b442078b16385a102cba302d9005e1eb80171b0a0b642a582ec802f08142ca80170a3a09646688da704ee0b6c366401788ae00541748463002e0b2c15f884510963ae410340179bd6227c25486550dd6005c3d98b1d103e20a4415826d0665118e378859505622152103c2071081115e1028cdb08ae0b643ae87370cfd115e102859508ae336c37f8cf488af336c22b82db19ea120c158867a821f248c494810f1215081610283d6887f1aac11543df87be3672102c6dd040a0f6616c8c62840b0f6436e8373040a118c21f81c70d36149c09587b4887f10fc231c0150dba09646ce851d08c6149c29c889f0d5a1b442cc8dbb1925118e34d86dc88af16d424184850cb609da222c2cd0e5910fe00a83df857e0b343e743d7802a3a721e1c2b105dd0ba600a880e853308e42e1427785620ba20f7c5950a1105567668d06802b165400a8155034a0f5c256802309f608a413b8da5063e1a142c884ad056a07bc3bf4277834a12b41eb80230a4213ec0aa897f146e012413b8789045601ec13241cb857e10d20e0c4eb053106960818015078607040aa859507ae0adc42882b71472084c13d84b903e6116c15a89e712a22b5c57880390422069457e81cb0c1a2d8a1eec11504390f5e0aa884e8787040c28d81c08783011444641c18f46055600a8595038210c40aa829b10a21b7c6f2846d09ea31bc079826286e30f2418f87cd04c70c9c18f82ea838307040aa83711d92181413187d50627030c1894371802a0704679847302aa16541b884d90a42096412b8d3112fe2cfc73d8a3700d204a4779859d030e1b4c3a8876d0db50dc6234809b08ae128a189c46d02d205b40798b58859f1edc45a429188d233ba0aac1c1002a0a4425686dd04ae008c62a82cf0a4208bc25680230b2215bc51b815503750b3e36e8521052212b401181c104ae315413b822e853f38ec2ad42918382165436e82590a1509de4bf821084970f24637876901321f4a072c6d10b8e03943eb41c1802a066616c82ec82c338e4779829e82ab0f942d3401582aa0054302816082f715840bd4015802a05542ca81c1059e0584419824b09560afc0cc88d2849714842b785890ec625fc3e88a3701020caa0e0c1550ade11a462781618caa005600a84a681cb039415f82cb108a1fd442584891079039644f80170dd612243fe401582aa092c00a80e502c218141658845088a1d0a0b0c0e502aa0054231824b0c0a15e42cb86d30d1e1b442e382cb0fae1fcc42287f90a621e62072c15511e20054231859505620bbc61f860504c6142c061887d07ba334a00ac24b02aa15bc1488521002a38b44cf40158522118c1258161004612b400a82bf0a5100562bc85970d96092c134829102c2008c25286c1095a15bc290815501ca38b41df8371002a25f43fc897a802b0f0c1e0857904d2165c369868f0da2171c365866d0cba18bc2ca827706260f5c13c81c1093212f40878d8b18ba05dc745801486e3261c3fc898484ef0f7c13b82b115a905860728155052214842b7824b0af2165c71686cb0cba118c1b882bf02c224221b8c15511e20c3c07282910a42369c2bc85970d9619b45a08bab06e225e44be87210b161fe44bd81d50d690dc618785790b2e1b2c3368bab01ca055414885210ade38b4369868f0da2171c1b885890c7a25721b8c4630205058635d83708207165428540e582aa0a44290856f049615e42cb86c90c661b2c336846304d2169c2ef830f004615942b3855f096212b451b8cc902c2058c21f80e50206060a2efc2bf0b7b24845d58916887f148425886b7010228da148c24b052216f415f82cb108a20fc21f85e68b7b118c3eb429182aa092c16584690bbe15e42cb86cb0cda19f43f985bd0f320a44313c2bf1085179e2bc87f30ff2165c36886d30b8e1a3c3cc88450a631fd42c4863c88c705547648a3908c60cfc478446389f6092c231826905960afc3fa88431b6a20fa231c24b05961fca125c8910af214c40aa824b075e22842cc86cb0cba14843c283708497092c298857908c622843c286271045118e0aa846d11e2165415882ef0a16098c061887d02d20f762c487548497227c29881550af2092c1d783dd0b2e1b2c33684630b2a22bc45288a90ff22eac456830f0ec5118e2cb86cb0cda197429085951a62226418788c9103222ea1d7c5210ade38b2125c89f0a6215e423188310ff21ff42c480170dd616641d786d10da620e42e3868f0496179c31e4463913e05542bc85df0b2e1b2c33e866d02aa11a423186eb904a0b0443944639b72209c148c46305222d3a298c1551d920b3e4788a39067e136200bc017105905563d186ed02aa28e416786eb1006096427d81f50b2a1e3a1eec5950eb50b3e3d186ed02aa) (ReplayFast.packedGroup 6 0x1ca403a412193ae0034578803509e2173c2ed8aef01420dac6078d490e510036090800d15d6002c55980559452275c577838f015e01540c880950cc6056c57481b507620c461b1836705af3a3457641b5891a1fb20adc15b18610486006800b15de02bc06189d7012a0174574804902420bd402d803714c60fb42ec807f03b10486577800b001a2bac04a805d15d20e3c05785cd0baa175c3168669036a0ecc1db8363024106461fd841103ce2a2a090cab301862b84577838f015e028c050809d03d2048457385ad15ea19ec0c88aed05f2133400a85011029064611c8c590322312c18884cd1399077e1fd8bda836b002c0068ab301862b845778aeb071e150c57a8121025716b4573412185a20b8c05e82e70e2501760618ae113ae2bbc575838f015e028c01d8ae300b6134c2e685d70ba219a402e85410a8614fc57a405d95de19241cf83fb1566030c570838f015e3a041db8aed091a0174552806302e202f40078ae701c716b457a409595661c844eb400d8016028c4c5840f036a321a005c00b15de2bcc2488ab280172bcc04a8aeb001a28a455989d700162bbc1c880af00aa198c1d8836306ce0dac57684f315d1015601a8aef01422e5c2e8838509e208640978af114c6034c32683fb073e01462fc8ae880172bbc1c880af15ea2acc4eb800b15da0bdc1b383b101c6198c33080510cae135a005caf513ae2acc57780a10016048435f86630cbe1744341838500aa086409783fb0e05048655989d715de0e4405780a30a56077c57480510cc60ec41b18d1080a302845cb85d105ae10141c283fb151604bc381400b93ae00d4559817700c22bbc1c880af0142002c5cd85cd0cbe2e5c1c284f1076204bc578836314c60cf402683ed18ed003604a8aeb15e62bbc0618ae115660034576806700a22bd411c854304d9014657682f71566030c57089d715de2bcc293812100a22ba2090c391007618341b28d190cc6198407182010c8a195c119831702560e82028caed00ce2acc0bb80c315c2275c57780a302422b6c11986c700a209b2090c04915da030c577812105ea0c1610f8d6885eb275c4e68eef159104865778391015e028c2e685d70c9219a45ec83b700a3134c2a0853e801b030c5708aef072202bc00685cd0bae192433480510762030417883630a8a2bd2006caef072202bc051800d07620d8c1ae405195de030c57080c115ea0e4405783b106c61fbc05180a113160ce41fd84071516395c1ad856b005a1634090400d9566275c5778391015e198c32f8b9700a2002c39b8535001a0864552833907f63992028c0c315c2028c1198adb00a20d6c017821080a3030c570823315b6275c0288aee812b2bbc57983910e560bd45768303012a28a406189d715c208e4119873b15ea2b6c33185450ba2014603f837518be2ba44e68050812b2bcc39589d7012a02bc559830514c604bc0ab8c1507090c1617a8aed15de0e4405787330bae19a41824733956600d4050873d07090bd6577839101421ccc33186610ba2191432b85db05ea2b840618a291566275c1b38d49006a0e14531873d89e2086457884150c990bd611c823313ae2bd4577816f15d200ec1b2805105ea0e8418b820102551cce57780af07620d9c1b28a2915d2030c57082390e651cae5778af307221cac51480c313ae2b8439e80c10e762bd4576816f0c1a2ba239ec9d715662bbc1c880af0cbe1cdc29a813504322a946918af08e772bbc0578305860a0ec239bc6630cbe1744005800100b51cae3958ab28e6705bc57a472f82de2ba2396cb2d15d91cae579817700c22bbc1c880af0d22197c1d8872586c60d9c39247298202298a392c35915d91c8e0b78aea820305340a8810115491c8610c812f08222024531433d93ae2acc1c28219025e298c32683fb082a0cf457547038c9a298a0f5caa503d62a2a379cab313ae0864097813d14c502e632f86030172124c0d0824d1b2d0dfe1c780bb0762198c5cb85d1171108c64bf85308103020411842a78d0a0a9a1b0c36106fd1ba62378c748c771ba43d2863b11251ba637987df01d21dba2ecc4cd065107ee0fd85e081df006401286e90e461c0c39280ff01de22da0c0c2f506d206042ec807482931eac0a44719803a3ab2296c065184d135e29683528013116c004433d983e0cf458384d715d11bfe3ff81d08ddb15bc6ec420b88da082a18fc3c9089616147058e1b063e1dec12746df912a0afc47c46db89fa020a360c1cf039a00c235dc0b700bd16d66fc85b5074a0d7235ac84711391ab62b584c31b0519fe06982ff0611193e20a811c8c8f013c0248a36887310e458943518c1a387c1a84613980a326a0efc36b1646077a308ce3b194518361c683650d850e6e2f88649080e0e6c3f88bf08b8700ec02d8ec7016e2ad224ac6b1165d07ee2e184950c1a07ec3ed8401135518364e7840113511256565820103fe2a0a1c1c133070604b451a4323934628cc24a83230262269a24aca33092a265a2e1c5c308022a1430989ac8bcf04746fe801b005a0cb22efc7330e55170e3ed8ad08ac324e43f4877d0eea228a152c09901ee1a1415241618b1a0b640b08cf2834b35140d2455f95d60e6c579415382a62a8c0a98a1b148914e62908a3687bb164c34283dd00610c9e29081cf064e34c2298c5210962073426845298aca)) (q (ReplayFast.packedGroup 6 0x2bc404a8003025e298c10c80d31316046c2068e49001628a403480450daa1adc4aa8ced0a11002e552855f15d60544069811b07f6002a006c13515e202542af812f14c6086406981851a0228a47808aeb1cca0fec069800b8bf22ba460f864b0bb6303c5774003826a2bc404a8af3025e298c10c80d3016e000c5148035006609ec14b826f0bf22ba40288aeb0abe002c0a58aa480172bcc0bb80b702a204dc5738af30016084456d823d0019014620a8e65154a05440c0872c8067000c514813515e202545798177025e298c10c80d3016e2ebc6238e870c9e2a941fd8aeb0abe0544005c051154a2b9c01a806115e6060460f8aed172e3bec5cd8adb048a2f5457a40038ace158c09a8af1012a2bcc0bb812f14c6086406980b70002262c022800303160614552800b1d0e193c019808b167603e444080828067157c57583fb00c62b9c0228069029a00440dc803105e20ce45cb8b9b046e2b8410d820e80232bac56d85e51df600446ae400b830a2a94031818b15ce01140348af302ee034c13d826f0d0a045c07b82f1029a002c56d823d0576003448c845d15da0c0c575855f0b89003615d806308f204fa005cae7041e084c10d821f15c20b9c4e682e309c2203423a880a8007011403485670ac6025410c898b0de618fc14b826f054e0fec20a8ae705e22bac2af8339172e3bec1088ada8003027405080030ac62acc0068a2913ae002c0a68001025e1bcc5318045054900060068a2913ae030c570800115e62acc0bb8aef09220e4400180af0142015456d8033043e273435d85cd0ba6175c3048669193a068435f8aa5049214d202ac17709220e4403282330806141413686090ba2068412686ba80670154001400b801a28a40618ae113ae00045798ab302ee2bbc1c880af00ba181c30485d108062b6c00585c31d5e016c5748ac900660c12005c003001a28a44eb80c315c22bbc0008af307222acc0bb805d0c12100c56d81b9001603740978a63008a083c03d80f680bb0034514800b01862b840008af3156605dc5778491000602bc050819f033a0b8c57382970de500360008af315662bbc2488391015e01741d886610bb6003403a803513ad00360068a6315660284080405d95de0dac02e8ae8801b2bbc0008af3156612441c880af007a055c0068ae900ba190403a405d95de028c1b183671a222bb202ac1b9041d00361b58641181d002e577800115e62acc24880c315c2275c05780a3151608640f186070c06182c2e8839b0cd2170c57580c115d22c842718af48003000c0578001156600e40068ae913ae002c2e185d30c12015404b8a29156602e4552814f14c6011400180d700ba03da05cc05d0006028466f409780ba2acc00180a102a2337c552405d829a0034574800300022acc01c80af13ae002c2e185d30c1201560da819c801b00344eb403982ea05cc573841315150036559800115de028c0068a8b00722bc402a86a115d5015620081e68073000c5598d8d15d601540618ae1001a2a2c0b98aef071e02bc02480390ba214142308ada8073000c57782f5035e3262006c00100060374779400b8002000c2b385630142262c31f82188003000c57783fb00162ba400089d71d8e17342e986490be218241cf8aeb081e10845788a8b00ba03445738aa502fe0384559849316e205346c8400180162ba40018aef13ae0034575838f043203742088c2f15e20a5c6358ae7000228a2006c40f084217ba005caef00160e4c1c7872315e9002e1fd800315de02840058af1081e10445758a8b001a275c5f48b330071003600189d7024a298c06b85f88017275c00581351565002e0058003012e0034545409795de2acc24980af02e62db402ec3fb000603446c98aa48073034464e8aa4801b0a5c06e8c2e80172acc57389d702ea0004514806107f62bbc0578035001a2bc42498135001613c42e685d30be21a4430482d301662dc45ef8aa5029a3134545400195de02bc06189d715c22acc1718175001a2bc419a800b000202e2006c40f03222baa005c493026a2f84278400395de02bc005800d15e2275c0908a2901862b845598493026a01745748097017a000c01c84f115ce174c17181751d3102f64c58393071e0e3457a8aeb15da106420f837519f900e60908a29001a2bc44eb8ab3026a2bbc24980c315c2002c0018ed70a86038a001c09707f601745748ab313ae002c577809d131600dc01c8a631592000c57a80bd15d6079c5458423083619fa05ec05d0e5d000e00180070002025c1fd800d15e2275c0908a29156604d4577849301862b8400582390182354c3318a8b172e108419c8aea812f003457889d7024228a4559813515de124c0618ae1015e028404b8aeb071e02f457a82390a86030476b865f000200dc3488a6302e2340455240bd95de025c575838f024228a40068af113ae2acc09a80c315c2002c06f84f10d76000409580b9826a05d405e80b881bf2bbc0908a29001a2bc44eb8ab3026a124c0618ae1001602bc2e986090b5a037c573409780ba2ba405186a080bb003457889d7024228a4559813515de124c0618ae1001601742e185d30bae182433480c10c1a2bd4576873b012e22cc171812a824304845594311871a2bb20adc98b0b4d04864eb8035001a2bc40058aef09e2173c2ed812115d20c4405780a11a92) (q (ReplayFast.packedGroup 6 0x5d45528ae701b6322c337829d15ea0bfc26a8031034616e406680cf0aae0f1a007c069006a2bb41ca82f70c920cec03380010d22003c0568ae107562bd4296852b15b601741d94043806a2bb40198aeb072a0bdc57480430cc2015419d806715de02fc740806316ee05c40b981ea80c71504269852b01522bd202fc01113ad015601a8aed00662bac17b864b0087001c5318043006a2bb4577864306ca115c18b405180662bac01a8aed000e298c1fd841117b6017c5454033881e00cc0288c8915de0154207845880ab000c27f876c80a3103c1d38345000e0e640284035956600d401e8a28806b0154559800714c6000c0008aef017e0d7405583a315e600d40bb8491033a05340a7808b154a006c0a1405f966a185201ac003006a0254574405d86c632da01ac00714c6017401a8a2880bb012400083750116330c17e832b0c0a0be202ac37906ee056a01ac15d006900f60038a6302ae00d64eb8055000e298c577803d000601741b1836715da0bf46f8803480ab2bbc0018ae91862275a028c03308a500d65798ab3000e298c0ab8491006900ce01982fb1c4a076c1a2403f800e298c001818d03122a2c5598aa5029e078a019cae9091a2bbc00189d70e5a00467638bcd0c19001e0088063012e001c57480331516034c5778055013e275c02f80b480672bbc4eb803f01aa2a940198aeb000e2ba4001898b00ea3b1c1c985cd15ea17c427683fb01a100fe0288aa513ae2acc0038ae9012e2bc40318011091a000c01f85d30c1202cc2fe8a28816b3b7c514405180a22bcc04b8af107fe001c5748063002212340018ab313ae00fc2e98679088e0f5407d4051800e025c0318011028a31e407d403f807613c2019caef000e2ba41c7807513ad001e577800715d6018c0018001007e198c2e8803315da014405c8a2880a30dd409d403f800e2bac01f8051071e004424689d701760ec41b18e7880a3018c23f4033812e2bc45cb803317b500fe5758097071e018c008848d000200fc17e82e915da315451480b506ce0ec43318051172e077a01fc03f00a32bac04b8050807f0f54575809715e20e3c008848d00060fec22386750cee19243318bdb15da12841d18df11a260d8c51480b50761001e4eb8aef000e28a401f872500bf000c1c285d70cd2174c30480b100c6004424683b107222bcc6c88aa501662aca003c063000600046eb813b06ea0d8c5778aed071a275c05d80c10cc619842e886571d5e016c02f8ac9000e188410f835302de139a01fc2fb012e2bc400180c701a603545458aa502f202f4514803f021617ec33489d70183018c57780010276004424680bb00c902f617d80d3151603545528179018e025c5788003007e042c59985d301730e144eb409780c600444c58097017202f4574804d07da0bec76c8b871cf2035c233851f06163b3c2568daa817b2bbc04b89d700ea0e441c68af31ca22bb205cc0110002018c09d84671bae025c05c844907da0a2a05cc06301f5025e00889d7091a000c5758aef071e02ec03a8ae907da025c1b1837f0762134c33185d1070a3abc5148ac906fa119c2668c030a11025e03a8ae90176018c008848d0006000462a8e7914520bf41c28aed0bae0d9c751407580c60044246800300aa3b1c5e686c280c700442468003029a018c514815f15662a940b8807515d22bbc05f819d012b181c2e88ec713ad01d64eb806314522acc0af8aa502e200442468003029a2bbc05f819d0c0e1744000898b1d5e2b245bf8e2c80cb0d8c1ba83110761018e008814d091a018c57489d715662bbc01ac0b100060e1401a85d315e618242ff4063829a000c4eb8c3115dd01861ac842480bb0e140588bac80670fec0194035817e000c01a83850b9e176c03a8ca706c60b5a007c001001e08dc57a866f15cd0156000836306d604ec51440119566015400880fa80ab275c02e805515d2000c0a68aef00c230c45144061829a00040af8163154a0184031817103d202fc001800113ae00ec763819b0b9a174c1708609033a0eb4348824904ca2b82030c1111805017602e801108b50176578801110a2168c578801104c1015602a801101f9015602a8aeb0006034c06a8a8b154a01741fd80d11666275c0018be915dd017600880d315160154575805d08a62bc202ec4010dbd0156026801113162e1c17d832b06c6017455280551db200ac06b80d3151601842568dab1c76160c21988b080c30bec001869706920d1c6f38bcb15da0fec1c58af301a211742f9865706aa08445b5405d802201345c382fb0656147c03580d50d6e156c02ac011009a2e1c17d832b0a3e262c58f403f87f60ffc1a283a715e500460088af115de00fc001877280a32bc401986de807f124c559403387fa1004579880915150046577800300660d8c008876c80672bbc1f68ae907aa000c4eb803b1d8e173c3218457063100461f68ae9000600041b58a29008a02346968766801b03ec07b80d907e1000e0018ab280173134552400393ae04bc09a821914c62bc4069800300161054327811b095602ac1a5400b800604d45788095025e298c10c80d3016e2bac0068aa50016004407d83d507da2ba417980f7008a28a40a8803f06d62bba008c18b029a2bcc0bb80d3016e004413e811c80232b9c552855f13160fec2068417191a0042005c00d026a) (ReplayFast.packedGroup 6 0x3be04c80eb933629ac072c135149102063cd84c1065900a604084ff00521ad2040c6db0101038e65180e881bf27544e885431395033606685e0810307a401486df053625a42c385850a0e0c7c06f80810eee252c076894108821a2c3368ccd12c1037e376850681031b6c44e4039857e2472014c6df005200e426985870b0a141c18f80810476070c07186ed01be36b412780e51bce04f421440df8ada161c26985851afa141c0758b250b0e311c0b2876101be0bb45b28c57019e032409885e081bf1f5406180de81d716dc21584290ad63b346f340e38052020426983cf01ca161428386ed07a215a42b28587063e15b4071861107ce25542688b5919a5038e07180e986461d82072c0ab0faa0d1c41740e387a2161c20e81190faa20ba040c081164a0b942c284d30305020626985070dd2161c18f823119ca038c29083cf07a21b04040803081c7134c2c285070b0e0c7c374823103ea1d842b680e3085203940c582ec81cb04f408c80dd0ad6130c2f080cf0262044a071cce509a6141c3748587063e08c42438521042238ac34f82ec811b1a2c076847680531b7c0148ecb09b100a604680e30052096426c40298b0e16942c2882f02320f44014842481c7023421380e30b4a00a2071cb2505ca096412e8c2916950236269808d0b0a379c5fa85ae81bf311c09e81190f6e059206ccbf50d3502362c285870ada0944429403981be37543a686df01be0a6c44c850109a6036c2c285870ada082c19484e901c602346d682ed18c6152c0e980d301ca04f461780ab00720d1c06c8ac515820d9444840e5917a05ac4ed81e51039034e069847d1c7502363a684d30dbe036c06f850104160a6c27480e311320ca43a684d30b0e0bb4631832304ba152c6238165011a006c00f8119185e02ac1a380d903662b02071cb2505ca17846c18ca316ca0c8a06fc4d30dbe036c2c380df0a0d0386172818281bf388444c84d30dda0c7c27481e91bde2be40f2885c81b7161c0fb40d9961a2a7c58840d781da1d8206ac5870a2902d62c384ff04b202d42f040d18ec210f436f40cd819e0e0c06681270c31033e3148849040207fc52a40cd8706349a065c3c9049d032655789bb0266291a044ca230c2631c2006c321011213bc025800c818f11a424d40ad86ae17a405640c1849a12f2006c00d07f102fe2bb843880b7037402d40bd8f3a1ce205dc3cf060d02e602781d8816f11343d040b38166140446340b38b2a0ac427d80b312d220440f288de816b35ec0fc8372816707dc00040a9838e12fc6718278812f11ac63a4095838e1a5463e407591020052036c3a71951019e0b0829303e5009e28d87b50a36009c1668d9880c333cc3d1402780ce018427d851b0fbe009c3f087e30f4a226c3dd40278a36009c67982c480cf1404721406585620a145db40638d821b72030c027093d016e144811c80ab21a43c087dc804f009c478805b0a3200a617685ad0a9d009e24085010032009c02a802903a20172014c5010ade358c0148069004a006403680551bf2146462087891ae60cac37080ef0dbe1b9c2e4871680bf1b8415f870880bb005438f405b8906121432d40558a322c62028cc611655010e2b78252806f072401b403f85d21e5a01ec0eb01d2218201cce5700c100de3a3875303861cfa01ac1f70b123432019c6ed010500461a68ecd1c05003e43f867280170a4436e40078aea03942cc4003888a1e9a000cab300060004007817715de00f405f849114520044574800706c631540a6819d006e181a003c00f15de124405f803515da0e5c0bb8067000e298c001800b02b22dd2005c0331516002c01bc5d115de02fc0038a630006277c4eb400b801e2bbc24880bf02ee001c53180030c0e06740a6814f001500ce0078aef092202fc0bb8003000200cc57080390a8200fc57a8037171e181c30b81a0806f001c53180c900222ba40078003006d00fe01e8a2900222ba4024898b047e2b6c50b8cb68073001c53180c900222ba401e8a29001e2bbc24880bf006a2bb41cb817700060ed433186670cca2e3c34386090c2a2fc40ce83fb15d605343508e251abe0ea42698af516d614ba019c00714c603240088ae9001e2bbc24880bf006a2bb41cb817700ce000c14c8af500660ed43318b8f006f18545f883fb0ef22baa019c00714c603240088ae9001e2bbc24880bf02ee000c12481a102de181c5758b8f17e100460078aef092200d4576800300bd003e01a8aed001e0e34577400f80722bd40088ae702ea003c5788af3006a2bb4033800714c600044eb8037016e13c401985d3047a182429b803f09262bba01cc01115ce09140ba800f15e200d45768067000e298c4eb8037016e00ce5ae84f08023003c5788af3006a2bb40038a6300060004577803d017e124c51480690cde2bd44eb8037002213c476b8ae90b9a175c2a180490c3e19a45708065011a32dc110821315b62b240d383b8801f000c0038a6315e6275c01b80b700b6175c33485cd0bea17c42e88043006a2bb40198aeb072a019c577803d1452012401c8a8b019205cc0848691001e06240c78aa515ce0b54065403995e6010c01e8a29009201a457780510dbe00cc575803515da0e5417b8003000e298c4eb8037016e016c2e68649067615ec2eb86690ba210c403380011316063400781710072)))) (q (q (ReplayFast.packedGroup 6 0x346c047858709fa181466486af03ee08340de4037802200dc2648c3e806f161c01b800d00b500de0088089001a13f424b83f3164a167c047858700520fec23687c1007a129c2b68e3d180a09cc01d83e708be00da044c08f0022161c01483fb08da1f042538e2503f630fc2a68216806f20742f1803708760222047c083002200ce2658c3e802300440068033009e1334605403380222c942b6859f011e130c0198e3b178500ce01483fb0b0e00cc3b0408f8b0e00a41fd80110ec21af42f3832280670fd46fe8322802300cc253802907f62c942c3856d0b02367c6df838905ca07740fd806d09c60042019c587012a00cc04740958b022c9401483fb0b0e3a5404a82e51696152c04c86bd01d1026627e8182812b2c942b6802907f6161c74a82ed051e0382047c02907f600f43f685810b0e3a540478cc90129023e01e8b2500520fec3f682e5169630a4006808f0e3204ec29c8082811f00a41fd85871d2a038202dcc0503e100f604f829b00520fec2c3803d1d2a128201ec0fb01d100ee2278760801b161c01483fb001a119c02d808f007a00ec3a684a7089e355c049c39d1045003601483fb0b0e024c74a803b0e9a0c8c006846f08d603ea019c6db03ed003601986ed001a03ea019c033011e074c01483fb0b0e024c74a803b11321d3404c84a6812700cc014803b0e9a226404784a707f6161c0498e8701f61c6435984ef013310ec2278793103a0654300409380522c9401d874d07f60264191408f964a00ec01483fb0a0611bc235808f012602661468d9e812703ec191874c811f140c237846b01f600ec3a6802907f6161c74a832280770c0401d405b9d2a127201ecd5703a500ee01d803d00520fec59285870ada167c04184c30ec20c8c6fe805b0ad500f6047803b012600a41fd8587007a3a540744095894e00a417681fb00da1a7a01ecb25007a13f42cf84a700520fec59285870712367c42c81f705ca07ea01ec4a700522c942c38d9f1b7e0b940ee80cf07f61cc401e8735038e15fc13484a919ba0b3434983c50b7d023e01d8c810ec2129c04986ed0b0e00a401d846f07f61f0404780ed122210ec72e408f83a60fec047826114bd00ee04980fb0dda0264237802907f6129c13081b70a06025401d409981f6328c62b86e91b0502560e18242812711ac2818512811f071c407403b95b200a41fd85871d0e2a1c0a682e113a600ec7508aae8113041445e89b6810304743fb801b0c1d00a625380291b32020404484fd0ca502262c380810b06023c27e80290112024c04a863b0052020404780930b06071c04481070c36080c123858709fa025407d89991b06034c2c3858309fa0224049809501f6071c083861b0406138c4d28543134102560e3809501ce032c35e810709c6186c101824701bd02561e4884d144631c4196830f1c7a013c25f8e2713a21a74271861d13aa150c101409389fe07a2044c1c70b0e160c42684fd0ada1d8404a80930792288c63880891c7a0c3c71383430d9e099c054812f0191024e0e385870c761bec0494095838e213407380fb01960f241a186cf04ce024e13c86310d3236243ab408f8052102a002c00503a6023c52a8a5f14ba170452c8a5b18d6177a047c793103a079454e408180521b7c04c80e70102024c04784cd009e074c0f68506812702040738047012613341678d7e8127039c047cc710c7500f63a4803d0f7a03b43cf40818b0a2c94047808105ca09640c1408181ca039c2c28587012618ec7068c710aa6028408c80dd0101024e2c280db01ce161c05380cd035a1d343af81e504d215f404986a50b9609fc16882ec8127161407380a7035a161c06d80cd0e9a1d7c2be826903ca0bb4168827f0c6a025439885010126382439a408f81ca036c073808f0bc203bc075811281df31c45118cea81d71c9c0988e28811f039c0478a230c75039636e836f0a0e14840728a370a0e161c0158531185e04640558b2119da18ea072c0e701c30c8c1e5408187a200b400d808118e1029e1e4863918e102662c381f70dbe00a404c80a681a72c9406985870b0a03e407440a7964a029c1728cc901c2141c12e883481c31404592858501c2029a06cc1d304b2141a053c5870b0a03e406780d9084e10942b480a681b316142c380f901ca03ac62b80d881d71614261858710a615b467287950d8103962c38d8301b330bc07440a78ada16142c38b25014e0f44069cb6505d9029e3568e2681331b7c2c280290b0e029c04c80fb068e379c1e4858e814f00a436f80a70b0a31c4069841d084203942c380eb0d2e15b4077802b005a037406c856b0a0e130c29c40ef964a2d94631850718ea0e04250847081d715b40758119015609441a340eb8ada00ac0168c5701ba0d1c067856b1bc2140425b40e5964a107421085850ada03941728d9e81cb033c1768b2f008e2d940eb80dd1825034e191802901a6161c3a682cd0bbd029e2c285870ada2c8417d80a701560e9c07280eb023203a2075c3d10852037427b8d8081cb1c64026814081a71b7c2c280290ada03bc07582fb01ca034c74f40eb8b0a161c07540e5933629ac072876081df1b7c2c280290b0e03bc075c76101d603e606580fa81df1a5c3b080ef068e379c05580f901f604f474740f994ca266c5358a6914ce29b4096848f146a0d44623845d1479) (q (ReplayFast.packedGroup 6 0x7c25b8343079215c4447803101e6164c01d846b06c1013601f802d19f201142b884b507d611f2024c03f0b260f242b883eb08550116016803f0b2615c41f580ba8037223c016859307920fb4215874505f6379c1e4857119f21b1416f801a807700ec1e0403f807e03d408a888f003e00bc01683c90ae21b14284403f8ee2007600e803e80870f5c3dc403f808a28da00fc03f0a42223c021811504c6007c5b2802f056a318c6984043805a33e42db804307d231d2021c02d19f200fc290801f096200bc15a833f1a6100fe01684c319f1007e0168cf9095e12c41e48043005e164c2b8821d022a31d4232846b08da043401f83dd04c61b0419381f300920114696801e809300b467c84b10792010c01784af0ae2164c10e811518ea11ac01f83dd064e1b0423681a51a5a158201fc521111e131c38a402f807e1484017844b005a0f2467c8043098e223c1b8403f807e3834017844b07921da401680490022164c2b882ff1d963a9c1148689037608246814049803603da01fc02f089600b42c983c90ae21694235846d07de33e417f803f062a191c196403f896e1ae401dc01d09d500be225802d0792377c705825f18e2169467c871903620f02016c56704e200bc0168da50076382c22580f718e100ee2b3802f005a14846d2803b04e200fc28580490e020bac1a0804d00b901260168521187e0122026cdf906ba0e940284049805a159c6d2803b04e203dc024825700be12e2024c06505dd00fe016802f08f60032016c02d007600bc138826f0792112c02a8d1d18e100b601d804d005900ee017827104de00fc01d402d84de00b40df81d700aa10c403c8650807f11ac291838700b6350c01880f706062fe201dc02f04e209bc1e4805b1a8603dc01d8524805f01241378271007e01a401882fb005e01241378271007e01a40188263059e0c6c286825b056e022a026c2b70a1900fe2c9804d079201241378271007e00c417d842b0512018c03d8b570a1900fe03d826f04e2013401f849680f709bc29084cd146d018e1378337099a09bc19b804903ad00fe1e4846b0a4600fc37e8ccf146d01362b883e90092112c1f6816d04de013403185a680f30f7c58d87b480c709bc66c404d946e148c016404984de016c026804f0092191c02a85a5089605b4016405b8792148c04280a5009628da02ac3c90ed21694236864718e22cec1e0405184de09c40188341038212ca01dc27100b231cc5ac402f8b260f24225824116ad00b61eb8650805317dc3b0401f87ae0ad400f800115722ab44e08abb144207f41b48816803f064c0cb401b805a006c1978e3d04aa15c408a85931a5211ac12583d104e2137200dc56f003604542c985490b6e3aa2006c00d00a200ec27d85e906ae133400f8c750d5211c41f08370803f007c0cc884e803f014401d800d015a17a42b780c30982391c131862501fa38d2006c01f00a200a42da805d00760034017856f0986391c0314029801a00bc00f80510a3216342b78ce70052153c26185ad08e20f2460c842e80530b640068ce700760144280802f015a17a41ab858d0ade19c40618b5b1cce315c5b9847107920c2415a8054801b14041ab803b015a17a403d805b0076007c1ab8051005e0d7402e85e9015a01ec261808100f2003401440818a3200ec2a785e90ed501ee28c83570ce214c403d8e5880bb12bc186402f80a2140400a8e42803f00ec27d8357068e00bc00f8519085a12bc26881d118ea0f642f48671015a0844670807b0f45014601d80ad09f614641ab8051085a0d1c34b802f003e12bc1c084d100fe0742028c03b015a014403e807f0db90146376803b0bd20d5c028805d099a02243c540518a0200ec2f4835701021fa44518051038606fc42b80898ce21d92040c03b0bd20d5c040805d83520e0402e867118c102062b7803b09f617a41b180ad015e0d5c2a083fb0b1a0c9419084c1063a391c6cd8d0901fe050c1dd80811372054c1c783b30cc62e5c5ed8a251542286452140818f4a1f8c3e1826b0fc9014605680510189017628c858d0ade06a41c08d0718c2118411640518bd214641ab858d0ade19c42a585af09be10240288381017213042e08e470ab5016e32d884e8077027401d82d91b0a334461482ec807700ec01ec6ed0f4500ee01d850119a20a0402e403b8dee332a01bc27901ae21d2015c75d100100a62b78e470b1a1a14018856b035638dc154841b19e5003616c884e800b1b6c008803d001a129c0148b250b0e00142cf802b006e24443b08cd50cd618cc46f89690afe09a411a4037800a07a401b8587164a00a4253800d007a0044002859f00560fec130876104d215fc1fd81050076079414186350c6e3a0c3518e09129900ee353894b152e03b47438a78806f161c5928029001a00f400880050b3e0354015c3fb04c2226442e874d020a07a41fd8def07122a5a002c501002200341948011001a129c01483fb0b0e00dc6458e87023a02043fb802b003600b42b980910c7607d41a48004806f00a41fd803d002209842538587006e1d3402d8d7b1b060364651850f007626da02dc74d00520fec01e801104c2129c2c380b501262a1c01dc10510b900de00880371b06038a01bc02907f600f40088261094e161c05a83fb04c21d8432981c5150e041409140118106004401b85eb01ea) (ReplayFast.packedGroup 6 0x5462b8281037e001c2b7801910aa007624a801d19d100862b78c3f08da196426784c507ee38ec67440198886167436586d10da6171c34780190052228200cc62f006e09a432a40078dba005c00c8015000e009c2c4856f08d238b43ff82a30072089467a85ab05d9006600b8d57000f1b742c58017000e00842c6858905c205343768655107631fc43a8019113e1bac01882c110ee1d6443c4031905620a41a780be803300c415f826905960efc69b884a800f162441d80170dba1bb40034017802e0b6c00c403d82aa0d7a00bc457002e203a01cc8b902d1005e00b8019807a126200bc045007a115c01c8043008e028c00b8071010e006402681d5040e21bc29385990d961b4432e85c700960afc087404d8f6203442cd86cb0cba19f402582bf11fa216c493404b91322304450889f06da22aa00bc03908ae0814237846d0096059402682e5002e0b3c198835f0f02242c15f88aa809b16945bd8ce0809700e4102846f16e6360c00b40478d56165438d4045807a00e42ca8cdb008a011c67a84830d01011e16d8da2808b00e466d8489008a22d467a807d100d01162348cdb05b60bb437787d4807f361416c86d905da1f5418985ba807b07bc2ca82af0a1900e622b83de806b334429080350022078401e8885007100f6668803503c20044013856f1a7e09642908471192201fc5bd4035807a148461f85010ca2148401e8c3f09f6140402282d1001a02f406885970d9200d431982b90ab22d3437c403d807e009c2b78d3f08e2096466885210a9e140429d80450d3e16a401e403f99a2003412c8521110a153c280853b04ee1a7c01cce2b04222de451c403599a213ec0068595008a0b4401380bd0e9e166c3648633006a1b2c33e82db0ade0964290854f0b521a3401c8097007b00fc648403984b2165402285210a9e009c00680b3002a073401c88710f4a04e47364035806a21dc40282b310c500e616d8cd1050e1a32006c3d9001900d601c88be801b140401e8027001a00d4245884e806b1634013800d09f60084219856f05ba343c6db854b0312063427a8d4d0096376c01a8047064605941e5404b8bc2129a01ec021004e003422a40358096376a010c519187e1b7200ecb5b18ae0f4a00dc01d0042072c00e803500361ba4289401b803a006c365862f002a06fc010803d04f20afc06b88f6807b007400d86cb057e0084336855504ea0f6c47b40358042007400d86cb0cda0afc21a87a908160ef46e58760804300d436e801d057e00d401e802108d6119447e84fb0bda0b34205862b0f9500f600d86cb0cfa1bf438687110e1e1c2c3728a15059211cc6798704804312b403a81cd037e007400d86cb0c5e14a4256856f0b221dfc010856a806b12b40198074804315a413386f507ed0076010801c80471bb436e4021855e006c36885c71b0a149c4508547048e066200ec023007a12b400e807500361b442e38595058e00d444c804d00421e8a026c825104203043fd4021839a1b643bf8529004100d616387a3075e208a00ec035003a22642ca843300361b4c347804d19e61bb4239874d16a61e92026c03d006b13ec450801d1132164401a88a7114a21cc16182bd01e22a644434035913221ec00d86d30d1e1b442e3863c8053226431e86ea804713ec450401d9aae009c450801b0da2171c00e8dfb0a4e151c1238db708e6227c365867d00460bb43d14023875e0bb43c3888b0f1a372200ec2d90f460ebc427401b803a008c00d84d88047167401188130902167421880c700c1008e04d84430b3900262d284ad09a216242b78009004616c42d78d8505ca00d41f783e508ca00a459b8294806b010459f8c2f0051008e2c485a5095a002400a814709fa008c0268041006901362d284ad09a213f41f78035806a145a011c4ad0b4a13442b78023146e136c1f2897e8013162425685a51102010423384fd0ade013400482e50b66332436e822f04ae04a401f404d8b1212b42d288810082051c01ac58910d200d417284e50b6101062b7829e801316240a382e108b621440048aa7157a1b745188ad70f9201040b8821300e500d631184a68047008c01a804c804714842ae85a70ace008c2b18569000a088c1f4804f06f63234117404f967e25fc139404d8ac615742b4850b191a0dca01ac521111e159c01184fd006a0b6410a8cf304e209bc3bf82890ec203f40158485030d00d623085210ad2157401a804d0a7a13f4447822b04ae0ac436b404d911e159c2b185b109f216bc23082db074e10fa024c5110bed01161ec80568087333c251403f991a1ac4108403b83ee00060f285a1000100c61658626805f0b641558066805b11a4016817b02f900b61e6846905360f8c0a48166803b03442ce401984b2147436640118036006422580111955006600e8837005a006401280f700bd00b600d88f1056234b41778257001e220c285401d8c0a020a00dc01b037e007c017802d0b260f242b88cf9165e0074027804b1aa231c475b85a50062143412c82110aa100c621884a50f721e0c38e401d879215c400f8593180e006e00f802f1a72007401683c90ae2325400d801f005e00c4117822b007620dc02187071d6d00ee12c850c806300741e48571062a084200ec01f005e142200dc01b0a3a007c017850c80370074022803f00360124026802d19f2))) (q (ReplayFast.packedGroup 4 0xccc37181d50d55003e2318017000e31d400d82570012167436580030f520044238866d0a42004c1238bab061e0ab4293838100de003a008c003002e001c63a847106c6002c00c801b001200340a3852100260b9416d82130b2a114408f8a31154e279c5488abd00a602c42ee80768007005c2b780190036001c01a80090a42004c0e782e5048e003404b86050022051c068859d0da2171c21b87af097a000c43484c31d51002600b8007006a006c29080090b2a34c2004c017002a1bb4003825718ea00d42a980090205006e2ca800b078500660058498801b005c00380350b12040a005c017000e00d4006801b0015003600b8007001a0b6463a801f1d7e11c4015806b004a00a2006c017000e00d42ca800d0036142a006c2d91d7e005c00385210056223c26682a0800f005c011800680172224245400780321bc40068017002a001c2b7800b08ca1b743ff802d165e0082005c00d003a028c055800a803b005c0068027002a001c2b7801d0fb2125436e84690dfd0076006801d090233d436e401d802e12b400c8015000e15bc00e4019802e0034013875d1b0a026c00d853e801b1b7400b801518ae0064679800d00b200fc014c017002a1654651871b0442059200cc017002a130c00c401d98ae007200cc017002a00cc2ca82b1002e) (q (ReplayFast.packedGroup 3 0x23446c400b89a600ea004c5010b020b640c1400789b2148404140039c8623c400b800700060ebc5d94003801a002c00b80070032006c00481cd039e000c21880d11992095c16d86ab025201b43f540038006005c2b780190036001c01a80090a42004c172800d00161674365866d001e228421b82bf0dda16f401e890d061e1e02007c01b0032005c00385210012004c172800f0022039c02487608023005c00786ed0b3a1b4c34786d10b8e1b2c3368003001a14cc31e8e6d0976242415f88a4801f000c00b80190036001c004852100260b940068147001e21a42618040801f004400d801905b6002c003800f0af2) (ReplayFast.packedGroup 2 0x300021ad2001c6db00050006478800309a6001c2b68005094e002405b8e2d005e07dc0008226801300240038c3f17650026001808309a62ecc0048e6d01061bb400184a7000a1d840058003000a10c4041850103d2160442e88df11b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21571 : (runProg 6 (evenMask 217) (s21571,get4 s21571 0) p21571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h3 h28 h30 h36 h64 h68 h76 h80 h84 h87 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s21571 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z982,Z6892,Z982,Z982⟩,Z2198,Z3446⟩,⟨⟨Z290,(R (R (R Z5336 u90 90) u93 93) u117 117),Z290,Z290⟩,⟨(R Z1364 u28 28),(R Z7198 u80 80),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u127 Z2433 127),Z3738⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z5527 u36 36) u93 93) u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1695 65),(R Z7696 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2703 116),(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u7 Z723 7),Z5772,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1972 u104 104),(R u127 (R u121 Z3045 121) 127),(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5195 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R (R Z6936 u28 28) u80 80),Z1114,Z1114⟩,Z2233,Z3519⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5360 u36 36) u90 90) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1389,(R Z7301 u80 80),Z1389,Z1389⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),Z3786⟩,⟨⟨Z545,(R (R Z5563 u93 93) u109 109),Z545,Z545⟩,Z1755,(R u126 Z2816 126),(R Z4524 u109 109)⟩,⟨⟨Z783,(R (R Z6743 u68 68) u104 104),Z783,Z783⟩,(R u71 Z2016 71),(R u116 Z3117 116),(R (R Z4938 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5226 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1146 7),Z7061,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2255,Z3620⟩,⟨⟨(R u7 Z344 7),(R (R Z5391 u90 90) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z7465 u80 80),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R u116 Z2589 116),Z3835⟩,⟨⟨Z625,(R (R Z5658 u36 36) u100 100),Z625,Z625⟩,Z1805,Z2878,(R (R Z4768 u76 76) u90 90)⟩,⟨⟨Z866,(R (R (R Z6783 u28 28) u68 68) u80 80),Z866,Z866⟩,(R u57 Z2091 57),Z3322,(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5317 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1230 u84 84) u87 87),Z7096,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,(R (R Z2318 u46 46) u61 61),Z3690⟩,⟨⟨(R u65 Z430 65),(R (R Z5448 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1606,(R Z7578 u28 28),Z1606,Z1606⟩,(R u116 Z2644 116),(R Z4060 u90 90)⟩,⟨⟨Z687,(R (R (R Z5682 u36 36) u100 100) u109 109),Z687,Z687⟩,(R (R Z1923 u109 109) u117 117),(R u121 Z2956 121),(R (R (R (R Z4814 u36 36) u76 76) u93 93) u100 100)⟩,⟨⟨Z922,(R Z6832 u68 68),Z922,Z922⟩,Z2164,Z3380,(R (R (R Z4994 u36 36) u100 100) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z5103 u36 36) u84 84) u93 93) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1046,(R Z6896 u104 104),Z1046,Z1046⟩,Z2212,Z3472⟩,⟨⟨Z294,(R Z5342 u90 90),Z294,Z294⟩,⟨Z1370,Z7216,Z1370,Z1370⟩,(R u127 Z2446 127),Z3757⟩,⟨⟨(R Z514 u3 3),(R Z5532 u93 93),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u65 Z1703 65),(R (R Z7754 u28 28) u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R (R Z4376 u36 36) u93 93) u100 100)⟩,⟨⟨(R u71 Z746 71),Z6030,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1976 u104 104),(R u127 (R u121 Z3055 121) 127),(R Z4887 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5199 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1123 u94 94),(R Z6961 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2238,Z3547⟩,⟨⟨(R u71 Z327 71),(R (R Z5365 u90 90) u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1393,(R Z7398 u80 80),Z1393,Z1393⟩,(R u57 Z2512 57),Z3803⟩,⟨⟨Z551,(R Z5574 u93 93),Z551,Z551⟩,(R Z1759 u100 100),Z2826,(R (R Z4735 u76 76) u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z6750 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2022 71),(R u127 Z3255 127),(R Z4942 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5230 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1191,(R Z7069 u80 80),Z1191,Z1191⟩,Z2269,Z3642⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z7491 u28 28),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R u116 Z2598 116),Z3858⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5666 u36 36) u100 100),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,(R Z1815 u100 100),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4784 u76 76) u90 90)⟩,⟨⟨Z882,(R (R Z6789 u68 68) u80 80),Z882,Z882⟩,(R u121 Z2112 121),Z3337,(R Z4970 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5321 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1239 57),(R Z7102 u104 104),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2390 126),Z3696⟩,⟨⟨Z452,Z5476,Z452,Z452⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7589 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u116 Z2648 116),Z4116⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5688 u36 36) u100 100),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,Z1931,(R u121 Z2963 121),(R Z4829 u76 76)⟩,⟨⟨(R Z938 u3 3),(R (R Z6847 u28 28) u68 68),(R Z938 u3 3),(R Z938 u3 3)⟩,Z2173,Z3386,(R (R Z5000 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5131 u36 36) u84 84) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z6918,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,Z2222,Z3500⟩,⟨⟨Z298,(R (R (R Z5352 u36 36) u90 90) u100 100),Z298,Z298⟩,⟨Z1375,(R Z7253 u28 28),Z1375,Z1375⟩,Z2463,Z3763⟩,⟨⟨(R Z519 u3 3),(R Z5544 u93 93),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1729,(R Z7845 u104 104),Z1729,Z1729⟩,Z2738,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z768,(R (R Z6716 u68 68) u80 80),Z768,Z768⟩,(R u7 Z1986 7),(R u121 Z3059 121),(R (R (R Z4909 u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5203 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1128 u94 94),(R Z6997 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2242,Z3568⟩,⟨⟨(R u7 Z335 7),(R Z5373 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z7412 u80 80),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u121 Z2542 121),Z3821⟩,⟨⟨Z559,(R (R Z5591 u36 36) u100 100),Z559,Z559⟩,Z1763,Z2848,(R Z4745 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z6756 u68 68),(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z2052 u36 36),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5237,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1205,(R (R Z7077 u80 80) u104 104),Z1205,Z1205⟩,(R Z2289 u100 100),Z3649⟩,⟨⟨(R u1 Z398 1),(R Z5424 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,Z7515,Z1553,Z1553⟩,Z2611,Z3862⟩,⟨⟨Z654,(R (R Z5670 u36 36) u100 100),Z654,Z654⟩,Z1893,(R u57 Z2945 57),(R (R Z4792 u76 76) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z6801 u68 68) u104 104),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u121 Z2125 121),Z3353,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z5328 u36 36) u90 90) u93 93) u100 100),Z247,Z247⟩,⟨(R u121 Z1277 121),(R Z7133 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2396 u109 109),Z3716⟩,⟨⟨Z461,(R (R (R Z5509 u36 36) u93 93) u100 100),Z461,Z461⟩,⟨Z1659,(R Z7593 u28 28),Z1659,Z1659⟩,Z2656,(R Z4192 u90 90)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5694 u36 36) u100 100) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1950 u46 46) u54 54),(R u126 (R u121 Z2997 121) 126),(R (R (R Z4840 u36 36) u76 76) u100 100)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z6884,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,Z2183,Z3422,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1103,Z6926,Z1103,Z1103⟩,Z2226,Z3506⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5356 u36 36) u90 90) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1381,(R Z7293 u80 80),Z1381,Z1381⟩,(R (R Z2480 u46 46) u64 64),Z3780⟩,⟨⟨(R Z540 u76 76),(R (R Z5551 u93 93) u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,(R Z1738 u36 36),(R u126 Z2809 126),(R (R Z4487 u36 36) u100 100)⟩,⟨⟨Z777,(R Z6734 u68 68),Z777,Z777⟩,(R u7 Z1993 7),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4927⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5216,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1139 7),Z7049,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2248,Z3579⟩,⟨⟨(R u7 Z340 7),(R (R Z5378 u90 90) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1458,(R (R Z7445 u28 28) u80 80),Z1458,Z1458⟩,Z2560,Z3827⟩,⟨⟨Z609,(R (R Z5596 u36 36) u100 100),Z609,Z609⟩,(R (R Z1787 u3 3) u36 36),(R u127 Z2856 127),(R Z4749 u76 76)⟩,⟨⟨(R u65 Z854 65),(R (R Z6764 u68 68) u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2056 u36 36),Z3317,(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z5292,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1223,Z7087,Z1223,Z1223⟩,(R (R Z2293 u76 76) u100 100),Z3665⟩,⟨⟨(R u65 Z422 65),(R (R Z5443 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u127 Z1586 127),Z7542,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R Z2635 u52 52),Z3875⟩,⟨⟨(R u30 Z664 30),(R (R (R Z5676 u36 36) u100 100) u117 117),(R u30 Z664 30),(R u30 Z664 30)⟩,(R Z1919 u109 109),(R u121 Z2949 121),(R (R Z4796 u76 76) u90 90)⟩,⟨⟨(R Z915 u90 90),(R Z6811 u68 68),(R Z915 u90 90),(R Z915 u90 90)⟩,(R (R Z2157 u46 46) u58 58),Z3372,Z4985⟩⟩,⟨⟨⟨Z284,(R (R (R Z5332 u90 90) u93 93) u109 109),Z284,Z284⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z7163 u104 104),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2412,Z3729⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5523 u36 36) u93 93) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1675 1),(R Z7623 u104 104),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2665,(R (R (R Z4266 u36 36) u90 90) u100 100)⟩,⟨⟨(R u7 Z716 7),(R Z5717 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1960,(R u57 Z3022 57),(R (R (R (R Z4845 u36 36) u76 76) u100 100) u117 117)⟩,⟨⟨(R Z969 u87 87),Z6888,(R Z969 u87 87),(R Z969 u87 87)⟩,Z2188,Z3428,Z5040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5076 u36 36) u84 84) u90 90) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z6893,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,Z2200,Z3469⟩,⟨⟨Z291,(R (R Z5337 u90 90) u93 93),Z291,Z291⟩,⟨(R Z1365 u28 28),Z7202,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u127 Z2435 127),Z3750⟩,⟨⟨Z493,(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),Z493,Z493⟩,⟨(R u65 Z1698 65),(R Z7742 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 (R Z2713 u100 100) 116),(R Z4308 u90 90)⟩,⟨⟨(R u7 Z725 7),Z5809,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1973 u104 104),(R u121 Z3046 121),(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z5196 u36 36) u90 90) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1115,(R Z6939 u80 80),Z1115,Z1115⟩,Z2234,Z3524⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5361 u36 36) u90 90) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1390,(R (R Z7302 u80 80) u104 104),Z1390,Z1390⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),Z3789⟩,⟨⟨Z547,(R Z5566 u93 93),Z547,Z547⟩,Z1756,(R u126 Z2818 126),Z4548⟩,⟨⟨Z811,(R Z6744 u68 68),Z811,Z811⟩,(R u71 Z2018 71),(R Z3120 u128 128),(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5227 u93 93) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1148 7),Z7062,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2258,Z3633⟩,⟨⟨(R u71 Z363 71),(R (R Z5394 u90 90) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z7475 u80 80),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R u116 Z2590 116),Z3837⟩,⟨⟨(R Z646 u93 93),(R (R Z5663 u36 36) u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,Z1808,Z2888,(R (R (R Z4772 u36 36) u76 76) u100 100)⟩,⟨⟨Z875,(R (R Z6785 u68 68) u80 80),Z875,Z875⟩,(R u57 Z2093 57),Z3326,(R (R (R Z4967 u36 36) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5318 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z7097 u28 28),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,(R (R Z2320 u46 46) u61 61),Z3691⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5450 u36 36) u100 100) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1614,Z7581,Z1614,Z1614⟩,(R u116 Z2645 116),Z4064⟩,⟨⟨Z696,(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),Z696,Z696⟩,Z1924,(R u121 Z2957 121),(R (R Z4816 u76 76) u93 93)⟩,⟨⟨Z924,(R Z6835 u68 68),Z924,Z924⟩,Z2166,Z3382,(R (R Z4997 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5118 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1049,Z6897,Z1049,Z1049⟩,Z2217,Z3475⟩,⟨⟨Z295,(R (R Z5344 u90 90) u109 109),Z295,Z295⟩,⟨Z1372,(R Z7217 u28 28),Z1372,Z1372⟩,(R Z2449 u109 109),Z3759⟩,⟨⟨(R Z515 u3 3),(R Z5536 u93 93),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u65 Z1704 65),Z7812,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z4380 u93 93)⟩,⟨⟨(R u71 Z748 71),(R Z6410 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1977,(R u127 (R u121 Z3056 121) 127),(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5200 u90 90) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1124 u94 94),(R Z6993 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2239,Z3548⟩,⟨⟨(R u71 Z331 71),(R Z5367 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1427,(R Z7400 u80 80),Z1427,Z1427⟩,(R u57 Z2518 57),Z3805⟩,⟨⟨Z553,(R (R Z5587 u36 36) u100 100),Z553,Z553⟩,(R Z1760 u100 100),Z2832,(R Z4736 u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z6751 u68 68),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2023 71),(R u127 Z3256 127),(R Z4943 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5231 u93 93) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1195,(R (R Z7072 u28 28) u80 80),Z1195,Z1195⟩,Z2271,Z3644⟩,⟨⟨(R u1 Z392 1),(R Z5420 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z7494,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R u116 Z2599 116),Z3859⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5667 u36 36) u100 100),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,(R Z1816 u100 100),(R u116 Z2911 116),(R (R (R Z4785 u76 76) u90 90) u93 93)⟩,⟨⟨Z887,(R Z6795 u68 68),Z887,Z887⟩,(R u121 Z2117 121),Z3339,(R (R Z4971 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5322 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1242 57),Z7103,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2391 126),Z3707⟩,⟨⟨Z453,Z5479,Z453,Z453⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z7590 u28 28),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R u116 Z2649 116),(R Z4131 u84 84)⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5689 u36 36) u100 100) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1937,(R (R u121 Z2964 121) u125 125),(R Z4836 u76 76)⟩,⟨⟨(R Z940 u3 3),(R Z6859 u68 68),(R Z940 u3 3),(R Z940 u3 3)⟩,Z2175,Z3388,Z5012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z5134 u36 36) u84 84) u100 100) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1076,Z6919,Z1076,Z1076⟩,Z2223,Z3501⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5353 u36 36) u90 90) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1376,Z7268,Z1376,Z1376⟩,Z2472,Z3775⟩,⟨⟨Z531,(R Z5546 u93 93),Z531,Z531⟩,Z1730,(R (R Z2740 u54 54) u61 61),(R (R Z4423 u36 36) u100 100)⟩,⟨⟨Z770,(R Z6731 u68 68),Z770,Z770⟩,(R u7 Z1987 7),(R u121 Z3060 121),(R Z4915 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z5205 u90 90),Z35,Z35⟩,⟨(R u7 Z1132 7),(R Z7038 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2243,Z3572⟩,⟨⟨(R u7 Z336 7),(R Z5375 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z7413 u28 28) u80 80),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u121 Z2547 121),Z3823⟩,⟨⟨Z561,(R (R Z5592 u36 36) u100 100),Z561,Z561⟩,(R Z1764 u100 100),(R Z2849 u63 63),(R Z4746 u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z6758 u68 68),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2053 u36 36),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z4947 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5248 u36 36) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1206,(R Z7078 u80 80),Z1206,Z1206⟩,(R (R Z2290 u76 76) u100 100),Z3651⟩,⟨⟨(R u65 Z415 65),(R Z5426 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1558,Z7518,Z1558,Z1558⟩,Z2613,Z3863⟩,⟨⟨Z657,(R (R (R Z5672 u36 36) u100 100) u109 109),Z657,Z657⟩,Z1894,(R u57 Z2946 57),(R (R Z4793 u76 76) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6802 u68 68),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R Z2131 u109 109),Z3355,(R Z4976 u93 93)⟩⟩,⟨⟨⟨Z268,(R (R Z5329 u90 90) u93 93),Z268,Z268⟩,⟨(R (R Z1282 u90 90) u93 93),Z7146,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2401,Z3722⟩,⟨⟨Z473,(R Z5511 u93 93),Z473,Z473⟩,⟨(R u1 Z1663 1),(R Z7594 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2657,(R Z4200 u93 93)⟩,⟨⟨(R u7 Z710 7),(R (R Z5696 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1955,Z3018,(R (R (R Z4842 u36 36) u76 76) u100 100)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z6885,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,Z2185,Z3424,(R Z5017 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5172 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,(R Z6927 u104 104),Z1105,Z1105⟩,Z2228,Z3509⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R (R Z5357 u36 36) u90 90) u100 100),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1384,(R Z7294 u80 80),Z1384,Z1384⟩,(R (R Z2501 u104 104) u128 128),Z3782⟩,⟨⟨(R Z541 u76 76),(R Z5553 u93 93),(R Z541 u76 76),(R Z541 u76 76)⟩,Z1743,(R u126 Z2812 126),(R (R Z4488 u36 36) u100 100)⟩,⟨⟨Z779,(R Z6735 u68 68),Z779,Z779⟩,(R u7 Z1995 7),(R (R (R Z3094 u28 28) u58 58) u64 64),Z4931⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5223 u36 36) u93 93) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1141 7),Z7054,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2249,Z3608⟩,⟨⟨(R u7 Z341 7),(R Z5379 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1461,(R (R Z7447 u28 28) u80 80),Z1461,Z1461⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3829⟩,⟨⟨Z615,Z5636,Z615,Z615⟩,(R (R Z1788 u3 3) u36 36),(R u127 Z2859 127),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R u65 Z856 65),(R (R Z6779 u68 68) u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2083,Z3318,(R (R Z4954 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R (R Z5313 u90 90) u93 93),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z1224,Z7088,Z1224,Z1224⟩,(R (R Z2294 u76 76) u100 100),Z3671⟩,⟨⟨(R u65 Z424 65),(R (R Z5444 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u127 Z1589 127),(R Z7568 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u116 Z2640 116),Z3881⟩,⟨⟨(R u30 Z666 30),(R (R Z5678 u36 36) u100 100),(R u30 Z666 30),(R u30 Z666 30)⟩,(R Z1920 u117 117),(R u121 Z2951 121),(R (R Z4797 u76 76) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6814 u68 68),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R Z2159 u46 46) u58 58),Z3373,Z4989⟩⟩,⟨⟨⟨Z287,(R (R Z5333 u90 90) u93 93),Z287,Z287⟩,⟨Z1341,(R Z7188 u80 80),Z1341,Z1341⟩,(R Z2425 u63 63),Z3733⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1689 65),(R Z7633 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2693 116),(R (R (R Z4268 u36 36) u90 90) u100 100)⟩,⟨⟨(R u7 Z719 7),(R Z5727 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1968,(R u57 Z3032 57),(R (R (R Z4846 u36 36) u76 76) u100 100)⟩,⟨⟨Z971,Z6889,Z971,Z971⟩,Z2189,Z3430,(R (R Z5057 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5079 u84 84) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,Z6894,Z1023,Z1023⟩,Z2206,Z3470⟩,⟨⟨Z292,(R (R (R Z5340 u36 36) u90 90) u100 100),Z292,Z292⟩,⟨Z1368,Z7204,Z1368,Z1368⟩,(R u127 Z2437 127),Z3754⟩,⟨⟨Z503,(R (R (R Z5529 u36 36) u93 93) u100 100),Z503,Z503⟩,⟨(R u65 Z1700 65),(R (R Z7743 u28 28) u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 (R Z2714 u84 84) 116),(R Z4372 u93 93)⟩,⟨⟨(R u71 Z742 71),(R Z5818 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1974 u104 104),(R u121 Z3047 121),(R Z4865 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5197 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1118,(R Z6940 u80 80),Z1118,Z1118⟩,Z2236,Z3525⟩,⟨⟨(R u71 Z324 71),(R Z5363 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1391,(R Z7322 u28 28),Z1391,Z1391⟩,Z2507,Z3792⟩,⟨⟨Z548,(R Z5570 u93 93),Z548,Z548⟩,Z1757,(R Z2821 u117 117),Z4584⟩,⟨⟨(R u1 Z814 1),(R Z6747 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2019 71),(R u126 Z3207 126),(R (R (R Z4940 u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5228 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),(R Z7063 u104 104),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2261,Z3635⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u104 104),(R Z5397 u90 90),(R (R (R Z386 u68 68) u80 80) u104 104),(R (R (R Z386 u68 68) u80 80) u104 104)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z7476 u80 80),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2593,Z3840⟩,⟨⟨(R Z647 u109 109),(R (R (R Z5664 u36 36) u100 100) u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,(R Z1813 u100 100),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4774 u76 76)⟩,⟨⟨Z877,(R (R Z6787 u68 68) u80 80),Z877,Z877⟩,(R u57 Z2095 57),Z3328,(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5319 u90 90) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1233 u84 84) u87 87),Z7099,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,(R u126 Z2386 126),Z3692⟩,⟨⟨Z436,(R (R Z5452 u36 36) u100 100),Z436,Z436⟩,⟨Z1637,Z7584,Z1637,Z1637⟩,(R u116 Z2646 116),(R Z4068 u93 93)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z5685 u36 36) u100 100) u109 109),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z1925,(R u121 Z2961 121),(R (R Z4819 u76 76) u93 93)⟩,⟨⟨Z926,(R (R Z6842 u28 28) u68 68),Z926,Z926⟩,Z2167,Z3384,(R (R (R Z4998 u36 36) u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5119 u84 84) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z6898,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,Z2219,Z3489⟩,⟨⟨Z296,(R Z5346 u90 90),Z296,Z296⟩,⟨Z1373,Z7223,Z1373,Z1373⟩,Z2454,Z3760⟩,⟨⟨(R Z517 u3 3),(R Z5539 u93 93),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1706,(R Z7823 u104 104),Z1706,Z1706⟩,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z4388 u93 93)⟩,⟨⟨(R u71 Z749 71),(R Z6713 u68 68),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1981 7),(R u127 (R u121 Z3057 121) 127),(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5201 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1126 u94 94),(R Z6995 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2240,Z3550⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5368 u90 90),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z7401 u28 28) u80 80),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u121 Z2535 121),Z3806⟩,⟨⟨Z555,(R (R Z5588 u36 36) u100 100),Z555,Z555⟩,(R Z1761 u100 100),Z2838,(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z6753 u68 68),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2038,(R u127 Z3257 127),(R (R Z4944 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5232 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1200,(R Z7075 u80 80),Z1200,Z1200⟩,Z2274,Z3645⟩,⟨⟨(R u1 Z395 1),(R Z5421 u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z7497,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R u116 Z2602 116),Z3860⟩,⟨⟨Z652,(R (R (R Z5668 u36 36) u100 100) u117 117),Z652,Z652⟩,Z1817,(R u116 Z2917 116),(R (R (R (R Z4787 u36 36) u76 76) u90 90) u100 100)⟩,⟨⟨Z897,(R (R Z6796 u28 28) u68 68),Z897,Z897⟩,(R u121 Z2119 121),Z3351,(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5324 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),Z7104,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2393 126),Z3708⟩,⟨⟨Z456,Z5494,Z456,Z456⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z7591 u28 28),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,Z2651,(R Z4172 u84 84)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5691 u36 36) u100 100),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,(R (R Z1948 u46 46) u54 54),(R u126 (R u121 Z2992 121) 126),(R (R (R Z4838 u36 36) u76 76) u100 100)⟩,⟨⟨(R Z943 u3 3),(R Z6870 u68 68),(R Z943 u3 3),(R Z943 u3 3)⟩,Z2177,Z3390,(R Z5013 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R (R Z5136 u36 36) u84 84) u100 100),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1077,(R Z6922 u28 28),Z1077,Z1077⟩,Z2224,Z3503⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5354 u36 36) u90 90) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1378,Z7279,Z1378,Z1378⟩,(R (R Z2475 u46 46) u64 64),Z3776⟩,⟨⟨Z535,(R (R Z5547 u93 93) u117 117),Z535,Z535⟩,(R Z1734 u36 36),(R (R Z2741 u54 54) u61 61),(R (R Z4472 u36 36) u100 100)⟩,⟨⟨Z771,(R Z6732 u68 68),Z771,Z771⟩,(R u7 Z1990 7),Z3071,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5208 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),Z7040,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2245,Z3574⟩,⟨⟨(R u7 Z338 7),(R Z5376 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z7418 u80 80) u104 104),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u121 Z2548 121),Z3824⟩,⟨⟨Z564,(R (R Z5593 u36 36) u100 100),Z564,Z564⟩,Z1765,(R Z2850 u63 63),(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R u65 Z851 65),(R (R Z6759 u68 68) u104 104),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2054,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z4948 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5254 u36 36) u100 100) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1207,Z7082,Z1207,Z1207⟩,(R Z2291 u76 76),Z3661⟩,⟨⟨(R u65 Z418 65),(R (R Z5427 u93 93) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1564,(R Z7523 u28 28),Z1564,Z1564⟩,Z2625,Z3866⟩,⟨⟨(R u30 Z658 30),(R (R Z5673 u36 36) u100 100),(R u30 Z658 30),(R u30 Z658 30)⟩,Z1895,(R u57 Z2947 57),(R (R Z4794 u76 76) u90 90)⟩,⟨⟨(R Z913 u84 84),(R Z6805 u68 68),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2136,Z3357,(R Z4977 u93 93)⟩⟩,⟨⟨⟨Z269,(R (R Z5330 u90 90) u93 93),Z269,Z269⟩,⟨(R u30 Z1294 30),(R Z7147 u104 104),(R u30 Z1294 30),(R u30 Z1294 30)⟩,Z2402,Z3725⟩,⟨⟨Z484,(R (R (R Z5521 u36 36) u93 93) u100 100),Z484,Z484⟩,⟨(R u1 Z1666 1),(R Z7596 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2658,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1957,(R u57 Z3020 57),(R (R (R Z4843 u36 36) u76 76) u100 100)⟩,⟨⟨(R Z967 u84 84),(R Z6886 u80 80),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2186,Z3425,Z5018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5193 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1106,(R Z6932 u80 80),Z1106,Z1106⟩,Z2230,Z3515⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5358 u36 36) u90 90) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1386,(R (R Z7297 u28 28) u80 80),Z1386,Z1386⟩,(R (R Z2503 u80 80) u128 128),Z3783⟩,⟨⟨(R Z543 u76 76),(R Z5554 u93 93),(R Z543 u76 76),(R Z543 u76 76)⟩,Z1744,(R u126 Z2813 126),(R (R (R Z4500 u36 36) u100 100) u117 117)⟩,⟨⟨Z780,(R Z6737 u68 68),Z780,Z780⟩,(R u7 Z1996 7),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4935⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5224 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1143 7),Z7055,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2252,Z3610⟩,⟨⟨(R u7 Z342 7),(R Z5383 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z7449 u28 28) u80 80),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3830⟩,⟨⟨Z620,(R (R Z5653 u36 36) u100 100),Z620,Z620⟩,(R (R Z1790 u3 3) u36 36),(R u127 Z2868 127),(R (R (R Z4752 u76 76) u84 84) u90 90)⟩,⟨⟨Z859,(R (R Z6780 u68 68) u80 80),Z859,Z859⟩,(R u57 Z2086 57),Z3319,Z4956⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R (R Z5315 u36 36) u90 90) u100 100),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z1228,(R Z7090 u104 104),Z1228,Z1228⟩,Z2310,Z3672⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5446 u36 36) u100 100) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u127 Z1598 127),Z7570,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u116 Z2642 116),(R Z3903 u84 84)⟩,⟨⟨(R u30 Z669 30),(R (R (R Z5680 u36 36) u100 100) u109 109),(R u30 Z669 30),(R u30 Z669 30)⟩,(R (R Z1921 u109 109) u117 117),(R u121 Z2953 121),(R (R (R Z4801 u36 36) u76 76) u100 100)⟩,⟨⟨Z917,(R (R Z6819 u28 28) u68 68),Z917,Z917⟩,(R (R Z2161 u46 46) u58 58),Z3375,(R (R Z4991 u36 36) u100 100)⟩⟩,⟨⟨⟨Z288,(R (R Z5334 u90 90) u93 93),Z288,Z288⟩,⟨Z1358,(R Z7191 u80 80),Z1358,Z1358⟩,(R Z2426 u63 63),Z3735⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5525 u36 36) u93 93) u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1692 65),(R Z7648 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2694 116),(R Z4272 u90 90)⟩,⟨⟨(R u7 Z720 7),(R (R Z5728 u109 109) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1969,(R u57 Z3033 57),(R (R (R Z4847 u36 36) u76 76) u100 100)⟩,⟨⟨Z973,Z6890,Z973,Z973⟩,Z2194,Z3441,(R (R Z5059 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5081 u84 84) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1044,Z6895,Z1044,Z1044⟩,Z2207,Z3471⟩,⟨⟨Z293,(R Z5341 u90 90),Z293,Z293⟩,⟨Z1369,Z7211,Z1369,Z1369⟩,(R u127 Z2444 127),Z3756⟩,⟨⟨Z506,(R (R (R Z5530 u36 36) u93 93) u100 100),Z506,Z506⟩,⟨(R u65 Z1701 65),(R Z7747 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R (R (R Z4374 u36 36) u93 93) u100 100)⟩,⟨⟨(R u71 Z745 71),(R (R Z5819 u109 109) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1975,(R u121 Z3048 121),(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5198 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1121,(R (R Z6941 u80 80) u104 104),Z1121,Z1121⟩,Z2237,Z3545⟩,⟨⟨(R u71 Z326 71),(R Z5364 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1392,(R Z7358 u28 28),Z1392,Z1392⟩,(R u57 Z2509 57),Z3801⟩,⟨⟨Z550,(R (R Z5573 u93 93) u117 117),Z550,Z550⟩,Z1758,Z2825,(R Z4734 u76 76)⟩,⟨⟨(R u1 Z817 1),(R (R Z6749 u68 68) u80 80),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2021 71),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z4941 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5229 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,(R Z7068 u80 80),Z1182,Z1182⟩,(R Z2264 u36 36),Z3641⟩,⟨⟨Z387,(R Z5401 u90 90),Z387,Z387⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z7479 u80 80) u104 104),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2596,Z3854⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5665 u36 36) u100 100),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,(R Z1814 u100 100),(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4778 u76 76)⟩,⟨⟨Z879,(R (R (R Z6788 u68 68) u80 80) u104 104),Z879,Z879⟩,(R u57 Z2099 57),Z3335,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5320 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,Z7101,Z1235,Z1235⟩,(R u126 Z2388 126),Z3694⟩,⟨⟨Z440,Z5475,Z440,Z440⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z7588 u28 28),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R u116 Z2647 116),(R (R Z4076 u36 36) u100 100)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5687 u36 36) u100 100),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,Z1928,(R u121 Z2962 121),(R (R (R Z4826 u36 36) u76 76) u100 100)⟩,⟨⟨Z935,(R (R Z6844 u28 28) u68 68),Z935,Z935⟩,Z2171,Z3385,(R (R Z4999 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z5130 u36 36) u84 84) u100 100) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z6900,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2220,Z3498⟩,⟨⟨Z297,(R Z5350 u90 90),Z297,Z297⟩,⟨Z1374,Z7244,Z1374,Z1374⟩,Z2459,Z3762⟩,⟨⟨(R Z518 u3 3),(R Z5542 u93 93),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1712,Z7837,Z1712,Z1712⟩,Z2735,(R (R Z4392 u93 93) u109 109)⟩,⟨⟨(R u71 Z751 71),(R Z6715 u68 68),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1984 7),(R u121 Z3058 121),(R (R Z4907 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5202 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1127 u94 94),(R (R Z6996 u28 28) u104 104),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2241,Z3564⟩,⟨⟨Z334,(R Z5370 u90 90),Z334,Z334⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7407 u80 80),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u121 Z2541 121),Z3818⟩,⟨⟨Z557,(R (R (R Z5590 u36 36) u100 100) u109 109),Z557,Z557⟩,(R Z1762 u100 100),(R Z2846 u63 63),(R (R (R Z4739 u36 36) u76 76) u100 100)⟩,⟨⟨(R u65 Z845 65),(R (R Z6754 u28 28) u68 68),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2044,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z4945 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5235 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1203,(R Z7076 u80 80),Z1203,Z1203⟩,Z2280,Z3647⟩,⟨⟨(R u1 Z396 1),(R (R Z5423 u93 93) u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z7512 u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2605,Z3861⟩,⟨⟨Z653,(R (R Z5669 u36 36) u100 100),Z653,Z653⟩,Z1879,(R (R Z2928 u104 104) u128 128),(R (R Z4790 u76 76) u90 90)⟩,⟨⟨Z909,(R Z6799 u68 68),Z909,Z909⟩,(R u121 Z2123 121),Z3352,(R Z4973 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5327 u90 90) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),Z7124,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2394 126),Z3713⟩,⟨⟨Z459,Z5501,Z459,Z459⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z7592 u28 28) u104 104),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,Z2655,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z705,(R (R Z5693 u36 36) u100 100),Z705,Z705⟩,(R (R Z1949 u46 46) u54 54),(R u126 (R u121 Z2996 121) 126),(R (R (R Z4839 u36 36) u76 76) u100 100)⟩,⟨⟨Z958,(R (R Z6874 u68 68) u104 104),Z958,Z958⟩,Z2180,Z3415,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5146 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u30 Z1078 30),Z6925,(R u30 Z1078 30),(R u30 Z1078 30)⟩,Z2225,Z3505⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z5355 u36 36) u90 90) u100 100) u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1379,(R Z7283 u104 104),Z1379,Z1379⟩,(R (R Z2477 u46 46) u64 64),Z3778⟩,⟨⟨Z538,(R Z5548 u93 93),Z538,Z538⟩,(R Z1735 u36 36),(R (R Z2744 u54 54) u61 61),(R (R Z4476 u36 36) u100 100)⟩,⟨⟨Z774,(R (R Z6733 u68 68) u80 80),Z774,Z774⟩,(R u7 Z1992 7),(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5210 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1137 7),(R Z7043 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2246,Z3577⟩,⟨⟨(R u7 Z339 7),(R Z5377 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u30 Z1455 30),(R Z7419 u80 80),(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R Z2556 u117 117),Z3825⟩,⟨⟨Z599,(R (R (R Z5594 u36 36) u100 100) u117 117),Z599,Z599⟩,Z1779,(R Z2851 u63 63),(R Z4748 u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z6760 u68 68),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2055 u36 36),(R u127 (R Z3263 u125 125) 127),(R Z4949 u90 90)⟩⟩,⟨⟨⟨Z155,(R (R Z5256 u36 36) u100 100),Z155,Z155⟩,⟨Z1222,Z7084,Z1222,Z1222⟩,(R (R Z2292 u76 76) u100 100),Z3663⟩,⟨⟨(R u65 Z421 65),(R Z5428 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1579 u63 63),(R Z7527 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2632,Z3868⟩,⟨⟨Z663,(R (R Z5674 u36 36) u100 100),Z663,Z663⟩,Z1897,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4795 u76 76) u90 90) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z6808 u28 28) u68 68),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2145,Z3359,(R (R Z4979 u36 36) u100 100)⟩⟩,⟨⟨⟨Z270,(R (R Z5331 u90 90) u93 93),Z270,Z270⟩,⟨(R u30 Z1305 30),(R Z7158 u104 104),(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2408,Z3727⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5522 u36 36) u93 93) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u1 Z1672 1),Z7606,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2659,(R Z4264 u90 90)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5703 u36 36) u100 100) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1959,(R u57 Z3021 57),(R (R (R Z4844 u36 36) u76 76) u100 100)⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z6887,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,Z2187,Z3427,(R Z5021 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5194 u90 90) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,(R Z6933 u80 80),Z1108,Z1108⟩,Z2232,Z3517⟩,⟨⟨(R u71 Z319 71),(R (R (R (R Z5359 u36 36) u90 90) u100 100) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1388,(R Z7300 u80 80),Z1388,Z1388⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),Z3784⟩,⟨⟨(R Z544 u76 76),(R (R Z5560 u93 93) u109 109),(R Z544 u76 76),(R Z544 u76 76)⟩,Z1746,(R u126 Z2815 126),(R (R Z4508 u36 36) u100 100)⟩,⟨⟨Z782,(R (R Z6738 u28 28) u68 68),Z782,Z782⟩,(R u7 Z1997 7),(R u116 Z3106 116),(R Z4937 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5225 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1145 7),(R Z7058 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2254,Z3613⟩,⟨⟨(R u7 Z343 7),(R Z5385 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z7464 u80 80),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3833⟩,⟨⟨Z623,(R (R (R Z5655 u36 36) u100 100) u109 109),Z623,Z623⟩,(R Z1791 u3 3),(R (R Z2874 u87 87) u117 117),(R (R Z4762 u76 76) u84 84)⟩,⟨⟨Z864,(R (R Z6782 u68 68) u80 80),Z864,Z864⟩,(R u57 Z2089 57),Z3321,Z4961⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),(R Z5316 u90 90),(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨(R (R Z1229 u84 84) u87 87),Z7091,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,(R (R Z2316 u46 46) u61 61),Z3689⟩,⟨⟨(R u65 Z428 65),(R (R Z5447 u36 36) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1600 u87 87) u93 93),Z7574,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,(R u116 Z2643 116),(R (R (R Z4004 u36 36) u76 76) u100 100)⟩,⟨⟨Z683,(R (R (R Z5681 u36 36) u100 100) u109 109),Z683,Z683⟩,(R (R Z1922 u109 109) u117 117),(R u121 Z2955 121),(R Z4803 u76 76)⟩,⟨⟨Z921,(R (R Z6829 u28 28) u68 68),Z921,Z921⟩,(R (R Z2162 u46 46) u58 58),Z3376,(R (R Z4992 u36 36) u100 100)⟩⟩,⟨⟨⟨Z289,(R (R Z5335 u90 90) u93 93),Z289,Z289⟩,⟨(R Z1363 u28 28),(R (R Z7192 u28 28) u80 80),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2427 u63 63),Z3737⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5526 u36 36) u93 93) u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1694 65),(R Z7691 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2697 116),(R (R Z4284 u90 90) u109 109)⟩,⟨⟨(R u7 Z722 7),Z5759,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1971 u104 104),(R u57 Z3034 57),(R Z4862 u76 76)⟩,⟨⟨Z976,(R Z6891 u28 28),Z976,Z976⟩,Z2196,Z3443,(R Z5066 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21571 ok21571)
