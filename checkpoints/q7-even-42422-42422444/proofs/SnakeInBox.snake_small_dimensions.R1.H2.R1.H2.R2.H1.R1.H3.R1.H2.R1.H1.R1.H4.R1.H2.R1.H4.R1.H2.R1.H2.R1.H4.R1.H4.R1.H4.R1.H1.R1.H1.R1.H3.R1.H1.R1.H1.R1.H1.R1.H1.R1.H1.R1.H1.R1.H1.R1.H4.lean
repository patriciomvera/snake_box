import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35563 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033491552) (lf 101166210678822) (lf 57349)) (node (lf 12148056227) (lf 9371846803936382615596) (lf 12148056227) (lf 12148056227)) (node (lf 12027628456416746422278) (lf 8855464081656258527296) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 140203907735727) (lf 8191029983444245594120) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 221195) (lf 131948911968280) (lf 122058139484240) (lf 221195)) (node (lf 130303739125901) (lf 8265042163909842763828) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713499443340) (lf 9371972922318135263308) (lf 112713499443340) (lf 112713499443340)) (node (lf 1121531563521802424) (lf 720652911562194956) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805715081) (lf 6641602571436743295004) (lf 10805715081) (lf 10805715081)) (node (lf 3959840787) (lf 954873077803057206) (lf 3959840787) (lf 3959840787)) (node (lf 136904298930377) (lf 1035953265735155812) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211559) (lf 7969732112650693017622) (lf 3211559) (lf 3211559))) (node (node (lf 87971467575436) (lf 123155772080156) (lf 87971467575436) (lf 87971467575436)) (node (lf 1581121) (lf 9371846811632964010042) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260036) (lf 1103475378200330276) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 954857684640038923) (lf 972878685319921696) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 1597573) (lf 1117018061242564708) (lf 101166478917674) (lf 1597573)) (node (lf 10847144907794593103878) (lf 123156845821996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852103) (lf 8265096218100487585864) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192107185) (lf 7453250292487068925960) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 112710479126669) (lf 954873077803057176) (lf 891817186803892286) (lf 112710479126669)) (node (lf 4228243499) (lf 8486457135990288580660) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 8412724220483030745172) (lf 13893198023) (lf 13893198023)) (node (lf 140204243271870) (lf 765688907835981836) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14295474323) (lf 7527082315773431414812) (lf 14295474323) (lf 14295474323)) (node (lf 30239992635415) (lf 14227767350) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 1144050653250650218) (lf 1826911) (lf 1826911)) (node (lf 3178821) (lf 882787995705966614) (lf 3178821) (lf 3178821))) (node (node (lf 10671579287) (lf 1035913683316555804) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 8412724206189379584058) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 1103512761730449446) (lf 131407143297191) (lf 131407143297191)) (node (lf 954862086109429812) (lf 891800692518862880) (lf 954862086109429812) (lf 954862086109429812)))) (node (node (node (lf 2483134469) (lf 1116978477548142616) (lf 101166881767472) (lf 2483134469)) (node (lf 101166882275492) (lf 1116987273641803820) (lf 101166882275492) (lf 101166882275492)) (node (lf 119310502125765) (lf 9150593976835685220424) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007219) (lf 7305793433487435923464) (lf 2007219) (lf 2007219))) (node (node (lf 647199) (lf 14227767320) (lf 891820485338775620) (lf 647199)) (node (lf 1450033) (lf 8486529193584326639668) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 9372062998708729348180) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 7231979437793722482700) (lf 3178765) (lf 3178765))) (node (node (lf 86871553228934) (lf 85769020948508) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911276715) (lf 1035951066443415606) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332689952801) (lf 1103500665089097736) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244369) (lf 765696604417376282) (lf 3244369) (lf 3244369))) (node (node (lf 87046201075363972919787536) (lf 9371756731943835041836) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 46734412161093) (lf 8412616123096857378880) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500738633) (lf 16443179088) (lf 66527500738633) (lf 66527500738633)) (node (lf 136347495350283) (lf 7969759141945038684196) (lf 136347495350283) (lf 136347495350283)))) (node (node (node (lf 581639) (lf 12080021528) (lf 972881985465417790) (lf 581639)) (node (lf 837764100167843978) (lf 8264979113515059462196) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893198019) (lf 8412670172889455689804) (lf 13893198019) (lf 13893198019)) (node (lf 8523800679) (lf 6051207673089068548108) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695919) (lf 1080987063388209176) (lf 972888577166475338) (lf 1695919)) (node (lf 12953460909) (lf 1008908577555300406) (lf 12953460909) (lf 12953460909)) (node (lf 1098997070630109380) (lf 16107044970) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3326231) (lf 909804097522712588) (lf 3326231) (lf 3326231))) (node (node (lf 10537361555) (lf 7822320292945868685340) (lf 10537361555) (lf 10537361555)) (node (lf 34638576148527) (lf 1144050653250650166) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181492323) (lf 1103472078725873686) (lf 7181492323) (lf 7181492323)) (node (lf 3309935) (lf 7010528447911373914144) (lf 3309935) (lf 3309935))) (node (node (lf 11208532131) (lf 7527136367765052981292) (lf 11208532131) (lf 11208532131)) (node (lf 125907840344261) (lf 9150539929242110165056) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906480301) (lf 134704670638160) (lf 15906480301) (lf 15906480301)) (node (lf 1008916276754251848) (lf 882795693897973796) (lf 1008916276754251848) (lf 1008916276754251848))))) (node (node (node (node (lf 548869) (lf 868363) (lf 855775195645329446) (lf 548869)) (node (lf 12148121765) (lf 8486421102795223040044) (lf 12148121765) (lf 12148121765)) (node (lf 127007083520195) (lf 9371981922920320254016) (lf 127007083520195) (lf 127007083520195)) (node (lf 1144046262788341934) (lf 7010483398720960593928) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1269899) (lf 900822184887795736) (lf 1071975470918910040) (lf 1269899)) (node (lf 130303739076749) (lf 9371846808334429126708) (lf 130303739076749) (lf 130303739076749)) (node (lf 129756131000460) (lf 9371981929517390020684) (lf 129756131000460) (lf 129756131000460)) (node (lf 1999084) (lf 7010501415318493364236) (lf 1999084) (lf 1999084))) (node (node (lf 1204243) (lf 7822194192156302082076) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 1035937872303685686) (lf 12550824099) (lf 12550824099)) (node (lf 136354006204616) (lf 1080989262411546724) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162411) (lf 828755799991205910) (lf 3162411) (lf 3162411))) (node (node (lf 4228128799) (lf 136349911810076) (lf 4228128799) (lf 4228128799)) (node (lf 35738289045536) (lf 8855355991966666555450) (lf 35738289045536) (lf 35738289045536)) (node (lf 1099008066820014244) (lf 134701180911652) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 1026915279751708683) (lf 7305766425083811184672) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 1597575) (lf 136348770959466) (lf 7305766430581369323562) (lf 1597575)) (node (lf 1035923583015338118) (lf 139649520484396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 8855392028460266979400) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175186096) (lf 882806691161735176) (lf 16175186096) (lf 16175186096))) (node (node (lf 112711552966797) (lf 1035937872303685656) (lf 909831585313407038) (lf 112711552966797)) (node (lf 7449600047) (lf 123157382692916) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 1026937270387376212) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 8781415867995595816972) (lf 3187075) (lf 3187075))) (node (node (lf 14295670941) (lf 8486313007608072929308) (lf 14295670941) (lf 14295670941)) (node (lf 531454995955236886) (lf 116555346772022) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 12913288357932668928030) (lf 1103466580228128776) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162439) (lf 8191246163922941165590) (lf 3162439) (lf 3162439))) (node (node (lf 14966579351) (lf 9150666010240467468316) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 8855464078357723643962) (lf 13356277955) (lf 13356277955)) (node (lf 1071983720075411622) (lf 134702523875376) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 98965107064884) (lf 8781541979780278698016) (lf 98965107064884) (lf 98965107064884)))) (node (node (node (lf 1122437) (lf 900814488306286616) (lf 7305793455477668479024) (lf 1122437)) (node (lf 101166882259080) (lf 837768490630168628) (lf 101166882259080) (lf 101166882259080)) (node (lf 118760746303684) (lf 9150611991234194735176) (lf 118760746303684) (lf 118760746303684)) (node (lf 1859795) (lf 8781532959386884407304) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 1117009263874179096) (lf 8191327254005001420868) (lf 1187975)) (node (lf 62126769446957) (lf 9371972909123995729972) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 131956428636256) (lf 14295916739) (lf 14295916739)) (node (lf 3293453) (lf 7969849200743446724620) (lf 3293453) (lf 3293453))) (node (node (lf 48930482233367) (lf 9150422815860589019164) (lf 48930482233367) (lf 48930482233367)) (node (lf 104466155454634) (lf 1035953265466703926) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332622835744) (lf 1103464381473275916) (lf 53332622835744) (lf 53332622835744)) (node (lf 3342681) (lf 7231862355198526914592) (lf 3342681) (lf 3342681))) (node (node (lf 106113677893777) (lf 918828887084285996) (lf 106113677893777) (lf 106113677893777)) (node (lf 46734412128261) (lf 7822338327135587500096) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282196226605860044872) (lf 134702925938750) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 918836583665713163) (lf 792723701350400036) (lf 918836583665713163) (lf 918836583665713163)))) (node (node (node (lf 1630343) (lf 98963160465432) (lf 909834889216999492) (lf 1630343)) (node (lf 26941055131661) (lf 7527136372163099492404) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 9371900864724097204300) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130791) (lf 7969669056758351577100) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 125351439925272) (lf 130849266532432) (lf 2214731789)) (node (lf 132504104607917) (lf 1144016568389681206) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287332377) (lf 139654083887216) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277083) (lf 1071933684510949388) (lf 3277083) (lf 3277083))) (node (node (lf 12550627475) (lf 9150485866255372320796) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405487) (lf 8265006138411358617658) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007363) (lf 134700241387542) (lf 15504007363) (lf 15504007363)) (node (lf 85771235328024) (lf 765699902952259616) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 11476983971) (lf 8412580083304722071596) (lf 11476983971) (lf 11476983971)) (node (lf 125907571875973) (lf 12885770304) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826572574827) (lf 134705073422430) (lf 69826572574827) (lf 69826572574827)) (node (lf 1144024265575612488) (lf 972867686445547556) (lf 1144024265575612488) (lf 1144024265575612488))))) (node (node (node (node (lf 286739) (lf 16644104312) (lf 972868785957175334) (lf 286739)) (node (lf 15369412773) (lf 116559775957036) (lf 15369412773) (lf 15369412773)) (node (lf 1035937878814244998) (lf 9372062987713613070400) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1144045712428351662) (lf 720650714149552136) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 24740957921293) (lf 12885426200) (lf 882809985938522174) (lf 24740957921293)) (node (lf 1062944631225090188) (lf 8412634130898297126964) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6376005711) (lf 9372062994310682837068) (lf 6376005711) (lf 6376005711)) (node (lf 69826908110910) (lf 828753600296828940) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 1466515) (lf 8486276978811053899804) (lf 1466515) (lf 1466515)) (node (lf 3557179428) (lf 1144024264971190326) (lf 3557179428) (lf 3557179428)) (node (lf 14967005339) (lf 9372026978707803340900) (lf 14967005339) (lf 14967005339)) (node (lf 3178801) (lf 882806692101259286) (lf 3178801) (lf 3178801))) (node (node (lf 6375596059) (lf 1008892085552283676) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 8855392020763685584954) (lf 106115691323553) (lf 106115691323553)) (node (lf 65427989127239) (lf 134702523793446) (lf 65427989127239) (lf 65427989127239)) (node (lf 1116987273641295879) (lf 855771897110446112) (lf 1116987273641295879) (lf 1116987273641295879)))) (node (node (node (lf 1335443) (lf 85765531074584) (lf 7453367404769078444074) (lf 1335443)) (node (lf 12416589991) (lf 9150593961442522431532) (lf 12416589991) (lf 12416589991)) (node (lf 44535120437257) (lf 125357748158536) (lf 44535120437257) (lf 44535120437257)) (node (lf 974899) (lf 101164197412872) (lf 974899) (lf 974899))) (node (node (lf 7527046286980976582794) (lf 1144024264971190296) (lf 1071961172301447230) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 131953475846196) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 8855473099850629562452) (lf 53331750395977) (lf 53331750395977)) (node (lf 3318163) (lf 7969786150348663422988) (lf 3318163) (lf 3318163))) (node (node (lf 116560313417874) (lf 837755296490635292) (lf 116560313417874) (lf 116560313417874)) (node (lf 16711688377) (lf 15033172022) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862863) (lf 1103475376321282056) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293511) (lf 999881587628425238) (lf 3293511) (lf 3293511))) (node (node (lf 35736342732825) (lf 7527082324569524437036) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624729795) (lf 9150620990736868098106) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243941) (lf 134701986218032) (lf 62129454243941) (lf 62129454243941)) (node (lf 109960223064118) (lf 972865487422292000) (lf 109960223064118) (lf 109960223064118)))) (node (node (node (lf 11074117765) (lf 1026915279751708696) (lf 891809490222497840) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 954862082686631988) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 118760746287240) (lf 9150620998433449492552) (lf 118760746287240) (lf 118760746287240)) (node (lf 2040053) (lf 972852292208951304) (lf 2040053) (lf 2040053))) (node (node (lf 1302667) (lf 15435874328) (lf 909835981749305414) (lf 1302667)) (node (lf 91882494649641645491191824) (lf 9371981916323250487348) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1744981) (lf 15301689444) (lf 1744981) (lf 1744981)) (node (lf 3244303) (lf 882782498147827724) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 105563585773596) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 1144039658134208566) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709958062240) (lf 1103478675124649996) (lf 123709958062240) (lf 123709958062240)) (node (lf 3342687) (lf 738678306798600224) (lf 3342687) (lf 3342687))) (node (node (lf 864779649745649808) (lf 1026915279751790636) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 97926681115943860034904068) (lf 9150503900445091135552) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 60480320978986) (lf 1103500669115629636) (lf 60480320978986) (lf 60480320978986)) (node (lf 900825487650652224) (lf 101166076461092) (lf 900825487650652224) (lf 900825487650652224)))) (node (node (node (lf 9740205138888510980100) (lf 109955995058200) (lf 1071964475802632260) (lf 9740205138888510980100)) (node (lf 26391299309580) (lf 8412580087702768582708) (lf 26391299309580) (lf 26391299309580)) (node (lf 43985633099788) (lf 139651667968076) (lf 43985633099788) (lf 43985633099788)) (node (lf 66528440295513) (lf 7453178237092054122508) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3288473609) (lf 126450951569432) (lf 3288473609) (lf 3288473609)) (node (lf 16174686353) (lf 12885426230) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769417) (lf 9150612004428334268512) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211553) (lf 7010483406417541988374) (lf 3211553) (lf 3211553))) (node (node (lf 2147721242) (lf 918820093004709916) (lf 2147721242) (lf 2147721242)) (node (lf 140200686117023) (lf 9371810782835944980538) (lf 140200686117023) (lf 140200686117023)) (node (lf 57731139264549) (lf 1103472079396962336) (lf 57731139264549) (lf 57731139264549)) (node (lf 1105944) (lf 792721500716531744) (lf 1105944) (lf 1105944))) (node (node (lf 15235113123) (lf 9371810775139363586092) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 8412724209487914467392) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324327) (lf 6272523563778688778248) (lf 69826438324327) (lf 69826438324327)) (node (lf 1117004867103031372) (lf 792724800862027814) (lf 1117004867103031372) (lf 1117004867103031372))))) (node (node (node (node (lf 1106053) (lf 1117015862219309152) (lf 7969786166841337839658) (lf 1106053)) (node (lf 125906229436549) (lf 954857686116761644) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453701) (lf 918844282260521032) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856716849) (lf 7969732104954111623176) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81000833945388945089052676) (lf 1080969471201902616) (lf 7453376422963449479230) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 9371864822732938641460) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 14227947604) (lf 7449731147) (lf 7449731147)) (node (lf 140204310388927) (lf 7010528436916257636364) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14161207443) (lf 810733698457960476) (lf 14161207443) (lf 14161207443)) (node (lf 12416622771) (lf 1035940071326974006) (lf 12416622771) (lf 12416622771)) (node (lf 14899888282) (lf 9150666050922397696102) (lf 14899888282) (lf 14899888282)) (node (lf 3309873) (lf 1071957876451164182) (lf 3309873) (lf 3309873))) (node (node (lf 10805829787) (lf 8486529180390187106332) (lf 10805829787) (lf 10805829787)) (node (lf 106115624206496) (lf 125356808634426) (lf 106115624206496) (lf 106115624206496)) (node (lf 131407143526567) (lf 134701315129382) (lf 131407143526567) (lf 131407143526567)) (node (lf 98959670804487) (lf 7969876233336327274528) (lf 98959670804487) (lf 98959670804487)))) (node (node (node (lf 1089541) (lf 1026906483658555416) (lf 972870984980430890) (lf 1089541)) (node (lf 11879620745) (lf 9371972904725949218860) (lf 11879620745) (lf 11879620745)) (node (lf 57730333810761) (lf 136352864600136) (lf 57730333810761) (lf 57730333810761)) (node (lf 64877763379250) (lf 855758701360300040) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 253963) (lf 1035940071326973976) (lf 999903577860980798) (lf 253963)) (node (lf 12819226791) (lf 8486511179185817124916) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 1117009263874359380) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227913) (lf 909828289194442764) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 954848888547098652) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34088820293674) (lf 16107044918) (lf 34088820293674) (lf 34088820293674)) (node (lf 1144037465621381278) (lf 1103489669972656136) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244363) (lf 828755800259641370) (lf 3244363) (lf 3244363))) (node (node (lf 53330676293657) (lf 8412526040109193527340) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235375299) (lf 9372062984415078187066) (lf 15235375299) (lf 15235375299)) (node (lf 62129454243913) (lf 134702926594110) (lf 62129454243913) (lf 62129454243913)) (node (lf 1138742) (lf 747687705076613156) (lf 1138742) (lf 1138742)))) (node (node (node (lf 13221798021) (lf 1116987273641295896) (lf 8781623053369664536624) (lf 13221798021)) (node (lf 102816082649251) (lf 1080962874132054068) (lf 102816082649251) (lf 102816082649251)) (node (lf 12175328513094792527882) (lf 1144024264971468872) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023543) (lf 972852293282758664) (lf 2023543) (lf 2023543))) (node (node (lf 1433735) (lf 17046683672) (lf 108858631127110) (lf 1433735)) (node (lf 132503030849709) (lf 864793387331960886) (lf 132503030849709) (lf 132503030849709)) (node (lf 5906276420) (lf 15435907174) (lf 5906276420) (lf 5906276420)) (node (lf 3162391) (lf 891789697402585100) (lf 3162391) (lf 3162391))) (node (node (lf 10404224882845061103626) (lf 864776897476165660) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823350956091) (lf 136347495776310) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859683) (lf 134699570298892) (lf 1859683) (lf 1859683)) (node (lf 3309929) (lf 7305658338692754096160) (lf 3309929) (lf 3309929))) (node (node (lf 1008911880453062800) (lf 7084387488397454164012) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 117111747289283) (lf 8412670166292385923136) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177933) (lf 134703462809670) (lf 16175177933) (lf 16175177933)) (node (lf 1026926274868150283) (lf 855774096133701668) (lf 1026926274868150283) (lf 1026926274868150283)))) (node (node (node (lf 13490069641) (lf 123151745204248) (lf 108864000032838) (lf 13490069641)) (node (lf 97318390292621) (lf 9371810779537410097204) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 8486529206778466173004) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121024600) (lf 7010483400919983849484) (lf 8121024600) (lf 8121024600))) (node (node (lf 5436219409) (lf 136347495776280) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 105560230330422) (lf 3691421747) (lf 3691421747)) (node (lf 12691792317210304249880) (lf 9150621011627589025888) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3178789) (lf 8781370837496880168982) (lf 3178789) (lf 3178789))) (node (node (lf 10805813403) (lf 8486457122796149047324) (lf 10805813403) (lf 10805813403)) (node (lf 1144019871287689390) (lf 8265042167208377647162) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 55531914428452) (lf 1103486373048336416) (lf 55531914428452) (lf 55531914428452)) (node (lf 85771235541020) (lf 855785095008075808) (lf 85771235541020) (lf 85771235541020))) (node (node (lf 55528894341157) (lf 8412616112101741101100) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 9150593972437638709312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203907735783) (lf 5903633718300100444168) (lf 140203907735783) (lf 140203907735783)) (node (lf 1026937269984591879) (lf 909828290939273254) (lf 1026937269984591879) (lf 1026937269984591879)))))) (node (node (node (node (node (lf 90117) (lf 15301927012) (lf 1071957877524906022) (lf 90117)) (node (lf 15369281699) (lf 112161729380396) (lf 15369281699) (lf 15369281699)) (node (lf 98531217785703672605851654) (lf 9150611986836148224064) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203773452495) (lf 6272586614173472079880) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 352267) (lf 136347495350296) (lf 12348883024) (lf 352267)) (node (lf 97318390243469) (lf 8412616116499787612212) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062962225558880396) (lf 1035940071595622476) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1121531563521802424) (lf 7969714092754625363980) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11879456905) (lf 7084324429206577840156) (lf 11879456905) (lf 11879456905)) (node (lf 12550840499) (lf 13422362678) (lf 12550840499) (lf 12550840499)) (node (lf 1117015867454554312) (lf 8855473108646722584676) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3227943) (lf 828753600967917590) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 125354795368476) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 7822338323837052616762) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820260004) (lf 1103478676735262756) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 11543085067) (lf 101165808025632) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 1138823) (lf 1144039658134208523) (lf 972878685991010346) (lf 1138823)) (node (lf 11745419427) (lf 11543593004) (lf 11745419427) (lf 11745419427)) (node (lf 57729796874311) (lf 8412670170690432434248) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175186156) (lf 7231916385199915925512) (lf 16175186156) (lf 16175186156))) (node (node (lf 112711552868493) (lf 13422362648) (lf 8781541996272953114686) (lf 112711552868493)) (node (lf 7449468971) (lf 954862084163272756) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 1008922871877861460) (lf 14966972619) (lf 14966972619)) (node (lf 140204243140798) (lf 7969759128750899150860) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14295670931) (lf 7822230220953321111580) (lf 14295670931) (lf 14295670931)) (node (lf 34638307581975) (lf 1008922871206674486) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701903) (lf 9372063014101892137072) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195205) (lf 882787997316579350) (lf 3195205) (lf 3195205))) (node (node (lf 12819095707) (lf 9150620974244193681436) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 8486511182484352008250) (lf 5033730115) (lf 5033730115)) (node (lf 135805189808295) (lf 1103478677137915946) (lf 135805189808295) (lf 135805189808295)) (node (lf 12080701492) (lf 7969885240535582031904) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 4630618117) (lf 1144000075715018776) (lf 1071957878195994672) (lf 4630618117)) (node (lf 96768164659336) (lf 1144008871808679980) (lf 96768164659336) (lf 96768164659336)) (node (lf 110514274869385) (lf 8486529204579442917448) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023651) (lf 882780299124572168) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 1008922871206674456) (lf 7969903274725300846660) (lf 647215)) (node (lf 35737416622125) (lf 1026919678201331764) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933443) (lf 125359358771296) (lf 5704933443) (lf 5704933443)) (node (lf 3195149) (lf 7305766414088694906892) (lf 3195149) (lf 3195149))) (node (node (lf 10134634630) (lf 1116978477548355612) (lf 10134634630) (lf 10134634630)) (node (lf 105015911276699) (lf 123152416636982) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287299617) (lf 1103503963624030216) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293521) (lf 101165405175834) (lf 3293521) (lf 3293521))) (node (node (lf 106113677910173) (lf 837764092583657516) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505183301) (lf 8855337980866691924032) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642313) (lf 134704671424600) (lf 66528037642313) (lf 66528037642313)) (node (lf 136348770959414) (lf 765702103586127908) (lf 136348770959414) (lf 136348770959414)))) (node (node (node (lf 1122439) (lf 1008905279020367896) (lf 104465953521726) (lf 1122439)) (node (lf 837765199679471754) (lf 9150422829054728552500) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 927853687049044106) (lf 954875278302806092) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523800631) (lf 6272568601973985820684) (lf 8523800631) (lf 8523800631))) (node (node (lf 7600842271574581133446) (lf 1117015860944044056) (lf 118754235842640) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 1026922976333217846) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 16643981418) (lf 1777753) (lf 1777753)) (node (lf 3162395) (lf 8781559983183671934988) (lf 3162395) (lf 3162395))) (node (node (lf 12550643867) (lf 109961632350236) (lf 12550643867) (lf 12550643867)) (node (lf 34638576148511) (lf 7379562422871689527354) (lf 34638576148511) (lf 34638576148511)) (node (lf 15504023779) (lf 1103478675795738646) (lf 15504023779) (lf 15504023779)) (node (lf 3252619) (lf 7231889376796291186720) (lf 3252619) (lf 3252619))) (node (node (lf 11476967587) (lf 7822284272944942678060) (lf 11476967587) (lf 11476967587)) (node (lf 112713432342661) (lf 9371900858127027437632) (lf 112713432342661) (lf 112713432342661)) (node (lf 1080994217999302828) (lf 16442523728) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1026930672914726923) (lf 891802891542118436) (lf 1026930672914726923) (lf 1026930672914726923))))) (node (node (node (node (lf 155659) (lf 1138794) (lf 8781505954281794551846) (lf 155659)) (node (lf 11611185285) (lf 918828889097732140) (lf 11611185285) (lf 11611185285)) (node (lf 127007486189767) (lf 1116998268758081600) (lf 127007486189767) (lf 127007486189767)) (node (lf 1080995317645164718) (lf 7305631303900850290696) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1400971) (lf 1116994970222805016) (lf 122058139566174) (lf 1400971)) (node (lf 792728653582860428) (lf 7822338320538517733428) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 1117004865827848268) (lf 1695823) (lf 1695823)) (node (lf 2089087) (lf 7453223273088327909388) (lf 2089087) (lf 2089087))) (node (node (lf 1812127763) (lf 94568469331996) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 109958276907062) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007624) (lf 1117018059967381604) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195179) (lf 7231916392896497319958) (lf 3195179) (lf 3195179))) (node (node (lf 6375612447) (lf 139648446742556) (lf 6375612447) (lf 6375612447)) (node (lf 4362469408) (lf 9150503897146556252218) (lf 4362469408) (lf 4362469408)) (node (lf 1892455) (lf 1103500666968145956) (lf 1892455) (lf 1892455)) (node (lf 1035922479140667399) (lf 855771895499833376) (lf 1035922479140667399) (lf 1035922479140667399)))) (node (node (node (lf 1204363) (lf 1117024658312331376) (lf 7969849217236121141290) (lf 1204363)) (node (lf 11879637157) (lf 8412724198492798189612) (lf 11879637157) (lf 11879637157)) (node (lf 57729259986953) (lf 9150539933640156676168) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175169712) (lf 891813890416492552) (lf 16175169712) (lf 16175169712))) (node (node (lf 6346382602072256233604) (lf 109958276907032) (lf 972881979022901310) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 125356405981236) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 9150611997831264501844) (lf 16040845519) (lf 16040845519)) (node (lf 3195139) (lf 828759097855049740) (lf 3195139) (lf 3195139))) (node (node (lf 14295670917) (lf 810733701947621404) (lf 14295670917) (lf 14295670917)) (node (lf 12953526453) (lf 1080980466318344246) (lf 12953526453) (lf 12953526453)) (node (lf 15101321423) (lf 1103469878763061256) (lf 15101321423) (lf 15101321423)) (node (lf 3211591) (lf 891795196571336726) (lf 3211591) (lf 3211591))) (node (node (lf 14966841503) (lf 9372062967922403770396) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 9150611983537613340730) (lf 13624713411) (lf 13624713411)) (node (lf 1108012517094375590) (lf 1103489672657010736) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1116991672695062580) (lf 87967910199328) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 11074084997) (lf 918828887084204056) (lf 882802289357127728) (lf 11074084997)) (node (lf 1400875) (lf 864790088797044788) (lf 1400875) (lf 1400875)) (node (lf 110514207752328) (lf 9371972920119112007752) (lf 110514207752328) (lf 110514207752328)) (node (lf 1859763) (lf 891787498379329544) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 1144030862041055256) (lf 972885278631592004) (lf 1302673)) (node (lf 62126769446929) (lf 1035926877456089140) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295916691) (lf 136354475212896) (lf 14295916691) (lf 14295916691)) (node (lf 3326221) (lf 855760901994168332) (lf 3326221) (lf 3326221))) (node (node (lf 48929945346057) (lf 9371783744745506291740) (lf 48929945346057) (lf 48929945346057)) (node (lf 104466155454618) (lf 125351439925302) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332220182560) (lf 1103472078054785036) (lf 53332220182560) (lf 53332220182560)) (node (lf 3162463) (lf 7305649331493499338784) (lf 3162463) (lf 3162463))) (node (node (lf 123705863938193) (lf 954857684640120876) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926090784102505085681668) (lf 8265060184905422045248) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282196226605860028488) (lf 1103512763341062206) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 12483387450) (lf 891813892295540772) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 1122313) (lf 1116991671687872536) (lf 107764488208452) (lf 1122313)) (node (lf 24741897609229) (lf 7822284277342989189172) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 13691076684) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114783975) (lf 6125012663782550487052) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473613) (lf 1080989262411497496) (lf 999917871512141912) (lf 3288473613)) (node (lf 132503030833297) (lf 900825483422728246) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426865737) (lf 139654620758136) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293467) (lf 6125012669280108625942) (lf 3293467) (lf 3293467))) (node (node (lf 6862900449933387776138) (lf 9371846795140289593372) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405471) (lf 8412580091001303466042) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007331) (lf 1103500666028621846) (lf 15504007331) (lf 15504007331)) (node (lf 98965375057944) (lf 7010555469509138186272) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 12013854883) (lf 8486367059599694495788) (lf 12013854883) (lf 12013854883)) (node (lf 125908377247941) (lf 131954281152576) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826572574823) (lf 134706147213416) (lf 69826572574823) (lf 69826572574823)) (node (lf 1026932871938015243) (lf 1071946878650482724) (lf 1026932871938015243) (lf 1026932871938015243))))) (node (node (node (node (lf 548883) (lf 16643981323) (lf 1071947978162110502) (lf 548883)) (node (lf 15369281669) (lf 8265096202707324796972) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177416278150) (lf 7822338331533634011208) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1974385) (lf 6272631650169745866760) (lf 1974385) (lf 1974385))) (node (node (lf 42333143932933) (lf 1026926274868150296) (lf 7969876249829001691198) (lf 42333143932933)) (node (lf 1062946280693858444) (lf 8486421107193269551156) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449747535) (lf 123159530176596) (lf 7449747535) (lf 7449747535)) (node (lf 69826907979838) (lf 7453232280287582666764) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 1728659) (lf 774704904928591900) (lf 1728659) (lf 1728659)) (node (lf 434226) (lf 954875276826345526) (lf 434226) (lf 434226)) (node (lf 14966939803) (lf 9372063007504822370404) (lf 14966939803) (lf 14966939803)) (node (lf 3211569) (lf 101165136740374) (lf 3211569) (lf 3211569))) (node (node (lf 4228112407) (lf 8855446047466539712540) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 9150539925943575281722) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273252903) (lf 1103486373450989606) (lf 57731273252903) (lf 57731273252903)) (node (lf 1116987274648551468) (lf 8781505950983259668512) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 1597587) (lf 864776894657298456) (lf 909820588586516522) (lf 1597587)) (node (lf 11879637129) (lf 8486529189186280128556) (lf 11879637129) (lf 11879637129)) (node (lf 57730333745221) (lf 126457259802696) (lf 57730333745221) (lf 57730333745221)) (node (lf 811091) (lf 1071957875511640072) (lf 811091) (lf 811091))) (node (node (lf 7527046286980775231620) (lf 13690830872) (lf 8191327250706466537534) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 136351522422836) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 9150621005030519259220) (lf 62127843418185) (lf 62127843418185)) (node (lf 3326211) (lf 792710507210866700) (lf 3326211) (lf 3326211))) (node (node (lf 116560313335940) (lf 864776894657511452) (lf 116560313335940) (lf 116560313335940)) (node (lf 136352328261812) (lf 15301640246) (lf 136352328261812) (lf 136352328261812)) (node (lf 140202833862815) (lf 1103478674856214536) (lf 140202833862815) (lf 140202833862815)) (node (lf 3342663) (lf 1071939182069088278) (lf 3342663) (lf 3342663))) (node (node (lf 53328528777241) (lf 7822230229749414133804) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161600707) (lf 9371981919621785370682) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 1103500667773452336) (lf 66527500755045) (lf 66527500755045)) (node (lf 116557292929078) (lf 999887085186564128) (lf 116557292929078) (lf 116557292929078)))) (node (node (node (lf 13221601413) (lf 1035922479140667416) (lf 972874282441506864) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 12080037940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 9371981927318366765128) (lf 1663051) (lf 1663051)) (node (lf 2007269) (lf 999873890375827464) (lf 2007269) (lf 2007269))) (node (node (lf 1433739) (lf 868376) (lf 8191264204709729747014) (lf 1433739)) (node (lf 11216124835161333678096) (lf 1116991671688314932) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48384216547396) (lf 131956697071716) (lf 48384216547396) (lf 48384216547396)) (node (lf 3260687) (lf 7969876222341210996748) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 8265006121918684200988) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 1080990361923141686) (lf 1564735) (lf 1564735)) (node (lf 15101313184) (lf 1103486371706159116) (lf 15101313184) (lf 15101313184)) (node (lf 3178857) (lf 8781388857392947822624) (lf 3178857) (lf 3178857))) (node (node (lf 1008894837821505680) (lf 94565113970732) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 112713432342723) (lf 9371864829330008408128) (lf 112713432342723) (lf 112713432342723)) (node (lf 60480320782378) (lf 134703328591940) (lf 60480320782378) (lf 60480320782378)) (node (lf 918839882200645643) (lf 1071957877390688292) (lf 918839882200645643) (lf 918839882200645643)))) (node (node (node (lf 9740205143287027277830) (lf 112155286749208) (lf 108863999836230) (lf 9740205143287027277830)) (node (lf 24741830492172) (lf 8486367063997741006900) (lf 24741830492172) (lf 24741830492172)) (node (lf 42336164282380) (lf 8412724216084984234060) (lf 42336164282380) (lf 42336164282380)) (node (lf 66528373178456) (lf 8781343810401557757964) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 5435957257) (lf 1080990361923141656) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607889) (lf 1008911876090232886) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287234073) (lf 9371972933313251541088) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244321) (lf 7305631311597431685142) (lf 3244321) (lf 3244321))) (node (node (lf 17594132414476) (lf 9150503880653881835548) (lf 17594132414476) (lf 17594132414476)) (node (lf 140200551866543) (lf 7527172404258653405242) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731139018789) (lf 1103473178908606496) (lf 57731139018789) (lf 57731139018789)) (node (lf 123154362794008) (lf 7969786161343779700768) (lf 123154362794008) (lf 123154362794008))) (node (node (lf 8338730055520019054755) (lf 7822320301741961707564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167502018) (lf 8486511185782886891584) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826438324303) (lf 6493884492663606050824) (lf 69826438324303) (lf 69826438324303)) (node (lf 1144026463994478603) (lf 855785095410728998) (lf 1144026463994478603) (lf 1144026463994478603))))) (node (node (node (node (lf 1138821) (lf 125351439925259) (lf 792726999885283370) (lf 1138821)) (node (lf 8412526040113556504708) (lf 8855392013067104190508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 8855355999663247949896) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129454063665) (lf 828753600028393480) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81000834017446539126980612) (lf 1116998268757737496) (lf 891817185193279550) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 116560312827956) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 131955623329876) (lf 6375989319) (lf 6375989319)) (node (lf 140204310257855) (lf 7231889365801174908940) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12013756563) (lf 6862999529118679597084) (lf 12013756563) (lf 12013756563)) (node (lf 12148170917) (lf 112157300195382) (lf 12148170917) (lf 12148170917)) (node (lf 14899822746) (lf 9372026979807314968678) (lf 14899822746) (lf 14899822746)) (node (lf 3326257) (lf 7231979443291280621590) (lf 3326257) (lf 3326257))) (node (node (lf 10805829783) (lf 1026906484061798428) (lf 10805829783) (lf 10805829783)) (node (lf 869299194036617376) (lf 131953878499386) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 127008828350631) (lf 1103500667102363686) (lf 127008828350631) (lf 127008828350631)) (node (lf 98959670804491) (lf 882793494874718240) (lf 98959670804491) (lf 98959670804491)))) (node (node (node (lf 872488965) (lf 1035913683047514136) (lf 855785096081817648) (lf 872488965)) (node (lf 12416491657) (lf 8855473077860397006892) (lf 12416491657) (lf 12416491657)) (node (lf 48933703852041) (lf 139651399532616) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023669) (lf 7969849198544423469064) (lf 2023669) (lf 2023669))) (node (node (lf 385035) (lf 1080976068271767576) (lf 1071961172301643838) (lf 385035)) (node (lf 16040452263) (lf 1008905279691817012) (lf 16040452263) (lf 16040452263)) (node (lf 101553901283135817486237712) (lf 1144030862041235540) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260681) (lf 101164465651724) (lf 3260681) (lf 3260681))) (node (node (lf 10256524826167014998022) (lf 1008892084880850972) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34088820293658) (lf 16643981366) (lf 34088820293658) (lf 34088820293658)) (node (lf 1843297) (lf 1103490769484300296) (lf 1843297) (lf 1843297)) (node (lf 3342667) (lf 7231889373497756303386) (lf 3342667) (lf 3342667))) (node (node (lf 87045020344130017658339344) (lf 8486313016404165951532) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8338874188302428700867) (lf 7822320312737077985344) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755017) (lf 134703329247300) (lf 66527500755017) (lf 66527500755017)) (node (lf 123154362794038) (lf 828755800930730020) (lf 123154362794038) (lf 123154362794038)))) (node (node (node (lf 73735) (lf 1144008871808172056) (lf 1071953475720249392) (lf 73735)) (node (lf 6862972516324592599178) (lf 1116991671687888948) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113813212455107) (lf 9150666034429723279432) (lf 113813212455107) (lf 113813212455107)) (node (lf 8523817079) (lf 999873891047030792) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695879) (lf 1026943867054456856) (lf 8191327255104513048646) (lf 1695879)) (node (lf 12953460911) (lf 900822184887795766) (lf 12953460911) (lf 12953460911)) (node (lf 14564368595) (lf 131956831289446) (lf 14564368595) (lf 14564368595)) (node (lf 3227927) (lf 891789699013197836) (lf 3227927) (lf 3227927))) (node (node (lf 102815008792731) (lf 8855301932278463594524) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823350956087) (lf 139646433312822) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913040483) (lf 134699570495500) (lf 6913040483) (lf 6913040483)) (node (lf 3342697) (lf 747685504442744864) (lf 3342697) (lf 3342697))) (node (node (lf 2617548835) (lf 9150422824656682041388) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 8486457142587358347328) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177901) (lf 1103512763877933126) (lf 16175177901) (lf 16175177901)) (node (lf 918844284475113544) (lf 8781505953182282924068) (lf 918844284475113544) (lf 918844284475113544)))) (node (node (node (lf 900799099506311300) (lf 125351036895256) (lf 1071965575314260038) (lf 900799099506311300)) (node (lf 130304007577771) (lf 7527172400960118521908) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886871693) (lf 1026932872340865100) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905775325369) (lf 7231844329804901122060) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9731940489) (lf 1117024657037197336) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 1116998268757737526) (lf 3959857203) (lf 3959857203)) (node (lf 123709622493385) (lf 1117015860944126048) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195173) (lf 6272631657866327261206) (lf 3195173) (lf 3195173))) (node (node (lf 88521223397517) (lf 954848890023739420) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019871287689374) (lf 8412616119798322495546) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 57181383196708) (lf 134700912476192) (lf 57181383196708) (lf 57181383196708)) (node (lf 864785690750451723) (lf 882806692772347936) (lf 864785690750451723) (lf 864785690750451723))) (node (node (lf 10773132750418740527108) (lf 900814490588217388) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670172895966150788) (lf 9371954901322555981888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507192058063) (lf 6493929528659879837704) (lf 132507192058063) (lf 132507192058063)) (node (lf 1026937269984591883) (lf 101166210482214) (lf 1026937269984591883) (lf 1026937269984591883)))))) (node (node (node (node (node (lf 155653) (lf 15436144742) (lf 7305766428382346068006) (lf 155653)) (node (lf 125905692565667) (lf 8265060173910305767468) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736546106405347334) (lf 9371972915721065496640) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 140203773452463) (lf 6125039683181291503624) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 614411) (lf 139646432886808) (lf 130854232637520) (lf 614411)) (node (lf 130304007577765) (lf 900818888634728500) (lf 130304007577765) (lf 130304007577765)) (node (lf 129756131049612) (lf 8855473095452583051340) (lf 129756131049612) (lf 129756131049612)) (node (lf 136905573990584) (lf 720652913172807692) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 11879587985) (lf 7379472334386467536924) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 1008916274136809526) (lf 12148170915) (lf 12148170915)) (node (lf 123159866671304) (lf 9150621013826612281444) (lf 123159866671304) (lf 123159866671304)) (node (lf 3260711) (lf 8191102048734865047574) (lf 3260711) (lf 3260711))) (node (node (lf 2214846491) (lf 10469851164) (lf 2214846491) (lf 2214846491)) (node (lf 4362584112) (lf 8412634134196832010298) (lf 4362584112) (lf 4362584112)) (node (lf 1099004218327990436) (lf 134702523777060) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 11543863340) (lf 1071957877122252832) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1204359) (lf 1117019160754192486) (lf 101166479114282) (lf 1204359)) (node (lf 15503515811) (lf 131952938975276) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453641) (lf 8486457146985404858440) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507124990128) (lf 7969786148149640167432) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 112710479093893) (lf 1008916274136809496) (lf 909831583702794302) (lf 112710479093893)) (node (lf 4228243495) (lf 9150539922645040398388) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 140203706269886) (lf 8191120057635816423436) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12147990661) (lf 8264952078723155656732) (lf 12147990661) (lf 12147990661)) (node (lf 531458844581576742) (lf 1026937269984591926) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 69825498701855) (lf 1103458883646619656) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227973) (lf 8781532967083465801750) (lf 3227973) (lf 3227973))) (node (node (lf 14966579355) (lf 1116978477548781596) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 9371954898024021098554) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846534) (lf 134701583564842) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 12080021515) (lf 8191246169420499304480) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 4630814725) (lf 94561624227864) (lf 7969849220534656024624) (lf 4630814725)) (node (lf 101166211170440) (lf 9150666019036560490540) (lf 101166211170440) (lf 101166211170440)) (node (lf 119310502125705) (lf 1026930673317609544) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023635) (lf 7969876220142187741192) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 1026937269984591896) (lf 972885277557784644) (lf 81605370723245044590002182)) (node (lf 62126769446959) (lf 8855464075059188760628) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704933395) (lf 126458870415456) (lf 5704933395) (lf 5704933395)) (node (lf 3244301) (lf 7453340366678639755276) (lf 3244301) (lf 3244301))) (node (node (lf 10604437638) (lf 1144000075715231772) (lf 10604437638) (lf 10604437638)) (node (lf 105015911211163) (lf 1117015860944044086) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332622901328) (lf 134699302060040) (lf 53332622901328) (lf 53332622901328)) (node (lf 3342673) (lf 6493992592248802672672) (lf 3342673) (lf 3342673))) (node (node (lf 123705863954589) (lf 864785690750533676) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042054213) (lf 9150485886046581620800) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282160193960349040712) (lf 16443179112) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 139646432886791) (lf 7010555471708161441828) (lf 139646432886791) (lf 139646432886791)))) (node (node (node (lf 1237127) (lf 1026919677798285336) (lf 1071961177267748926) (lf 1237127)) (node (lf 1417261) (lf 9371783757939645825076) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 8855392030659290234956) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 6493929530858903093260) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 1144037459110920216) (lf 1071975465952673872) (lf 1187857)) (node (lf 16174686381) (lf 1035930175722176566) (lf 16174686381) (lf 16174686381)) (node (lf 53332287332425) (lf 17046683754) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195163) (lf 76972793921548) (lf 3195163) (lf 3195163))) (node (node (lf 102815008776339) (lf 8265042150715703230492) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823216705591) (lf 7822284280641524072506) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 134702523662358) (lf 15369789635) (lf 15369789635)) (node (lf 3187075) (lf 7305676353091263610912) (lf 3187075) (lf 3187075))) (node (node (lf 12013838499) (lf 105564659515436) (lf 12013838499) (lf 12013838499)) (node (lf 125908377215173) (lf 123158187999296) (lf 125908377215173) (lf 125908377215173)) (node (lf 1957999) (lf 134706147213392) (lf 1957999) (lf 1957999)) (node (lf 1035937874518523976) (lf 891802893152731172) (lf 1035937874518523976) (lf 1035937874518523976))))) (node (node (node (node (lf 286731) (lf 16107233392) (lf 999890383050244134) (lf 286731)) (node (lf 15369347237) (lf 9150503889449974857772) (lf 15369347237) (lf 15369347237)) (node (lf 927851487757353094) (lf 1144019866924957760) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1144046262788145326) (lf 720650712538939400) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1663115) (lf 1144016568389681176) (lf 130854232637544) (lf 1663115)) (node (lf 1062946280693907620) (lf 112162266251316) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465227) (lf 1144026463994724428) (lf 5436465227) (lf 5436465227)) (node (lf 69826438225983) (lf 7969732107153134878732) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1237139) (lf 8264916049926136627228) (lf 1237139) (lf 1237139)) (node (lf 837768498751226002) (lf 1080973869248479286) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1117015867454554312) (lf 1144039658134257764) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244331) (lf 7969786155846221561878) (lf 3244331) (lf 3244331))) (node (node (lf 2080595991) (lf 8412724189696705167388) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 8265096210403906191418) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616135) (lf 134701181108260) (lf 61029942616135) (lf 61029942616135)) (node (lf 94565113888779) (lf 7969849211738563002400) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 1335435) (lf 1144050654123114616) (lf 855777394668585002) (lf 1335435)) (node (lf 12416508069) (lf 8486511174787770613804) (lf 12416508069) (lf 12416508069)) (node (lf 48933703852101) (lf 9371900862525073948744) (lf 48933703852101) (lf 48933703852101)) (node (lf 974947) (lf 101164197216264) (lf 974947) (lf 974947))) (node (node (lf 7526974222789667537028) (lf 1080973869248479256) (lf 999903577189777470) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 126455917625396) (lf 11879702695) (lf 11879702695)) (node (lf 1071978770998051014) (lf 9371972926716181774420) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3252619) (lf 7010555458514021908492) (lf 3252619) (lf 3252619))) (node (node (lf 98966516678788) (lf 9150395794262824747036) (lf 98966516678788) (lf 98966516678788)) (node (lf 136902151184565) (lf 1117009263874179126) (lf 136902151184565) (lf 136902151184565)) (node (lf 17114603743) (lf 1103472077786349576) (lf 17114603743) (lf 17114603743)) (node (lf 3227975) (lf 82470352060438) (lf 3227975) (lf 3227975))) (node (node (lf 1318945) (lf 810742494550982700) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 9371972912422530613306) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720617126) (lf 1103490772168654896) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 1116991672963498036) (lf 1071944679627030560) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 13221568645) (lf 11543085080) (lf 882802290967740464) (lf 13221568645)) (node (lf 58827026571307) (lf 900818886352879668) (lf 58827026571307) (lf 58827026571307)) (node (lf 972888033719779464) (lf 1035937872572366920) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1728691) (lf 7969885227341442498568) (lf 1728691) (lf 1728691))) (node (node (lf 1433745) (lf 15033171992) (lf 8781623064364780814404) (lf 1433745)) (node (lf 11215908654132681342992) (lf 8855473082258443518004) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728707) (lf 139653010145376) (lf 1728707) (lf 1728707)) (node (lf 3162383) (lf 7305793435686459179020) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233353) (lf 7379562406379015110684) (lf 48930482233353) (lf 48930482233353)) (node (lf 104466155389082) (lf 1080989262411497526) (lf 104466155389082) (lf 104466155389082)) (node (lf 123710025179297) (lf 1103473177566429196) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244383) (lf 738678305187987488) (lf 3244383) (lf 3244383))) (node (node (lf 123708011454621) (lf 11543167020) (lf 123708011454621) (lf 123708011454621)) (node (lf 97926681079912863791333380) (lf 8412634137495366893632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076604459) (lf 1103490773510832196) (lf 61030076604459) (lf 61030076604459)) (node (lf 1026922976333217803) (lf 101166076264484) (lf 1026922976333217803) (lf 1026922976333217803)))) (node (node (node (lf 9739988966106397196292) (lf 102258474139672) (lf 972885284000301124) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 105565196386356) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 131955086458956) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654621749478) (lf 6272586616372495335436) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 5435957261) (lf 1117018059967332376) (lf 1071975465952804952) (lf 5435957261)) (node (lf 12953460881) (lf 918839882200645686) (lf 12953460881) (lf 12953460881)) (node (lf 48933972287513) (lf 1026943867457142880) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326235) (lf 6125039690877872898070) (lf 3326235) (lf 3326235))) (node (node (lf 1286173) (lf 8412634117704157593628) (lf 1286173) (lf 1286173)) (node (lf 140200686117051) (lf 8486367067296275890234) (lf 140200686117051) (lf 140200686117051)) (node (lf 1035953273856082082) (lf 134700241584150) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 109960223064088) (lf 7231916398394055458848) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 15235080355) (lf 864785693569187884) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 136352327729216) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856897071) (lf 5903588682303826657288) (lf 62129856897071) (lf 62129856897071)) (node (lf 112157300195339) (lf 828755801064947750) (lf 112157300195339) (lf 112157300195339))))) (node (node (node (node (lf 548899) (lf 17046790270) (lf 828759099868315690) (lf 548899)) (node (lf 125906229502117) (lf 8412670155297269645356) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035941177349128326) (lf 112163608428616) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856913489) (lf 6493992579054663139336) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 42334217805837) (lf 1035933474257109016) (lf 882809987549134910) (lf 42334217805837)) (node (lf 1433647) (lf 918833287144243252) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 125358553464916) (lf 5302214727) (lf 5302214727)) (node (lf 572022031244836926) (lf 747674510937079820) (lf 572022031244836926) (lf 572022031244836926))) (node (node (lf 10403111059) (lf 9150359765465805717532) (lf 10403111059) (lf 10403111059)) (node (lf 3557179428) (lf 13690830902) (lf 3557179428) (lf 3557179428)) (node (lf 14161633435) (lf 1080990361923174502) (lf 14161633435) (lf 14161633435)) (node (lf 3244337) (lf 972878684648833046) (lf 3244337) (lf 3244337))) (node (node (lf 6375596055) (lf 9150593952646429409308) (lf 6375596055) (lf 6375596055)) (node (lf 106115624272048) (lf 9371900854828492554298) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029808136231) (lf 1103489671985922086) (lf 61029808136231) (lf 61029808136231)) (node (lf 1116987274916986924) (lf 7305793446681575456800) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1597603) (lf 900805692213133336) (lf 8191264189316566958122) (lf 1597603)) (node (lf 12416508041) (lf 8855464070661142249516) (lf 12416508041) (lf 12416508041)) (node (lf 48933166948361) (lf 13422641224) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 7231979435594699227144) (lf 811059) (lf 811059))) (node (node (lf 139275) (lf 1008918473160097816) (lf 972881980096708670) (lf 139275)) (node (lf 12819226795) (lf 139650057355316) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 9371981933915436531796) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178761) (lf 855785093665898508) (lf 3178761) (lf 3178761))) (node (node (lf 954862087519223940) (lf 900805692213346332) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1531963) (lf 15435874358) (lf 1531963) (lf 1531963)) (node (lf 17114587343) (lf 134702523547656) (lf 17114587343) (lf 17114587343)) (node (lf 3162443) (lf 6125039693076896153626) (lf 3162443) (lf 3162443))) (node (node (lf 53330676293661) (lf 98967589650476) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 1116994970223198266) (lf 15235342531) (lf 15235342531)) (node (lf 57731273498697) (lf 134701986414640) (lf 57731273498697) (lf 57731273498697)) (node (lf 116557561364534) (lf 1071944679627227168) (lf 116557561364534) (lf 116557561364534)))) (node (node (node (lf 1351813) (lf 94565113888792) (lf 96764003221552) (lf 1351813)) (node (lf 102816082665643) (lf 1026919677798301748) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829040083011) (lf 1080973869248757832) (lf 58829040083011) (lf 58829040083011)) (node (lf 2007253) (lf 74773770665992) (lf 2007253) (lf 2007253))) (node (node (lf 1695883) (lf 16107044888) (lf 972886377069412422) (lf 1695883)) (node (lf 11879702701) (lf 9150666023434607001652) (lf 11879702701) (lf 11879702701)) (node (lf 5906276434) (lf 136354743648356) (lf 5906276434) (lf 5906276434)) (node (lf 3293455) (lf 882782499758440460) (lf 3293455) (lf 3293455))) (node (node (lf 10404098780955983101962) (lf 8412580074508629049372) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35738356244535) (lf 1117019159478976566) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709958062240) (lf 1103489670241091596) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211625) (lf 828753601639006240) (lf 3211625) (lf 3211625))) (node (node (lf 1008911880453079196) (lf 1116987273641377836) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 117111478853827) (lf 116561118134336) (lf 117111478853827) (lf 117111478853827)) (node (lf 58830449360938) (lf 134703462613062) (lf 58830449360938) (lf 58830449360938)) (node (lf 12886007872) (lf 7231979450987862016036) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 9731907717) (lf 116553870131224) (lf 972886383511928902) (lf 9731907717)) (node (lf 26391299260428) (lf 864790091615698996) (lf 26391299260428) (lf 26391299260428)) (node (lf 43985633050636) (lf 1008918473831350348) (lf 43985633050636) (lf 43985633050636)) (node (lf 8121139304) (lf 6051252709085342334988) (lf 8121139304) (lf 8121139304))) (node (node (lf 3288604689) (lf 1117019159478976536) (lf 3288604689) (lf 3288604689)) (node (lf 8855301943827497320592) (lf 1026926274868150326) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769369) (lf 1035951066711900256) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277089) (lf 8191075027137100775446) (lf 3277089) (lf 3277089))) (node (node (lf 1946370060) (lf 116558702215196) (lf 1946370060) (lf 1946370060)) (node (lf 140200551866527) (lf 7822320309438543102010) (lf 140200551866527) (lf 140200551866527)) (node (lf 57181383442500) (lf 1103478676466827296) (lf 57181383442500) (lf 57181383442500)) (node (lf 123154631229464) (lf 792721502327144480) (lf 123154631229464) (lf 123154631229464))) (node (node (lf 1351717) (lf 109962706092076) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 1008911876761583680) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826438324271) (lf 7453115184498247565320) (lf 69826438324271) (lf 69826438324271)) (node (lf 14228185172) (lf 882806693175001126) (lf 14228185172) (lf 14228185172))))) (node (node (node (node (lf 1204357) (lf 1080989262411497483) (lf 855785095679164458) (lf 1204357)) (node (lf 1368103) (lf 9150539918246993887276) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 9150503904843137646664) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129789796432) (lf 8191102041038283653128) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 81000834017453136398098442) (lf 1144019866924613656) (lf 7969885257028256448574) (lf 81000834017453136398098442)) (node (lf 7449485359) (lf 8265096207105371308084) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 136353669906516) (lf 7449731143) (lf 7449731143)) (node (lf 140203773386943) (lf 7305676342096147333132) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14161240211) (lf 7084360458003596869660) (lf 14161240211) (lf 14161240211)) (node (lf 12416622757) (lf 1117004865827602486) (lf 12416622757) (lf 12416622757)) (node (lf 14094516378) (lf 9372063008604333998182) (lf 14094516378) (lf 14094516378)) (node (lf 3277119) (lf 7969849206241004863510) (lf 3277119) (lf 3277119))) (node (node (lf 12819112095) (lf 9150611967044938924060) (lf 12819112095) (lf 12819112095)) (node (lf 106115221553312) (lf 136351925076026) (lf 106115221553312) (lf 106115221553312)) (node (lf 135805726941383) (lf 1103503965637296166) (lf 135805726941383) (lf 135805726941383)) (node (lf 98965375074356) (lf 8781532972581023940640) (lf 98965375074356) (lf 98965375074356)))) (node (node (node (lf 2483101701) (lf 85769020735512) (lf 101166881570864) (lf 2483101701)) (node (lf 12416589961) (lf 9150620983040286703660) (lf 12416589961) (lf 12416589961)) (node (lf 57729796874249) (lf 8412724213885960978504) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007267) (lf 8191210127429340741640) (lf 2007267) (lf 2007267))) (node (node (lf 647179) (lf 1117004865827602456) (lf 891820483728162884) (lf 647179)) (node (lf 16040583343) (lf 9150593965840568942644) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298454544) (lf 9150666041026793046100) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3293449) (lf 101164465848332) (lf 3293449) (lf 3293449))) (node (node (lf 10256632915856606773254) (lf 1026906483658768412) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34088820228122) (lf 17046683702) (lf 34088820228122) (lf 34088820228122)) (node (lf 53332690018385) (lf 1103492968507588616) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178833) (lf 7305676349792728727578) (lf 3178833) (lf 3178833))) (node (node (lf 87046200935750735069642768) (lf 810742498040643628) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1613893) (lf 109964048269376) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 134703463465030) (lf 66528037642341) (lf 66528037642341)) (node (lf 123154631229494) (lf 7010528450110397169700) (lf 123154631229494) (lf 123154631229494)))) (node (node (node (lf 188423) (lf 900818886352863256) (lf 891817192172601406) (lf 188423)) (node (lf 783720904639398026) (lf 1144013269854765108) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893214411) (lf 9372026963314640552008) (lf 13893214411) (lf 13893214411)) (node (lf 8121147495) (lf 1071931485487693832) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433759) (lf 1035951066443415576) (lf 972886378143219782) (lf 1433759)) (node (lf 16174686383) (lf 954865381221548086) (lf 16174686383) (lf 16174686383)) (node (lf 14295916741) (lf 136354877866086) (lf 14295916741) (lf 14295916741)) (node (lf 3277079) (lf 909804095912099852) (lf 3277079) (lf 3277079))) (node (node (lf 10671595675) (lf 9150449837458353291292) (lf 10671595675) (lf 10671595675)) (node (lf 69823350956079) (lf 1117024657037197366) (lf 69823350956079) (lf 69823350956079)) (node (lf 7181475939) (lf 1103466581167652886) (lf 7181475939) (lf 7181475939)) (node (lf 3162479) (lf 8191102054232423186464) (lf 3162479) (lf 3162479))) (node (node (lf 2885984291) (lf 9371783753541599313964) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 954868681233039424) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676941) (lf 134703731048522) (lf 15906676941) (lf 15906676941)) (node (lf 954873081225707592) (lf 7305793448880598712356) (lf 954873081225707592) (lf 954873081225707592)))) (node (node (node (lf 1138699) (lf 126450682740760) (lf 111063023091786) (lf 1138699)) (node (lf 95119232770189) (lf 7822320306140008218676) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 8855464088253328293964) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905708437720) (lf 7305631306099873546252) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10805715085) (lf 1144046255204073496) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 1144019866924613686) (lf 3557187603) (lf 3557187603)) (node (lf 136904298930389) (lf 9150666047623862812768) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227941) (lf 6493992586751244533782) (lf 3227941) (lf 3227941))) (node (node (lf 10537361549) (lf 9150539909450900865052) (lf 10537361549) (lf 10537361549)) (node (lf 1144019871287591070) (lf 8855337977568157040698) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 125909316706469) (lf 134700912672800) (lf 125909316706469) (lf 125909316706469)) (node (lf 900814488306286603) (lf 891813892027105312) (lf 900814488306286603) (lf 900814488306286603))) (node (node (lf 10773348923200854310916) (lf 8855337969871575646252) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172896167501956) (lf 8486529200181396406336) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 132507192058031) (lf 828744803935240200) (lf 132507192058031) (lf 132507192058031)) (node (lf 116557293109332) (lf 972878685722574886) (lf 116557293109332) (lf 116557293109332)))))) (node (node (node (node (node (lf 286725) (lf 15435874315) (lf 7969849215037097885734) (lf 286725)) (node (lf 125906229436579) (lf 8412634126500250615852) (lf 125906229436579) (lf 125906229436579)) (node (lf 113812943986883) (lf 9150620994035402981440) (lf 113812943986883) (lf 113812943986883)) (node (lf 1144046262788341966) (lf 828750301493461000) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1155211) (lf 864793387331960856) (lf 118759604682840) (lf 1155211)) (node (lf 130304007577741) (lf 9150485879449511854132) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 9150621000632472748108) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007277) (lf 6272631652368769122316) (lf 2007277) (lf 2007277))) (node (node (lf 792721505079361672) (lf 7527046286976412385308) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12148170899) (lf 1026930672914726966) (lf 12148170899) (lf 12148170899)) (node (lf 136354476007636) (lf 9371981942711529554020) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309863) (lf 6494019608349008805910) (lf 3309863) (lf 3309863))) (node (node (lf 2214846487) (lf 131951865233436) (lf 2214846487) (lf 2214846487)) (node (lf 4362584096) (lf 8486421110491804434490) (lf 4362584096) (lf 4362584096)) (node (lf 9003074083391570215076) (lf 1103490771363348516) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1008900880973791243) (lf 7231979448788838760480) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 1335431) (lf 131948912394251) (lf 7231979454286396899370) (lf 1335431)) (node (lf 15503581351) (lf 136350985551916) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745223) (lf 954873079279550536) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507124990128) (lf 855785093397463048) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 112711552835717) (lf 1026930672914726936) (lf 7969903271426765963326) (lf 112711552835717)) (node (lf 7449468967) (lf 9371900851529957670964) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 8486529211176512684116) (lf 14966972615) (lf 14966972615)) (node (lf 3162371) (lf 765688909446594572) (lf 3162371) (lf 3162371))) (node (node (lf 14295474309) (lf 8412526031313100505116) (lf 14295474309) (lf 14295474309)) (node (lf 531458844581576726) (lf 1035944469373550646) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1576312652513787934) (lf 1103464381204840456) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3342661) (lf 891795194960723990) (lf 3342661) (lf 3342661))) (node (node (lf 12819095703) (lf 1144000075715657756) (lf 12819095703) (lf 12819095703)) (node (lf 5570617411) (lf 8486529196882861523002) (lf 5570617411) (lf 5570617411)) (node (lf 1108016365720846502) (lf 134701583761450) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1026919680147488820) (lf 891800694129475616) (lf 1026919680147488820) (lf 1026919680147488820)))) (node (node (node (lf 9463472261) (lf 864785690750451736) (lf 855780693203468336) (lf 9463472261)) (node (lf 101166882275464) (lf 9372062976718496792620) (lf 101166882275464) (lf 101166882275464)) (node (lf 119310502109321) (lf 8855464086054305038408) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023603) (lf 882780300735184904) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 1035944469373550616) (lf 107759119499332) (lf 1187979)) (node (lf 35737416605713) (lf 9150611980239078457396) (lf 35737416605713) (lf 35737416605713)) (node (lf 1745107) (lf 15033253984) (lf 1745107) (lf 1745107)) (node (lf 3260685) (lf 855760900383555596) (lf 3260685) (lf 3260685))) (node (node (lf 18143619768329) (lf 7084387479601361141788) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816351084699) (lf 1144037459110920246) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332622901280) (lf 1103512759717183496) (lf 53332622901280) (lf 53332622901280)) (node (lf 3178841) (lf 828752502127362080) (lf 3178841) (lf 3178841))) (node (node (lf 123708011454623) (lf 900814488306368556) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042086981) (lf 9371846814931498893376) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196222757368004680) (lf 134706147819630) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 139646432886795) (lf 7969786163542802956324) (lf 139646432886795) (lf 139646432886795)))) (node (node (node (lf 1368199) (lf 1035926877187244056) (lf 891820490707484740) (lf 1368199)) (node (lf 26941055131685) (lf 7379562419573154644020) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 9150539935839179931724) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114800375) (lf 7453160222693544607756) (lf 17114800375) (lf 17114800375))) (node (node (lf 1140957193) (lf 1035953265466703896) (lf 122052770775120) (lf 1140957193)) (node (lf 106114751766673) (lf 1116994970222805046) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769429) (lf 136355548954736) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244315) (lf 972854492306014220) (lf 3244315) (lf 3244315))) (node (node (lf 12550660251) (lf 8412616103305648078876) (lf 12550660251) (lf 12550660251)) (node (lf 96114251522628260181950494) (lf 105565599039546) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789603) (lf 1103489670912180246) (lf 15369789603) (lf 15369789603)) (node (lf 3219847) (lf 7453250305681208459296) (lf 3219847) (lf 3219847))) (node (node (lf 15235063971) (lf 8265006130714777223212) (lf 15235063971) (lf 15235063971)) (node (lf 117111478853765) (lf 125357211287616) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129856929895) (lf 134704670769240) (lf 62129856929895) (lf 62129856929895)) (node (lf 1117002668079775816) (lf 90166933454884) (lf 1117002668079775816) (lf 1117002668079775816))))) (node (node (node (node (lf 548875) (lf 16107044875) (lf 8191327237512327004198) (lf 548875)) (node (lf 12148056197) (lf 9371864818334892130348) (lf 12148056197) (lf 12148056197)) (node (lf 8486430125394151096454) (lf 9150666030031676768320) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9372026984762097385646) (lf 8191075019440519381000) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1155085) (lf 918839882200645656) (lf 7305793463174249873470) (lf 1155085)) (node (lf 1062946280693907596) (lf 8265060178308352278580) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465223) (lf 9150666036628746534988) (lf 5436465223) (lf 5436465223)) (node (lf 69826908110942) (lf 738667311682322444) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 1269907) (lf 8412490002516081475612) (lf 1269907) (lf 1269907)) (node (lf 1482805) (lf 1117002666804314166) (lf 1482805) (lf 1482805)) (node (lf 14967005387) (lf 9150666049822886068324) (lf 14967005387) (lf 14967005387)) (node (lf 3309867) (lf 855785094336987158) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 8486511165991677591580) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389089) (lf 8412670162993851039802) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029942616103) (lf 1103512761596231716) (lf 61029942616103) (lf 61029942616103)) (node (lf 1080958476085461003) (lf 8191210140623480274976) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 1597579) (lf 774704900767711256) (lf 8781505956480817807402) (lf 1597579)) (node (lf 11208532105) (lf 1008900881645305900) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874309) (lf 123158724870216) (lf 57729796874309) (lf 57729796874309)) (node (lf 974931) (lf 972878683709308936) (lf 974931) (lf 974931))) (node (node (lf 7527046280383705464964) (lf 1117002666804314136) (lf 104460584615998) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 12080463924) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192783) (lf 1035944469642133588) (lf 62128917192783) (lf 62128917192783)) (node (lf 3293443) (lf 7453277316283856453644) (lf 3293443) (lf 3293443))) (node (node (lf 116558702723204) (lf 9371756723147742019612) (lf 116558702723204) (lf 116558702723204)) (node (lf 16711622837) (lf 1144030862041055286) (lf 16711622837) (lf 16711622837)) (node (lf 15101321375) (lf 1103473177297993736) (lf 15101321375) (lf 15101321375)) (node (lf 3260743) (lf 972859989864153110) (lf 3260743) (lf 3260743))) (node (node (lf 35736342749209) (lf 7084360466799689891884) (lf 35736342749209) (lf 35736342749209)) (node (lf 15235326147) (lf 8855473085556978401338) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 1103492971191943216) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 105562176487478) (lf 8191327234213792120864) (lf 105562176487478) (lf 105562176487478)))) (node (node (node (lf 1155205) (lf 1008900880973791256) (lf 891809488611885104) (lf 1155205)) (node (lf 58827831877675) (lf 918833285130797108) (lf 58827831877675) (lf 58827831877675)) (node (lf 118760746303624) (lf 8855473093253559795784) (lf 118760746303624) (lf 118760746303624)) (node (lf 1108019663920054450) (lf 891787499989942280) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695889) (lf 15301640216) (lf 1071964470836527172) (lf 1695889)) (node (lf 11216124826914795126800) (lf 9150620987438333214772) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728659) (lf 126459138850916) (lf 1728659) (lf 1728659)) (node (lf 3211535) (lf 7453367388276404027404) (lf 3211535) (lf 3211535))) (node (node (lf 48380659310600) (lf 7822284264148849655836) (lf 48380659310600) (lf 48380659310600)) (node (lf 102816283967642) (lf 1117018059967332406) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101313240) (lf 1103475376589717516) (lf 15101313240) (lf 15101313240)) (node (lf 3318163) (lf 7969732118148251156512) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454609) (lf 1008900880973873196) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926681115941660810297348) (lf 918839884214009920) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 60480320979018) (lf 134703328395332) (lf 60480320979018) (lf 60480320979018)) (node (lf 1116994971498381370) (lf 972878685588357156) (lf 1116994971498381370) (lf 1116994971498381370)))) (node (node (node (lf 79791760533807327459983364) (lf 105557411676184) (lf 107764488405060) (lf 79791760533807327459983364)) (node (lf 26391299309604) (lf 8265006135112823734324) (lf 26391299309604) (lf 26391299309604)) (node (lf 43985633099844) (lf 136353133035596) (lf 43985633099844) (lf 43985633099844)) (node (lf 2039929) (lf 7305604284502109274124) (lf 2039929) (lf 2039929))) (node (node (lf 2214731785) (lf 1144039658134208536) (lf 2214731785) (lf 2214731785)) (node (lf 16174817457) (lf 954868679756480566) (lf 16174817457) (lf 16174817457)) (node (lf 66526426865689) (lf 8855464099248444571744) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178785) (lf 828750302432985110) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236557) (lf 8486421093999130017820) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117039) (lf 9150449853951027707962) (lf 140200686117039) (lf 140200686117039)) (node (lf 1876069) (lf 134700510019610) (lf 1876069) (lf 1876069)) (node (lf 116557561364504) (lf 7305703374689027883040) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 12013887651) (lf 9150449846254446313516) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311429) (lf 139650862661696) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826572574767) (lf 6051162634893771505672) (lf 69826572574767) (lf 69826572574767)) (node (lf 1080976068271767563) (lf 828759099599880230) (lf 1080976068271767563) (lf 1080976068271767563))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026943867054456843) (lf 7010555475006696325162) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 8486457131592242069548) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 8265060189303468556360) (lf 1646665) (lf 1646665)) (node (lf 62129856913457) (lf 828752500516749320) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 80999653353768227677749252) (lf 105560230330392) (lf 8781532989073698357310) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 9150503893848021368884) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 126458065109076) (lf 6375989323) (lf 6375989323)) (node (lf 140204310388959) (lf 828755799320117260) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12013723795) (lf 9371720694350722990108) (lf 12013723795) (lf 12013723795)) (node (lf 434212) (lf 1026932871938015286) (lf 434212) (lf 434212)) (node (lf 14899888330) (lf 1117019159479009382) (lf 14899888330) (lf 14899888330)) (node (lf 3260721) (lf 101165136936982) (lf 3260721) (lf 3260721))) (node (node (lf 6375858207) (lf 9371954881531346681884) (lf 6375858207) (lf 6375858207)) (node (lf 106115624272032) (lf 123157785346106) (lf 106115624272032) (lf 106115624272032)) (node (lf 131407143526599) (lf 1103490771497566246) (lf 131407143526599) (lf 131407143526599)) (node (lf 1144008871808172043) (lf 882793493264105504) (lf 1144008871808172043) (lf 1144008871808172043)))) (node (node (node (lf 7158066364012550996100) (lf 10469212184) (lf 909820590197129258) (lf 7158066364012550996100)) (node (lf 12416589989) (lf 9150611975841031946284) (lf 12416589989) (lf 12416589989)) (node (lf 57729259970569) (lf 131954818023496) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 7305766411889671651336) (lf 679987) (lf 679987))) (node (node (lf 647185) (lf 1026932871938015256) (lf 8781623061066245931070) (lf 647185)) (node (lf 16040452267) (lf 8412724202890844700724) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 1080980466318524500) (lf 62128917192777) (lf 62128917192777)) (node (lf 3211529) (lf 882806691430170636) (lf 3211529) (lf 3211529))) (node (node (lf 116560313417860) (lf 918820090991263772) (lf 116560313417860) (lf 116560313417860)) (node (lf 34638576050203) (lf 868406) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114587295) (lf 1103486371437723656) (lf 17114587295) (lf 17114587295)) (node (lf 3195211) (lf 828753601236353050) (lf 3195211) (lf 3195211))) (node (node (lf 35736342700049) (lf 8264952087519248678956) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161633475) (lf 9150666026733141884986) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642343) (lf 1103512762401538096) (lf 66528037642343) (lf 66528037642343)) (node (lf 1105974) (lf 828753601907441700) (lf 1105974) (lf 1105974)))) (node (node (node (lf 1613957) (lf 1080958476085461016) (lf 972874283515314224) (lf 1613957)) (node (lf 102815948431523) (lf 1035926877187260468) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175202411205714526218) (lf 1117002666804592712) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007221) (lf 8191327221019652587528) (lf 2007221) (lf 2007221))) (node (node (lf 1302663) (lf 16643981336) (lf 999907975236288582) (lf 1302663)) (node (lf 106114751783085) (lf 9372062981116543303732) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704925252) (lf 139653278580836) (lf 5704925252) (lf 5704925252)) (node (lf 3326223) (lf 7453376395475658784780) (lf 3326223) (lf 3326223))) (node (node (lf 10404224882845128286218) (lf 8486367050803601473564) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 35738356244527) (lf 1144040757645852726) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101264032) (lf 1103490769752735756) (lf 15101264032) (lf 15101264032)) (node (lf 3228009) (lf 7231871362397781671968) (lf 3228009) (lf 3228009))) (node (node (lf 1008911880453079184) (lf 1144008871808253996) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907571876035) (lf 8265096213702441074752) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175177957) (lf 1103500669249847366) (lf 16175177957) (lf 16175177957)) (node (lf 12886040640) (lf 7969849213937586257956) (lf 12886040640) (lf 12886040640)))) (node (node (node (lf 13490004101) (lf 442392) (lf 999907981276201030) (lf 13490004101)) (node (lf 97318390292645) (lf 9150449850652492824628) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 9150593979034708475980) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121139288) (lf 6272613637970259607564) (lf 8121139288) (lf 8121139288))) (node (node (lf 5436088337) (lf 1144040757645852696) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 1035933474257109046) (lf 1466419) (lf 1466419)) (node (lf 66526426767385) (lf 8855473106447699329120) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326241) (lf 720658410730946582) (lf 3326241) (lf 3326241))) (node (node (lf 2147721228) (lf 8412670146501176623132) (lf 2147721228) (lf 2147721228)) (node (lf 864796144299262110) (lf 109963645616186) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57181383442468) (lf 134702523744288) (lf 57181383442468) (lf 57181383442468)) (node (lf 126452897726488) (lf 8781442900588476366880) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 55528894275619) (lf 8265042159511796252716) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412634141899923931268) (lf 8855446067257749012544) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 110621361578709332299202606) (lf 7969624018563054534664) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 1008922874092453972) (lf 891813892429758502) (lf 1008922874092453972) (lf 1008922874092453972))))) (node (node (node (node (lf 1335429) (lf 1117018060974129252) (lf 909828291207708714) (lf 1335429)) (node (lf 10846928735012479320070) (lf 9371900847131911159852) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 116561655005256) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129789796400) (lf 6494019600652427411464) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 95118293082253) (lf 918844280247222296) (lf 8191246185913173721150) (lf 95118293082253)) (node (lf 3154468903) (lf 8412670159695316156468) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 139652204838996) (lf 7449862223) (lf 7449862223)) (node (lf 140204243271902) (lf 7453250294686092181516) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12147990675) (lf 7379508363183486566428) (lf 12147990675) (lf 12147990675)) (node (lf 1098979476296319140) (lf 1144026463994478646) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122059885199514) (lf 1117024657037197418) (lf 122059885199514) (lf 122059885199514)) (node (lf 3350935) (lf 7305793441184017317910) (lf 3350935) (lf 3350935))) (node (node (lf 14966595743) (lf 9371972895929856196636) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 139650460008506) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 134701315325990) (lf 135805726941351) (lf 135805726941351)) (node (lf 900818890580885556) (lf 7453376406470775062560) (lf 900818890580885556) (lf 900818890580885556)))) (node (node (node (lf 4630585349) (lf 1080949679992307736) (lf 972878686393663536) (lf 4630585349)) (node (lf 828759099600830600) (lf 9371981911925203976236) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57730333745161) (lf 1008916274808094792) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007251) (lf 855758702970912776) (lf 2007251) (lf 2007251))) (node (node (lf 385055) (lf 1144026463994478616) (lf 7969885260326791331908) (lf 385055)) (node (lf 8781505959783715651750) (lf 9371954894725486215220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461164236816) (lf 9372026969911710318676) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3326217) (lf 1071957875780075532) (lf 3326217) (lf 3326217))) (node (node (lf 86871553228934) (lf 1035913683047727132) (lf 86871553228934) (lf 86871553228934)) (node (lf 32438948806682) (lf 1026943867054456886) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332690018337) (lf 134699301863432) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211601) (lf 7453250302382673575962) (lf 3211601) (lf 3211601))) (node (node (lf 87046201075363972919820304) (lf 9150395803058917769260) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55530505150531) (lf 8265042170506912530496) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454227529) (lf 134703731900490) (lf 62129454227529) (lf 62129454227529)) (node (lf 136347495350279) (lf 7453250307880231714852) (lf 136347495350279) (lf 136347495350279)))) (node (node (node (lf 319495) (lf 918833285130780696) (lf 104465953325118) (lf 319495)) (node (lf 837765199746654346) (lf 7084387492795500675124) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13758980291) (lf 9372062992111659581512) (lf 13758980291) (lf 13758980291)) (node (lf 8121147447) (lf 5903633720499123699724) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695903) (lf 123152416636952) (lf 999910174259544138) (lf 1695903)) (node (lf 132504104607919) (lf 12482723894) (lf 132504104607919) (lf 132504104607919)) (node (lf 14564368581) (lf 139653412798566) (lf 14564368581) (lf 14564368581)) (node (lf 3293463) (lf 8191264172823892541452) (lf 3293463) (lf 3293463))) (node (node (lf 102814874558611) (lf 9371810766343270563868) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956063) (lf 1144046255204073526) (lf 69823350956063) (lf 69823350956063)) (node (lf 6778806339) (lf 1103469879702585366) (lf 6778806339) (lf 6778806339)) (node (lf 3285391) (lf 747685506053357600) (lf 3285391) (lf 3285391))) (node (node (lf 2886000675) (lf 7379562415175108132908) (lf 2886000675) (lf 2886000675)) (node (lf 117111747322053) (lf 8855392024062220468288) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676909) (lf 134703731245130) (lf 15906676909) (lf 15906676909)) (node (lf 13422878792) (lf 882795692287361060) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 106507) (lf 7113981976) (lf 118759604551760) (lf 106507)) (node (lf 130303739125925) (lf 109963242962996) (lf 130303739125925) (lf 130303739125925)) (node (lf 129756131049668) (lf 9150611993433217990732) (lf 129756131049668) (lf 129756131049668)) (node (lf 136905708437688) (lf 7453205258689818394636) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 11879456909) (lf 1144050653250650136) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 918844280247222326) (lf 3959873587) (lf 3959873587)) (node (lf 136903762026697) (lf 9372063005305799114848) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162407) (lf 828752501456273430) (lf 3162407) (lf 3162407))) (node (node (lf 10805813389) (lf 9371900838335818137628) (lf 10805813389) (lf 10805813389)) (node (lf 1144019321196232862) (lf 9150485882748046737466) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 130307497435301) (lf 1103473179177041956) (lf 130307497435301) (lf 130307497435301)) (node (lf 918828887084204043) (lf 101165807829024) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 11611185315) (lf 9150485875051465343020) (lf 11611185315) (lf 11611185315)) (node (lf 1630279) (lf 1026926275271098432) (lf 1630279) (lf 1630279)) (node (lf 140203907735759) (lf 7010438362724686807048) (lf 140203907735759) (lf 140203907735759)) (node (lf 1117009263874179079) (lf 999900283486847014) (lf 1117009263874179079) (lf 1117009263874179079)))))))
set_option maxRecDepth 524288 in
private def p35563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aae35580168d4f1a9c00b522d8cd219f28a4c08b2291450e0459142a28b022c8a246838ca21a0a89bc055226d02ce04380b2815f021c05745838ca6160a231c08d08c508a6033822884c7022c131425b8116096a12ec08b04b9097e045825ea203022c880426181160982207c069081d01ee031807a815b021c05640ab810e02aa058c0870161050603281408b03194c2c045898ca616222c2c6530b09161e329858689c31954270431f8cae0c7a340c6510d0105ae044816a882301a4208441380d2104a915c66922a9448e32b9122a23f0ec488f5119809a4462878c06721e1488e0bf9222a45317743445227829a06f2912c10d028701940a1522381fa021c05690fd015504fe032813e8e171784146422180be1c34110870aa4430a6c07a838305990516032819b0289487e2f0847ea43b067c2a681d2882b01a420a521b8a9a48660cf85388e7744b429c47078e3e1cea371c7650dc51c0e03f80eb04da010404b42218ec61d9c37e87030e2607f411085b1059d1abe00b86af0e0d485e01983faa42b043c01b413f833604fa909c19b01c5484601a83faa207022c881520f856e1842906c4a70b5d1b4e02f8220818b1b4c0624c7d88d231f2905d1af013524c6498835b128d482616d80e2a40f0b74071520581c20dfa901c2af06fd480630c84baa3ff1ca435a51fd87a6112a39bc7670e6d47ee04582ab01c50bae17580e2a3f304140e951f780ce0ab407151f5886212e28f9c03b013547c635c870ca3db123402d83a523d947be02d91ed884a100a8f5c73d097547a607f862a8daf1b5c06243678d1a0d9a8f3c4df0a091b3606286cd0eca1ad403851e580b6051c09d44598b9a1162886c5412219478e35c8740a3c31b3406249d993b227c41b289c4a307460c11051df8d721c528eec0ef00e7016c03946df828e03bc14c86dea3470e0c169518b8a8212f236fc05b0dbe1d3c383821f0022001c8c546df80b61af436f91a28e3b1d7c38e46cf802e031436786aa8e1f1d3c38751db821a475a8ecc2b10c21475e03281a902811c963b187248e671c7c39951afa35e03128c8c337018a46440a9510d818a12f488686cca3ab0ac431151d38d721b12128c33704a147460418250a39f1d1438f86caa39b1c3c3a786c8a367021c07f82832365472e38780170d5f1d3c35746d58daa03128e4c2fb0625471e1ad8384a38b07341cc51c383460dfa8e0c5b30ce946fe8cb839ca37b0bfc1b2833aa32f03f48cb51a5a34a0e7237fc0fb0dfd460606580d12301069e03281a7027d1c263b28708a3771d8c381519b8de61ae63b186b8827b0174062919b027946e617d8310a36f037c1bf519d8e16467416751b5809244a2361c7670d851c4638882cea367014405551b1839a0e728d5c05f235546be36687650d814666075826d059d1bfe043804701551ac6488892903f22662354c6ff0e0e1aa435886b50e624662368c6d1018946668cc80708e5b1d8c39651ad8e0e1d3c39851ab83be08828d4c1a7234f01940a251a5833a0dfa8d1c06d000a04e28d0c097059a467e361919d8ece1c4a36dc7630db5466e36d87630da11c663588718a33300242015197810e05fc8c046d98eca1b628c6c05d23191ba63af86e8a313462437f51958eca1bfa372c7670dc91ca63b28728a327055406291918dca1b3e3b386cea31f0dfc157839ca31b042c356c0c50da21ab436d813a8dbb1b743af8704a31704e403686d923131d9435a51878d621c1a8c2c55d0b9d460e38380c50d621b52388c0c50e221d943665181809e02aa8bfc0cd06fd45f63308690a2f7084489a437b8cb619d21bcc37b01ba0de28bcc5f90d4145de32a83df09c145d60f581ed0c9d45ce333867f8ca20cc433f467d8ca213fc33e517180f2112a8b7c1b30a8d45b60508488a2d719742dd8672a2d3196c349516785820e12428c1b910a145960708538a2c7194433f516183ce00da8afc6630d2545760dc8386a2b706d41c351598cce1a828abc53122994556328867ca2a707342ab515186960d34184825ca29f15b4327514d85e60b7c071456d806200cc2b6514b8142072c0c0514983e20adc12e51478c7a1a228a2c2b504b5450e159825ca283198c1ad8324a27f007401983f4a27b07940f1834ea2770d2c1a7808b03c60ad412e513986da0d2a89bc31b022204b2887c48f0c36443a89ac65706560c7a63ecc7d226a16c42de8c86a26b323c2d98c8498fb31fc63e85b718f144ce8998e5108463932899d12b1caa109c7255131800e000414c8221225f0b3c37f87650e2144b606780df03a544ae21c84211c9d1036034840ca253018c080807aa24f00240028001091e1084200813b0e5e44963af86dca2470c0c18f512181aa036c01b41e783ca079c327511f80d21284206511d8c4618ac158911b8956038a887c0090002108c200910f09751a0e3348682a2330404031844700f51d2e3b2874a83b3043409741d583b2032c0ea46858a021a1288bc6510d09445632886670d01444e08282f4a22312e4887c729221b1d9439e510b8562183a884c6570422162210cc219040e00da883c65f220b13d433b5103856e097a880c1e904b543fe31f90fd8bc21a2287dccc909ce326a87cc65f0ced43de26484cb006d43d633b8631062143ce17f8355067143c60f482b3045143be25984b718ed) (ReplayFast.packedGroup 6 0x21c044879d035a06023cec5470a42152604680890a350d8e094879c81231ee49b6938901221e121b0c2c104e10246046808700fa022c044910710160bfc12793651e723c2474b901f06c60d84048816f231a123424b8548a72717649c2539189f613829c7c5bd271b197c33a5377810e022c1749376a7170be4189537f810e02249bf479da3921e7236ac5f70e9e1b529c4c32b003600ac9be8132a70f00ac00d812c9f8b093c4054ead84d6099c7564e899d1209a47e25385811a021c24253838aba15da9c0c08d011214b428d537f839a06023dac4e725c51dbe3b787b5220e1fda9bec08d01124de29bdc087011206029bcc4c70a394dde2ed828ea55b1254956537584720e729b9c6570d114dc601d806f23a61d7a9b7c7b509ce1ef29b6c02b01a205029b5c4e721f14da602980aea6cf17c48be5365849e0ce29b1c1ef03e2193a9b0c64f03e20d3a9afc083052e1b529aec05f03b61a9a9adc0ff04f202ba9acc10526af0674071535588ee1a229a9c10526a3067c071534f8952104a9a6c19d055e0e441bb534b809601ea627c5c10b7a313a9a4c5b70b7616cc62353478aba15e29a2d33301c602241a7534385920e12953d2a708014d0613391d0a33b18642e6919ca67f00ec2348098a39b09a48e6533d80aa04ca8e6c097239a47428fac29f0b9a47d299dc6e90d8e0262995c04126554ce61578376a66f478c25d5335a3a6025a999c08b056a038a356c05d0d594cc602c8036a65f077413591d084a70a5c0ee826704a54cb624e858d08054cae234826d01364ca68cf82cea64f18641695325834204540a0530789424c1a991c5d126430d4c1258348850f0a1c98fc0ff015d4c7612785e9205d4c6e255910aa633156c2bb531785c20e7298ac331222d4c4e104831e826f043c0b54131826e007409853118bd21a42987c4c722ed4c3615a837ca617131c27053098956183a983c3b1081d0ff62eb862a87e70fcc01083fca60b0be418853038c96161a980c303069d0cf61ac833ca5ff0bbc31252fd8cb64b4297dc203006d4be62908518a5ef138c2a752f58bd2174a979c6410d114bc60e68396a5df0ef427052ed82c61462975c2f706254ba62b38036a5cf196c33b52e585de0e72971c4d525c318bc33b52df8372152a96ec5670aca00da175c4c70a2d0b6616c82eaa5b718042ff92d9a5aa154a96bc60101c54b560e581c501c54b4e08281d0a5a3138c33b52cf835a154a966c211063d4b2e1f284e0a5930ba431352c783c60972962c08500fe4af2961c08501064ada960c6590ced4afe1708394a57b12d423852bb8d360d2a95cc1b502e54ade2ae85d4a30f017c398872d230e1b4400686d2a56b021c07e80e2a5670ea4220840ca563014c05652af8d861caa956c3a508564aae20191ff00e14aa601f80f1086e01c2953d1ff00dd4a9677185951dad4a8e02380ac890f17842435271812e49c40de52a182360c0c0b541e78c9e079c01b856504354a7e087819902f205aa94ec0ed008611b404d529b82d6047428b519d84ce07748ce50df8c761a22869c03d00e14346869849109364342869d0df091e434a94cc0330222044c20a85978b2e167432752978caa1a2294ac2af05e94a4e1da83b30c9d464604182a123214a468c486d2a51f47bc1fa528d8bfe1a7a945c64322c54a26222807aa50f12443ad5285807610c4236806f2507474c04c521380ca484a940c0dd03a149fe0d58376a4fb1764344527b86d6038a93cc1ab223549de097813702220c7a93ac543097149ce1d08400a4e31b0c378526fa3de0fe2936c6d3002a100a931c4ab24c549ae2538414a2370af488d5269894e104a933d19b03794996253840ca4c71a7492751f584d647d2930c46d0131497e2c98ee0a4bb0fe42ee8484a4b7150c0de52598752103292bc03507ed495617f833aa4a7002420052518ca21a22897c2990b1e185c89786d2a3d71d6c8f5524f857a183a926c0310435492e08f8201006d48ee91d8376a4930ea420a52478a9a4552922c33502a5490e0f3821aa4831ae4038523f89520ea4207523d8cae1944199523b857a1a7a91cc3a1080548de0c6810b027548d61ef847ea33b0a5c8ce8252a4671cf425c52318d3a0af41be514787c217748a38580a45f0d4c1c352238d7201ca905c3a907f147d602081dd012e473412951f382da1bfa8f8d1f100e147be1d783ad0c9d47960c8875a8e1b0a2434446fd83f61bf438651e181d6010413691a0a35b013c91151a3a35a100a8d0c07f2341462e03f920aa307017c8c146a980c21aa2128c08304a144ae07991f4a21f12448c547678536468a22cc08508b11d9607c910e8ec7061c8f246df830e1b7a3b0c48f23dd1d7e03f91f28ebb10ec89546858ca21a12038c05b00e101b602d806c80df016c03741538102054a10fc05f043d026e03f809a84a7020c1294155810205520acc08102b1100e0308402812f01fc04b440180c21002202c0610809055e04081568277017409d413980ba04e222bc08508ad026603f8098813b01fc04e47578ec61d5a37ec7630df91d6e3b291e08d4f1d9435347598eca1d7239ac7650e691c7e38f875a8ea31c7c3a847498e3e1d223a2c71f0e891c9e38f87268e9f1d3c3b047238e9e1d6237ac75f0de91aae3b386aa8df71d9c39146b38ece1bea00bc6b3002d)) (q (ReplayFast.packedGroup 6 0x1b60a3926700d9207e806843708623bd440f500f84da026a806cef5004a01a4779cef321793ece2eb925c9deb10ac212841f218e009677a841700493cd612790f29e6317ac780c35b22f93bd603480631e021d747988ef51c953cc621384291ca93c067988f011de93cc60348063226639620efc1df23053c462148f01885610948714ef9853e46aa77ac0690e5d00a62ed8688804b137c01284df00513bce21e90c0805300a400c83f90bba0fd272dc63106251cbe397843b087a4372397d0d5087e4362005c72f0e5a4494368800b0275394e20e8e429c3b018c72a4e0f8ac6160a012c02500324dcc0994e05883e431a40fc06921b116b62d686430b511f460c38f348f5f3c440a38f7a8f57196c347479383b64f0206dc0db00521aa23bbc3a508ad1db63c987ab03f2207a354c5d908c50a9e3d78771054e051c70e84e30a8e2002153c7af0fa2035c3bb80c90ee2075c3b693cb01e6036c06b806900ce019477a8ef71de63bb429c848f0b261aa43f082a70da51f8600a800725550a9e15382a51df21a7477847af81ae1ddc064877103ae019403187af279637e23d7c0d70eee03243b881d700d2019c03187af0faa20049e58f311c22381470587e10b260c8c4028f011c111ebe3e880d70eee03240eb8e1d00c6009400c87af1c1e1f848b1832f0f6213fc09947af8eee1ebc3b847d181ae1ddc064877103ae1db472993cb0fa1394e0348065087a109479581471f4d1f4603480631c22108c70547778662396c8b186690fc21ddc3e880671ca63ffa7d7c5d70b013e9601f806f079a1bec35b4f5d835a151a794d2af0131396e70e8e5b09fe0cc48b186690fc21f447948f5c9cb71f7c198876d00c6458c3f087d1084a108c72d4e578bbe1a2270ece1d0eda3e947d7806900c6395c21290da9f5f1f848aa4fa59e0a1f7a70ece1d1e0b01a4031844e9bfb477c167476d9bfa1f843b691549e0348c42d64e199e0238640a38f4e9c3b1dc440084f30fbd1f8606d80d70fc1380637d83ca9bfb1db46fe8063100238747828e571c021f543b88f3181ae032403181b903ae383a700c06500c638043b887b70292435c1c78e0e9e0b37f419888010faa3c143b880d7019201940dc81d71de93c163b687d51002035c06481d70ee206e40a58fae9c3b01940338063201e3874782814b0ee137f63b68dfd00d2019c83b8fff0d0219a4794c8051ca7164c8454dfd81b6035c34087e18cce14e23b9ce2f029237f23b6c0db01ae1dcc29c80d70192420487387710fc242040318e531e520cc43b64f2980d2051c7d98fa508561f7a3b6c06900ca3cc47948ef508561db23f0c4ff201a1f82873c33103ad435e03280631c020c8c71e47e181ae1dcc06d85390eea1f84402500d804a006419781329ebb035c064806700ca018c01280191c3a3c140a38fff1eba04cc19681d68fc301a403390e721ae164c80647d180d241da3ddc35b22bd1dce27187bb0a8a1dca3ddc7d10f7606e440047bb8cce19fc3ea47af8f7606e43d747d18fa2035c06486670cfe075c0318e0c8fa3009400c879d065e4f24099476d8fc21db40dc87d09f230c8c7c853c98cce19fc27f93c8a79720040dc87d4a793035c06481d727924f2c3ef53c980ca3cb49e48faaa797035c06481d700d201942158f271f424f260a38770a78f0db41cc53038bbe0854981831ea78b158c2d553c38d761cbc2128401001201ba9e0c29923054efe35486d2a77b192432681f2a483076c8e6c2a70da51bae25c8337a4821d02128c04701f601ea0a9c0df019e075a008c33704d209440a9800500224732128c6eb0dd21c3c3638251000e025a1b3c2a906cd473614b91cca7770e3c1a453b98772193a9dbc05707ee0fec9dac4df089d09e6156827903d209729d9c1cf0aa54ec625283b908c54ebe32f8b38a75b054419d53ab88a6173a9d4c845012a20c29d3c87d0b6621ea9d2c09502ed4e8e3339154a74317e49cfc66b0d3d4e7632e8672a73713fc8bb5399878a4e5e2ae8574a72b18bc26a5393878617042ba536f8cb619ca9b6c18126d7013c057525d8ac6160290bc5b5231b156c2ba5071812a11d280ec5e71f8b15842e74f3987ae0fa401b4825803a485a410c35b070d206602980b28fef41c4719841f20f51f9e3f380908fe3021c04585df042a0a423f3c08701160b843e5c20905150d8e8128ebd04d24102048c7cb0f7202441b1878489070234043802f003649742404363a712120c7e2836289070d949c0881486c7034c068808b203a4e041bf409181220d8c3ca87b905fe4e243f88f39231a20a41278f0926ca20b41a9936b104a19ac35085e50ba2157441085dd1056206404680870116120c3fb83e1096e1f9a9b5c6650ac218e28c6d3930fe145e62ec8484a03f19ac8bc4f39811a0224260851c9e130bfc1b29364901709b474b47f1a71202443dc83630f2a206417f87f110560bbc9c483950f7a20a23f8c7f1011612d441487f7849e40823dec35326c91e7633391628eeb19a48b14363a7120d8c8b1476f896a15121b1c0d501a2023404486450cce14e428f4091a6fa02441b1802b003604ba3b5c36526391da61e3857486c74df49bf87f70eea13bc87c87bc812302441b1876f0ed6441c3b4476b8252441c8e4876a8edf0d8c29d936b0edd1de6177862a86c714ec3bc836326de) (q (ReplayFast.packedGroup 6 0x3a2c1788e7e80fb021403f8edf00fe021476e80b51dae176c0418e9f0f4a01f474580bb83c602e612e82b7055618a203ec06900fe020c0428e9f0bb6450c74980811ce202e403e8ee31dc218a42c782ab23f6490412f81a103461c1419a8e671d8a1c741918366816b01fc04180851d3e176c8a18e930bae1e9405a800f017a02e405d83ff0ef63a2c0f1825d04360adc02592a51bea461c3b0477b87fe3a4c042807f0fda37d4031807d254a16b4403407d8bae176c040807f010a39c40418e9f00fa188488182b7068a038c0cc877a8fdb02d405e80bb010a01fc212925f277d1df63d2847110120cfc23287ed0f1e1e9423887ed0b520cfc232807f0106175c40b80cf0f06118c01a802107560ec410d8e9b1d3a3a1c750841922e21df240bc7a508e200343f685a9067e119403f8083102e39ac73684a509423a7403f80831d523a8474b80b5001e000c03f8083084a01c435a8729265a3a9a736c5a9010601fc04087a5067e119400684710fda205c7358e6d01b6202403e815d01c60b747574e6b810201fc8a18e7701c21294250825d04be07c40b185191cd639cc7378645203939de2318035076e4bb41304817902e1e942d48471001a01fc0418ea5067e11947508ecf004239dc2314ecf8b5201fc0418ea10f4a11c40068ea5067e11947678e77894a128474e8e771d2f37c474b8f3b847a18a273bc0b50006109473b80709d9f118c3f1c03302591df63f181f90ef939de05a80bd00fe020c35f8745097a443c29d912d1ced380e00f8021104f09740708462902f1e9423887ed2286202419f8465104e038415b84630762205a413d143067e119412e803508c612942508817810a020c2d693d9100d1fce34f86a50c8a0d1428c45a98f4a11c40068809067e119470187f30f1e209c07e855301fe20243f980850106175c2d4903520663d9c2a092c3102d16a6066914304ba097c0f185a89c43058c28d4e038f4a11c40068809067e119441380cf08c600841db85190fe605f40594827867e11943f6936a903b058c40dc5190c9a0d3a3c6c04f0efe02ca3c1c0cd019e097401a8462801b11c43d2807f01060034413878d0bae4f7440d400d8f4a11c403f8083103a380c0068e2103ea09cc3c14e21810202140418f3f034a01fc74f85d7067e1fcc232807d1f7e3abc07f8287206e40cc9b48019008e40c471084310ae61f8c22582dd094e038a757c083010a18a42f285d2801b380c3d28471103a1fcc8a1800d019a097412f81e305e216a62eb8081010a01fc2d48e711d160d1473fc77b0202090a2d4c0fb048500363d284710fe6450c701881d0bae003405d808500fe3cec74985a91d5e39fc0f1821b04ba3b840258059056e37d47678ee32552163c94845a9810201fc0428e71034a450c749862105563b84771825d0b1e009c0f8880723f6129c2d44e7f80fe02140408e71034a01f412180630c521f6625582b701c51dee042807f1d8a3abc73f839907061f643bd4f3ba2860cfc23280af003e011c028825d0556090a701c7a508e20cfc3f98465016a003c00180bd0102021403f80830946118c01a802107560ee41d88513258a39b479d8f3d015e03ec7a08e03083201c435a872908064f662b085d4a58b020403f914304c2097406682b5056e02bc1a58e731cde39ac323901d8b2a16bc403481d867e1fcc232878f8f1e178c042807f010609cc23985d503ea0ef42ac8584901f129c95947f38bbe176c3f7d2c310391e0e3c187ed8bb6203a3c6c8270bb61e32238c7a508e220223f5c03504511f660fc87d88fa7191c1a447cd878e11ca3e4c4fb0a9d1e1e0e685528eff058c9af4471867e11c404280832586174c97a901d0bca201c3bf939f0f0e4b1429688168f0f4e7c2ef92c50a5a1e1a3c4d16322aa169c2d284a7256608b42c2477f8f2e177c4114471810a020c2e9808500fe020c138861908e10cfe042807f01060cfc2ef85d70bba1fb43f7877f0ba64bd480e85d50bca1fcc40386350cd61a84138835305921f4c9b287c8867f4f6403f80830fd617842ec8789103a206c13882c90fb2020404280830ba64bd480e85d50bca208c40386350cd61a8419f836d0f994f669ef93db0bc24f629efc08300fe4f760fc8272a7b74b0c3c653d9a5861fb23e4c7c906da1fca9ebc6690cfd4f5632585aaa7a70c0c1a553d1894a0adc30553bf8fc24efa9e7c3c7268d4f3698c85770aba320a899c5bf0b72170c6824c59884a3bca629d13318a6179c62c51338bd617a46264f118e5e44ca13bc34f04ee44ea3aec72f1caa1d7472c472f9e221cba9e5cc5307863222643ccb3078e321a9e4c5b10b7e16f4628534998924d24621511b80c603ec88d53c183b60a9410f52a381f64a8a509ca2b078e284a9afc4c70a314aae0d28136a4cf15ac01b51df89ce19ca8e8c3a308ce115a8e6c34f06fd450e0f49142a357011421785730799045608a81a68c13078411446078c0e0384304518380a602aa367c0810216063436750e78cba19d286dc5952399435e0bd80ac8e1f4744387935e9d2701fc0428e92a117065409d507785920e2a779cef3086210dc86c4e1d846e160a40fc4371b9901b60c380ef00d9009640f802500d2018c70e8e411c9610bc7274e1d80c638747298e469c3b107420c8e1ca01b10bc7254e538846394a77ac3230dbd) (ReplayFast.packedGroup 6 0x253e229897b287625e49fa91850bca16b410e92ff129e515c49c5431a81239cc50294491432318c04a8aa3195207e4a188274a8ab19dc2718448a89350245028e732891512e02880b2a893114c9fa944928b65154a25945f287b50f48c2545fa4a232aaa25c4532876508c9fa8cab194e2f64a0384630772446ca258b24a8b7508c54f5449a892515432d945b28a7517c04a847328a651861de86770cea138c21984491845517e63081f928bb0c4417c8b12a8b750ec50a8a17230a17942d6945925fe278aa2cc21d1396515e17c9140a8ab31a450f8cad012a514e0fc9451a30a09d4a27c5e5289b0b04314544993662a2c5538a9f012a15748c285e50be22a842399393077a50d653e86290b5a08cc2254a05a84e20745028985281239cca13881d140a50d42299448a89717949615449903a51244b68a23130525b6a20896ca8932074a11890ea86b4fd4229892f120224aca1a924b08c612949b5943b125150d6229892b1242249c511c3c7256e11cc13593ce940b50247398a05286a1f362298a23288e02543e68cd0a88f282c63d53b9876e4ee2a1ac45328125082502d40914094dae70785ad045618a2502d4351ce62812967c1510a312816502936b288e02549678174a88f114ca21943b2882511663f940b18f14dae2299423147228dca1d940b146528162298a052882114ca22865b287e02540ba817702a206b428c855309824dac26a543f942650faa22d443012a11cc0bb83c7035a154c3da8cf2a8873204a20c1f9062d50fe3da831703f231ca502ca05287d504ea1189d0940b196c5028a13a5ee19da502ca130f6a2812509c7b50626284ca09543fa84628e2a1ad4352813492ca04543b8ac217c42e742a385464adaa1ad42727ea39cc19a8453286a1a2440d8151287218f431d82a3287550f62f292fea8772a64a0791850bca1692a1cca9113721bf604a817485470f1c8c282a308e64f3c04a809303ba1bf4997543788a6508ea089184a59f0544a114173a57205cc9678ab6a86b4adc2e98a911372179404a941904e1209e4138e03026550ce2719116a8630b04315542f82c63cf2505ca0b163650b60fc9304a857130426a54298c8a1462a13ce73280e118c01a8e9f9d3e0972a12c09504e5508e28c83b72811209e0188033104d50864de8ac3152a507e1e3941d812a11caa0dc9bd152a02540b9541985821892a0bc2c1051949c693892e294af295452b939d8b664e72a0ac313282718dc26b54118bca188aa07ca91152650362f89184a81748ac2718e6ea813118ca03c4a50c4550161249403a5460a4aa00c4cf02d2146281ac36d20694ffe3239138a7fb023c14953fba7f64adc4118acaa7f72b0c9ec8ac0a7f3344c1ad8b4ea6df17049b753f789ce4b9a9fac3b10942118a9f9c4a50c211f4e3e986a2a7e300cc0108134a7df17948c253ed85d218aa9f5c1b50362236a9f4c08d21ee13841d593e7824200da756cead12a94f9627a88a6a7c7037c1be483d836a20f290ac08d09c20eac90a53e18b7a16fc62b53df804204b29eec021277d4bbe27192eea7b707442a953c3a53e15429dfc10f02594dae2738cc2a6b30d4c192532789de19da962c2c107154b0e331835b0d214aa601992a5804204ca94cc1d703014a46344863b0d3d16be33585aea4970ee49254e9f85563a7a79fc1f11e7d474617b91d0a50b139c2758c3ea4e3139c663526186b62d6292fc3e124b9492e1d585809d3b0db474e5241894a1832918c5bd0cf1489e72d8674a3a305441a551a1836a05da8c8c55b0b6215d2887d10f196d461e2829116a23719a42d2510f8bd632ba658c5e90be232c273fc4e91cfd44062788c1e9e23199c946475d9e221d72873d0df251940de0da8546a06b437c3515033803e04ca818c0dd03ad40762f38cb4a01f0d645cd4fbf8bd21eaa7b3c1e30b0d3d06280854e9e7f078c2c14f3d8a3218fc3444ee387c2112a770c5090a9d3b7e2f5917c9dbb06640714ed783ea0c5a767c5bd06f51e7e012879e9d8b08342c44eaf878a4d1a756c1b311251f7601287dc9d5316fc9cc4ea5836a05c274fc2b70c490ace0f482b304c53a7635286a30cd64f4274dc0cd0196098c018816a9d2f194c3444e938cce1a8a745c10f02693a260da8c0e9d0f13942738c389cff13944514e7385ca18aa738c2e3052539be26a8637062539b615b860c90d7139c274886a9cd706d42a546eb81e61baa008c29b0021399e07492709ca7083c9254df5831e4642627c0eb2341208e2d990e6902f03cc9e148099d5a3a22403c3c3242d1fee07c93268fdf03bc91347ed89524a623d2c08722351e5e020900e8f1f10ac72947818b66313a3bec0ed24c11dee15793588ecf1764315475f81da4a1238ec0f7221d126607a876688b3126422c4705891a47422d4c5b1263111c60d5923086cf039c3af433f86060d2205ec2b3220102d605a807f010609cc3c040b58f0207e43fd407d8f06380c057400d88e21e9419f8465101200343c785df0fdd00362d4808100fe02143be8e7101063a7c0068edf0f4a176c2eb91431d2601f4070825d04be078c1a28e8b1d8a02f477186a5016902f6042807f0bf612a477088070b263b5a05ac68d104607e43cb407d8b521df4006807d00fe16a404180850efa3a7c2ed91430bae020473887a5019a097412f81e3068a)))) (q (q (ReplayFast.packedGroup 6 0x26142ec85d70bb633444e994208127114c04982a3144601442eb85db0bb202d42fa944902e517d6151809300a2176c2ec80b50269130e3918730826b0254a00817502a2206c7018134854705cc04980510bb2175c151944108a650eca22865b287d0a8e2ec85d7288507de2f287cc8127024c0fb8173078e50520fbc0510bb617640b9938b1391024e02885db0bb202d40b980930bae28e40fb940b146d07de8e0865b1425024e00685db08a60a8c3d0890b078e176c19a845308e6024c3d483c7230a4adc2fa85f10f164f3c26b81f7265e130c26291ca8f53176c51f87a913e20f1c2ae857509b216cc2719315148d1ea61e3845327b2092c40d84d902a2138c752854f19991e862ec85db1412503450742a38bae176c51c943b146505ce02885db0bb202d49fa85d708a60a8c3d087a902e6288c3d947cd85de18a23d9c5d9151905ce5488ac9124e02540b987b327ae2b1a3d9c66308e60ef41e09455150505ce5648a71258617940b981510b5a450c40d47a98f66288c3d447b38bb2175ca078a988f53175c564943b15811e8615180510bb2175c2298a4f14462952151c0510bb6176405a80510bb6114c19a85d70bb224044dc82a3136102d6413881c80a3023473987cd08be1174a0080b5252218043d087a9142e1ff402887b3011a1f741ae81f526091ece04687b30ff11ff63e680b5142e1e84948860108ba02344ba87fd0ff125d694885e52742114c4ba4a1782ce0dd428c86450d4525d68c28fc5194d25064118a168f531e8405a92910bca4e842298aa31f8a2a823d0ce97016a50bc73987a10f5224ac489c913133650b44a047a9a5221794a178453274246147e289988f4302d43e68e730f42114c3d4897513a751044e94a5789c64e8a4e9d38b13a525d69c58b4a8f534a442f29251230a50649c58b4e8f434e8422e808d0f422b0c3d48acb12ea3a4c1b983750ff31fe4071497590462b4a3d0d3a108a61e8433787a78cce1a7c2f287a68ff30bc431547a7a30a50c23d0d0352742114c3d0854f09c64e8422987a728462b1a3d3d0f914ad1e863d08a7714de29c453984e727391e863b38623058217941c59185036a2ada2e9d305127102d605a85d3285e25d2292c23122c5148e2f28628816b02d42e9808d1ce61f34a00805108be1f741ae816d0c5646cc97d848886bb16242c183ef25d10936314835322cd02d62e980b524a2153c271845328de14949739423195502d692880b483cf2854a068a16816b114c73987cd0ba651bc05a81e708a60934229835d19310d7e177839486bb0d740fc9185268e17941de94670c510d76a328bd8849b285450c943d13c5079e2298e730f9a174ca3780b508ba02343d08aa3153e1e9c53540b5953632641268a1109c605b405a835d195607e49c19347077a10cc0f38c2a86bb196c33a835d220232842e08c2086bb196c33a943b0c26105c962838707160d741af82c1058e18a42f291850f561fe465085c50a461d5c36852c5836206d4461424d88ca184c12647ffa58a18a2126c24d0a4b4b9c65c424da8e202d49738cab0ffe32940fc92b7230a06d42a39383268e09342f9854b0a4a1a3421791eb058e0e22a38d2e7143951be65d9423195947568ea862aa3b3188c8ec862aa8db50040b185190c92193489d858707de04ca028c3e100a216042c4816328d7192c89d5469820a18aa2e9ce970ba53b8e2758c2e80a30f8424485810dfe192c771806900a14bee1f792fa83cf122437f845080a3194c1f084890b021624324864300a2079a3d3c6890c7e461428c85e50f4d519e24482c1011e09d2a32c2ef0ecd518e17880e2a8c3175412590f9103a2462a13c2f10c51174e3e68e730ba6509c938946128c607e4928930516b1518e9288a40a8c34944685543782a205c2a13c7cd0ba6114ca13942308a64e2c5a78b512876502c5a454278f9a174ca0c8317062618dc31884d70ae619d2a0cd4632381504697184e7240f4e2c59f51c18f6a330a2e9caaf286e174a873c2b706911e9e0b3914d0c4d174e22990e708ba023456487a714aa29c433186890c7e190428c8167229a18942f285d326421a42873d42315922954a0892c295270bc4903494f877a2a042e093968f9b39cc4a790e728121f345498909127225dca16892298c3199c34f4a939ce6253ca0487cd1526318450c8b29285a32a2630d03508a63184a118bd898c34fd42298c612382504e8c285e50d3e199c596942d143947069d08453194e509c6554c61a74219948c285e50d4a0d4ca0c83848ccb318450a8ca7164a0254332946108e52a4e4a794090f9a4e842298aa3153e2a84528897115262a924b8c66523811f36739894f21ce4e843e6941328ca25c448989a113360f1c0fc855b0af1519622990e7284651269c5893ca827439c229892b2846249a873c81d21ce39da3e6c94f1ce65124a0987cca4e349c4a31d2f725c5504e739894f2892114ca09545f8a024552a2dd38b13a1515e9c58b16a8274e2ca0994411665512655793a127ea0cd42298a052742508ca18cac1158e509e2b086670d3e17942e753ef952e2a44549c66727de1a7a502c97f13760a8c04a8a5508e643e41de83c109c6112454149bb9526208c548497f9372208c4dd494fa84e2074502943112fe248c4bd93f508a650ec4bc894f12ee492c23184a526d5) (ReplayFast.packedGroup 6 0x4e2c0fb89d10dfa2c5a4bbcc790dfa28ca4b9c45303ef07dc8c2496d99021bf451c4905920a17041e19396929f131c27083ab00ae0fda483c96d120d0a8e1b682a28fff159c101858280331ffc00c49379cb619da3ffc0510f1b175c94b46b197a602544f8421d8bae5022102c567040a160a00cc0510efe24dc26394010a32059c00c86b10ffe08743c68915127307e498289429243447c2d6478d97da1dfc263851902ce079c0a88ea5288228c210ec7ff0aba01443bf8937098e500428c816700321ac4229896f0f1a25cc4ca895d122a07e410e9347077a11b427084e30a9606e4420478d80a2131c3bf94010a32059c4b787ff126e0064358893917a22fe44f7809503f21e340ea889b025a06cc490493980a2131c3bf94010a32059c4b787ff126e00643588977146231dc0fc80950f1a0754471812d0362248602a8e748fff006466a46b182a226fc35887ff03cf17640f385528fff24b453b8ea515791ac64968a7702a225bc54b8abd07db025495c41e7a8d2074200cc93700a2079c3ff894f00a21dfc263851912f2114c00c892112724adc41184e3049613841de83ed268e48540fa86b1061208942b581f29243259c49084e309e2153c4c6494f898e1dfc28c89790bb2253c4bd84c708a646142f2929112fe13841de9397268e17040fc89de92ff138c4bf82730b824b9c5e3497f93e24dbc4ef497b9782131c28c815112fe25ec5f8497f89e245ac5fe93a125ce30124a7c5d9098e14640a88453129e46142f2929112fe138c27083bd272e4d1c75281710b8207e40d6855513ed25fe97390f50cf207e42e08a00929f131c28c8151129e25ee2a981ad02e1253e263851902a205d47528317062628ac31a826b0ba91ffe028877f126e079ca0087ff130624e4271894e9273208c97390f503f21ac49d0891692434b9c33b90f5133e19749d086b08fff24dc0f3845300a2131c28c81510efe50040b3896f0ffe24848c285e51272138c4bd92c10d3d25ee2718971a5ce2fba490cbcd0dfa27a23ffc05128021dfc2298921230a17943ff894f09c643d487c81f9139d253e263893989c2015c09647ff836a1ffa490c4c70a3205444bb8c730dfa28aa0f3c051098e14643bf8939124e15744a78929274224bc32d81e712f2247c2e0867325de15d20f3c0510efe114c4a78929230a17942ae892103ce4e4c48f494f92e224620f3d3f50b5a114c314823303ce518249cc93700a21dfc263851902ce500449c894f14d925e62ec83df277e013c244494f8bb2131c28c81670efe114c4bb8aab230a1794948894f0c4e4b4c2a9494f898e2afc97e84e122ee253a4bbc4c70a3225d60a88ea4927305444b789391d4a29a437e89ae92df25049ef84629283033c9ed4939936e1bf4547401980324efa49bc5db252e0142491c5d7249524462eb86228fbb1f7412e490f8bb64b22485d44d070924261be8348908b18a42d68233089d1ff62ec86228ff3176492847f3878e0f1460c47dd8ace3d9a3d9c3c709a51ea65008a3f100e283a3d0cac915322b444038a888f1701641fc46658be2198434745d3a5ee1352239c25d069109ce0fc938283cf138c22741358c7618f42d240b5a3aa4fca049c6470c961692028c45300a21a1c2ed85d70bb24fd404980b5274205cc3d381e7026a25dc4bc893912e225f20f3cca9195e2ca44b88cb8826b4e8409a81e7282632aa0f3d3a10cca46142f2869f0cb2514c4a04135953e2a845288971154902d604980510bb2175c2ed80b5026a079c631897b1432025465481f904e6092c40d83b782a205d20f3c13500a2176c2ec80b50126079c2eb89770bb624240fc85d2843b09d4a2785ce83cf0edc09a80510126175c229847303ce07e43d081f90bb251720f3c5d927ea175c2ed8453143e287495b918503ce092c2f2911b0b5a192c10e89cb06920be4331935888e74e2c59243b7826a024c02885d90bae176c22984730f1607e41db87a1812a51421dbd3f508a60edc634478b8bb6175c2ec847327ea114c50f918503ce17942d694590f9a278a239d3f508a632b450a83b78cb6514a09ac0510bb6176405a809313662a2c4918aa7012a175c54f8aa30bb22a2c9fa8453230a17942f8847315420ef41e19434812701442ec85d70bb61a1c2298093274205cc3d38135076e266c4d28731904626821dbd2711916342ca0f8a40826b01442ed85d901261e9c3438173026a0edc3c585d90bae114c398899d144625ca398d3a10bb2036c04684530e62288c3d047a7903a39dc25287f28f4325bc4b889368e63175c39894488f174e842ed84530f16245451e881d04964f623c5c0db011a1e2c9d085db08a64adc411824b103a24423c5c5d70bb6243c398c78b28210ede34385d902e64e842eb85db08a61cc41db478b903a4b6c3f947318e622a5c5118ac68e631cc451189ba8e63249c40e824b27f50ede4bf89be8547176406d85db011a1a943e984a50c021e0c07141738cce3a4c788869f08c64ec41db85190686193a09ac16d00a2024c2ec93f50bae176c2298173054604d4a2094568547516c95b824b10361f4c0a8836d02e227949c581b1108905ce9d085d90bae176c0b982a3144626ec9f745f586da1f4a151c335140a50c20b9d3a10bae176c0b987a7137d05ce2ed85d7274225fa049c0510bb2176c22980b50126)) (q (ReplayFast.packedGroup 6 0x193428e8923242b128c2314f11869e0d2c15a8f10a3ab272c8e5ca232396139c49b51cba7162c828e0ce5b0bae3ebc63483e907ae1934184830b2242118c28e47f982c61fe428d51a1849617428b8c4e718a9296687c8a58a2d717fc3115167844a16aa89ec4ef25c5440629086a2a1d7175c70750b38bca42b629087aaa06b175c2c448cb965e232c87c4fc5a1f2293a7c7d2e109a53e2e27283c109b13d9e72d913b127e007c01a83f50b093cfe2eb8c689e231f7412e8ee3803e00d41fa4e9d809a090a74bc2130b1129de2b3856514ed3a1e72d85dd0b02160c1ed913d14ed232e27a88ca968b2d142728b0e9cb7192c2b3893e97af2f5c2788bba9c072c8c2758b0499f703444bb4cf5a1c63ec42a090ea994f29441a44c8d804e07cc12c80e298f331e47438a99193931e66498ee3199531d60708c73881a16b24e7c089005a24fa49cc65b1271272e4e589ce8fbf00943ef49cb898e1dfc0b1851d0946272a634c93f1e7e0d3a4e7c129122226644e784c70efe138429084e315522ac43b78a8c98c7128c2528c6098ab2ff433b4c198ac2179c2e84a1994322af25fec65f14a52f662518538979f16ac2d282270c192f3653f84f310c12d0e25a8a8c96534b043274b1b881216b2565cabb15512b0e1cb823707312aee27a886095470d2c1a6808b14a12a86044808b06992a6627a84f111452a3e18982f916752a2606380d103ae4dea53bca51006e29ce0af893e94e3233427b8c2e94d329a485685431f1d29a629f853d1f1529567c690ab0a8242ca528c309061600da50cc9e50ced273e50c89ce941f0d341a5808b0c8e283a521d3ff13a128e61b68396945f0aac12e4a23a7162cc250cc4c70efe058c29a851d1222118c01a92eb127d283e1b69151069a281615b86a093cb197c59849d38692452432749d186da1a8a4e7c4c726fa1dfc0b1851d094625dc29c468f8bd2198c34749cb87d627261d58462937b194c18485670c9d26ee27a88d8937313cc96f49b3837223e24d8c5610be24c8c8be49a183920e624cfc5d724a1266e2c0946b0b1126662eb8e96930b16ac2d3897f895210324bbc0dd035645424bac5dd24bd25be9c58b3c92db17741f5925c925717a42e7862d0d2124a632485a692270ef426c49118ca648a2483c095234121fe1648730904f158c2c247f9903a209c3d4c5dd28d91cc60da838a8dfb50b443f45f58bea16f42e18c448beb34242e08c5487db3a742fa42a38cb6339210ed2e719c9079e02780aa80a317742c0401980a208740b980510caa087401484c70a32059c0a8877f0032079c34482a30f92261432a86890bae24144a784e307da290c9738a4087db241432a86890bae253c27189050e621bf49738c8a83cf014410e84c70a32059ca00877f03ce25ba10ec051098e14640a8877f0032195410e83ed005249442eb87a910d224ac55d81b328351ea648987a9288e1bf442a81b302e11cc63988c8c8f531ea463a43ed8ff2087602884c70a3205443bf80190caa241c10e86890bb60fb44958a950dfa26f21f6c4c70a32195434485db02a21dfc48883ed1916269437e8a4087db195434485d70bb61dfc48984c70a32059c32a86890546054422983ed09c613841de8c6b02e2150c23743ed8caa1a242ed83ed25ce1cc637e8a4287db4e2c58d421d80a2131c28c81510efe006410e8a7512563a9455d421d80a21dfc00c89070caa24a410e8029098e14640a887311916269460583ed19f51cc69d0896d12ea1cc44cd4975898e14640a8897692db33b44118cf492530064028877f120e131c28c815112fe24a44d28c0b1d4a33ea494c4c70a32059ca00877f12da138c27080570756118c070912104ae24a24b6c96d133225d49738c0c93334e2c5a143ed87da29024bfc0510032131c3bf851902a2241c488898512ef3a940ba8bcf012a27b24b6d2e7134d244663a89910f531bf451747a18a161382292c6110c5105ce27e854e8033006402886550a4a49f40b9452580a21dfc00c84c70a324f7448393f508c612943d086690b5a149431447a180a2131c28c8019120e4fd43bf93dd08c612944888977280e176c22984c70a3205443bf896d0f521e84a068aac8f5315743d48313230a0be42f88b348f531ea40fc83150af20be49e58b1f100e2c424bbc4ff222e3cec227496d92da50ec4bb899892db25b44cf497b83f20c524bcc56b0c9d25ce027894181fe02aa49fc34f06960ad412e49398cba337a494c3091211249e2718936923f1bfc244490780a2241632a927c83ef10e421984272179036e06f89408033014432a84c70efe14640a886890bb6176400c80db125a2a5c37e89be81b7006402886550d12175c2ed877f12f2245449c899c80330144263851902ce006432a8689054617649fa85d701b61dfc0468453120a07dc497943b125225fc493894f120e247a0fbc9050032114c02884c70a32054432a86890bb6175c2ec81f72871241e271936e920b006402886550d1217649fa85d701b6176c263851902ce1dfc046845312f225cca24893f120e25ec482897f8f9a12942fe846301c60eac8b8497b8caa1a24263877f12e6175ca24855d0cb607e42bc83bd25a2138249fd43b271624fa4b9c4c70a32059c32a86890546175c3bf8973133d25e600c80510caa1a242ec85d70bb6131c28c815108a6) (q (ReplayFast.packedGroup 6 0xdf415e82b90b5925de9fd897700fa289a4bbc97728824bbe03e8ab2936717642444977a5de25dc18193fe92ef01f48618303139e058c9e9834f1d0e0d4c12589770a36114c95b89b2a7ff058c89d9134a187430c1f78cc327fe0fbc8618c9509ce0fbc87c8b32a7ff430c9fdc3ef27e701f466a53efa39e12e29edc5bd0c3d4dbe2ec9378a5a318b42bb517182fa120230fd3830c3e099c37e49b3981626cc1c3470f852e1c3a861d0c322e24b444358a20a5a34b445549171a6de4f6c273917127bb43d40fc90f9139945c6968936f22e24f6e03e92d127b32acc9e5cb3b285a289a9bcc5f90c454dbe9688a9b26de07e4508536fa60a2c829b0c4ef11994bbe03e8ccaa5bf12d496f52e9a0ee289a970c07d164223048838c9ca5a3058c181913b224624fc013834f22864f4c1ba865725a21a242ec93d90a6a11c49998f3b05e2090a968c65707de4b44969c5e30d114b460b18303227624fc013834f22864f4c1ba884b266602840c08101020a090a964c66319994b162df9382983726840714a77878e0f1460d4a73878e0f1460b49fb87de330a435c1f9260a2cc2434c03114e5215627f93a2854f138c8aa407d82c601f45078a7710d501f60b1865107de01f4263877f26fa14744fd85210a6a14dc33382a7024e1a245058a5110aa117c1a685e306e611c4a1380e280fb01f4187816325d64b1203ec07d10d22aa2237c1f90b5101f6237807d02c629da237c46f10d721ac4fd47a982c61ea2952c5210d254a66185893e9ecf01549264f3f8cc61a425e6c1b910412d0e25a854a961713a47374a95865e1a02547c35b169529d63318a5294cf09441214a0ba6c224fa4efc453256d01f623789df13f6193403e49fb82c64bb428e8cfb17b101f60b1834f00fa33ec74349df88de277a4f6c45f14a1277e43489df10d7131c43549df82c61474976845d19f614e24dcc16306064f4c4e78e8712ee067428d847b03012156184834116851bf62ae85d088df11bc333865102c61bf4263877f26fa1474093852108be0a9c528812910a91bf637e924a90d30c0c0b18a8e8dfb058c37e485fa2b212ac7494855927e0d3c00f803126c6131c099484b8a6a117428d46fd9da64e8c27184ff258a0c2c40d81ad0c9a4bb4290854688df430c2378ed31ece0fbc37e8be7109612c44dc88ce8dfb2f049d184e31616229a2a2c5b5263111be7698f6708de27ec2a2885f141612c44dc86fd10a9217e54a84b1137221a22a2ca7513da50b457c446f9e7e3b4c1f7885f08de212c25893a309c61512237ca6d14ce12c41e1846f268e114c0fc89e312f7058c9bc485f9ece3b4c79f89df179a058c1f7885f098e1dfc28e85210a6a253c23184e3006a151c49f81b905ee25ec4244bcd94fa1dfc5e6852125a62172425c84b09e62c2e0dc8a858a8e14849178e9294cf2784a168aec93bf299c4ef942d15d527ee58589fb285a2a12861c163141d3d9e76993a309fe217a79fced309a2217a45bc3c709b1217e0b1886b13364bb428e893f0a6a0c2c948484b916e217c425942d10e53b4e197879c9cef18ac11c844a9cb74a4c20a4b43a2b20adc12e4a8fa2760cbc8914a7786060cb497049cb8782431486184691da5206e0c08783809e04ca1f7c3ef254a272c3c18a9a8ff34b2460f47838606058c49f80270f0629dc97447838606058c49f802714ee4bbc4e5881a87df0fbc3c192a515511e0e0b1830326de4ba43c184e30ff1267e9688c2e8f07058c72d865306064f4c974834f141e01f434d935880fb146c73b807d0f06037c94c481b8a0e1fe60b193d306ea272c181834f056a450c49f8035004e396c7b393d90a6a1a6c34e93450b4e01e420a844e87df058c4e58a8f10360fbc547881b254a1fe452b899e8ff3058c4e587f919f62d0c743864d1e232f6428e4b4393961fe440d816319f614e406a80e1019e128c8a8936d0a3a0e3c3229162933f267c2a28b4315612a3e3da81631cb6194c18193d306a63cfc5478f1127b6138c27493a311ad3c460b193cb151e0e0478853dba7b6289c1c282c919cd4f6e3339359a856193a547d3cb02c64ba45078a8f09d22242974c30302c644ec9e9834f22464d64788d3d306063c42547c16327960c0c79f87b525d22a3a9ecc1630f4e146a547c163141e2f445478c0ea797058c181936f927e009c53b535982c60dac1c7936d019e1e0c29c8e208f13158c3c4532f865a1e72986c35304960cfa97dc45308fd4bbe18192e9865e4b32634c2110b0929de18185dd18d2057c09289cf14ee16042c183db04314b8689d831ea5b739fc44f92d38372151a968c4ed11994b2627988c0a54b272c187891102c61fe495292c5933624fa952c1630c9a0c2c28e84a325234a9423152718bd24072435c16310d5497e9c58af0a49714149d15229896226e28eac5e9258540ce32391629f8b0d2c788ce87019606749b64e87869e4c341a54aa58bce2a5e164861e9337007c018813292470fa42c2486b8c9a133c3d4d033127d0fbe3d48521054e17744cd83ef270a3a1a40dc9cb1222248c40d8f11152e2a9455e8ad5096a21ac2a24f1193962444491881b1e222a6c2738a59151e3f128e0c0cf0a713c4640d8aa8951f12d42a24a0f86da283a40dd1d5151d15160b1854b0a8a06b42908181103601f428d492382c6175c8e087f91e22) (ReplayFast.packedGroup 6 0x519e267816128ce51a690a851ca8cf145c28c846302c24482a31c15d0a3151865808b0509ce2c3aa09c11f04314f669ec9412a8bb43e4588545b86b22dda54cc3a9289929c654c8a7095a713c45ba41198232193a531ca63049e2b4aa2ccd21049e2ee2a2bc423087a38aaa2ac5830aca159ca29c11f006d27de4fb84e713e551361828307006d50c649c8676a84703340678610a8272dbc1b28afaa8232ed42f88bb090af215c5f64bd786b20d6c56f4b45968a2cb25dfc4e715b913965df8bc517c213945fc4bbf97ae13ac2738bbea80f19845aa503fa0c240fc1c18f80911b0d5444647f99cfe1fe29eecb6506ca2bba9ecc35b06b22b9a9c7c1110226193a93dc65b2821452e17d82f915c1430e1ac8ede96bf12c45af4a5f899e1462525ca4b06ca297a64cc1ab06f92d7e1e084e5218927f61b4927a90b7501c18f485797aa13bc448484da5da38843cfc4cd08c5009e0ad84e328a6009a3b6c4a7089d0a9e3cf8c9884e7327446b84ed1871009e013927d0c82452a013c15b09c60a9c013876d261e09cc514865b13fa19d2139c15b054e1db409484e3261e09ca3b6c2a702b6009c3b6884d09de216c7678856909b287c7678a1a8edb1db41538b5f02b51db6153815b004e1db21f7c4eb07dd009e271802721864c3c13989f509ee2132139c273186a13dc4694273a58a170427b827310c14b16581942d14fd430e01390c2a2af00aca0c50c396be284650884ef10992d7e5af8c9b271e2c825afc4ef11a6235443085bd04e5009e271802687df13dc460402786064fcc03e854f0aae14c40e58179004d0a9e0ad83ef16be0a9c271807d0a9e504c0b1941b1d0d0a9e5af815b09c601f415386472886155a7e7c64d09c12d7e0ad807d1577138c3d4c52d0a9d009e1a5893f004e0d3a3cfc79f11a50fbe0ad83ef0edb138c3b6479f89da30d23b6c07d0aae0c0ca2643ef86060fba0adc7a90caa1db434492c502b6178c8ab821da5ce43e459e415b80fa1ea43b6865528a613ec93e92c528621e7c0ad821d0aba2aec32d8fcf0ce92aee51481f921f2430c5af415b80fa508c0ad479fa4fa1e7c55789b5156a2aec558479f80fa1e7c0add3d90c8e056a962c76d00fa1ea49ee92c5039a155c03e84fb09fa338c61c8a2703f24d1c1e18c6e919716fc673415b80fa4dfc0e68a0f06da2744350815b073214c415888caa58b01f4a2984fd19c613f4513865524fa13ec27e8c3903f24b1467353dd8eda514c03e87a928624f72a29d15300f94f7627e8ab2a7b307341b693f30aa60e641a4853105da47ea4f6c12702c627b23b6d3d927ba1db29ecc76d286231527e7c5c10b7a43e45864acd8b6616f45664cfb835a155a4fec5c10b7a27f23b6d4310f524f6467d864d0c8e0c24093915504360ccc7e7876d27d251460b1851c804f009c999544d80fa510e0e281791d0d491e0bc851c99f701f49ec9247288633ea9ecc7a900fa13f4a1893d8a8930334065837c93db19349be89ed0a3933ee03e8e8719f6511e0e28552a88b033415782b92869510e0bc8556a87f153c2ab853125a950f61d48410a48f01f492383eea87305fc2405435848e4d2c120543182521ea2a17c5b51a31508e01290f90f614a460e68868a2af01f40e691570c82191c7e2cfc50d11455e03e937f039a4fcc1b6834907320b7c12e8787004e455a434c32b25c91ea63d494230c8249f494847a987de508c434942f0f52195c93e88b70cee196c638542f87de21a487c92e7165d50ae9d085f9203e14c4314837328c5508e434941f246221a2968d2d10ce55086a04831ea83f4ebc33b53db878e4f6a7e2c36d07321884350486990d23f14181941b85ee0c4c5594fc59f8a4a46181830b0c9a01f40b192ed0a3a14ac9485419803604ca923c64d0a5a4bb27e2c07d24a2191c326816325da147423d92470301277e52281f915a921a61f7886913be058c89d893f226a266a4efc1631f8921a61f7886913bd504e0ad8cfa93bf277c671514b8bb201f40b1914b004e24fa4efc07d02c60d2c1a7824b056a26e429789df1c4150463318b3aa297058ca17834b069e452c295852f2665503e1968396a81b19a4a2f540ba71629fa434c86902c60d2c1b4836b137121a64349250939f0d6c9a149b9939e01f40b1893f2296009c071845d0a563882434c86900fa058c4dc8e87038a206a9f9c37502b60d2a9edc3c518394bbe1b986010d4128161e285b5272d27ee29886a48c3f16c42f3861e8f4f0dcc502834887df01f44e781630a5a0d2c49f8a171c420dcc01387a72296212c071407d80fa0fbc4fd526789ea233a91ad2e719ad0fbe91a83ef00fa2ccc88388cea46b0fbc03e93f291970bb4071486b8c9213244c2407d9196288403e88cb10d5459e2b492669433176491a49778ad6459a03eca1912ee2b2c03e4a198252286255ec163069528664bb88cb00fa4d84649407d80fa4b9c4bb407d80fa25dc55e8129159501f655e88cb025201f450c50c38b7a15da55ec8cb218633324bbc8cb00fa2af40948976a5c313d442648cba5c24bbc27a88cb2797510442652ef91964f749704abb8bd24f6a465d2e125de232c55d52efa5c2232c62a47a990d21ea2970c07d11964f2c97748cb825225dc46593f725c15026100820f006d501e0bc913aa7ff102c2d548cb92ee430c3da88caa7f7))))) (q (q (q (ReplayFast.packedGroup 6 0x384c048557385ca086aa30c0d501a202340449460a70b06d41c447e79c261f9a779c32f0ee938567bc81471e1d37ce2158ef29be317749c24def9be238546f782671be53856134826b1c294e2611a85aa9c3f4e2470f557181a603440488376a7ab191c9ea556f811a0224322851caadb05bc0de530189be0fe270fcaa1257e0242709c08b01124c026f8cdf11c2609b470f435d8bba0d72ab5c03500660c32ab4c5db24a125e63358978aacf00cc26694f78a3a53dc28b5565aac6095c6535563806e05a4551556188ba14ac28b555f852203fc056555d84120a3217ec2fd06252b166a28ac51bc5556e080934a959b10942188accaab31904343808b010e3ef41478090a6ef4ddc04855538d0e18aa566d5531bb12b162128dd895832b3456085b7158947de07980f11b61306e8fb85a6921f243c03e42d785ae306a166c0f90599555e2778860aaab07342a855539ba60164aa1555183b6553e14c86d2a2234444a61554d912211faaa5c47907f53ca607694c308d23ca2953c0f3254d55260178414aa8f11a4375554189d65502aa2c04d2415550e32986552415550627b85c1118954fe2db88eaaa7b139c27788dcaa7718043125539a92a188aa9bc4ef119d54d633183650d2154ce8008f170646418aa98c32b06bd54be0cf81991485525e1b6885f1d264564a4b8a38a82f0d5487983850496505aa96c445081954ae9c78036aa530db41ca55278a3a4aac28b5257803e495aa92c4b3218d548e02780b2841b08342ef85828f131e24630549589565252751c1a51d4554861fd84fb07ed37e60c681851bf1547e2a081bea90f016c0788297018947861c1829b23c1011e0239486aa3b15743b4551b80ae1382a8cc36505fe0ce2a54c5e90ba1157e2ef94a8877f12ac712401584da005400487010d861acc3cb81fd0abe0efc2ba55178bba162252fc10f14bd545682e85931fe5302622f83ba96db30245b6836515ed544e0738070aa23181c30584ab0d45543e15b8262aa1b524c351500f89fa4552786cbeb201e33a2712c2bd0c191c5e0df86f50e2d1dce3b9814d028e3c526fdcdfb029a051c7864dfb9bf60524712550b806204b2a84c02f07ed541e0858154aa0b4d8c12d5503830e051c8cd550184d20a5c16647e38fc60fdaa7fc32d222d0e961d28495080553f601d806ea9f719dca7cc65f160553de0d2816aa9eb289c04a8c6ea9e700d4019830d23dd263e026807b088e155a4abc7270d9520ee4c7883b0372255a92dc1010336075a534c0f724b529565348a54a9e3012409949978202075a448c4a10762105241bc891037206d441b4891912206cc4a8484390862fec44e81b312bd210e421899703622392421c1b9036a210a93ac42124e953be1d59214a5ff175c97f432980ba017c19454ed8a5a1462a75c52b0a9d47ee4fe833f23f60e526fec0f11bfa01c2a74c2bb0c11484602c92110435539e24684baa9cb016410d54e3865e0844a70d033063d537ea458376a5a316f496854dd8c92146428e83b92429536e5088a26a9b30674a6bc10103a5535687b84e0a9a74f5c19894d1a1e20902a67c059171953369d184e31509532e2ca858f20f1532612a807ca98f06640b5520181f24802366c05b0d99531607c82cf09761d1438d54c3892a0e9420054c18a7e062c3f754bf9ffa0c8c830510186a64402a5ec0f100e152ee1f285df24b952e60fa8244a577191c322816325764bb23d1c7a327161eda8d1c49d03b6468a8cdc0ef0376466c03754b780ce018c17782469f5f0f947d754b585fe0d5419254b38caa52c626d864ea783175c1f2925c8d5f076c35793c0902f123c40b47fb853a1fea24bc521092d121e05484869d8b177c76247a583561e923cbc0eb0f2d08162ef820484430a64110400b80ba002a3c4c6690f11468e2ca91a321b54a9e218803f00dd1d8e0a38817084a44943b18013000a4a9a025c04b22c10b9e172820904910b5e17382d701c552be02b913f025d52b62b4840ca957199c34f82bd1d2552a61068e0ea94f012403d54a58cd6181435054a3844e169aa50c5d726f1527e2c087ff1e71527602b83f4a937073ca49549985920e2296bc5ff25ad525e1ca949585624d4aa49c37106de038a942c1cf0731328e296855289e34a1461384f11945524606680cf0c19523e06e80df0c195236044808d0a39522e16e85fd0c5152262eb8778a90f03ec05754858aca0f742c05483839a4b92008c0eb002152062718556a8ff14242ab547d89de13ac451547b8b3e193a701c5210aa121b61ac886c968b380c5a254798bfa098aa3bc0cd206151be0c0810f2679433602b8132a03312ac3085017a8de30427e0c181023e3f0219ec24f067940561f584889f8f099c1c24fc1811200da7dec08901160d3a7ddc5d70b05202e80a880b1f753ac6a1186289013202480b8e9904da3ef25c6c08d17193a8e0d5834a9d1b3a3480c8eb104d63f1a746ce8d04ce09b47514e8d9d1a09a47e049c386b60d644e150c9a1921a34866547586aa29720b0c16114bd51ce155825ea8c314e428d477d80861df2868c1e304c12e361d5803695a72b4c5bc84eb17192b4e2738ad2892f125c8684a63856a098a4dfca63137d380e70184f128c1501e349915f280d51c615e8610a8b35164523546f97720d545b0546d86b20e1aa35c45f08fd) (ReplayFast.packedGroup 6 0x381c85e8435085a392a85ed0bd08763902703ce07217d58b6093812122cd58ae9d095e5203d20f641e81b30372256241ec83d112d4e4e339862d272531362d98c4cac5343f403e539ba736191433e56278c9a19144e885112271589617681c90739588e17983fca51b14d494656218cd2383c11693c4ac3f06e4a66561d88a24924227473b833e1ceab0dd175048558661b9834cac2f12ac306521fa23e487a86ad46f0525395e3298e569f0b13f498a4e079c0e435278cd60d21e20d22719ce331a3217c468f4e338bd217ac68b4e159a3a348c2f38d208d57385471342fd9f0a3c640a38e32802b076c02f826d008201fc38080150d661aac17e81fa84eb025413a5539993e13bc46c43ef87de228c2778c1ea60354e431547f98ff2267c6494efb89be3c1a731c0572601398677d8e611cc5585608281d6ac2755ac949561182c624fab07cf551e06051c70d560d857208a2b05c1a306f958261aa915cac0f0cb4b02c31f0c8e1a02b01c4fd222d57aeaf586a2ac030db4af589d0abff3cc44ea55fd891e12ea4abc0430796255c04c55fba29a0e62afcc59f28f645d41864c658b7e16f462f4a7794ee30a41e18c64abef0bb41ce55f583021a740d582bd02c60dfaa38c69d095651c26fbc147029237da3b1c48f0ec557ce0c381bcabe3188434455ef8cd614c4301869eabdb0f84a8b55eb872e0e54a4a86a0953301a454c4f0780ae4aa41fc4efb811e398477d826d1e0d57a6949840cabcf007c018812eabcb0ae493f5281819a4a02af1c031006a3b8c1ae83f8abc32a0caefca7b078e29f2aeec125023e459a937c05724dd576e18e933cabb350343348251236a458c807832f2baf04c4aead4f1021e0602852c46d08d64292ae9c66b0d4548ee91d86a2aba32de40dc8b62978f0d541b28bc6ab9f093c60c520fa41e51c41a455cd8bb64a5a2c3d2dd042a161aae5c0fd285f013c0565133908607547c04d0397ae2bc23c0c781226650bc2e085bb1a0550be899942f1a1d54f62979462a85f15bc899942ea677010c074816f267605529eec5db27b954ee0d5901ea93f4b742c253ed85ba54ea74bd49f0ffe4b7479c8e96a7cf176c9f649238ac6248a9efc1b1070d4f2607f8246a6c30b8c12153578bc20a4a9a8c4e30cf13f0e01993de9d67291451884b5141913a627484ef09ea324a753d53d192d3a3e04684a326a139367e18eb31d1e099c75344e9999613a464e48c391ae39349b088c29c9b139c4604e07994210c4726429f80fe0a5c134871083bf0a7c0ef47738ee6381a2c3c5df0b0d2f6697694511d462f629a4c1ab0a714a262f0807ca03712440cb875a9f930af49ab488d80c64f9a436c86d111a0d6c1b288868e0f01249444457892203b423481550dda1ba438386c708ae002404c4fc39f86406c1358fc89f8709b41348fc2a50f03dc9434781a6921e049e48c5a80a7014c5c655c984fe1a22ae3c4e717a9571601f84312b410cde01f8431066d462601e9188a4db0a6424784230b2655743a0872d237649b2ae1c4a5056256a291cc48f083248e2ae0c2ad0451087e191821eab7f166c2d1864ea8f71664a3d510d83164432adec49305521b42addc0ef2b730534037400b80161002adbc02100f556d63a284b8a4e7106493955b38066050aad8d36304c51cce370873308091b3607986ccab5f12a420a5213820a484aad6c2bb0952182aad5c61b29cd130e26185c88233050408b8118a3134624038510d89224432ad4c0630206038aad3c18905361d6aad2c08305421b42998d1ef2661568e01e95a181e601c2aaec0f90c3612f2369c5930da5488615b84a527a2118c01a802904b9077e04181de8e9f1d3c3a14717a4420e0c0c48716a7bb17649b64ca19942391421290c49943106420f8e50976701dc2284bad89de13d46504b6d85fe4d925b5c5db05ca5572572cb6d17660d545ab49dd96a230141aa8bac93b3276457a836516d527661ad835915c5270e5b6835b06b22b9244ec9d91386275c1aa89dc911b21b4446889c910b1824124486d90da2212703cf811c0e052c7775017a7b2405a5dfd3d927ba0d64570835b177d4f769ee84e71dfb2bcc732c36516d13986730826b04ce3992730ce6104d23bf23f5c5a109520aec3f584148f5f1ebc714433781e60cdca73559f806a07b47dd83faab3b0e84996559b990e3412accc48f0a86108425e55978a624a32acacdeb1bb216546cf557380b20fea9b8c0e726e1552e02986530caa0eacaa554e788ce539a6edd5730521365e6cb858f0b26376a6cbcda10b1a365aac9d1cf0975550e0299542ab232b14211843d1a75563e0b393d28d5b1ab4005958d802610027c8c34f03460d22436c86d10dd3bde77b8f911ebd2b861ac835b15c12fbe08d816a973f2e7c59e835517dd562e0819589809a01eaac3c4250832391aac2c42f21a9560e1778248ab03193428e47d78fae008aabfc21121d555f627d8556aaf713d49735573803600b4ab947d781a2031c3eb81d1011202340e9851d0c9a3ef49c08fc181a603441bf8e1e902b3ef404847d79f8207349c085490a4220543dc87bb0fad3f06068802b26fa031c0eb87e72831008e9be8023010e00bc015801b005a3f02abcd37d01a2008c0638087005e00ac00d802d03ae3f060978fc1026555de0118087005e006c0168fc0aaeb)) (q (ReplayFast.packedGroup 6 0x18dc8b995148edf4a6c28d4637986e18dc290852d1142304c61087f90edd22865de86370a5a14844cf88a125b6305a450c76f185d18de618951516ee4eb431b8bbb184253340dc88a08c6f545452b8b772a2a30c460a8e9306a60f1c26984c10c6e0cee967833aa75b1ea42718c1f1d260d4c9d684d3078e30529d6c4c10c6e4eb4a7647698ce618b432f876915fd545661b8c311872468e2de91a2aa070094333852d1d264ecc1b8950d18c6590c3c3929a9dc314b477054bf896a4312a5bc6671d2658d42a94ad395a62dfa9cec521273a4e8458442b584c6543c15a86a0a8a7195c93e5421a68627d2541ca8327162c1a78ac32b05c2082478a4b7d96f616f45be53e184e648c29edc5310f0d4d5e2f080a90521468e9c68b02a3232c342de8b0e97872f0c2de8bc4a01717e43e64fc7a746138c26c4f15849246d41ce4f0589de229a53dcaff271629ea777c0251c0a0bb4b1f4e61878e4642615cc2b27b631226f7c30b060604b240bc4fd0f512046296869e901b0094a10480593a218ec322836d2ba61a943e985170d120fb42ec92209007009440e92ed04ae5982400c19902f207423fac3d909c11e8ea33817f025a04c4089917680cf00940929452804b019c01287a3065a53840128067066207d43d1802500ce1dd440294b729c620342d488028fd3141c22747e587420f2a3efc3a123451f5689288168f6f00f4a8147719cc2051c6f74025804a1e8c19780679022019c3b847b1a176402c2c990a28ee33c143ef40d986aa3f1c87940d781524d5a012c0250ee103260c581bc80d3138c87c4025804a1e8a032d4bf1e29018e1818abc804b009440880630f6e43e427787f480c7035c064806302520742031c02510220194031877300cf138c87c87b6804b1f5406c80d70192019c03280630f3a0df4012868510021edc3b881d70372583c35583231ddd009606c80d70f3a0df43ea879d00d2019c01287b10fd20d6c9f091630cd254543f255058bb64dca9f0c06700ca54ca965c64f068e541282ccc410b7e33f2702d4932bd52dce5b98e551c0a436262cce1521752e2615a86dc96e73164ac38e4e8c3b18745b984b516f9187625884b71711173e2f385cf0c3940b632284ff25953b7685d90a90b9a40b254fc6150c3641622fac5f51a164f8468f408981123b72548d5e1153e0f045484eabace23aec07c8eaaace303ac076903cacdf110ca1e5585888601341d4958500f559b61fc83f52cd7177470756698752110cac2c0cf0819437620e95848d5b432c86e841921c5003e07c966880171ab4007800aacd303dc7b747338e6604ea3a7d6590e9e17da24ec49d080917de249829d0c3217da8e7c48d08d212e48e7809aaccf176c31548c389d2230ab32c4090125598e3279661899e133401b565f96ba303c1aa8bb6acbb1784244565b8bd242dab2cc4930c3212f2b2bc10507220bd2b2ac557033e153ab29c4f711a93bb6285894e9dd7137c09847d18fa206140c68eec8fa31f4477555ab894a118a957c0f9085e56aa94ed273255e4a723ecc08b0fb1479604091e49eef02048c9434383460d0c5f7493192623ddc4a545cf88ce173ab28c36d0691593e00c82eaaa57018c024952aac9b07e48dc564b809a0feab24ca45148e3b7c51e50e5964221dc2778b3aa0a7439430b9052ac8f347469185b11a25591651e8a450b6228dab21c52b0a35590635094950d4538ce04182970da138567198e14ac7f0e54a4d839cac7b18ac24280ff2305085e2ef8217040a3ce2b1dca7111ae30e42798ccaa30712148c1847eac73033c06f81d0a3bf4e44265812c862b139c26c9395062a15cc8ef519f8f2e467c8cc4b81a8b62e029c9c5c12725542600d9508a20306e4880915cac6f1a9c37c81fca20344042a35635833a48eaa3ac0870515453e951828a842f160496e82170b1124c67bb89309f5b1e04843420b83fe082c01b4f779eee3eb44af514ba2ea0c34adf4fad86ca24ca524c41700e10d661ad835914912996a3a8a649eef0d641aa8944980330047b886171f59300630d86151eed2fd682f903b0c3241924c8cbef229e05aa46fcc01175251b46884899834648ea150c2a505423fb241ec83d17ea26440d888de907f238444c81b5107d3a2667e8e89135125368a58312906b20d44a681b912c927769d8851693b327644ee52f982a24be236ec6470c821934ad84339a4aa0ce491b86dd1df1069e08b81a6ac67192c323864d26c60acca8785a6ac63197c32d8b3ca2a32a848a840e9830a03a2a36c1b928d9087e152821eac5f126c202559981ee5662ac3c4232b0d559e22f9566aa0303aca8054878106521aae5c0f100e5480624992009cff00c473f40278ade009a0adc56f02b5063e27d930e8023063c0084777892a1ddaad1c43d2b4549ce2479272ab8717849b955ad8b4256b2acec08d2b850efe34e83bea9fb039ca7e55138076544a736c4a51cd9519e0bf95ca8097018c0254c8d86123232a03d169280d1b3e02e86cea65703ac9954e7f803a519a42dc30310b509ce1f78272933f39fc4cf4a178a6e285aab6d11f090922164428246a1af03f486b516180aa4582074c0e92ad94dae096813100ae4c2a994c2b7258d42f60759329012d392e20e959c8dab065c34686d49c0f175c2fd840b26d532867038ca10852108420d8e429c0f) (q (ReplayFast.packedGroup 6 0x5e45219139069a191c01286a08f6f27ec144836d154226843db47bd8392070c012816306991ede14482df0caa1ef416f86550d12178c14489fb0f6e25de17093c68f6f27ec0e6850a851327ec8b9828888d711ac3db846908ce3ada3dbd06908da3ae2235cebb20fa11ac83545af852e3fb2144c2df098e1edc16f89fb05121e1c32a868921fa05b44bb85af0cd6142cb1d87a10f023ec423b90e301ee33d434d8697072e0e64a398ac3046237ea67accf5185d16be16f865513f60a24093812921fa490c3db897703024dec09087870d1205b4285963b0f420f6423b803722ea4d8c17581a50a6a10342d786a107320ac417680e28b5f50fc34e80e51bf6459c2d74dfb8f02438480890ed1dce3fa48fa9038982b55c4a1f497785be19544fd8289253e1e1c34487a108ee14723dbc2df13f60a243c381270caa1a2487e8087232e028423e82510f6e191432484c909b643dcb1d8c151bf61a841cc897f056225dca884dfb93f60e040b691a9287e1a7425394f30f023ec48658e591e5e051c0c3803f23353056b1d869f28aa489430187811f6233d472c8f2f028e22923dbc6550d1211f43d0428985be578c6fd89fb05be1954344838102da049c8dc86450cd64894285963b0f421e048718f2f24ae4d1487082891dce11a460a4289a8ce09441448fb11cb21edc7f451b985be131c8dc54f3844a16ba8dcc4d71bf6142ca7949fb977a30dc6fd82df13f646e409493a309c629fc32a96292716562c4384dfb9bf646e23dec7bd1861578e32a92d2a37330dc8dc8c312bc616f461c55e3a44e4e2c5875231a46230e28dcc2df025229fa4fdc9fb17793dce8dc910103f221224fdcf7309ae27ec82c95d1a3922172ac5cb0525be2bfaa79c65509c2049c944d4f307ed21765408a4d2c12217282cc88916f25744a664f7393f637ee333900f05bd2dee6fd8f7293f727ec544928893f32dec4fc8c44983b316c82c88af25be3072a4bc94f05d5511633c8bc518b622bc60e92df18814ef611293bc93f32f045838f3513f14a2626b89fb05be0ccca2292890c921324b1d850b1f5a049c87b822513095116335963b0a163eb2944c2df0caa048409389fb09ae4a2401b917522c20ccc9f4c24516fa0902944c65529e61e82942c5a1048545b6122958b04812df6081807a94af2df45bf4a39aad657a24fdc52d09ae27ecae987810666418c5de8b7706aa2c0a4fdd44709ae0ccca22837689af04a416f431581be182a16fc31509ae0db455082df13430cc4a4b47698a6627ec94292d685bf307c18a84d70ed2268451c82df026128e616f8a3893f70bcc4fd49a1862a135c3b4836d15420bbc1cc81cf038e4b5c31442df85be0bbc487c36d15420e644d081c325ae243a16fc36d154207341cc82df14ad27ee89e92d713f51da69f48c79062a135c9f4876922da4a24098529bac4e0fb428b5289a7d20c5426b8769147245b61b696292512195c320863b06924fcc4e886a1004a3c1c8b64a3986da0caca948a392b1e0bb40e9520985da48223b4d3e90a1a4a6c61887692bc316f461b55dd839e155aac3c1cd28fd4fa618a84d7100b14b4402524ba74214cc9f444d789ae307a60bc0ff01611f6604a8e8289af135c9258c16804b00943ec4089804a0222702c0251c0955960129662aac70094b305161804a4582a99c0252c81082e012820a842f009410b5497804a525aa86c0252c59540e01295eaa9ab0094b005301804a4c02549c0251525527e012949e8b0f00942c34e8f804a3a3aa67c0252bc54b6601292d8a2cf00948b354bf804a5772a5bc0252bf5014e0128052a6630094998549b804a533a7e4c0251f910b5e01282d6a92b0094ab25493804a558a96ec02525b948260129208a8ab0094a86544d804a5352653c025194d50fe0129492a8570094a4d51fb804a47ea96bc02525ad508601294949d2f009474b5413804a51525c6c02517195026012941293fb00944fe53e9804a50aa9f0c025289927b601289eca6a70094a044a51804a2942551c02515450d76012835ca68b00949f44f39804a3ce2999c02526a54b560129332a58b00949a2477b804a1dea16cc02505b14ad601292b4a4f3009496a4e53804a394a8a6c02524f144f6012914ca23b009488e4219804a0862071c02501c500de0128036a1ef009487b4c1789ae31e4541d4fb187129ee2ed937889af135c60b8a7b0ca243f45418fc7a58a27d253dcc1709ae2a0c53d83c71f8d305e76984d69507135c7698a8289af135c5de4a878052056a26bc8a309ae44f454382731cdd135e60b83150cae49f461893e1114644f461589690362135c0b884c102a253b29f0c657005209cc0ad53ad84e619e260bcc171da6502c58152db92ce4f7c45352cf836a2d0a94dc3f3186b316c60e8c2b297e310260bcc3118724f8461b47698ed230e252bc509133f0094a1f47bda1fa009a3cfcc5b178a4d0c4ff4315862a199c33f8315249614b4a5b46378a5a53b43cf851a862b307c31b87bd0bb24dcc7708b77186230e46178a7f05f60c523decc1f1dc218dc5bb8c79133e1ef4618499f986230e42ed87690b664de461947bd98721da44fa85b3186a2c0c61982ff0f7a407a3c3c52d0f0d18dea8a91730c6d22869c095028c6f18dc92595148c6f30dca8a86370cce14b435183530ca243f4a108bbc8c6f) (ReplayFast.packedGroup 6 0x170c64d4b459dc60c0c49f817928fd13ae27583ef04220fbc41383bd28fa3e3a52cce0f0bba44fc52c4ad382ba14b491d4a59904e015c09749f7a91e0dfa278c2112cd513963378b4509e213944fb807d1e6a2b4a275d47d09d643d453f44ebaa8241a42e184eb14b1550627590f587de3e2e87a81f51f16209a834c99907dd3e2e1de8f8e87df0fbc14485c30b82334c1f782892a82170433587d726f217e49d085d920d21f34b15924b1f1643e45924f8b8b8243e458b8f8b167d0fbe1f7821cabf70334113943497533c245d445318a62074403c961c93bb192429689dd102157ae06782f4a807500c12155afab5e49ac34f405187b60142af0cbbd0b862faaaeed38f025d57462b193c507522612ae3c2f107f9562e1f284fb2a2d54de1089454aa2f1f5ca2d953709c116062ee951702421602a9bc4c9099653caa88c0cf015553ee17091b0a9e7084c1018036a95b4cf48668584a8bb044c866545b8b0a192427054558fae47662c285650ace38ea509c93923b212ac50954458a5e154a2c1c01d07e2160c2c0d4850ca61f5c2c086490c864582a1bc2730ced2f2e4f3809517954f96ad7862297cb43d455348ddab8e2f9241dc83b036206d446e4589a42a00622c1c7d70b12160c1f892dca78715b49c753ab8ffa17649d5963ca7671f5cabe84fb2caa58e4549957d0c524a043084c97aa6e3252478c819008e114245cc8b9279e23c2468cc9709de234205ac7fd0bb202d4b1e4ba38b662ae4516964d17454eae2f293aa91b72a4c12148c591b6139c462539d89ea23429bdc1f91e8d4d860e98398a603312c2dd8d06a5d74d7c25192a4a5b7070c0ae936ca3f71f5cabe91fb0f914a962639526a53b4334a788450a46343dc32752278fae4ecc07151c1819647028fdc1cf0722453431451f58caa131c32751d187ce2eca8c8d1910c5146e69db844aa347095c1465191aaa651ea8bfc5691c7704ac71d51698a72069428e40a18142038a870cf13028e38b2834c5ad0b4e129ca5650598246459a81cccfb070d408e3eb85d90a9e4c042ab4e9d80b23a727c0cf8109ee30ea808c8a30b82233a7e3d2790aad3e0647785c1116126ee4dd8ccc9ee7131c6fd4f1d8816038a782d5dd01c53ae612790229d6f22442254e73999213d446a4e6b87aa4e4271dc123006d380e302860301c537ee32a8055248533d603c936098cb50dc1a54c5d8536406a432cac92af62192624ce13060644d4195913b02ce47ec61fc1cf2bed30f61819135185f083c616d13b1847043c0974c1f93fa329a5e3c30306564c4a56dc1b11041208e16091c686730c9461c4327833a45fc0e9432596062b6c1928aeb16ed0c9656d8b0329f62ddc5e38c1f09de0bfc1b2865f064e0c94411833896f30e1c0d68b78978f3c146114bc39c0645a25c0d2e7051251725bcd2a50aa12d8e05481809623089c1bf4aeb86ca457c290925502a24d7a542ca852bc230c2542c37b05122c44542938c95b70a2461d4a858512312c6328c5c950330b46148bbb139e27ca4fac9f515022baa036c03d00d92a064fa8bc716c527d65c0835528b62c4242ecf1d1c76051c7c6428993ea199c33f8288906b3f0c90a42dfa6c60982144c28910ba27d433382df201e01f45de8c2f2746138c54288352999217614482df13ea30c45408bbd2746138c333900f1da630bc7b9885c9503199c807905916c5295e29b8e9303464d7a4fdc5db1ce527d661c8c31051227d47e3428993f60a224fac28913ea30c416f812914ae27d4526c65f1499295e49a8b0510e213d40d9939d0a8d2936b1d867693f7573416f44d789ae228a4fcc52d2c9d135e61884d7051230e45de81b1070e0d4c411901f186527d66188289104630cc33585f9102125962858f8089af2c0c26b82df051230c432a802912c729fca1689f489af135c4b1428993f2502c4fd89f912ca0a2449a8871160a29340d9817102a2472456d92eb227127ee16f88172a2927e64b2932f2a29259ea8886a092cb2ef44b293a3186e259c4fc8a57186229fc54088af03620e1c189817106a647424fccc370512259c6188963234622bc0d8838706a650dc9e94967977a25949d1828912ca27e44fd896712ca0b7c61b85bd0cea18b42ba8a43877a4c2a4b3c965051227e46238c49187a4f944b349f993f20b7a4b3c96714862f0c61e4a818b7a489a4fcc4c729da14b49e14965977a0b7c4fc8c3116f213f42718965150a22940d8838706a645642f28c3f0dfa092c19f8b0527162a024b2c2df16f213f4144896496f3138c5bc8c3109c648c2620c1b120ed307633591670c9d2f0e0da8e6b0c360e2a4fcc9f90f3a3ada542c1b5150925962718965106a2a125bcd41f18b5295e144896293f30b7c4fc84fd177a416419795d093f32de419995c3183a295c4fc85f523222f0c61b85bd1e6a27fa60ec28909c633d25bcc4e305be307427e832f177a199cae8888922022de24fdcbc5188225a44fd915a983b3ae414484e3288a295c6fd9191178643e460e4f2f85aa0b8c0714eb985be13f475bc4e3150537ee5e08b0706aa4b6a67accf5178a22bc4b489fb27bd33d6a7c8672948719e462449fb96fe2f141aa8b0e92ef03cc95647b7a0f23af4841929d20dd0a264fd828905be1edc4d0865512ee155cb14497785be27ec14495e312ee26861b681c90386)))) (q (q (ReplayFast.packedGroup 6 0x2dc460289f1181a1ac42ae824f04e23a842e880f90e9d0a8e0e783b705461f5c3cc932706c21f24abe8a67033e58e4549436188b2278a163c1cf12e10a8e56c8af515f227142ae824f2756174457685e5012a0d843144175839e19bc12683b705460c0c0ba82c709c6230c4dd930f0a7e148e41185228a7f1cc41a9834b02a22cc427a92b9275221ca163c30325ce210c1c3835318c905d612683b7039e0a8c3cd85d50cbe19dc27188dd13764c3c0ba835322be1a4429085e526160bac79d83d527ea4eda0bac3b7261e093418181cf069605440b88175106e2f2a151c1cf0a7e0a8c16382c10a46210c1c3835510da441c5d245238a464b0a151c53f039e162c30982a30e6221b42e284f5168d1cc61c3915b036221e22e2c86d09ea2b82151c2a30b890b1e8e3838507160d540da8ba4854719dc973863105461f1c5a887c513ae2ba45a382c3058e093c9b281b50a8e1bf436ac49f0da917169738731168d14fe0e783b70a7e175432f889713ba17122eacafd15e655ec437453f910e0b0417885d50cbe19dc271930f016214fc11888970b8a457c34885210bca16b49fa82ea8a7f0de40ea88970b8a457c75a8f790a7e05bc8de8b68912f21b48838e6517f5221e3d5865f11ba19da3d5cafd15e64fdc577479b8fae0c0c89185812276043c2fe822716364d4a3ccc897108e3c2444345d595ea271456c8af90aba093c2ea827108a6025450c8aec8b8b2dc457e89f116da30322c0c30322461154b05913a88b32d947848bdc88ab0c0c89192c7069109d602a8036839f09341db87d7201621a4195953105de067413a8201041e11540e790f703a6033403c845889cb03341b4936088eb579c05c445986fe091c181919088ab21a4a98819d291630f41bf42758482448c588424d876e09344ba94a11f660ef487581f5082e162c309856f0b8a1d4c3aa873712162abc13a8455125e116448e90f91042304c1ad84e3035a2f0c49244598fae52844978901155e3ecc1eb83e921d6381cb1192ff0bfa4b1c60f8f09123511561db824d12ea52847d983bd21d607d420b858b0c2615bc2e287530eaa1cdc4858aaf04ea175c2c0862b0582139455a91c7135d09d652789190f361e644d68a5d012a196c23a941d04ea509407c845508b20a5c3d5901b0d21242e1268ed721d51606a44824d949a29ac2c0891d121617e4126901e921729ac5268581123a246487c84e30cbe04c44db89f3125d16065268a6b0fae16042fc901f0b760d4c4e0890b14dd27068ad8a6c8b030edc2c08131149a29ac529865f0cee138c4db957d0f9247440d691df02e20f5426e815128d126de32f867714c227044d78c13136d29865578a9d157e29bc78487bb14c21484b274a9d8cbe19dc55a8c1314d929ae52683b7026229ac5294a71959619da535c65f0cee073c5654a4da7162932533c7c9216618a2526ca011665073e17787d709f655f4b2a948b0c52073c3c64a01a88227324eec5230d21243e1ad903890c74a1422545bba03e4e840d5924b29bd16061db85d926f216042ec83df261e122427d86ff0896102c8c0804f025a14e452f4581a8ca17649bc85810b76197c33b84e32046218c5538a6b18262a72431c5d926f216049c585bb965e4b9c32d84e320462c8c88288748b03160432f938b264e19dc27184e72046218a2c0d2e309c6139c8118b3089cb2a3431582c104e90ede1db85b70b02139461b43b7876e160461944e58fae0edc2dd84e5121e175c3ff82111f7615944ee865d1c7619bca1b49dd961222a487c84ef1c763092487c4e5076e16ec1448325121e30cc2d98561260217c49b3930d0ba1271e2eb821112db0494a09496b8bb62dac10482e521e2299c14949638cee24d632f8b348b7716ec2c08a7e921f0edc6268c448b774e2c58185818b76170c1db84e519b50fae1f5858089cb266427242e985d2243a1f7c64313b90ede1db855f07dd1e362fd80e287df0fbc3c683b70cde573454243b787de0edc0948a70876f1e341db94f90cee138c3d4878d12c62e041db8b0329f219dc2718c372bc227cc50088b1188225aa1dbc78d12c619bc1f78a8512da29344e38b0d126a2bfc1db8b0497030fbc3c6866f12c62a145a28a7198521e34a0543b7812a4af422984c7076e14724b1c99914e22e04271867112c61e341448b03177a27cc7c0496392c629c43c68c270649258e3c68c310f1a258c614c78d1605309e1778c490bf618a2609c7bb06b614fc1c34a7194e22e063c68b8096f3178494b4b758a5a2dd23c6c78d0b86594c5bc4bbb87e20f749f08e3b044a07cc8818c7504bd2de62e1878d283d2dd61a186a2968b1f5ca9b917b16030f74571c3051c751e3e6f9878f201a390255dd4571c5a10ac8394a8184a209223c6c4e50f1a0fba53ec1a50a71296657a8b3f16a221eca368ae293e70d6c5bc493d95ea24f48ad8b3e92c3131c9af88350a3913ae3eb866b2b2e17e480f8371227a18a2272c4e509ee4042272d0f90b822cca1f7c3ef0abe41a41f785630cde13ac87a8b01184e27cc53e8c6904220ef470785dd14b22eec4b084e5168a3cd45ba44e589ca43e24b0c9f3182630a44b0907121f212d45408abb1841296627590f51602197c3378a592b0e44fa52cca7d07de158c634821114b129f627590f514fa4e2c580513f98f219da87ad06909d6) (ReplayFast.packedGroup 6 0x2ff453845238a460edc32d83e5124e4c2a32dc937106216f493392068a47472c2918c5489cf196c2738b20906305945588831126d225e0b28ab0912b16f4555488789c61d3a433c16516710f3e87c8880802f005c39383ce90cb555c33b48458cde230c87c4833a7162ac23eec5bd0fb920c60b28e729047336c2d98cd28fbb499c66147c782ca507a3d9c5e91a0d1cc612b93bc8ce33c3c0a58e2689130f7c244416593f60592317c5b302e9160e97983488a6343c414644e5889e114420483fa86a30b942ed8b6b21e20824a01424d82ce093428d864d1d4509360b3851c82eb270c572416582ca0edc3178351049a04a40ba424d8fae13ec4cf860105ba18a20bac3b706a205942c1817500fa1cc43d984e482cb0d443178175076e1f5c12685310ce2175c1f28e972b8e45ac9f691090fba038c0b2865d0f8e19dc4a68aca8f8f05d41db862f06a2093429886710bae19741f291090cee2b2c27a8779a71621da298c7c909f655f429985308ce305d43e38cc30b663312332c333110913965d18cc2849b0bbc1fe83b70c5e0bbc3e281750cca19c41a887d70ef20db41cc952f049a13942638079284e1954b2786971bf6274c121830904511de60ba83b70c5e0d4433286710ef20bbc3e28fc30d524a923e3c65d0f6619da3e2c5ff0c511ece27a939d0f5716cc46747698a6e0baa1a8c62f0fae1da42eb916b0f5618ac549853325ee1cc20b2c30b06ea05941a847ab82ea197433788c30ced1da60ba8731192e16cc46846658fae0bbc31486010bfe1992256c53508c2101c256473182ea197433b46658cca489c0e385528ccb1a743b4465d8cba24d2317c1750c5e175c41186648d631f5c3584665876e199431787310b07175c3eb8faf0b06048496e46b18422504a32dc87909de2c8a317c1750c5e1ecc33286b10252196c2d9938b1591196e4328a3e8c5f19943588175076e1f5c31787c909f64744b2a91530a421f1c0b1865a8c5f1ac4317866500fa05d43d5812910621f1455b91c9174120c62d9883110a613d45164831a85a2ae4abd88668d6305d435888330c5d1ac633281750d62221c97384e30a9e148442288310b66325a418c7bb106121169d3884509de16cc59247c78cde1f1ca034887a5fa454a358c1750d624b9a437c5d907a651aa3e3c9d90b66270a332c1750cca1f1c2eb88239426188a3e3c3b70cca05d43e3886f10464eca437c665076e1f1c3e487d709f659548e88175016a1e6c8ef83d527660bbc8fd8629004a329c955896090cb341ca168ad08f8f05d43e39431106720cc2d98cad09de23ba419ccb509de23da3e3c665076e05d43e393b325ce138c0ba86650f8e20cc43285b317ce40e44ec835b060626c45a5486589c621144878830908b2c9c27793a690671f1c0ba8665076e4ecc098483197b613bc44a4823a3f654c23e3c66525ce138c17786290bca42b42a7466582ea24e433289bb0ced1ece5a885b316ad19961db873125ce138c332874f87ca545a332d2e702ea1cc43d987ab0f8e16cc3a7943b0cca114c29082ea8f8f1f1c44a84f517e51f1e1ad883b070d1ece0ba92e7076e1eac33887b30b661f149c58ab68f8b4e2c43247b38f5619c43d984f527162ae23d9d38b10cd1eae9d384f5168216cc59f479ba846509a358cea70b661ac23a7c74f151e2ffa3ccc16925311d3e49e8ced18262ffa398c66f118618ba358cbad118919c6434832b2a620674304807903a518be0ba94308c130bbc2eac249048e182415c8394849b074ca5b4175876e1f5c0ba824d0baa19ac317807d25de13ec4cf462fa0160a8a2eac3b702ea09343eb862f09f6175232dce870c9a39ac528462f82ea093409483b7049a08740ba807d1596472456593c117324e2c50045bb87ce0f549f044eb9ca6171222cc5ad27ea1162126c7d7049a18bc27585ba8c5f05d412683b70fae087427185d5a9163f1c2fd840b108914fe5288abc849b05d403e853f05460934291c66f118509361268fb321d60ef40fa821125ce3e3c5f2424d849a148a2e2c31f024a4f82291d2e70cee43e4317852316a114fe337900b11860872291cb1f0f662cba23ac2ef06be0e740ce948b06fd116628b86451251115606680cb019e07241bf94b6849b05d41db866f0bb24de4a3288c312ea43e403e85d90f5629641268b2f168e2ba45ad89d709ce3e3c12783bd25f64ada163c40908950936337865b25ce2efc1c2944f0d21073e0e3944482eb0934abf824d039e05d49d0901f035617e4a13866b05460c0c977928d25890a8e9d0901f0356537a0bac3b70546073c0ba824d058e257c48b8945134e197c33b84e31e6a40e44a583530f360cfc22c8474858f0edc151948b039e19bc0ba824d25ce138c291903906a624c41ad82c708a9148e12683b70cde256448189331e12251c3cd845910ad0a8e0ba898b054605d4291893b2af620c2151c1cf02ea24cc4a99107106505d60ba81cf049a0edc151853f043a17143cd84592a7117162718b9f207114fe12681cf02ea0a8c1db866f25ce138c81c835b17ae1e6c163c45921c90a8e0ba81cf049a0edc33782a30f36514c22c885725ce0b1a22cc3030fae1f24abe8ea32c720c7454981d1098e46441b0c07904850b1e5e98c05116e2f8a151c1cf076e05d4a45853b0b16105c12f82c709c619c481188f10546)) (q (ReplayFast.packedGroup 6 0x1ee412142e386c20efc10488dd064a0c0c709865700d2148c474866b0abe57bc49287a701c60b8c03c82430f7204bc02b804f0896114408395ad0a9a1a7a3dcc113104a1ee21b0c8dd06c124267c8890891bb0efc10483251c2604ac32b83030246459c398864f0cd6148a148d0a11c7e107c84a42638526098c1484895a6ae035c131c2d504c51f2e9898209047e094403d87cb019a1b7243ed2a508c6037c09b92ea8f7356fc22547858c9a2dd4a764679a3de19d602b83fa864b0c9449443618cde01a49d64325877e157c1b086790649197e335893489eb082454087ca89cf0924b1992a30f950d86291806906c219d432f87b886c30efc034836126264d4444a4361877e08243c281230cd6195c18c812b22ce52cc273822503e6169c27a86890a9e09ec299836100491e161df855f077a01a431643bf8a4621f410890eb0ac631a432b866b0f0a0cac8bd87e729aa4e3c02b93e115320f741df812e8f0b21f4108856318d2195c034866f11ba4b348918305060e58cc02b892722da089c3c282730a12421a3c2d0eb00d20f743c28037018e0bd2493c3e5124d2376335887d0422383c2ee856318d2195c49e88dd0606193c8f784dd2939237649e866b10fa08442b18c6900d219bc46e95d1044a08c49d6878582460f741f88037010e39343c2493d90fa158c63483e5125121f643e893d06560bbc434835f033a252c23a830310b630f42638c271299254e3ee9390929b074c0809191048d252e2fc8628927b24f44944947878a0f0c5c1493d90fa24f42914945a8e6090249ec66b0cae131c1518e13060625e48bf864e92772a4c31448c5918a2caa49cc689189255842f14935a2ce48c243ec87d126a19bc1bdca850f8e01a427b837b11b124de33587a90a5a14241818e13025647d4a009166926b21f4144867980d219e403484f7271a21da499c3030cae49ba302c4e30aae230a1dfc66b2a0616941b8836f077e180c07181c90c0923768a1826104be15ac46e487d90fa24a2498c373258924be6179122925301a4493c66f11de439433c492586ea3a8cae949198a5a328c485d6350d4523de9c4844a91df01a49c648e98cde230c33c489789c61f1a44ac5bb060a139a449c66b0996195c89a864f041e4162265c32b0c9a132c443c4c9101921f632b84f5031e4b4a291c0690a4513d603486790cea197c4f284f510ed1f761ea8e3a8c5b19d4316865f0aea2cca3e3c0690cf1148eb18867489cf38ec2048448876f0db44b34219953e414a109d3fb0691080e11288f682cb178444a4069876e1f1c2db816500d2080cac584e704320edc0b28203042601a4ac585228433080c1db806902ca562c10c421380d2080c1db87c702ca16dcac5821309cf2c9c43e84ef12c5084e1db806902ca080cac58213043319bc87242038f8e16dc034820304322c9c3da8b40843301a4101821902ca139c29146058cd61a7ca81839d0c060bb460a45238cee2ff47c58b20843301a410184e7076e1f1c2db81650fae08645a0887d04222194af6913516324b7c57b4219840601a40b284e70427158c63483bd1f1e2c82101c7c70b6e18144b18165076e0f9441382190a4652ec03e85630c0a194c3eb8213040643dc090830d165118160b28887076d086648c81658f8e16f459980698cbe19dc3e380690fba0edc10c806909f6197c3e385b70b7a05942918ccf19a2181466b8fbf262214841ad955517cd05963e383b7043201a42de812902ca225c449898319ae2b6c5f3489789f61ea20b2c069076e08640b281290fae225c48546058fae13eca86866b0c0a528c4cf489391d2224c8ea88ee906315a420483d3099a302210cc06921f220c43e34069843201a41db491992320eda422c0cb25b5086610c884480d30f940349516924732ec5ca8be31e6a287a46ec66b11b908661db82190a46248c3e3865f2b1619dc271855f0cde28448a9885719f641da491c3b72b162492302c4fb0fae18144cf490fabde18da10cc923076e08643eb886522f619bc492891b21f2138c42b890f2a71246e3eb891a924b1f1c2db88d121f1248e1db82190fae21948bd86530f8e19bc87c89230ac6157c10995e7025e4e3c3cc8857142219ac271865f13e62e7c9a149238f8e16dc46842198fae0f949c894550246132410c48c5996e32fc50d8f09172120ce68885b31a351f1e0b28b39118a05943e381291065246e296891a923b06ac901491babde4e7c30292d890cb192c18283071e7231a2141c283263d1f1e3e3852302ca0edc48c93af123605944328676923705943e383b70a46246432d90f892330f94a9b49178656219a3e3c1650f8e261a480d16723e91f1e0b28b39076e059446287c71202245c27d8beb036220843d48ce8922f059446a490182ca2ce40b2882302ca1f5c1db8523118a1f1c44b832b10ce2402485c4fb26164c3ca7592a507aa118a480cce915d62e6a44bc4fb0656195c3448bc72246178c100820f21ee45da3e3c1651ce61f1a44ac32b0cae08241708bc7262658cc14648678cd657bc7774865965613bc4404523876e148c44a88672b162ff44328a9a912b219c44a889710cf219c2de81310a460edcac5938b1665219e9c5886691ef095c0f947318e6243da46ec6050b4d23160b2865b0f8d084e1098922906316f464b465b993613bc46a45238a46) (q (ReplayFast.packedGroup 6 0x3c0a457c987115d22c6458858f0b2641ea458cff70b1a400a438c8ad115222c42f5887096470bf4a65960e911343bc6478cbd16be33f2438c88910e254d44584b1f9fee10947fd4b1b8f1e0ce2576c32d073905960b28aed236a21a2576caed02ca0cacac14b11a196431421e8e4496130cb4a704afd80ae577234cc6990cd92be602b83f895db0594576823b15df556c9724aed8656082457694ff02ca0bbc1088c3d048e18a45778af78eba0ce2577c5a1269d2bb60b28509065a17d63ba8608854f00d4206416582ca2bbc1538af70a1217d45764af78656458c8c38647187e4d2c18f4af399720f046454aef82ca0cac1538af30a122bba579caf31e2a30f4195911722c61dd43ce86450c8e0c7c1078201025e2afc0878af5281e480c0d5851895eb153428c4af386560594153850529fe2bbe84385f580d217d20b2c1650cde09cc284806915db0cac8434ae987ea2b961d4875c95c700cc010812e95bb0c0c49f805718452b6632b831926b12b4606680dd03a52b362b485ad24820eea564cac90b552b2e70a860721d902b605680cd2b612b2694991212bd127de15e89f6957f091c55dd60d0729212642488ac838303bc0e0478f8f1e2dca193c39d064e0e5255cc5b90b7e2d245198d071e122e9a4a0c5e31282120255bc22d130918ce3198ab7087a10bc7144ab79c6210c48374aa7825601ea537cabb14dd13ce66584f311ad2a7e26584e107b2048c406cae310192a060ed80152a9d28962ee92968433086487690570c32438a3fbc32d28660cb451287f715021a0488a86690c0e4224547cc53186d2a0651293d715021f9c5478c3718a62c0c61d953516ed289627e94fe8fef0cb488b932f0fee2892533c65714cd29be7189083084a41e23fbd32f27ae181c3f38a8f065a4f5c537940f225a104c8b18647063e556c26f87f6951f132c1b094e3065a448c107820109be38ec92885e308be145c24091c1015529be9eb832d14ba104c8b18647063e083c26f87f722524dd2533ce1306062814a584a25a7ae538c1b08ce919b6334c51285f10dfa4d9c125824f06a60cfc5cd4a138c960eea502c5690ad638ea27ad269269e31820b2c16509c653fc1394165940a30e41958a1302ca281428489bb09ea299c2df8cd494cf299c64e4a138656284a533d39919a9284e5378a0514261f9c48b4a138a123eb410892770042015c0248411142641b20b2ca050a12299c19589bb2bce059461e8a45176e098475c4a678656299a502c32d140a4cbc54787750c0e314c846832d0eea538c61885b11865212645488490c3e229a547d32f151e28123fbc7f70bce17a466f4a8f865a4f5ca718607151e2a7c2df85b9199d2a7e8468ea90bce333a54ec5b911cd2a3e3038c950b7e49c48464a15971e093c50a4a05986e326c9eb94e319b628146694a81a9c60a22537c32b230e30e453791870a0a1fe483f84b7199529c647f8cff036626aa537d18719cd29ae46b8ccb03662622533d11519cd29861278a1c94bb03848db4a59835648149a44a4f863e01540ec4a4d8562182a521c3e5063a209a51fd07b2006164c8464a199432336250fccaf1dbe32ea4ddce151375286676f8ce4942738bc20f907493e32fa44f88ce28beb315c68f85f50b722d1427a8d169423015c7318033025d280693483ba93e72aec3dc4633a10638b421b906a842b4c0c10a84e689a70f142ba863309a527c667094e327ae19fc323913503ea33442d48cd893cf0aec35047a78f0a19acaf787a7142e038a4f2c5db0116021c6ed828e93c740dc97c8ea491df14b49cf474f819e5872316c03505ca082c2ed91a289ef23bc43b88ef0f8e19bc87287c711de18b427b84e30e9e2c0a316c7c700d2138c521862c93bb117c28e49d78366279a4e9c1b112b527165958b2715ba430c59749c39a1234047988d0c935f08447dd85650bae1ffc8849453135e52724e0c9e317be2f6cae78b649377181c844496dacaa07423f8c7f10bbe25b24dbc1790a3126be70987991d2d26b604f80e2934f175c88442178fe2047c10b49938422219418f495b92b606e44c94587824604ac2c3498d8fe2177ca4282051c751f2e3e593eb1d5a2fc24c5c4110766138232ec65d0ce514fe550853e930f19bc542498386da3052401c5491005228640288a092f303e4b2c49718c8258ca4aac02d12a924d60f089349253105c494492581ee2492474c0f711d11d8e077876286bb01441ae47858c8e1e124b1c4dd28b92586157965692bf00cc73f46af8512312a028c56500a10d061a08b88853f017c35740eb81d60a7a446c04d111925660168c8c8443076c1104955803e533a49ec0f52b4d24e60c59286926b007cacf471781ea1c5a22bc19108ad24a621e8acc924f2a84a4948d191a23372492c48f24e923a60c5951e8b0f1fc42c348dd9542525241cd4090b891f2e4aa8839037226323dcd06f20f2106484144f58656158c1088c6909cf015c93b43bf860645ec32b893882cb2f1c170832b2626082432b816509cd0d86195812b178e0b843e582b309e9084e7c88212847f089c16a823e85c70efcae182e2864b17840518e7085c70efc104832522460c0c70982e3297e0d8410180670a46102470994bf0606195c33591ef11ed0b8e46e83bf04120c94181855f0cae0d8417185db05ca0a4c02792a3025e) (ReplayFast.packedGroup 6 0x38c203844e91431f9c06b82c71ca604a417682db0656141c8b1864513762284071929f08c214724ddc1c328c606aca0748b5a3fa178a2e2ce311f06051c78b42c781ae1f9c16382011c7608242e2873b158630f452c45c581ae1f9c1638a5f26a50b1e06b82390fce0c6c10780910cae00cc09784cb07aa171498a82c70899171604880d7041e00cc09783d50fce132c11c831b0cae13fc23ac44b058f10241da866d0c9d035e19580910cae448c18f87e70c8e192c18282c72a56035c17795310482583423a85f92cc9035e32b832b063e191c32583050fce0b1ca95809100f2219432691230b8a035ca81836f1c0a0e742038b2b02fe4dcc57285e307a6116c1dd40d78b8a0cac18f89bb116a035c5a448b5865622d24ddc32b0b8a09044dd8129063e191c8b188c30a0e0b1c1828abb0656448c12080bd0cae0c7c323864b060a1f9ca95809122c6102404989f705c60e6c8d68e8d144d26ee19585c5116b448c19345c58cae0cac18f86470c960c143f382c72a56024403c864d0b8a381432ec4610a6a145a2e2c0910cba04a4195831f058e195c323864b060a1f9ca9585c522c6141c461908700d226ea3f4c3ab089119761959123063e191c3f382c7012201dc03c92770cba540c702834325d5197619587e701220b1c03b831f24ee16ec32684e101220cac18f864722c61f9c163807724ee16ec32b864b060a54ac2e2807910ca193438383bb08a619740348e1519c6461466a465d81220cac18f82c70cae191c32583050fce54ac2e2916309c6181c32e88b48b8b102459442c786560924048832b063e1f9c16d82c7025217143f483da95d3291468f8bb716ba3c2469147e98c8e458c20487e8858f0cac18f864722c60cac04882c70a0e139c22842c786560b6c1ed831f060a1f9c0488e3b0b760b1a572d5b105152a0e79184191e551f6e046808708d61f6a1d6c3ad05f9281e5c28b1718f6281c7848c8094e748fc3ae4a3594e63082470c8e114691dae59f8ba119da28ac3b58cf291c323845a64a0199520f0463d48e19a222ea468448a191422bb245ace152119229623f84810bc225048df4207961a081c57f48a1a406503a449c78f06ba1d721edc31f048a0c1411443bf87e62c6a1d6cae507f10d7626f94ae85fb0bf4454843f086610e4721416586ba059420f843121350d768488e35084a423a196c3f311690bf645482fd086a10b472a42fd9c8e10ec863427780660fe2048c32b04ee024409291b52bee01ea142d12306fd09de1d694e301220d741d68285065a04a428283db06364bc48d882af05fa05f413b879d06fe06aca2342fd8122224c1ae83ad050a0cb4094850507b6489497881f5039a154cafa879d0eea49a453783bf151e0bf21edc32d25e246c49bf81cd0b8a448c18f864d0c9649441ed818108fa11ec9eb8a010aa50f6e0d188a124050a161d694e3012204941d683db065a46c44498657114a1a2414285e2914b0cb497891b1039a448c92882870302068c3c3920287b702441ae81290a090eb6452835da9fe02444708a8306560d741ed8df110710d761d688e106ba0164048812907f20ea44498acd8eba22ba1d6c35d11c202441958129244a01641fc83ab075a491c3b9435d81222a0c08f8acd1be20d72566c8e10656015c048812922460fe4572833895072384048812904e6015c5748a82953f04a41f949f19cd237dc74148e1812204a413988a91505159e2c285670aca019a45dc0e104be07ca45ac8a9115b261c61a48a9962222a421784311cb122a6728843721c5224e04881291332224ca2983f29127224c048812925221412452c09102521422449c09129fe0cac9f3915300fa21a64cc86330671024619580908b5322b444f84b51149059671b84191c7102460b28091154e0bb4080839c896746941ca43bf915a22a42d488a686c322ec47084b31169081e25a8b04812305941b08207063e55d418293731c7602441ec8b012b06178a048c1650122081c18f864d09c213f49b9812b0c96448c1b0824905de16145a28338840f05940488361040e55d417784cb077e091a3fbcb1f1c350efe17795310402195cb06886708ea0c0cb06947b0c51081e1b08165077e55d410383612aea05941df84df153e1e862f19372877f05941b083bf09c255d426543bf86c202440b2812b09fa084410083bf157e4dcc3d08940877f0594100809102561f9c71d821109b60c6c1b08893077e091c16d8acd223e25049b943bf8456089c1ce8395038e0efc1bf47a1a23e1e3ca8a472f91f616fc47645f5a36646fa048c36102ca17d418f9123060a024471d872f0bea0c7c0b2864d09c22c24285472f89be0ea4580960715ed17d60b2872f0bea142c108820110d254c41778ad1225a06740e980c7099638ec3d083a90c521d741448611063625323d0c1650e5e21a4a98819d03a6031c26587a10beb17d4397c16516a227c43fb963b04221e049858e59168250f43974b45968a2502455d2972ace178a424c84911552d460b289f10d0608041718b510fce38ec1d4875d18712d460b289f10fce132c2704207840e0f7471d436186c205925a4c395073a519c1a0828a93e3142c3fbc66f02ca0e043fb89f0968b447c3c74b41851258ec3038a8f21d92cae896839c917712c425b88ba965308cc9ea4b278c8a0eea592cffd0296)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x277627b886d10b2222c9b288f89377299c18d8201041e38ec019815d0cae26eca538239045e18a4a118a05160a2b224a6c143129a2772561c86d0f721712533c31f0c8e458c285415d8142057489185810402084471d80dd01c2299c22f95e294cf14e4175491d960a299a0aec91d294e032c09b815d0402083c87b80cb10f529669dc92a4923b05741008e3b123a00cc100820f21ee2b0c270491d814205741088201041e29644ee865709be2bb458286890bc627cc48e951108252c16334850a95db137c0ae831b0142080452c89dd1c76195c94989f294b356cc71d415d81420de427b81d50cae0c7c095864d0c8e0c1416f8a5915da2c14a538103019a057412880a10d0658ec746903f13dd2c16912877295ff193458084e095db1a045384ac3971a4a92538c86d09ee216442088fb11c6226c0da949894b30c7c52c8a71294d211644e93d9108929c606592a10c9a21ea52cc31f060a38ec4ddc0a1244a26ec4ee49e1819a08a24eec37903aa228e4fa86ab114526ee26f894d93e60ec4952491d89024c1c4f949178cae529c1288103019a2b92438c9f50d5621c23f3c9f520c11ee60ba85b513b10f6e1ed84cba0c6116e82e842320bd0f6e0ba89d90b6a1ee2195c0dd01960bd2142d32523520d2a0aec22927d1035e0ea83392c763a3481f89e1144e4e4c4f440a182ba0cac3f380a1187e035c97893db287d035e050815d0fce0a1406b93530226043ca76428581ae057419587e70142245c32b91350c8e192c18295032a560dbc1ed40d78fce028401a80330042132c09740a18fce05740488ed30656035c1008209042226ec3359225014238ec03388c30a0e25343048abf05b60bb452c9087225a01a43b98ce7144e23b447a861f11f1028619589bb02ba19ac06b87e701223b4c14281292c4a141c22d891d13ba0dbc1b880a088b70bbc1af87c5287d0a16195815d137619ac06b8209040208443f380910cae253430486890bc62afc16d82ed14b2116c1424a59a87e038c5268397033e1a924ddc15d0656035c100820f04221f9c0488ed30cae540c4dd80371c76019c9f08507129a5774089856d089e102cadf943f05da091a4ddc15d06561f9c06b820101223b4c32b8033137604a4b1285071c0a101c224831b2661277606b820904221e824ddc0d7041e00cc097832b012205743f380d7129a0244019815d06561f9c10782110412080432b831b0cbe4ee4304828525a5253603c8239165650fc1ca491dac4a0e5c1ca82db047226ea45ad27b10674c4467145f59a2617a46854459aace518401b437fa70615ec9e69319078e32ba142c3d30be906ae41985b70b7a341a0aec32b03560d7c972819d05de057431482bd050a0804b3394830fce0dfc2658c3c85c717ac34841ab929a084410482010656057461f80910cae1f9c0d592f12362019c11c845913fa1a2420388b4835705744a682010fce132c1048c3d02ba253410087e709960844107812f022600cc32b81ab07f64d54a9341ab85c625340ae82010fce132c19581ab04720e541ce8a5d0122083c0978113021e00cc20a8af508910b8e0ae832b129a06ac11c83950fce080426580910d0a0d4c107812f0226043c1718519038f1484675927b0d2506ae4a6815d04021f9c2658209187a2534107815d04021f9c265812f021e0824195831b03560e541ce9145033a473415c8246835725340ae87e7012206ac2a782db123a2b0c3b6933283572534107815d04021f9c2658211065606ac04886850cda04bc32b93c2835725340ae81ab0122138c10087e709960cac34282db187e2b0c0e380e30816112c1de82e309b23272265c0910fba132c9c8494d82ba02441958657226a448c32686470c960c147e0895308b2577403b894d065609224a6c32b224625340d5c391240606ac2a9815c88d711ac637494d865605748918fc10122195c89a864b0c9a0c144a9864708b2577403b82db15fa30fc1cb81c701c6253420583da929b112c0484459a5e246c40e692030356154a22acd21192233049e78d1281430f4c2248891080e028424042c793ba33f20aec0d704120cacaba815d05de4b941af82c700fa115452e8fc90c510b1e195815d06be4b940ce82ef01ae0824aba831b041e08040488657058e191432490f72bb90c9e12785f10ba10b1e0e98ad1129a01e4442415d81ae0824193807d01ae0824aba8201064e019c22c82c70636083c195865702ba558c43d929f07362bb452c866d2772145a3d9c5e70f6527766528c7719e2398467c445981ae0c9c104807d08b1229603c824688b3035c3f383271ca602441638209065613340ae883110f605e41cd8a5913ee0dfc15c845890f73c4428c45f58bea1202193c0d7041e21ec097810f058e0c6c104832b22760c9a450c2470b46113243dc7e701ae080404884cb1c760f5427088a10fce035c100832b1c7602441ea84cb058e0c6c1088209041e13fc33689dd23ea0ee4952851710f614841a988a52c92501c42249dd9142138ca1848a18fce035c1008e3b01220844104865710624b4a43dc39b067e2b4412e4845935629c49d28c90858f0b1c42280d7041201f2422c7e701ae0b1c7298091025208ac17682db04720844104832b244a228498a88c3210e26ec3b9815d2406019444188810b7a21ea0aec4cd02ba277442249bb8386) (ReplayFast.packedGroup 6 0x34406b83db0402083c3eb90f708e911664ec862f202d0f6e22c80d70412080405084cb06060f6c11c86290b0202e415e83488997035c06884ff08b2084426d83db047218a42f2812329ee114c27b84ca88eb38ec1ea84e088b3116406b820101a24df471d83d52615116606b820f04220824100865709be0f6c37f84591c261a2471d85e308be120222cc12308b2578a1edc0d107b6137c26d84ff01ae080432b937d08ea38ea1edc31b01ad0cae17285db2809057647181b51135035e068831f01ae3f3c3eb85ba81af0c7c325912301a213ec27f84df244a31a406b815d05670b945b582b30481057605081d522460de4ae184f7202e235c3559063254611140ae82b304660a2a0aec4f727aa181c19540d7a246034427d84ff09be0c7c182864b0c9a035c37f844502ba26cc1ed82330c52179427b87d71c760eec22984cb99aa46146908bb515d62d621edc31f2246028432b93d5048257c41bc84f7108a418c195c8b119b9057606880d7088a13ec18f864d06560574182864b0c8e037406f8bcf04510cae18f80d109f60284326824106560576950887a81af034426f831f060a035c06380cd1c76112c12284090451035e26f80d122460c7c182812b0156035c4d9844b048a092416e8229081221f206bc0a1048a092415682f481a3035c06891b50aae0344a5380cb014201d40ae84cb24ee08440679449019a040c2848ef315c6398c75883da8e5f106484a46338846107484843db8826183c1ed89f5151e4192265c30318463a1a0aec0d1294e0284a2480cd02ba0c0c89183492626080412e446b88d61cba183c30719ce16fc6008c0303622672183c5c10b86334a0aec0d1294e094406681030cae057498982090c9a191c572415d81a2529c06b84fd019e0284a2480cd018e040c32b8307063e08041088e3b09b60ce40ae86290a4a13dc2cb901709950c1e06894a701ae13f405094490206195c32683070c660ff493e833909ee405ca7b93f5099518ce06894a70142512432b80c700ea4f8406b84fd09be0c6c0ae882709ee5244443415daace4b4a068c15d222e035c0ae80d10606448c107931309fa30b20aec0d10606448c1079313185a0344891820106064c4c050863301a2384c891820102ba083c87b84e11c760ea41088acd01a2448c1078e13040243dc0ae8e3b0422028427083a90eba2a14438c96905ce4f7c5e242c993aa2bec1648b5c82bb0574284429181ba0cac442415d81a2448c10083032626028431980d1224608440ae8291115d057606883032246080498980a102ba18ce2c082dd048e57ec78c415d81a2448c10895150c66034426f83030142057475189f306fa49a415795fa8c67034418182852246084498980a10c661aac14882e68c674a042c042e7950a2f14587835b18bd0a4626f863282bb137c4f98e132246080471d83b105d503460ae80a101a2031c0e8802282bb0a440ae80a106f20b9ca71821109ce40d441384f70c0e405c70a8273216d0b9e0ae8ae305222be488b82e69093429c81585cd216d203665c936517250b9e19c82fd0523057406b82912626193417388078a9a4a7c28c42e7841249dc01084e705ce02842848ef3244a10444f9880685230a4440680d7253e15342a2d42922c50a460ae880d29c628444068ef3052202d44068ef3244a538c05083790a8a27d435588488a8b2034779922529c60574050837910e21aac46988cf0a8a07d4a7045458a8a3abc4634871a9c648940508ac285232034779922529c602840ae837922c6191c18f81f5041e04bc019841111460de456182910d56233c2da88b9118d201e1bc88708f7327640ba87b90ab615d440383c5128e2c4c1aa8bc8910f405c434ce1520c920360ae850888d7170c2e088ea82bb0574104846b2c0a057423593130c9a04ac2708a9915fe2bda235c15d26260c1c32680d708d61fd6a638af488d7028427e922506f213dc80b846a82bb0574091880d09c21fd44978b012599203632688868feb0f64406415d89be035c27e886901ae137c09584fd014205741088827063e4f8495283b114090576091815d11564d4a0aec0d709fa0ce426f812b063e05749f0446b8d56235a0aec4f713e60ec412489731282121423540d78142075401180a109ee035c9898647060605743fa868112391fd6282815d81ae4c4c3268303060a38ec0ae8aff0fea24be4a792a482bb035c98983051c76082432683030c8e245c050830709be253206bc0d702ba0c0c497415d81ae05745534ac998f208645744aa7814213dc88b891d98f20de483093d92265057628280d7814213dc0ea815d01ae0c0c891913b0b020a140a880cd154e247488b87731082238c752889a923b028418185812246033455382dd0402247478c8246940b13dc4f98c51178a2c3c62f8c57137717c496140d79376445c050837909ee0754091812b01ae1bfc0559181019a050412f877310da2164420888b11c6226c47c824f036a3d8206bc12b024602840ae89bb222e0de427b81d50cae035c100821106364d4c87b83390fea2b240a188450ee6417ca5382390c52418ca1184390846165c84e40d7825602844dd911706f2195c18f8a050c9a191c9f08aff294e040c16f87f501ad2b2627b8a679116220c17f89dc940b048c05081d5063e0bdc323916313ba1dcc99291d726bd)) (q (ReplayFast.packedGroup 6 0x425c989959b04c22ba48178edf28b1245e3268a128fcf143463c90b687730ee43f383b929c61e82397c647122e20321dcc0d1075604a41dc8453014213dc05e8379202e24bc63488a11c2a1cbc84b90bb0412566c0d58fdb287615cc68548a1875604a41dc85ad2cca169418f8507045e08ac4504869918642da397c4f7055b405c43482ac8c671cbc319908f085e426a397d0a10e5e42ba4a3cecb215e11b484a492f825231a422cc50308b102f606880a1017a234e54484ea918f04a42828682817b034405e83b3118e0f6e04683b109d502f605e945307b5132e84e90ab084642d219dcbab1a262d3c19d8a3687b70f6c779860687b702841bc84f7202e0344094850707b502f626580bd22c61914463c5170a3a12ac53e48ad89d644840698610913b00f44bb47e9974a2fec1aa8b468f230334067860e88b32a7c3f440bd817a4c4c104830508b20b945b5947929a1116605080d1115a04a405e93130c9a191c461820906f2132c32b88d3089e116412082bb15ca05fc81f857b89ee2fb222cc64d16524c6c28b40bd814203444568129099615ec02380bd040208e427b8261202e230c1fdc379113a41147648269205502f62bd80a101a222b41bc84cb07f60ef40238129017a08cc27b92251186019446343fb8142034445683fb089211622bdc0a101a222b41fd844f08b304a463c89990f220fcc0fb43fb8142034445681290996234c2278077008e01e422483bd124602f40fa8211045e0fec1d788c301420de44978459214e42ac85a8c7d1d91116622c857a925f0284068812906f216ac912865900ca19dc46340bd8142034409488c3113a090405e8e8c92470ac417a489d86f2227485390ab1d9211a450148d381420344456812918f21e443ae9491294d15ee2bd89d8918f136459648ad81a204a428347e7a0664c4a265c0d1011a13ac9d880a10cae132c18f82110fce196422985e506ca1a4445648b992462cba456cce5230a335a1b2c365173d1fa622481f706711f9e0108035011a5592265c4cb0fce034404687e909d51f9e068808d09d6132c1d5812901421fe40fb879186f21f9a265c64701a204a426543659a060d945eb8b668df33a8c29c46ad997e407465d441b88e200941a441f78d5a07dc20d90c708424302357cc43188e1abc5838f3117811ab635690dd218a108c85f441b885a106c86c46a787e622b231cce3f215e10948504571aabe0a321e7c78118b10f061e783c11955131626c88c719810c3e7eb90930ae642d20fdd34719c5035e27b945900fe405c1bc830f063e3f5417b8571008209ac0ee80d70f2227540fd86630df218e426286a6916b287c65b48ab9756343c6018d1321863412434c4f71c2a405c403917d1a4233040d5951d1921203612495c104891ee63dc89f4900f13dc70a8d1d180e4b0c5aa42ad97562d3c68582ff055915b6849902b15e60f3c50a83c187820f1463f43cf87860f14633433b9e12342a156cbab26ca28da06bc80d1439034606b80d1043b0c0c455912281a303442b6868501420874989864d05ee0ab443684f71116220c47f86630d26148419d42ad81a215b406b8685043a082493b807726261934050837909ee405c91284e7100e1aaa10ec56d043a0284156438992da155a156c4f7202e33ac93d8693118e14842f286290aa60b040d6838917d9087606b82ad03ea084410e88d7079e196c64b8ecf2a710f3e1e792d12469215e81d90631fe6417c936905c8ce313dc67582c9916a339a10ec2ad0422489405080d703ea19c41bc886909ce08e4117821d10ae3c3c0a48386843b0de40329045043a0b22434c0d101ae028415681f5042219c42718869043a08bc2228ceb118e17942d68ce71dbe3372434c0a1055a07d410880d70ce20de4271821d11724a048898ce710d233ac463d27b0d2121a62f28bf4908742d48229007215649b484e467193b2405c338885721ca0d6ca9c4671a5a23c32317c4f70b77181c43441ab8356591a273c67120c10ab605082ad063e0bdc4ee42ad8142034406b927700ee16ec18f864b09ce31a41bc9225055a1aaa2ddd28122260922156c9d9202e092412282ad222617142de8f0c8adb035c2dd8209041e231c05085bb0ada21b4317820f01ae04bc6118113222e458c27186590a32148434988430a8e23922b6c5bb041e082406b856d118f0c0c616456d918e18bc2dd80d70412080413080a106f2083c0ea812f15c6489461181130ada458c3cd86590156234c35582390c52179434888431ed639e47b082691451234e0ea81750a3249ac469876728d1234e11c822b05ba4064591456d8422083c097856d022600ac6118ae30636080405081f50cae559432c85190a4249ac1bc88d320c6181c34981d51086337c7c4858d1f252476349915f0cc22cd2469c9d902ea156c2bb85b11e19231e779862f8c5e0c0c06b85bb1157083c6118209227518be31780a101ae22ac436837907b522e6355831b149d22ae2dd80a106f2075406b862f244a1dcc4618239045e40fc0328af0914706cc0d88bf8908b16c447d45bb81ae034418f84e70b7649da317c0d70a0d16ee03b864b18d2028489183790c8e075491285bb0ee62a5443688c31fae424c7c690b50ae61f2a2ddc6470997458c28343db9186418206bc0d101ae080410783db26fa11d687b895287b7) (q (ReplayFast.packedGroup 6 0x1e34b32416587e60ce428482730ad9019603283032246080406893132c210196032805101420de427b860702ca1a14443416581a20ebc275802d003604a406a80c7014213dc1bc8065081e529c1d994e324a20fe41b283b9076a05943ed43b98906178a1d9d01706f216ea1d7c0a109ee01441d78685202e0de403285ba875f034403284cd06fe02841bc83650c0e418c832845b151d0dfe1ed82e7a4d2145a141c283015e011c4a642b3901a4fa44f094a680cb014406880a11de6019470983030252448c2759313259a4894a2184f70b02033411382070b5a102413985092696056c3b988ec840f038471290e681270b9c3cf406581a20ab406880930252489405083791de6195c15983b3081209cc28485972b7e019410342b38142024c98980d1063e0dfc0288ef3259a04a427b901705660de429d8657075e08bc42b43afa3fa4b4a1bfc22b057f16b4a48892285670de419c82730a12132a049c0d101260ab63eb84ea81273bcc06880a10252024c20482730a120ab2049c0d1025200bc1828ef30142024c9ea82bb09ee543ca489241202e245c159886509e2157c139850905ea4da41fd42b381264f5415d9241122e0ef4068961700a23bcca4883050636008415994a7088e153a159c129014213dc80b94910bca092449183b5077e139427184c4855b0de41b29060817b183405e420786f213dc80b8b5916ba596c5b0405181a20144181931300f9050e07093e281af01e4178888480a30344050805111a502f6045837910521e543e7882d1056405c98e405180a202f410482b2817b014410382ad01a202f4094942701420de430e80d70ffa445c8b184e30c8a191c32c8669063e41940a182bf116e333c668936719ad0afe15f8c6b0be231c215fcc8314122e1c58c8f091911050e0198143006a0984017837911721a4c290851728c611840eb80e315260afc11786ab11810ab61eb89a681af03440508379017a081c028803504c218741d784f7284e0cec06b83bd07560ea41e99369055a05d41bf855b0aea15e42c6909920523b0c2e6826b14810ab61bc90bb205e428ca2c845f0b221a4206bc0d1014202f4028820709ee04a41bc861d006a09841d79427073e00844378379067602bc1dc8175055a0dfc2ad8407078e15d481385791d8207d406b440797a22c745068f3519150ee684b902f190e45f4a2c43af89ee04a401984092cca22842d6831f045e230c0a18507080d081e028820726262dac4b8896a840f028406880510772266419c80bd09ee405c01a837904c2081c1de83ab07520ebc22c833b096205d490b837e896342ec2da845f86fe2ec222cc0330b5a024c2d2831f160a08bc2798143080f139c42488f8877304a48c34207806a098405084f706f204a44d391870672405c19d8c790a06424c103902a86ff28f468b8d1d1e122d52156ccb9196617c46604207878a11620bad4111771014601a80bd0142034410382ad076a014422f83bd02520f4c0ba84b1080e2a3c1dc85bf0b6a345451d8baf16a63c2468d417582ea27641bf85b513e9101e20388e088bf081c068845f099a45c428e44b186f24192243c15324350ee654783b90ff2134a22cccb914c22e4a203c7b317fe270c5a543b98d5a32c488743b5841222521bfc9d9231a05d2156c207017a03442b482ad07a61024340911b11410ab605e820709e2034405084f706f23bcc19c9017055a0f6c1d48487025231e42818ae9067616fc85a42ad8b5a024c18f822b09e6142c82290b7216a0a4630b8ce6840f00d4050837907721164103861d05220824258862e852300d41dc83a9076a31a422c82070142034405e83db080e18741d9837904c20ab4470876b140e12d41488451008e42448528ec6855b02841dc83b5075231a401a8459040e034405e83db080e187409484f707660dfc15684b103ea0a4454a8659125e1abc1e38c6d0b62320c9888c888d5f22d44e088c5117247544e24291888a0a4429c8516896312c418f437f814213dc09483db06f2425485490bb1c2a1abc54a8647063e07d41bf46af888a203485781f508ce4f3230ec0a106c912c6323880d088a2a52103c45907720ed41d48c6901a204a405083db076600d405e87b9040e4c4c104872e840f0de413084b1151e425c85886af0a3a28d4103815124aa1872258c7e7096223842dc8ab91a0112c62df85b5190a29dc67b84b121211f9e84a90bb1dba28043f9910f0d591ee605087b888b30ee41da83a918d2034409480a106f2102427b87e7067231e428184588fcf10244634459a02e222485543b9806a02f4068845907721f9c419886926260824323880d088e2a52497d34714323382434c033006a116401783b91e721e82419c033006a00bc79c8129014213dc1bc90171c2a0ab4104880d088e21a23f3c033006a116401783b91e720ebc0688129014213dc05e911b2cca169480b9313063e196457481f5106611521dcc0d10772245c18f80bd0d0204a4108892f0fce4a2c1dd494f8b1e163480247e7806a008401795628d0315a459385a488b302841bc80d109ee02f434084590252538c80b8e150fcd11660688a9f08b1253606688848d03195c04992cd26264b4a22cc3b9017a03440948917063e084422c892f0a0a1a043228643077511662b4911b08b124be05084f71c2a405c01a8379122e) (ReplayFast.packedGroup 6 0xbd404a827085eb26944a189a90d1e26aa0f9c0a100a20c0c153802f055a04ac197865703e6137c34485e305ea090c37f8445090216b4103924085eb13dc03289410692114c12583d2855b579c49f8c2300ee0a161218a2f00ca0d220f9c0a106060a9c02882ad03e616b412cc2072482585c17541f380a20bd401780a106060a9c1568e13024604ac480864522ee459c14284f7065e10249fa8e3b03e609641d683cf888613821d6c24300ca444c1758521080e0eb40a681491bfd0eb6704814b1de10bd601780a106060a9c1568e13024604ac480864522ee0cbc32b82f5040e523ca4885972c2e4fec49181d114aa210a17ac8f1054e13dc2d693f518de0bd410c8ce685eb01948558ec908d2429a156c3032bce2b7449f8bb318450a9e113914312110a0e4a4888b27be2dba036c06d1981024e32d8ce680db25f45968be115b62322032d449252901460508093005e0cbc0288303050613dc70a860702da1e04032853b063a0494a2182851fd63ed4799806d1cba094411e807b1dd2416ca2491e1079d0a0e017832f01261e0405084f70c0e014470a830305063974128823d047608d4774905b1fd6404c142804903b60054799807b043e51241e742838142024c017832f09ee116470a86070f020a9c86782f5055a137c14142f5887643a2153c4f71c2a181c21890e8812700bc1978093047a08d415384f704a20124094807b292216b4490920b04e61424240821918b6323c4e58cbc854f0284017832f00ca024c11e823b046a13dc22c8251009246d418c807b019a033ca249491054e0c942ab835d05e90c1e58e8bd106b63242153c5ad0cae0a9caf4840d223e191401994f6854f0d24153825c85eb0c1c1c48c6f07860bd4a928ce6860f0fec6378307128d0bd6183846a8127024c1fb82f50cae04a487e83f2812700bc19782f50252049428480a1075a024a1fbc2f5005e13dc094832f07b230e2049c98701250e269fc8c0286f73cbc12142f5814200bc197837b08b2019417a845508ee0824050812b09be1d741d483f7064a0e2223bc2f50f1e447c95282f50f1e115410482fd09b600bc18c80a10cae56fc12182d5121209ec9b9445fa4c2302a22ac2f506f600bc19780a108b2117c22a447381c2050c239445f805e0cbc0508657063a0c64095812309be13743ae83a908b602f48b38e3b2b7e22ec206445b8752028432b8e13077e56fc8b3840d03e60964af5824288ab0bd4050802f065e0dec22c878f063a0bf432b83190256136c22a445998b62f1462f8b0f23aa315a22ad5bf04862d14344440791fe220c3dd889a87f711ac4a388bc85eb00bc14180a1065e0dec1ec82f487b7051c71a437b805e0cbc1bd43d98a120bf21ebc5f51a1d0f4e6758ce725ea338a1ddc9f11c3209b45bd433b93aa27bc3dd8a4685eb21c44574065805e0cbc032850b05e905760ae8840865b06d447142f58f0258ec156c4f715950196017832f01420bd411e823b055a04a4196850d18f205b419c837904a201248da807b07760fcc1dc833b00ca3fa47d8905723c23b9a1ddc50d0cae43f427b949115910ab6050802f065e0bd419681d506720de4024807b0a1658ec8e082ad202e295466542ad86f20cecb1882ad21690cb632b8303009201ec0658e87065a58a409483f318f2143435384f707710cb661192970a164704985949708ee0baa17ac32d02520bd219dc46b0b86170446f8cee85eb00bc197850b014200bc19782f5065a0cec05082f5005e0cbcae183ba86770cec92b950906721d741d48e3a85eb0cb4094802f065e142c196802f065e028417a833b24ae0efc1d4875d2a290efe7098e3a86770bf41df42f58606384c01780a1252e0c74ae181230256459c98584dd07b211dc71d822503e6096412182f52382145a196c02f065e028432b8c790a1a0cb41e98379067243f427b833b202e2ba42df806487a700bc19780a118f2143419686572c520a0c45483bf915e261c4b48bc518be2c3c451882087770de40ea84f714e2405cb1d922510b90ee644483c121890ed69a78622876701e42238388875f04aca2642ad8cee405a06dd26901b6104a028c60709ee0de4028428395c62be205ec4f701a6035405e41658ce631ba068cbab049e28da032c50d18f242d2028d017079d00be32b80d100ca00bc18191230052058c89d402f8cae019493e806502ca00bc107828300a21a14336821101a204a4050865709ee405c10081f5023e0c6c15682390c521794456845524f64ee426685170a421a521bfc40717150ab6156844b23de548422742ada526448472d428380ca01440b2948b01a200bc107820106360a0c0bc82ad0a5615343eb8fc6855b1524ab185188507522c10782012aee154cab1852b0a5e2a4c07191911149059602880d1005e084410490d1041e02841568165222e458cb0182830c8a190c1f9837f2ade13ac1dd83af0a9a26da1d7c1810a26154a0b2c37909ee0592156c02f0422082406890d101420de427b8ef302cb405c0948164805f02841bc80d100a2195c03284f7063e04a43268647060a00a493e899922c60b7c80b8165005e1e6c40682ad075e05e428e851907620eac2a68448875f155c2a9936d131e11142898916855b0ab4068402f8c9a522c01785530a5614bca4680e3152601e4124402fa91607140e582ad005e)))) (q (q (ReplayFast.packedGroup 6 0xa4032805101420c0c709807d023e17f42fd890925b209742388125006a14fa08fc05101420c0c153806528a616b49fa8e13297e169c322945080cb01444fd806500a20c0c05082a703e617f42fd8909258e097408f8035120a118c12c929709f6188498583b304850966175824d2382106a0f9c051005e07cc10bc2370c5107ce050806500a20c0c15385ad08161024a138e13023e048c71d812b22ce25640558ea30356118c17541ab8bb2122208fc3031c26579c49f80bd18462a4c0f9406580a20c0c709865700ca047c10482e50bb60a4c128804f0486167ca3d85990e62577208fc0a106060a9c02880650bfa242412e8035229200bc96389850cb243ac12585e509ee0cbc675815b09ee1bf422f869080cb014432b802900c902f606e825d1f2101960508303054e019449080510b5a0c0c70982eb1d46129c49d406581420c0c15385ad0606579c57184730819018e44d83bb13dd0146017832f09ee339c0508051005e0cbc0318065023e02f4056c2112bda195c2ef82171d8a083410283e90c92190c13180ad0ae10196050802f065e018c028821100ca06ac3f8838883570284031802f065e047c27b8e15202e45f4403411f80a20284017832f09ee018c80b855f07120f4c08f93431e7e275208fc5e926862902032c0a1005e0cbc27b806300a2084403280bd0bbe0f5c0508063005e0cbc27b901700ca0eb205ec4f7202e0eb41c4406580c60144108802f065e02842788563104e157c05e8bbb295d018e27b802f065e0144181820704b20a1410b80651c2a018c68e8d21148e1584991934280c713dc187806322f901960288211024a384c08f92dd18d2085c18180a100ca0a9c0d5428584b2081c27b802f065e0a1470a82ad1a3a348462f82bf148e0b541258c18857f16e454b42ad814200bc1978259050a201c76f806386a6018a142c051042204a418184f1104e157c771961084b3384c0288211050a09641fd80a109ee00bc1978d21077e34742b080510422385418195e71e321744156824b05a90966103802f065e13dc14288ff135606c469082591c2a34742b09077148e468416a42859c26014410882bf050a0fee1f291d8850b0afc1df8051060600bc19780a12bce101c78c83e905090efe0288211060600bc050855f14860a9c15642bf840e014418180a109ee00bc19782591c2a0afc02b840707ba13741df89bd0cb2115440383fb0d21115612b82d4880f308c1a58353075b3b7c40342bf89ee00bc1978259040e014415f8587075a3b7c1fdc35b07f6250a1d6c8f5147a31044d142bf84b20c0caf38f19050b014410895e70606028432b8c692212192432185df1416308c024828484b301441088303014213c4413855f00ae52bc15383dd0246096426e8c730b5a033c03d845a840f0284017832f0af506ae2238441057e090a028c0a1005e0cbc02884f71c2a06ac80b82071a3245f4691420780a2028427b802f065e38540d58379202e181c1d68207100d0eb627b88aa840f16c485d41ab80a2028427b802f065e38540d582d50496081c68f86fd1a1d081e050802f065e01440d582d5049613dc70a82071a421bf46894207814200bc197805103560b54125830309ee385410383ad080e13dc79886fd16b1101e37e8d16875b342c8ea8b4e85ab082418180a112120d3c06682d50e160a2c0be942e840f13dc60589b1180d06ae27b8e15035634646078b5d1e02348a0d5c20709ee0eb40d58d211a3a291c5528c10875b13dc70a83ac87f73cc44418c4113a90eb627b83ad0b620fdc54b95fe87ef302c30f89ee87af2ee4608941716c10eb66038d19061f2d544e78a3c859316dc411421384462422028c02f065e13dc0288cea82b713dc66a406d80ce1142028c0a1005e0cbc27b80510759019e11e914e80a3056c10480a109ee0144017832f1c260c0c101806d00ce1024109824b19d613dc66a8ce30dfa17a4673406d82b608241818203005e384c028806d1c761f7412c84090b5a08d4225406d805e0c0c05084f7065e014403683d70b5a08d467582c906a60d2c1878c2287af523c7438c2300ee0c3e02b844a860f16b411a844e840715ac101406d82b608240178303014213dc197865719aa0f5c11882272b5a168c2cd95bf15fa5774260804f052617849fa824d00da3a1c1be85110ba6141c461830f19d60c1c1e390c887af00bc19784f700a2102c0ad82091c260f5c22282431e5e33ac16483532b1d0f5e028802f06060cbc27b8ceb05920d4c1a58c2300ee015c22842c989ee0b221e9c4f718162bec4f78f0916dd0f3e65c8a1d17262cb479a8be0875b405c164415b805e0c740ad438989ee2ee46088b6128b243ca17ace89070d09c60d8891482b7056c050802f065e13dc80b867083e701dc121415b814200bc197820700a207cc03284e302b5081e27b83d7169e344c9618c0280cb0284181807d28860a9c032807904e216b410396170aa909c670994bf0606102420580670aaa3a8c4ac40658142090c032806283e7028418182a7005e384c27b832f00a2195c1568123025624040f9864506a60e241a5834902a2092c12c85ad04e2111422084fb04861a244a0845305ea4adc22f433b914620dc4ca42f5935633fc7528c1084e30d4c1a4824b055a13dc8bb8307079e13dc12182c1089e4fd417585210676) (ReplayFast.packedGroup 6 0x195c0318689040a0a9c29692bb109a565c2f142a7840a018c0948029135e14b495d881d1c424f44408420580c604a418e832f09ee028410287f1054e5414130420580c604a418e832f09ee028415388c32af20814163ccd518de22dc64e42619186235c6738261058e4b7c6374205918613dc050856713320ef467382bf09b208145f081b919490a9e031802904c70284651852d02f20ca44854205842e2fb2033c5db16d64fb436e406380520cbc27b80a100c608241a8832703aa098c10282dd00ce2b8c461850711ae098433a81af1f323d3c7d8857319a9019e10280a103aa008c18c82090052195c50b833d00ce0d241b983af1c763c6467a8243258a118415343af806a0ebc9fa91b8875f131c17582a70d36586a19ec4c7041200a4878825504ae33d4071865d1c750a9e17587690a6a3cba102c319041200a432b85df040a08344c691091e321924321856500ae4a3c67a8c2311ba15c41ba92d50a6a147c9d8869e84c713dc0318351065e028419383af067a13dc197802900c60d449128327075e0b7410480a102564a9443e93f5075600d498584e304c60eec1408a63054e23ec44d88bd040e0d544a343bb80ce112a153c1d521e24f4453186a50a420a9c6078afb00ca0d5477b42638ae2098c8788cf5285d0ebe2ef898d015a52bc884433d918609841638ce718de4b3c4c443278632018c1048029065e02841938a17067a579c7708f1919ea0744651433d8f52395c29682eb09f64fd41fb432780520c3e050832685bb1e0467382890a1658ec87790e282eb08a4b0689e680c700a419780a105ba0ebc18e831907ae384c03195e715c63c6433a80bd127e308c024824305e22a4c40085350aa6141c228830f0511018e1eb8e1306320c7427b832f075e0b7419e80a100520fec0ba806307d105d650b8eed02ea00d42308f19152610241214175a7ea118c3e2823d2371018e05084f7065e48945f68029142e384c18c831d05d614d454983bb0512142c203806302ea1a5c79d43bb83aa262463781af244a3354513809507de0eec204c07925ae3cea203c50b24ae4c2a1fdc52d0f92036c1fbc289194646d444943ef9cea15cc74243d7863a13dc19783af067a00a405083ef15c60c9c33a88c319aa0f5c45e88b711910fbe952887d07560c9c66a83d707d30ecc44d43d798de0f4e0ea8bed131206bc51380951d0a39ec2b98e74877f06bc9d243bb8362025472f8ded1cf6052c26f8e82864f0c9c65143af93320b7616e87a084c3098460742dd875e0cbc27b88d704e313dc197831901420eec461821305ba09c21d6c3ad19cd0eee014832f1dc20fbc2968a5f18d20fa409743af8cae4b4c27b832f0256048c18e80a100520eec10983af07650eee9be87a909be527a1d7c3af19cd0ece42c88bd1082241c47143af835e4ba2138c27119cd0eb610b8389836226221b0cce706ab33542d88cdc867b512c60b86ff016202cc12180cd003e08a2194c64529d90a9e0d782a685bb339c0d7838706a60d2c6378151168605c44ca406383aa142c279806305ba28349148a30864f58e494f8636861f2b8ca57841119410c061808c0e85ff06bc18782ff19cd0c3e759854b14610c0660183f7180d0bfe0d7907685bb142cb1d81d507750b564718841040e456a0b2cce30aba4e5cacd85cf18ce4e540b242c386ee259a15fc88b10b2220c44d8f3511f10ab61568177035e0cb2156c949282e250a153c5471995084e10989ee84e309c40f8428595a653b20f8d34303e20e1a141d34304e3085c0d7820684c3300c6038bd11cc22f8210bc38720ee276c1aa89d4842725745e880652749081e4458355110507c6138885883bf0d842d441b795261d9a0bac1230256195c01b91ef075d01460dc805081b3131c0949526816b16f4411405183622432014c1f1014200bc197802900a2036410884f7202e3eec2ac85d70ffe55fc81a837904c206dc05a881903be05d452389ab28b2324404a8e9882eb081c0ba821327be269419389a284274f7c48a417595ce05d49614207911621644418b6d11f1077e27b89ef180e302c608832716dd06de09286b0835f06e40d8899481b30284017802901b20cbc27b901681b301444fd84f7005e0cbc675802f065e00a427b82070426085c0b680d90f7e2b9c3e08b4f13aa2d641c381af036e093c1c286fd26ca0b0c2f9830123260cf206cc051005e0cbc27b8213040e184c1418cd5070e06bc0db82ff0cc60e143488693053a127ca5a83292a32020c0ef80d90e210a0e0178029065e096627b8b9c842f084c103802f065e13dc10b93df1285085e1098207005e0cbc01484f701420a0c9ef89a516da2452109c02f065e13dc01480a114cd07ce3f48ae11df903662ad86630d2252d406c858f0aed00a601481f1aa0a0142014ce1300a207c44e381f1025201440f8807d0cae00a4181802f065e02840f98a8709c6084c90784ab0a9d084e02881f10cae01f4050802f065e00a40f98a8709c6384c13986291e76113c2a79655094e2a4a0f8c029014207c4181920f08e6129425582eb2bcd07ce27b8d0b1a0a2d3c68989bb180507c60178051042e00bc19780a100a23cec01483031c2607ccaf3821304860b7448481f10cda47d2109d0f1042507ce78c8473017a236a08fd30724d20baa032c89b11462572014c0510cae)) (q (ReplayFast.packedGroup 6 0x9660118a5284ab0bbc31487c928e20e5211fd51b0fc6138210ec02d0c59085e816867c804f009c8a54213804657e2108c0232485083e15486d4841303dc8864207809e1e8a102c1852675080e1ea888c840306649af41f1a8521a7a0c7d56b277105c689e89fd072905964f987da825703b48e74125898e4a7c43d4123839a4db206dcfc310f900560ed801521b5025604a8a1c81b3165c06bc78f08960a22017c02f144d028628983ec80db0d8c3db4067820e4b5a032d3630569018e1b794a4805f4b84510402986e205aa011c0291da6008c014866b004e0c0c7098657005e52fc09293f3157a058cab283730402080c03e89b9121d00be014802300ca29ec01480230cd601b406b850700ca00bc01380db0abe0c0c98982091c2613dc06c80a100ce33d4091833f04aa018c071412399ea0dcc96280638c06018a050d5e715c6084c0508325009e308c493884b1261036601184f7004e00a406b866b00da0c0c32b80d90c9d00be011855f0cd601b4af38ae3004e015c0178373124d036e1ba958e81b3130446184d519390286b2e821280cb028427b8023005219ac03680d72bce009c181893f02a226240b8806511460cb206bc0230cd601b4af38ae3004e384c408852d126e50043d3803726a601e46518057020a218a036c0270606384c011812b02462402033c2350b361132031ccf51e3a16b2017c02706064c4c10480230cd6195c49980570cf2308c192834b06ea4b14301840b060d009e0118ef3005213dc0508023004e019c06b8a8909d615a401780210cae19ac01a956500c6230c64e831b01b2335426c806d078e20c463740d98046244c413406780c6008c33580d7004e13dc050865700ce0824989864d0a0e075493b9225009e012411f877315ca210444d88e3040e0b049c2406d98f20ce446584d280cf008c33580a100ce4e84017928d26f214dc32485690d5204dc28e4063825213dc013937d00c6035c66a802300da4c4c18280d91c76114c67195671dda46142f2966480db195c26380230cd60b7c05084f7004e4df403180d719aa048c09580d900da0c1418d93e1171a559c637952307a60fa206bc4f701422fb406b84f72b86338c12c8b3b1e6a289a036c02322ce19ac32b865f0c9e08049de4063804608449668b01104d009e05084f700da009c094806280db00a401180a10cd62462031c8c3193a2a2401180290cd652fc56c40278632009a017c66b2742407c2fc95e50b4d009e011802901420a8c03184f70142009c104802e804f028427b8063004e00bc2f0820517d9009e05084f700c6009c01180290cd6195c01781650a0e084caf38679056a01b2031c0290046028403193a1203e14cca6f406389ee035cae1806281af00a401195ef0cd6028429686371132574a013c023005219ac27b80a10cae157cabf84f1104e0afc8f7887d04e1008e011832f0f3a00a2011c0230cae49f401195c3041e035c13084f70046009c66a40d781ae195c06d40d789ee063c0508261060207c406b418f8052008c0c780a109ee083c18195e7127e14b46118057009e1204651845d035a4a0430586a5245e2fb20c7c0a109ee09840c78301042e07c61a981f105e9085e0c780d7841e0cfc12593d302a2028427b821d02e2035c48a418f8052008c130818f05121ea408f8ca309be085a130c91100450876744883b183220f210bd1b50f1d083e011865721fa13dc011945319ce289c66e8b9d2b9e338a102c217055a0b049fe40dba1fa008a033c4f700c702846738bed040a07c41c48206805f339c513828317d9008e031802f054e13dc031806706064c4c89182110046195c42d807d0d1233542f19481150d019e0318067005d02b63b6961c80cf3b4c011806301b64c4c094806709ee028410780ad04c2191c3268284841f008c03180db024a4c4c10482b283f752ac30541af818e01ea06dc2a701b608440fa84f70142008c66a812903f5036e06d84f7004604a446182c70046018c107831f10ca06ba107c0a1151106be0118063024a0acc18f40db84c6008a033c0672625035e0b890771351008e031802f01ae018c10e802281af3b4c031802306064c4c89182011c2638ec27b80a101b60fa45f680bd041e06bc16e837301ae4b5c25680e285bb448c1008303262602e419f41af835e0754b1d8964841f036c031802322460804709821109ee0b743ee930b09c60284181931309ee0fa417f8bec81b7018c01191230422083c1008e1301421ea423a852d01b6137c26b8553225227ca187c3e528b5008e0318023005d0b561e08c2a854f018c3ce41fb83f60dfc1e383ce81a303446854215894a1a7a109c3f3051231e428183b882cb296443e40239da6018c27b80a1061e008c461850702ca084c104832a82cb141c46184f700c602846738213042a33541aa816484270754a9183e90426289c4c48c6f035e1f62011c0a1061e13dc0119505054d008e27b806301420c3c0ea8023098e21f401a812302564a945c684e10a16264c23082d504124c4c323817504823cbc52685370d3d0b5618083ad07650ace18282b2854f084c51383b313120efc637421785aa06bc1c54205870e085cb2f40638052195c0318319024a081470982a72576058c1a794dd04ae5592153c2a700c601f410242a7840a018c0928029054e14b440142a78052) (q (ReplayFast.packedGroup 6 0x144c7fc415780fe3fec247806101ca134c2348ff90a263cdc0b781850376055c3ad83570709134e07280990eee140a24cc72924e50d1600184f301f603f470d8f5509ae47747fd8003066e3fdc07e8f5501fe3fbc24784f301ca033c35a86bd0d7e1d6438c8745068a12f429d900109323fcc9a4868b0d3a400c45885f6868b03fc7f782751ff50cde19b80bf817e3a4219bcd91019e000c800880f1fea13cc7fd80e508da0cdc7f781050206386c1a284072006134c4488e5b1ff21a5ca7386132215101e249840689a73fd47fd846d011e400400184f301ca36442cb850f1ff2120424684b90a7647043ce806918dd0d163a086b90ab90cde001880f1fea3fec2368d91019e400427982c10c360d142228e1b05ba0cdc2498ff9200622442878596868b49a4af48c370b3a18a216ec4f31ff6039480095130c364cda001c0031ff63ffc2a08f5502020414123409d89e60b741b340039ffe000c7fb80bf1d2202747aa8101068a14ac7fc43458202386c01d8ffb092213cc3758ffb019e119423689c91fe9027603f80611ff6124427980e50316027410486d10996386c08182751fdd02762698ffb092213cc2788e1b02063fbc14d82971fe63fb42ac87410e7e1cb4361809d29863fe204ecffb01ca033429f87971f6e078c963950f04ca0d142b0809c8a7f119423695ab07563fd2278c18b1ff61244265874d0a4d132e03581ad09e6032c26544d3a00613c47f781031c3604147aa806109e63fec06584d30a7e1c743a084cb8d72132a29fc4f11fde04147aa818b1ff612442f685ef0a7e1d34294453f89e61cb4b1744d39eaa01fc7fd84f3019624e435a84d289e301fc0308ffb092213cc072829d12f21cf43ad91e50763065427842758c36400205fc0ff01f6091a001cffb1ffe1244001855b1ff20ec405f8e9101f603fc70d8fef053a156480187412b561ae423c853e817f3ffc7fd8491017e1b1436586b90e8a15647f781050206157470d40bf9ffe000c2ad8ff90762031c05f8e1b02063fbc14e829720063fb4ad584650f2e3edc52f81e304e902fe7fd84910aca3fbc08280be8acb13cc2ac87410a2b1ae4a8940bf8ab63fe405f8ffb092213cc07280cf1b223d542ae86b50d761afc3a586f50e8a12e425e846d1fea14a42f788912566400c2cb8ffd0a2a53042b0c16f1e6d157603584f30196132a2adcffb092213cc065851f0e821cfc35c87370ab63fbc07f81050206134c748455b89e63fec14d8ff30ab63a443828ff52a2659a470d455b89e603ec07e8e1b2b9646a4b07453fab8a3fd228fc4f31ff6039425c84691d2203fc29f8fee80073fec7ff849109e6147c74880fb01fe03f47f7853f1c36016c7aa8ffb092213cc072873d00064794b07806fa64a3cda001c05b0e821cf435c8939000601ba2acc4f30a7e3fea28fcffb1ffe1244072807f0a3e3c0c02e81950dae1d44293451f9ff63ffc24884f301ca033c06680c70a3e3d5408092131c363fbc01d80710d7e1d1429fd55d200114ae70d803b1ff6124427995468a3f01fc7fd8fff092213cc066851f1272016c0008e1b02063fbc2958ff9025614ce132826d04d23edc9638fec8a57016c70d8079223d147e2798ffb01ca033c35a873d097211b42348ff51ff24acc88f8ffd0886386c01d95b889e73fec067841709e63ff421684211fea49647fb450d80ba3c0a281c4eb1ff113ce7fd80cf09e6400421792b31fe913ce7fd8ff708464002278cf37264a3c0a275c16f0a263cda273d3710f2e09941348fb709cb4ca47f644d7a3b6583a269ce1b099753f4262d1a72c1d12c63338c6124fe1a82171c35b05c512b61b981d6890719a428441b3836620fa23bca7305f90bfe29685e10c7e18ec28c88110d46068c15e82ff01463a6c6518105051d11d643c8873096a2202239c8bf11fa12d4472446b89be433222fc45f08d62a0c796446b883a108c790445f9e563c9c2178f1e88b702b42a74459844607ac484444d86e6075403e8376860f0c1c2264455803e542a228c023156511360118aaa88371e94afa4409a29a021cafa44078c2a12ea1fdc4f716b90fde37886e52a0d0fbe7e9904304da3afa1f6d4b70392038a1f4c5630cd22ada1ebd25d101e58821e9c3d327162c0a1e9c02314fd06be00d81ae879b16c41e641b392b606cc4e98bf6879f01f412f43c1a7ca112a1dfc02306650eee03e90d08773078c011821a875f07e41d743b3947210321d7c02314b50eb620c95fc871703e438891eb04ca119402343898db21ca424d958d21150dfe01f806f254e03bc7ad4373833a067c749437182a61e44818860e86df4a4cad74355906e23321a8d1592bca318219fc43d084638da13bc01d04ed0cf62098411019e56da19cc9e910a228aa197d0d112890cb6255920c8657138c8a988c283f707ec630420b84160a2a194c891287a11fa193ca9d114d06c60d88980864b2e34242431f946221640d9891484031cec100431b8a5611743b74319878a2a2a183cad50b622b3a10ec21d006d0c16263887a8603015410d42ffa91a558407142f5811651d2039d1e300e50b7e75b847e85bb474ca8942c7a31e0e5a10ace8f04290afe29a8603273d0ace22e8480855b043440d42a786960c2c40d42a3a142165480442858e6a48ca141c05504e349340964263a4ae5392130c0231569) (ReplayFast.packedGroup 6 0x25c7f98c5d0d81031628a86e6817f000c0bc8342813b045c09f408580023ffc0c883b080a7012c7488ffb00023ffc248800309e603942a0818b00a63fcc0d38f0300de3fd429387510dee06f40a480c51ff901be23693ef0ef9014e0008fff03163fec2a081ad000603940658053037a23a41c18fef0206583c08b814080a700047ff818b1ff6150424884f30dde1bdc3a587450a521c74345868d0c265244801404b9ff600047ff84910006039407d80ff01fa386c7f78f5500b6012c0d38ff307060a6c47486ef23ca01ba025cffb00023ffc07e8f550a8203ec0728f032c1e57cc37986b90589000600184f31ff602747aa80c700023fd40258e1b04b60dfc01f86b50d6e1b8c36181571e6e02143be919b00a63a42042c085017d055e0008ff509e60274025825b1c360dfc35a87351ff6144c1a2408580023fd4279809d0096096c70d837f0d6a1cd47aa8ffb09d60d12025c04b013a3d5400180cb01f63a44042816f1e6e2fbc095c0491bdd02160008ff51ff603ec748804b000602747aa80c70efa1b043718085034e0d0c78195071e6d02160818fef009602747aa8ff307360e0c4a8404b813a012c042811981f60602042c04b1e6e05b40008ff5000602747aa80c709e63fec70d825b06fe00fc3af86b523363a44371805381fe3fbc1c18ff3034e05540858f02809705b40008ff51ff6012c70d825b0ebe02fa025c16d00023fd4001809d1eaa031c325864709e63fec07280cb1b22040c07d8fef1d22010c236877d066e1b1c36486cb0dea1c643a292012006106c7f98383053606fc16884af023214348c54001800209d47fe400180a6386c07d8e9102063fbc001809d1eaa031c2798ffb01ca032c2a1804b02da05bc2758f371ff20cdc5f7848d02560cd41a38001000e1c3c7f6404b810a014c70d80fb1d22000c04e8f55018e3fec53486f70e8a055c02583a907563fdc7fc84691249055e7fd8085013a3d5400180c714d21bc4361854300a6386c07d8e9102063fbc0728e670132079423483ab1ff1031e0c481871fe6069c781404b81f63a4400186470c9a031c6c880411f6e04440254085813a3d54001864b0c8e032c6c8814902323c0a029c09d1eaa3fec035825b06063c0c0c380531ffa150c16286bb0d7e1bd43a287ef010a3fe427593c91d2102167fd848d0a3d014e04e8f5506063c0c0c3806b04b6016c0018ffb01ca203c7fb848f02ae03fc7f782890d7238cc7f681ef068202140408ff91e6e046c0294341800601ac04e8f55101e3fdc0ab80ff1fde016c1818f03030e3fec24780e504b60a2435c8e331fda0d5c1a08ff286af01ac04e8f55101e3fdc0ab80ff1fde3fec247825b00b624f435a82c48607000c08b91d684b70274001864b0c8e032c6c881192c1d0276001864b0c8e033c0658d910202386c04e8ff504b60464592921b0a9a137c3ce850684b702747fa80c7019e03349998fef01964ad474881011c363fec181846508d253bc7fc41e580060334063826504da09a47db8fed03ca0164528825a860713cca7e86b70d8600ec00186470c9a039406680c71b224dc43cb809904ca09a47db816d1fda079402c821104b629441ee830327e1027606380cf019a4ccc7f780cb256a3a440808e1b0006191c32684f31ff603946c8846d013a4dc4132826d1f6e044402a916104220e7c2b78fa4813b032c06680cf256a3a440808e1b018e4ccc7f780030c96191c6c88119164a153404e826504da09a47db8fed077644da04ecffb08da027219bc0030c96191c32680cd1b2209941348336868b1c147fc4337a5963fb2162ce1b051313cc8ee427580060316011811108d5000e05f82c5018e033c00180cd04ea3d549998fef018a386c27982890a664dc216ec48d1ff10b160018ffb08ca132a144c0c51c360a2459280cb234d0a166c8868884eb031470d803b05123ff400184f31ff6150cadd814d0d6e1aec35f86c30dea1d140748f3704ea11a41ab427589e63fec07280990972123428140c585123ff400184f31ff6039407d81011d223d542a180c51fea11b413a84eb1ff21234142870484eb03ec7488ffb018a3fd423682891ffa04047aa854302063fbc27980e50efa1b2c3a28275097d031606296691fed031607d8e9100fe04047aa81031fde0a247fe80031ff6039416e84691ff2144c79b816f030a03140aa81090216475c78140c5891e01842a186ed0dd21b8c3a280c50dde566416281be85bb3fec24781011eaa0a247fe800309e624943a0873f0e5a1cdc361925301f63a4408084d31ea90a260018ffb01ca0cdc7fb83451d220b7408181011fde3d541448ff508da010c800861b075a1cfc39b86c309a50a2616e83451d223fec0268447051211942348ff90756137c1fa428985ba040c7f783451d223fec19b8ff7091e13cc07282891f6e1e5c365874504ea12ea144c2dd088e040c7f783451d220cdc7fb800309e63fec26b82890afe400430d862b186d135e0808f551ff6123c27980e5238214ec25c873f0dca1cdc36184d30eee00147fc851309d6476c79b87d102a90b761a28e911ff60cdc7fb848f0006033c06680c71c36055c7aa93331fde0b742328003068a3a447fd84cb88d23fe423694ef1fe9055e7488e1b007613cc0d684cb020e135c36286e70de61ce416094fd02ae1ad2278cf3706af))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1c7fb900100460e84247813102da05fc748804308da1df407d81890d8a48e439283cc81d7012c00092a70d6a1b640c881d3033606640758f028323012c0b6817f0ebe3a420b7d3dd24a1055e0ab80af0ff23ff20abc505015f4004057804b222e053e03488d68257476c78140af9ff6134402580011b22137c26d8ff5025613fc0578465029e386c3838ff7200205bc0c492391162055c0c895f10481064600084d11ff6136c26f8ff5025602bc232814f1c361c1c8008ff7031248e402584ff02de055c2ec8e7683130e84395872d0df61d048d58fb704723fbc07c861b0759055e0ab953f11d905be2ee83eb1d8a247a0abc5b31089053e09f804b1b2203cc01f92a70d6e1afc37d87450fca0f2c1e88ff7073e0e8c7fc9001011a2244203857320063edc3f6859d22c104ae0a784650255053e7fd84df1fea04fc268804b0002529c70d803f254e1adc37d87e507963fdc1d18141a23e3fe209fc001083210c47fb87071c3502be26f8ff51ff6012c00088b3119a11b425a8e9111aa013cae680ae8257137c7fa8ffb09a2012c000812b1fee1c1c88f8e1b1ff210c401f92a708ce0e8c09f412b89be3fd47fd8419025504fe70086b68257012c000889f0a16077c2368e91009e55a4057411780d23372075d2371e6d02ee3d588d68097012c7fd407f894a3fe2029c0690b91012e029804b1eaa519c8cb85e10509014e0258f5500fe067c0cc80531fea008c4b1946326be04c203fc1171e0602ec0298ff51d22012c7aa800101d63ff45928e1b236a400420b844300fe3fcc157839106fa0744095961480ff3fdc3eb80e500ba03b403f8193027e3ffca109003116256f4396849c827f3fdc076807f0a7a04fcace8ff908d2444209fd0031162185410740eb80a63fd405d81171e06017474880ed00963d540008d9100ae03ac7f9813f03a25854400816d0a9a3cdc3448fff0216124422b8df51ff23fb41d582ab04f62a8c12f413f9b2200040258f5500a63fd405d80eb09be04fc9788084827f02ec0258f55022e3c0c6c8800100a63fd404e8e1b01d63fcc0c9805d1d2203b40e9816d02f21a2479b810b027e3ffc2488df51fda0aac13d83ce827f03b403f8001101e3fdc2478df51fda0aac0128e8f20063fe415491af267d03ae1c8934d00462004235868900620444075834e82571f5c4cf40eb84f628ba063c10d08d502ee7f780531fea3a440008d910046031c123804d200250d4120861b08863fdc030848f022e3c0c05d812d026200c408783e51e6e0c040c680eb2b923fb205dc04b1eaa014c7fa91191ffa110c7fb848f00c2400430d87d700463a440b681791e6e06340758fed03c6080c95480bb2c9611943b280fa817715f410680bb02561a14049412ba1f6445c6734117809605147aa40fb81da564c04c40c78002105ca1a405380a610bc80040539d2211b402180c701f6014c08b808d1ff20e8c1e5802309a2455a08bc2c11c36016c236804301da012c7aa80e52b8a1bac35b86bf0d7214ec36187450efa0d9c25d816d04ca184c8fc896103063fccad294b904dd014e0638e1b1d221c9c02940fb818e386c7f78e910a2a11b4362874106ce1e5c900826504d23edc2729002818f0124000807b1d2211b402180ed2002031c11c8fb70ae603ec8018615080e1d0439687250eae392c1e885cb1fee13bc2228ffc81f7012c7aa90010fae000403d80c701ca3a4411c8fb70ae6008c035846d00863644a108fff01f61c948d583d1074213447fb84450fda4a7207dc46d01da1d0425c853d029d03962498491200650847ff40c7a002008c748846d077a03b40258f5500023fbc120861b018e3cdc0cc80e509761cfc361877d02da074c8ef8e8a81cb12342488ff90a263ffa063c61b0fae11b4076804b1eaa000406392af240212fc25d8ff9200614ec24584911f923ffc7f98e8f15a20adc0b680111fd9031e236804301da1d0439f87250d861df404d816d04ca09a47f68131077213442b783d0809700040258e1b244a3c0c0a48ffd0e0e02740248ff71fea3fec1d08419004603dc0628f370216031c748846d0409031e9128f030096386c024800102923ff404e8ff51ff61c1c7fb83a10832008c07b80c51e6e042c040848f030e017400b80fb018e03948f940fba44a3c0c0258e1b000205247fe809d1fea3fec3838ff70742400411c8fb7235612643904017a002000423280af04ca039411c935b002e3edc7f683c707920774b1b40e5a0023fbc120861b071609f42d7401784724d6c7db8fed008a15cc0ee8016818f02048008fef0482186c1c584bb05360a5c39f8ff31fda1b940f1827d248a4512062c10f025a04cc0b6817d09a23a442368956817f3fdc80188b1265a1854261409d888e01349f482392869021601181308107008c09940538d7e544a025c06b035a4894b07400380b6062c2488e330d724772000c0010006193428c804b02da3fec0008fff0922000c065811b068605ac7f98347032e3fb40298e9101f603fc07e8e1b1fde3d54a43854107061bd426281c080a7000c025816d0236032c0b583471fda020c1a18ff3054200047ff819700a604ac70d40539ff600047ff849109e600ec366404b9ff600047ff800309e603940258e9100fe014c7aa8101020a386c7f7805b0076021404e8f03018a541c79b8337017e) (ReplayFast.packedGroup 6 0x145c2318033039e05aa014c645099e00a435141978a5a53b428d81f1099a43fcad54193a3922e720c8c02309fe2cec9c58ab283133dcc121408d811a27520c3c4ff112e235a0abc5012629050621583d2825753d44c440d586f20f4c1b2812a81a70e4c1df40a781a6035430840a380621e62045c08b014502361d78b4e8117022c2ec93730032144c3448641069d022e2ec80a30116144c34486570031022e2ec808d01463a7c0f7845d01163cf40a080a70a5e06da0a0c5d90c461a741a540a7811a028c2ec8f3d1d3e11740f786f88147176434485d9090a18fca28808d0bb247a48c1408d8bb2029c046824d05ca0504149828d014600943134141811a176434489992b86029c0a0827d09090506172864113ca1764147834901464534312408d814e1764289845d011a1a2432082e51d460d2c1a792d50146055a046c0a708ba02341858ea305b21d9a053c1412802152428b84cd22f2029c10e41578bb20a3c14989b304ae526a0a0c023003104fe0ce8ad129ae221209dc0472ba904be12895d4825718e419f909b085638e207bd0f1057608a401881eb069205aa078c04f021e05f409640eb806a008410d40e995820c1a072c0f104a600f48f840c9a4f203162968811057a1a8a05fc5071186379a05dceff1c2e051c7a340af8952112204ec001299628fa040d0171ef101fe06682b11835018621883d2802710f41e9400b84da0a7430b90bc800302bc00980011e0605142ab40018016004c000811309c20182005c0011fea004c7fe800b08664002025c049004604b2005c07f1e6e004c7fe800b015e14ec02592370dc21d2427c84d1010901fe0008013001601fc94f930b002d01fe03f80130aaa02ba03fc0010026002c28892ab00e7138400bc131025e015489140019ff6000403084d11fee004c7fe8421091e02bc29d804b07a613e434283e50e8e400439480bb0809000602b800101923fec00b8e9100e6119423493f51ff101ce02580131ffa10eca7e86bf0e8a1aec37a86b70d86039c057853b09721244249848d1ffe400c7fc8513011a139c79b8fef01d203947aa401780263ff40258ffb00fe386c079843b00e6005a03fc0570002055a00bc00b1ff60004a1780131ffa02bc29d80f3087602fa009c081013a01fc0098ff500ae137c1d4920b293a1774ab640139ff601fc0408001015e002c0098e1b002e12340a0409d815e0004005942f03ce020404e84fb09be487a04ec001001650bc0f395c30261020600080af0016004c70d853b1fee01fc7fd87f7091e03cc00b8ff509be020423284b9018a1d02040c0171fea03cc00580af0a76012c00092b1293a3a441d594fd1ff21afc23495b480ff02bc27d80618016021200bc00b015e14ec025819b254e478c8954013a94e13ec042400b815e14ec025800102da002c748804f02fe05f47aa8f37010206140098ff51ff603dc0de86f30d724a9c70d807f1ffa1c1c09f80eb1fee3c0c03083a1091e042c00b407f815e002c748817f2901004e0058e9102fe3d540be8f37030a05b4057853b00963fec07b81bd0de61ae403f80131c361fdc8ee40139ff601fc7fb848f00163a440bf8f55015e14ec025816d01ee000404e8ffd0aaa1084009812a80ff002c748804f000201fc064c1571c3501fe0058e9102fe3d540be8f37030a02bc29d804b02da3fec07b81bd0de61ae403f91dc817f119423c82dd097101fe7fd843d2001002e057816d0a7602fc7fa800b1c3601fc7aa8ffb0276039c02594fd034e1aec7ff86f5019104ee2ab8553101e1fda03fc00b02da05e479b81971c363fec800818d009610f4a7e86b50dc6541a005c0bf1fea05b4057804b000202747fe813b1ff6061c7aa8179236a3cdc20b844320023fdc3eb848f028a3c0c0c6810b0016449c39982951e5222c403f9278830f02bc05f8ff50002027467d4013830e57cc00986ee82af110c03d40bf817e04ee0768ffa81d7529c27d8082817f02fc9128f02817f05b405f86c70efa3fea05fc16d015e14ec02591250dea48dcaf98f3702f23d52057c0bf1ffa03ac0ab8ffb0322150c7aa81931ffe067c05780010312113a075cffb032202fc7fe85431eaa064c7ff80af094e03ac90c40138e521b6420080130275069e07b804b29fa1adc35d86c30dea4cfc07484f0832f05147814193817e3ff47fd853d0323012c4664189a9ae075c98a832a81070434024808281d7445446140c59c36012c91140bf9ff6055c20b80af009600040758f5501ee064c7fa81891c361c1c0248ff72002008c1d087d7026253c4062816d0222044c0868f370fa23c0c0cb8fff07ee06ec1c085070cde1e7405f914d17b2064200bc0f7009657cc03786f71d221d1400b84b8832f03dc2a083890dde57ca0c4c1970311066e000846508da50bc74841978096064c7fa92a70d761bd435a86d91eaa03dc0b6875f1d2205f479b8185037a15047ff91db246e3c0a0c9cf5503263c0c01180c68327055c2208ff7088e1d8c70d419190da3fca0c4c0af010903ae7fd8157082e02bc025800101d63fd402b84470882386c7fb8189243a04bc0ec8fff02123c0c3ea908a83131f5c7fd8e1b01e6012c0b6817f02f23a4479b803b29fa1ad435b86e30d86026499f84651ff20eac9db883908d6031c0848f03031a0552075c157082e02bc00080eb1c36)) (q (ReplayFast.packedGroup 6 0x35da0e9cde31a8a0f4c562923f0862374a0ddc43d1b9d06266978d3b0b2a351a09ecf31001904ae0ca813c81ef04ac07b92c0825704ac9c58667167504ae333845081ef199c46140d9803a268412b836d2a5e45cc01191f903a6535c06c901f02561a840dd8a0f291203dc0c4412b86da407c27b80230c8a522412a80c9047d0366a9781d301fa0db456894d7225a47e412b917309ee2a840119627252e4a6c41a851d03de05a428580d90c8e190c335965121e204ac13f837a8257178c96383e50b09036635089670256177c32a8023025a00841f3820b068e036212bd17309ee235c0d684e9010a01f41748ccb18de2d0c673425584aa142a0bbcce7144e11bc66a412b931204ac0bb42558322141a0f5c3df090106ee0f5801d2b9a4a6c34b81ba849f094c10ec24f0f61020604680808317069488e40f5a5861eec24f835b05f20e141c39305228203d40c5821c84a7008c556831300462ab417c8b34805f0cc4017424f929e0a8a058c2350161093626c8c92818b177480a400d801a0312114c00d2035082600682088447003414f421d801a1e4a10cc00d26b90856006875a827b003409e417782da29ac0bb420f82864d22106d5df07860c62102d53b2741080e0d181a51d2507aea9793c683cf079c135826d1b45079e6c082691b0507961cc923c839f206c098417babb60c747b34171886e0f4a0b2d31702ca05ec170817129a60a2a0b8c2e1262a04040b887750f3a4f9c9a5822f088a181c04e8cdb038f071c821861b2109071e30a8617207905ee8b1864702ca4afc170817a82e3059498b91630c8e4c543ba8381223241bc95f82e102f63af4021817082f706743ce865104a21a14a6c86890e1a05ec1408241057247320b8d04104ca3af40b8960d03d208bc145417182020004a1a82990d0a313c0b694d882cb1dd417085d4823316d41e940db81b604c2089c1e707a5044623e8181021e11aa006c4f7001a204a053c18126be067c182400d804619440068688805f0bbc017952925ca0d7c1b580a729124f9c314807d03a6535ca118247049208942d094e513e6034622583d2814f00bca41813105de18a4a41835f06d60da4053825509f617ec9c38f04814f0bbc3148c3f06be0dac1b494350fd6029c0d7807b02e2007c2fd8228814f0bbc314876727ce30fc4cc835f06d6182412485fb04c605940b8402f85de18a4017900b05de17f4259402f8c120bbc9f3802f00f2029c3e2898306bd029e17792e50c520e540538079022500be08c815d15de09449f3811102320bbc1c083fd048200bc0e38069039e202c06885b516fe093c62b41c7a0823af481283632a021c4c3618fd109ee28dc3cb870313fe11940b683c306ba41ba0aec4f719b904663ba937722e60bbc0f287cd073a0e54089ca5d1f9104468a1832e81d346d408c807a816b0efc0ea8f83015f13dc046408186f20202046c33b02b900be1198235073a04440248233004608bc98a8101236a081c046811312c604cc096945b0992454c0bc81c303d600dc112822303d2038c1a7828b015e18a40178e4d01d202d40c9408d846608d401191b5040e04040888049045e07ac0469277002e53c40e180311576454c98a832b10f654a4805866b1c060ad41458e8d005d02361178233022207ac11a8023262a023422a84f7072a0d4c0ce960d29ae219c0e3854e83db49ec675408da36a08cc11a810109c25614117830f022207ac011820702f2070c1018225044607b40f480e3069e0e5414591530caa4c5452e87c50c9e1a640178e4d01d202d41f78cdd271616340468fca805f4c54017821909ee29120f5ce1f1f7a0bd4ab841118092008c0f5811102660c34096934512f507c627b8a2683df1444a8d93be83cf1d74a1e82fc83cb033406782f30a49078e7e1840c83bf1deca9941d994de0f4a0e8cf251c92051c7ce41cf93fe16d451b41c1816a0d820dec5b119a902d605a82c9199d005e087929f02f2005a0dac373132d0146028882f108e06d4427405180a2275c48141bb86da0edc9e386a1019a1ef40e941b789ee1e520d3c29703ba4d020cdcc6308c5065e3158685281a140411e845a8163158c05840c586b6471c1c382cb01890636045858882d70634a8340278b46009a064c0790e9d031617c92c30f764c148a0849f03161e4a058c6692ba21612037d44b182e090a00ec01d123600740378563004619ac3c291f5026101be2968a5f004600743d488ef08d601bc3c2812d0262012432a84c701b101be48d801d803a328a025cd451bb2107c6e9401da70214b400e81cb02f253b428d8645018a0854064401d8a5a297c00e804b12161ea432287f48097008c2968a5f26d614b405886450a2e2244037802314be012c00e8333026211ac27d80ed93e60f4a058c023003a03144089639026227e4305406f902e0212036c0ed00dd00a60118664803b4e042968805003a328ca1586a30c8a4a7ca76401d99460afc06f80cf01c200a42968805039a0c6c3b780b1094a128463182150a9e097c35286450fea0e3c1c88031003a58340369129110901b6442844700d900a629688051cae065c3c38029034e145c0cd80df057e1294250846129d6318c0b58ca30d4a00c400e838f21ae0e44531960d2a4201b6036809d022d066e3c3819b034f201417f90fc833714b440281970052) (q (ReplayFast.packedGroup 6 0x2b14068409785263634aa5803d297a377c8ff91ec812b014c0258db480a7014c025814f045a36a2029c0950096053c6998db1087a162c6c195a30d7a1c8c02940958096053c6998db1087a0f4c079858b0ca2195434386151b6e16846d6844b089e123c271817d045a1f846c195a3007a1ad435b92ad0e521b0c3598daf0ec2552c1d38d510526450c08281fd0136025c2de84d5012905f60258da9029f162c0a7817d0c2e186c6f285a11baa10ac1e9844b009647dc0c2803d21a64ab435b8ddd0d861294aa58d590f2e11944e4417d829e162c0be841703120a740cc822d00a6012c8fb858b0ea61c7c39486bf00e2434c00481851b1e1d842d08d868333062414e858b029e05f420b8dc10332371c3a9871f0b421ca435f8dbd2b4200243b041898b16053c0be82250cae012c8fb8653031209240cc87570e2a0b3c13283008333105c2c580528313105c02591f70ca2014c3ab871503320b4a0c2cd89045a37020bec6530caa0f4c0de842b087a37546e7920b0b420fccaa180591bca11946ac817d1b11053e32986551a7e186c0a783d3037a108c69c8d3b07e6550c90585a108ca349402c8d471a5a05f614e919e829f34fc30d858b02fa13dc6a084171a7e186c02586530ca21a1c32b85c91a1e1d4c3948d35045a34b40a789df08820a4c69d954b074a34f20bec6510caa024a0a7cd2d0ae634e2082c04b03ce35446a582671a9d03fe025824281a7365caca407f8b263372036c63b0ca205d470a404b80da194432a80d301fe0f4c082807f009612a492c81cf1a7103fe025806d00fe25fc0108b7c80ff03fc08280d300da194c31e863b0ca216ac3c082e5029e34ec6ea8239030a01fa0a7c06d020a034c1e9842302fa34fa07fc0d301fd041606981048097034c02580ff846608c469a404b829e01b432986510d0e062411e804b076a1e046e2404b829e012c03683d30ca6194407f87811b2e0b9466e85c1146503fe07f81898312034c0348d448313053c069806d0ca21a1c66e81bb065206220a7c63d0c76169c0a781348377034c03686530ca219540dd414f8d0e01b406986530ca21954119822b1a8e35146968069029e55b40ddc3f305aa34e20a7c06901a601b488f8d3d0ca61944aa182791a7234c42b985cd1a15034e069806d0d0e447c0a781bb2ad9053e329865500da0fcc0df40d380da0f4c328865501a63764214814e81a7195403683d30ca210fc21585091bad012e03683d30ca618f431d86550cae099406980eb04721e2c11589850822012a0e7c4330a1235020dfc06d07a6194432a82730a12374421b8de68097012c0df881f1a7506fe20e842b1a71034e0e780d302fb08f46e040d3839e034c0be806d07a606fc69f81d79baa10ac6f141cf81a605f4132806d07a60614ac881bf80da0f4c32886552a860f620c2c06d0d0e011c0c2911f0377550c23f4185847a36f411e806d07a6108c6e2417d80da0f4c32986550d0e35640be8d5507e655b42428d57075610941fc804d1a4905f603683d3085e356a069c08f00da0f4c32986550d0e034c0be807f2ada0fcc0c281bd037634e20dec437085e34fa0c2c6530caa01b4343808f01a605f403f956d07e60f4c328823d1b7610cc21785091bc101fe1e986530caa1a1c6ea842f087a373403f8d3a82fb034c047806d07a6194c32886550d0e378c6ec956d07e6374c216814f8a12379a069c06d07a60ffc069806b08562b12069c0d3020b351407fc23d1b89034e047806d07a6194c32a8687083a108c6e78d3f00ff0fcc13b8955009a0c92036c7d70caa195c09880d300fe08f408184170ca2195432b816d030a34ac07f93251a4e05246a0810f02fa141c2358d250a7634e469f855300da144c2468d3c81ff01fc11e8231030a34bc0698d2b0206041431e863b0ca2195432b863f03024aa40a780ff1a4e05246a085070aa606f42d3832d056254f407141bda4d634ec0d0c59304a50616069807f046e08c420b81851ae235cc0a78d5f034203cc6bd41a183b6194486986b5232a087c6bc838d077d0616069807f020605340a380ef02da08dc20b86510caa195c0a78d6b1ac2141c869853b0d6e1aec36186f5030a043c0be846b1a92359c3be8d68830b03bc0b686511aba06140df819987020efa0a7c6550cae4c9415641058caa195c6be82571ada4c9408241038ca206f203fc0d30ca201fc08181bd0caa195c0f781a1020b04340e741039b8a18f431d82330002040c6de85930b56094a081c6510caa11143028dc280ff19446e280d30332053c0828103046600040eb8cdd041601fa0ebc0691b89053e328814e8333034c3288199020a06f627b88d6833308fc31e863b04664ffcad44105a34e07ba069c63d0c7604140698dc5033201a403f81bd0b16102c6de85ab026a08ac11984a51b0a34d46e0889d1b7d06f608280d30ca206646e2806900fe122c20b8cdd0416000411582331b0a34d412f82ef03ae370429d95a301e6478c0de425f8ca619440e0420b8b26163c6de84a91b8d01fe31e863b24122a4c071807f0415066631f819f03321462069c65101a506f63288cdd0ca606f425e40bf8ca2195405f425ba02e372a0f7c1ef1ac9095e0a3823d1a89095632a8657026108fe31e863b01c201fa105c63b0c82194415782ab05620d2435090171c2a372a0f7cd35028e) (ReplayFast.packedGroup 6 0xa640ed83a1091e1b3a01fc6550ca2141c00380590cae19540988053007e154a02dc4e300b2000c02586510caa1a1c32b805b052604c4aea80791186536c0e28105004a153a02dc4e300b2194432a86570262081c01f85511185016602c80030caa195c097825480b346d4001405380064464001804b0ca618f431d86510d0e111431588f7038100fe00380030096106c0f240078ca2195400385071b86194432a88c2800f000c32986551b82001c1e98dc5085e108c6dd95451b79001e6e2804b1b523704003853b0006194c328861b007e11142238dbd1b7649b4000822f1b0a15cc0348d0e807f012c6d48dc10c361f5c00380030ca21a1c2ab96550a9e0404012914d072a36e42c180692cbd00f62c981168007000c003c04b2aa5000e01e805f000e012c02c91f70132025402986550cae025c0018d991af64cf40868d690dbe0c840a3831310c1000e32986550cae186c30c8d7d1b3e37ac098933d02f6455ca37810d04fa027c6b68da71dea051c0018dc9229a37a201ec03f007a194c32881c11bc500fe01e805f00b202642c5806d009647dc32986550cae04c40bd816d02fe09940548d58807b017c003809907a60254029804b0c7a18ec32a86570c3600fc2d385ab081602fc121813122ae07140e58fc9007900fe04a80070c32186c02f804b00b247dc04c80530486195432b8d9f1bd600fc35a951301a2356a01fc29900b600fc6f484910452479410a8dc91ade065408a8d6c807f067c93184ab007b012c32986510caa1a1c32b813102f605fc8ab828f056e0b5c1df40078096014c12380070ca2195c558804b00b247dc04c809500a600f414c923d07020b4c1fd87150d72434c982403d809647dc6cc923d1ae6012c1c083992ab200f403886bd0d7e1c643a282d30ff61c740618da11b3a12f48a6869d0a76470201ec6530caa195c01c803f007600f46ca8d4d1afe04cc09880f102f62d8c4124007809601648fb8099012a014c02f809b07020e3c0038d9305360b4c38a86b92a260392003c29905a61c5435c91bb2a2601c400386550cae04c40a2817f1a92087c6a940e58caa195c0688d4c815300ec99a9512813719441df805f8096014c12340598136016469c809500a634bc14c805f1a7e03e404c86550cae04c40b680a91a8603cc6a3849301ca119c2368d3d1a4a144c3c1817f1a5204240868df91eed03ce04d86550ca203cc0498d4081e7026469f80531a5e017c04a829900b234e404d86550cae04c40548d4302da34d402586530ca21a1c121850702f614ec2a6826521aa027c6958717081234da072cd35013602540298d2f053234fc07c809909761d0c38c82d3070248f2054c16d09220824695817f1a4a11b402180fa8137025404d8d3e80b334fc04a80590137186c6a24059812a025c02c80a91a4a03940298d2f053234fc07c80990ca61954167871b0e8a03cc0ff809b08ca11a4412949b1a79026e02586870152026469f809501f2025c692805901ca014c6978299059e1c4c361871b0e8a03cc14794c50136480424691311a8e34f42c593d081e7194432b86530caa484450d8a4508ca1ed425f40e58ca6099413483b91a6102a66a280a91a7e552c69e848d012e02540298d2f053203e404c86530caa186ca6282cf08ca1c54ab9872d075234ec2c983a48153025c329865704ca3d9c32a865726790266029804b0486105c3298655013202a469c8d3f0f160ea469d84231a8902a604c8d3f085e351204cc0990152373c0de8de281a305fc09840a98132105c0eb86530caa014c0258e9d24150266494809780a603fa04ac04b1b6234cc8fb8103012a1adc361804b0ca6195432b92a9026205b404b8d5100761df404c8dab08ca19d204bc6550cae04c4025878302fe04346ba81471ac5025602586530caa195cae28dab012a434ca898d831aa236a40bd92a9026202a433a4095809657146d586530caa1a1c20b842507e636b4aa1956c80db014c0258d3f1b3236c46c491f723125542029c053009601b46d88185012a099c8788da4812b012c029806d1bc6025c11686870a620392036c05300da0254878825f009636d46c682671b4d0256036804b012a47dc029868701a20e04878828d01ca36d46c68da7007a0a5c16687150d7201c4ae28417158a50f46e940d180a643c4036804b012a47dc0298687051a03946da8d8d1b4e034420b8ac503a64c1c6f5919d1bbd034602580530d0e01b414680e5012a36348fb90d30d6a1c2406840e58ca61944034964481a3012c31d8db51b1a369c0a781a71bd60cd415d8607062a0b0a04bc06d00960922036c22d03c2014c025863b0c821944a7481752c1a3c6455f84f700da096a04ac095045a34d204ac0531a8a01a43288653009634cc69f861b1a1e195c3438d2d0a62277a029c0531a8a012c072809500a6162c3438de301e637ac2d08dd9158a03446e2822d012d03ce31e863b0bca05f42d240e5812a014c07980e50b42378c6f5817d82fa36341168dc482fb186414e86530caa053c20b84311ba60fccaa18465233e356a0a7c03d0ca2195c30c8ab1053a194c6fe81f909ee343a072c04b01e647dc112809500a6162c32986571bc6376409a8ac501a2123c2f294e50fc2363401e94bd0d6a1adc39486b3074a377caa591431b4e3934072918503f903ce0298d4481a3)))) (q (q (ReplayFast.packedGroup 6 0xc600e807d024a0bc417780a1015600c4119823d22c600f605780b503aa000401e8f7c806300c401180d724ae11ac22740ab803e007403e80ab004600d40c69178822b1a7c351837525ad03feb0e847707a503ce2da80b481d70dd406e9151034a1f4a06dc64509c203da062c15b036e045ca1681148037006c01680230486266410d40a98cce26640928023015211ac95483c0812f03fc333867f004600744fd80ff0cce025c33e80db010203140758997027503ae09280ff1332199c4fd8081012e1e7433e80db018a257c0119419251a2a4c075824306a205d449a87eb089503ae01180eb047655ccad7844a81b7020401180da818b03fc0408003040614dc28d409781fe199c8aa80ff0cce27ec9468129012e4564ab88629227a4ce204bc12501fe199c09784c700e2020400182eb0d3a04a4300928d26fa266428e809707da05b4071922513f6016c27a801d00462a4c062407180e205d2062c3d30486011c4cb8075014e031422f863301e60ce44e68323026a16d442989eb037228b209acff11d2a47847dc412f803a1412094c0ff003a04a2001c6670046000c0cd412994ae141207fc023020627ec0f8899902b607e418882fb05f203fa092c94b040a4e843eb85351525048627b8190822f13dc3d6411589ee1f0a088c4f70b8d041627b8b3a820713dc55940ff89ee2b9a069d50d00d1016698a83d31f0a073402c812f01a503ee062805101e503e600e82e1238a27eca7d833109ee07b41a98ce719c64c4467540d38aa613f420b80230f1e4aa493240c581f2031421784191db63f941369050818b031406984231daa09b47f040f981f203ec20e904b1fbe09b476840fba0aa3f9c1368ee481f33b64827826d1fc503ce0798fa11f5610747cb40f381e63e6c2118f9481e710bc20c8fa681e3033ca5340e58952027a069cfdd04da3b32068d2a90819031682684232091030e3c783d2817f199c011809e8177008c92f8a6c8007000c0c740a980064f0a053c0032511028e00196128143000c1b7409f80060eca032c00300c9026e0018fc48133000c54340278006009a04bc0031321025600195e88127000c109408d80064882045c003271d020e0018a0a8103000c93e4071800645d2036c0030e1901a6001864e809f4e6c027406386f20d941274055800658a2027c00326fa4c3c263922509c6061c27d807112ea20c402a802309ee19ac034808108aa018c3258a51226e54ac027809919aa020c0368ab281074dbc50780a103d5018e001805500460f7c03880690102115498781870cd613dc418897509f64894263937d010600dc8b08049009e026466a84f700c60efc04681d51ef6026c05d4063aca2018c12e406d877e075405d81f900d9020e038805500d202044ba84f7261e061c011866b09f6138c0878a5f227214841df808d03aa00fc665916f1ee624544ce937b1259020600184c726fa049c09089ed183901a6001807100aa13dc01184c726fa01a4093812128363072034c4f700e225d401192a508a600fc0c9808280ab4c3c27d809300aa06ac0458095012e46049f3808080ab024c038897516f2015495284530a4633540f880232882020a02ac07112ea024c5bc806900aa008c1384069a61e138c3e383df01262de4987818709f601c44ba809f0146008c096804f056601a403b8243044e18348a18249244a029ca0d93ba814f02fc66a80a701523d4c1488f44817f1dc418f40a993be15cc0e886171e163db40a38e22814f39340f8409f89ee0efc05781d519aa3dec7a3809b8ae602d2034cb79261e13ec049807112ea0f7c9be89730566008c04d83bf015e075405a8f7b1e8e15cc27b806881370bb490482db13fa059c8a84097826e0c1204ac2010249024e00190fd09ee024c0a8930f09f601f40948095173a46f459d4095812a2ee2049d30f09f6000c263851d0126029a04ad1c915ad01c61ef80951d8a0fac04b86ff00e1025e0628095812a025c04cc5e10911025e01184f719ba02540d581771565025600184c7004603c428e809388f61a22040c4f7077e0202038c3df0bba01c42254083955e2b1c4df92b680ff129c8b4407187be5532036ca3113de278c48a406980062b1c51b8d0f19e2300c43f899d239258a45d5405f80061a2202dc00300aa084202cc0030d12073408840538b720f4a025c3c507a500fe00190fc800f08cc04e400380b2000c02984e30ca2195432b813122ae1124003840b007e181493c88c2800f000c02984e300b21954224865725521944461926b0a9d000e0018059000e110c09a804b0d0e189402986510caa024c46880d3046a071c6e24053800e012c3438625000e000c329863d0c761944029805b1bce370c11a85a70381016e001805f0476016a02fc0070006111409a86530ca207046e2405b800611142238417000e017c02d8dea80bf001c0018445026a097a02dc0031bb2374c6c682350fbe367a029c6510caa142400380030ca618f431d86511bce1e042d382351b8500fe003863d0c76528a003c003000e08ec02c84f7000e000c02586530ca21a1c02d8235007e36cc6c58de700a6110c3158de11ba2186c2b98d0e80a7366c6f3863d0c7619446eb85ab00fd00fe003865700061954a78810f00b2020c11a804b088a111c01f8dd31b6a36346f18d9f1ada35bc6ec804501f2) (q (ReplayFast.packedGroup 6 0x575a037c37906ca417a021c05900460124008804309fa53c402ec131021e03a2021c0590022141426f906b294e033c065879d210614e404b9073223e0baa01cc0230022016408694f109fe469c06594a68023002c7bf907f02924894789400b80b204040058685294d002e01681d502fe01640808ebb001600e4021804100f641ac7e68447088608bc841868320e60684000400b80b200b475d925b1e2601744cb819d20be067c8408153020251dc0448f43030607540b6803d00de0004117823321063f3481e8eab01ee1c0c005829b002242f436090852042184c10a83710b4239b424b406f80b2445c016925b1e26265c0ce905f06460a940a9810128ee02247a1810b033e420488c906b01fe3f3411c934b1d561114037907281ff0c8c111839f074254b483940f980d6489487040dd805a131c0b1877f0a3a037407c84a3243203fa09fd43d131504f642a8058826f208452940bb805a02ea064c0590a02503406441359642008c9c58a9a812300b45ea8c9b164204f454d402d80b20cc40488023005a04c2017c79d00b100b601681cd005e288c02c8135005a4c542718f5d0a42058c2a24115822a058cac0834a826b00bc9c591c915bd00b609a9317005a58949b64135873a0b8402c813702be02443ba802d004604ec09a933d101904de1cb839d055e04fa016c059072e0e74157813702ae0154016813f80b21e748e1402d80b202440118137072e00fc0ab8055228e1dd40169315103604d47b3960d0f3a20344fb8445013a094a016c02d00b100be02c802d00b2008c0178a8d026e055c5548ab1096a2abc09f82530bce19fc19886670c0e42120a7c20d152100be02c8091262a00bca329147007e008c5578aab136a2ac402c861f27ae094a09fd3d700b104de02c8091262a00be017850480af015cb364135804602444cd412f81ce292201bc03700b1024602c931509be024208bc77500b1041608288eb023223ca082c071064d024602c8331025e0e7402c931509fe0bb4a53805905b619fc3238117102a0cc49eb8105262a13fc0488fc308aa203414194f3258e2894087834f10f904be02c833127ae041498a84ff1f0a44b42098127a36a03b208bc05927ae0cc40828f8505c24c5c09f92be820b01641988104815f02bc009809b016a3902057c0af1c8e02e472740af80c202bc860410580b204bc98a84ff1f0a1e743ba811700aa041409382c728722244076412780b204bc98a84ff020a1dd406f841301d9045e02c9163024e437c08b81c3072e0e740d182870301045e02c879d1f0a045c163816500f9045e02c879d1f0a045a097c0590662016498a84ff0eea5894ac4812ba87a0762094c0db20f2004c839412582f20752091d11700b1045e263817903924d7c28e81159d1e037606e916481b7036c0a080b51c59036e06d8e308223147490a8518820f3c4c83f814b029238b48da8f7e820b5894a534103a9925862043c087135903fe140818081f332641a6402f805e016601181052716040a017cf850662008c02c867f0c8604c4a5696251222043c017405981fe055c011810701f2017c02c85e2820f3e1404240ff9f0a0cc40119483026103ee07d8fa11f56050470640fb81f602bc05a8e1081f7382c0098fa681ef3aec81e826d1f9900de1ee83f107ca19a4ae887d7044a00dc2b1808a81e738f40a0909e81d71f2c03881b281c7008c9c5886081b702bc84140d98a12120c8b140c5882e044205ec417080502e620c83d2816b108c1e940b388420f4a057c42507a502ae21a83d2815310e41e940a1884e0f4a04dc42f07a5025e20e83d280eb13b41e94073896e0f4a038c5bf07a501be24d812a80cf07a422c403d803a06d2005c041001500d600e84ac8063001c0fd402f81f2048a016c023005d00a6a3b844c803f001c292401ba9524c849884007800e025a00cc44903ee0f4a003c9fb000e006400e80f70242001c00c8667003a142a003c125000e044c00c801d01ee001c0118125015a593a003c01b0032199c092815d003e18a411e8006803f007400c80f700461a5cb27401b803a0064092966f01b5006600e807d024a008c00c864d0c960c2c038801b0c56007c1788029047a08e48b18fbb018a045401680312cde01ca018c07d007900b601e844524d100a6014801b22d6188c09280fe8053049400c864d00e20c2401482450046266418040298036007c1df8023003a01f47758019003618ac3258e1d05e245ac09280d70052552408a402981ae049493484ff0151006e00c8309017204943268071003a01f42eb85d9005a03ac014915503aa00c4037801b0c421a7c01a948d152500d601184a71dd6035a00dc01b00ce18a2018c01d00fa008c9c3802922c63cec00e807d00320c2405c80eb25ae01d46f7402980320c2405c80eb005a175c09292ef003a01f401180c5006218a496b80af024a00a2018c2f1152614d408a402d8bb2036404d401f8c560db450789d105e62a840c54019803e02e4092817525de008c4cc8fbd017a0d249468a9301c618a434e80190a2e558c05080751d3a035a00fc01f0bae1ffa00fc035005a007c00e807d024a00c431586290bb217fc05980ab016a01e408083d324ae103c9e380af22c608ec07d40af815e057205ac10701b20752057c15b00f204041e993c701e502ae08a8ea325ad) (ReplayFast.packedGroup 6 0x24a02bc0010112019c07b805700464aa202bc14500ae209a033c55f0046158c4cc808900e2039c03e809f179d0176005935e80a7180c25380c6801302ec00480ed036100be88f851a8003489405d811704a600bc011800112de2ad2000c0011332014c59c92c30be23382029c05d00e60004017899900d6332459885eb00a60d6c831815521190176000899900d601746648f311661017600081230242266402e8b211e62326a02ec0011332017403788d480bb01747988b0b10ed017601180010cc2266455882e304b1000603380bb0002008c035805d27162aa202ec05d179a00060118a53000201ac5988b0b1641019e07188768003000405d8877000203640918121022e041402e868b06b6418c129812f249e131c08d80670139036600088cf0002008c43089fb279500060918121022e01ac011800101ce104c77d81268003045c091812101b20cf4000811d20f2026c07a411d8246048405a80b909be41ba07ac12309be419a06cc0230246048477d87af0002026c2e2405d805e0172057c0cd02710176035805d015e3334674807380e60002057c06b00ba09840918505167a335ca1695cd1451017601788d9017601ac0918121004600bc666805d22ba191c1a98125157a04c2037cbcd1671003605784b501b211cc0378861001a11d206cc4b5151a31c406c8b0b1625036600680ba815f2ac46748b3901ea02ea035c02302460114098806b025601ac091800101b202ac02e80af0c8a046a035c12301560944022802300d64464aea406b824602ac06c833d04a2011401195d50396000408e806a81b3048c02280ab01b1047605c809b20f101ae03581230156047405a906e8257048c02280ab01b204aa048c091193d046608c804b2319019e03d80672c190556097924e823b419cac48e2a8237447c173403181f2037c0184069823a046c03440eb81124f12002c00514ca01b204ac4a70c9a025202cc4a7082a492426484e0805b00b40754003800601620a9d61f00b102fe05f805880c700b40314151805a083a0a6c02d28ed00f6016803d00b1052e0cb805880a300b402840d5805a035201ac059005a00d20a4c3d700b1019e0168066828f00b42588058828b0fa402c4029805a00a402c4031806201620a1c37300b104e601682c2825f00b40a14129805a07ca092c02d06c9047e27a8058822b00b441e410f805a1f2a086c02d2225042e01688008213085c02c410782e6016207fd5d900b103e6016923a81ef403c02c40ef8f120162076c02d106d03a6a66805881cf00b40a940dba8be0162068d40d00b1032e42f8058818f318402c40c59e820162060ce9300b102f69d18058816f00b423840b1a45a0162055c50100b102868aa8058811f19ec02c40898cd20162042c66700b101fe0168bd480f700b41bc4079805a0dda038c02d03a901be016888e80db00b453c405da2c60162022c4fd00b1010e915805880770104136870123761acc38a81fd00e2466201cd38b1cde21d2019c059047602c200bc02d090d00461ad8a52801700b40924005805a0d645254001800a00040b18010800b0164016879d00dd000602c854500b200b400580050d0a1e74011800110c24d2429c905f030606940d48f431e26042c436833502b21b9c36d938b0271002e02c802d000a002c03b879d0002008c0a1905f10da00cc096813302c6131c00b877e806700cc0b48aa2802f128c28e400b80b200b400286850f3a048c27f80230002002c107905f10da04c48e08163022a0a9a005c0050016112c091802300220584235401180b200b400080050d0a07541aa8f7e801701648b186450cd2224428b8059000a1e74342807e800b001483f800b20e60284841400b8016004419e8e2c8023002c002907f015650f4835400b80b200143414009805a0d52002c059000a00243ba811e8013016401192a90eea1044002d0730046420c06d8097009241ac26f805d08d500060058e2d0002001488f8128800b01640028f7f00020024083801109fa153400b851a802300b40028f7f00020024083850503aa136c9234009807200160008023001638b40a690e120fe031c08680ed23ae4c948d380df26be0342000c02d00b2008c0058e2d0d0a00040028153028a3c4c0a5907f09fe4aa43ba8414800b002c71680f91efd0006011800b0896113c0008f7f018e4382000c02d00b241cc84180050b1a42142c980010576162c342800b089e13fc04287d70f3a054c1b88999003e00449098f12800b0164005844f09fe0214839844b210638b401d856f07c203143a9871f0e521afc00280bd001204bc5248ebb01de519c7bf400580b2420c005844f09fe021401d856f018a1c7c35f87550dca05b48398e2d018202dc24d84951492420483e80050a2605547a1403b8016113c22580230022031c7894039828a3dfa008c05902da002c22784ff004638b40a38f7f02fe4aa48dc8ebb08ca039c01d9283025d002e02c80230016004401c8f13008601e422384ff088a420c042906b29e2266c839816d0212043c7a1807b1d7605bc022808f045e00042c980890ade01b4180408f80b23d0c0b690830f3a3f3412085730112162c2c6908505764c240b04089818a1d54372816a808b0e84841823904663f340008573008a164c10c8753018901ee04780590016008c008804309fe))) (q (ReplayFast.packedGroup 6 0x22007c00100ea2a6a004c023001e00245578011156a29d49888ab080232ad400880ba802700040a7400f8026003c9c58b3723920c4c56f863505ee18c400d4013a7162ce2007d38b167a002605e84e3001e004c00480011cde01fa004c01d0012288a009c00f0176008c00e81531551003e05e84e30002008c01c88608017000409a4009810a4402000c00f00120224050802309be00049df8049001600240588023001e3f0c88f926505d5000600480b10002033ca5380128003000400c800901120054185808b010602c4011800f01420d3c02f827b0496158c26f81e3001601542d685e5003e00c4017401f801e002404480f7021e1bf408a40158012022405080b10046003c26f812d009200540f1800a802b003c011812d0092004e00480b10112028426f80f70016014c009400f8012022407b8028801300840278027007a00a40048027005600d4128802d0826008400a800f1e9a3dc47d08e8100aa00da007c027005600d4128802d082600840008335016a39f47a58f6f001e0104136861b00aa3d64110829903b6069c8cf932b225e3d942328f9f011a3ea200ac027005600d4128802d082600847d58fa71eea3d4474280b91f36562402a80cd1ebe007c00a860b1f6900c601a8251004200c47a68f711f423a0401bcf5b0532076c01d86d280630084054809b016a3e5426f8fa2805f00847d58fa7016602e47d884df1f3500b601580f1004d00ae090801909c20f54a8d802b000200a401193bf154500ae09080bd0052054400c951b00464efc9af4027804e0bac448802b0242113a015c02705d6224401540278052009c09080ac804f49a4013402b8052009e01080268053008400c8001252e4bb403e816301ba060408185370a6a021a010c003004200a4022812101ce104c26f80c28053006402b84e0804300648da81210056138200cc64509b60282000c001010a008c01480190212027c01093c5005e00dc413402981c2037c03c80ca8033000400c84df017900660108019000200a406b800100a602fa014c0210002008c001858b00320074042803d04a200d40d78055005221ac0698065005a0a2c72680511d0a3d7c7ba8a811ea100b600080850042008c02a801910d601940d7802901a600d4128803d0006162c003801d007e00b404d8f5b1d023dc47a680311ed100fe0008085004600640108055005206bc01a8251007a000c2c58007003a034c032802d1eae3d8c7a48f6d1cf600c677c829703ba00ea014c64b2ad62612013c00901f5008600080bd0032137c000811f0186001c04280310a6e02bca534019827a0002009c4c7223e0bac253911f22d1000600c853b0002039c90c853b00b900060008019002602c42908125123a02ec8ae88d880270004090801900f6049452a4001803214ec00091c1294e008401f800101aa008c05192648003009c02c81250b16008c010803f003201ec014803d04a200d402a8001002616b400b804d2b12033406780a70ece1832014c02901f50166010803f004601ec04f80cf024a137ca53800c804f008401f8023004e028c2084027804e0082014c0290a8203cc85c4029a13642bc0a08e38804f01ec26f800b007a529c01a825100aa0334067801f0c1a049410e802680430284044813f022600f402a94a7019a033c00f860f00c5006600c8129009e0064094804500b2006409480450051006602d80190041016e011804f16622aa402d8999198650b44fd8a2080b7333459892c919924c44663405980564c2a00cc0450006153c02c801900af00ac014404f808a155a019c0ab018a015c056402b87aa000c015841524d6041c073402b87aa137401581010216013c08840018066000202bcf3b0001015611a8000807f023c000403d847a000201ac23b000100be116800080574ed4014c003236a044a005c44b0185000e044800300e2008c07b81308007002c07f8002804f004c00bc0170136025c84d4017a12202d48474013a0123b2c7ec8a81208d000e02180890016036c2a680030186447c009400d801a005c04d80611c7d005e71c8171215d004e0bc851a801b424471a80132129000e044800b01ee000c06d80231e0d002e0068043000602240148017001646d4013401781ce005c01e80d7017e447c04a94508053010c00691e6804f00bc061400d835a003401080e9017500860118a231551003601089fb0086039c90c8021007e04840a684e30b1606b4306802727ea00340118aa9239238845cb402781121694324856908c6145a010c021005202040218023024201540739219029a138c04481ad021a18340b0941900562f3c2d3802709821354048402ba2ce02941f18077089612042cd8453048607d418b8023155e0014558892b070e01b2014c021008601540018121029a138c04481ad000e00f401a8143028e03e408680fd0a4200a422095ad0902090c287805a8053112c1de854704990086021812101ce008c0018089004200ac7b38825005200f40ef80d70486166c045402981ce48640b040218052017c0018020801b008c00640218042039c2f18463000e4864005851a8053010c011812102650036006854a8007010c04485630046000c090808b2959000e000855f0086015c00e8071005201f406081490bba000c077801d0046158c044850501ca131c28e80eb00d2) (q (ReplayFast.packedGroup 3 0x4d400180071cde138c03a804311cd00160008135009600040028134800f001c9c58002800f001c0088b32800f002c2c58119000e00241de8004801300243b3803d0bb20b7a003cb15078e0016a0a8003800204c4004808110c2005400780091332000c04c8aaa800700040048999002a004c1f98007000a01ec84a8003001a0cf400b400380020024003807b000a266400a801307e6006443080031f0e489409d83db1e3500664fd8008802b00240038015156a02ec4308aa9037204da00ac009000e032406880ab01b627ec019814b2046191c2a780b709561884b2a80ad004a483c01a8047000a20244da40119332) (ReplayFast.packedGroup 1 0xb001200140118003000e034402184e31cde0002004c02300062c2c3bc400784a6008c00340058046004400240018002324a002c001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35563 : (runProg 6 (evenMask 217) (s35563,get4 s35563 0) p35563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h74 h76 h84 h91 h94 h104 h107 h109 h110 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u45 := (R u109 Z2295 109)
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
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35563 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4594 u43 43) u107 107),(R (R Z7595 u28 28) u116 116),(R u1 Z3 1)⟩,⟨(R u84 Z892 84),Z5257,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1787 u43 43),Z5640,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2860,Z6761,Z2860,Z2860⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4810 u76 76) u91 91),(R (R Z7760 u28 28) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,Z5356,Z1112,Z1112⟩,⟨(R (R Z1972 u104 104) u110 110),Z5742,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R Z3120 u128 128),(R Z6941 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z4921,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1254 57),(R Z5444 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2285,(R Z5853 u117 117),Z2285,Z2285⟩,⟨Z3500,Z7211,Z3500,Z3500⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5022 u43 43) u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1606,Z5531,Z1606,Z1606⟩,⟨(R Z2607 u116 116),Z6354,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4215,(R Z7449 u28 28),Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4688,(R (R Z7647 u28 28) u104 104),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R (R Z5278 u43 43) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1823,Z5665,Z1823,Z1823⟩,⟨Z2908,Z6823,Z2908,Z2908⟩⟩,⟨⟨Z288,(R Z4839 u76 76),(R Z7780 u116 116),Z288⟩,⟨(R u7 Z1143 7),Z5377,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),Z5768,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6977 u104 104),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u74 Z473 74),Z4941,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1355,(R (R (R Z5464 u43 43) u91 91) u107 107),Z1355,Z1355⟩,⟨Z2401,(R Z5871 u117 117),Z2401,Z2401⟩,⟨Z3632,(R Z7267 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z742 71),(R Z5047 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z5566,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z6446,Z2658,Z2658⟩,⟨Z4274,(R Z7469 u104 104),Z4274,Z4274⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4749 u76 76),(R (R Z7695 u28 28) u116 116),(R u1 Z41 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5308 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1846,Z5691,Z1846,Z1846⟩,⟨(R u121 Z2953 121),Z6856,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4859 u43 43) u76 76) u107 107),(R Z7801 u116 116),(R u7 Z315 7)⟩,⟨Z1182,Z5403,Z1182,Z1182⟩,⟨Z2083,Z5788,Z2083,Z2083⟩,⟨Z3372,Z7001,Z3372,Z3372⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4962 u91 91) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1484,(R Z5489 u91 91),Z1484,Z1484⟩,⟨Z2463,Z6014,Z2463,Z2463⟩,⟨Z3691,(R Z7338 u104 104),Z3691,Z3691⟩⟩,⟨⟨Z783,Z5207,Z783,Z783⟩,⟨Z1723,Z5592,Z1723,Z1723⟩,⟨Z2680,(R (R Z6550 u28 28) u104 104),Z2680,Z2680⟩,⟨(R Z4363 u91 91),Z7508,(R Z4363 u91 91),(R Z4363 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4790 u43 43) u76 76) u107 107),(R Z7737 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1074 u117 117),Z5333,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u109 Z1908 109),Z5711,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u57 Z3029 57),Z6903,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4886 u76 76),(R Z7838 u116 116),(R u71 Z332 71)⟩,⟨(R u84 Z1219 84),(R Z5424 u91 91),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2183 u110 110),(R (R (R Z5811 u43 43) u107 107) u117 117),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3430,(R Z7025 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u109 Z632 109),Z4992,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1564,(R Z5508 u91 91),Z1564,Z1564⟩,⟨(R u57 Z2518 57),Z6178,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3824,Z7425,Z3824,Z3824⟩⟩,⟨⟨(R u65 Z840 65),Z5236,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1750,Z5615,Z1750,Z1750⟩,⟨(R u126 Z2818 126),(R Z6674 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4486,(R Z7544 u116 116),Z4486,Z4486⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4607 u43 43) u107 107) u117 117),(R Z7603 u116 116),(R u1 Z7 1)⟩,⟨(R u84 Z901 84),Z5263,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1794,Z5646,Z1794,Z1794⟩,⟨(R Z2873 u117 117),Z6784,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4814 u76 76),(R Z7765 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,Z5362,Z1121,Z1121⟩,⟨(R (R Z1976 u104 104) u110 110),Z5746,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z6950,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z387,Z4927,Z387,Z387⟩,⟨(R u121 Z1279 121),(R Z5449 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5857 u117 117),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3517,(R Z7228 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5027 u43 43) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5539,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R Z2612 u116 116),(R Z6382 u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4231,Z7454,Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4716 u117 117),Z7653,(R u65 Z27 65)⟩,⟨(R Z969 u91 91),(R (R Z5284 u43 43) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1827,Z5669,Z1827,Z1827⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6840 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z293,(R Z4844 u76 76),(R Z7785 u116 116),Z293⟩,⟨(R u7 Z1149 7),(R (R Z5383 u43 43) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R Z5775 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,Z6981,Z3318,Z3318⟩⟩,⟨⟨(R u74 Z485 74),Z4947,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5469 u91 91) u117 117),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R Z2425 u45 45),Z5966,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3642,Z7275,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z749 71),Z5054,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),Z5574,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2662 u116 116),(R Z6494 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z4298 u117 117),Z7473,(R Z4298 u117 117),(R Z4298 u117 117)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4772 u76 76),Z7705,(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5313 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5696,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2961 121),Z6862,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4866 u76 76),Z7812,(R u71 Z319 71)⟩,⟨Z1197,Z5407,Z1197,Z1197⟩,⟨(R u121 Z2117 121),(R (R Z5799 u43 43) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3378,Z7005,Z3378,Z3378⟩⟩,⟨⟨Z553,Z4977,Z553,Z553⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5494 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6034,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3732,Z7403,Z3732,Z3732⟩⟩,⟨⟨Z798,(R Z5211 u91 91),Z798,Z798⟩,⟨Z1730,Z5598,Z1730,Z1730⟩,⟨(R Z2691 u20 20),(R Z6594 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z4379,(R Z7520 u116 116),Z4379,Z4379⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4795 u76 76) u117 117),(R Z7742 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,Z5341,Z1079,Z1079⟩,⟨Z1928,Z5716,Z1928,Z1928⟩,⟨(R u121 Z3046 121),Z6913,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4890 u76 76) u117 117),(R (R Z7848 u104 104) u116 116),(R u7 Z336 7)⟩,⟨Z1223,(R Z5430 u91 91),Z1223,Z1223⟩,⟨Z2255,(R (R Z5815 u43 43) u107 107),Z2255,Z2255⟩,⟨Z3446,(R Z7036 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u109 Z644 109),Z5000,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1581,Z5514,Z1581,Z1581⟩,⟨(R u121 Z2547 121),(R Z6214 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z3976 u76 76),(R Z7429 u104 104),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R u65 Z849 65),Z5241,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1754,(R (R (R Z5621 u43 43) u107 107) u117 117),Z1754,Z1754⟩,⟨Z2827,(R Z6702 u116 116),Z2827,Z2827⟩,⟨Z4510,(R Z7562 u116 116),Z4510,Z4510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4614 u43 43) u107 107),(R Z7628 u116 116),(R u1 Z15 1)⟩,⟨(R u84 Z905 84),(R (R Z5268 u43 43) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1815 u107 107),Z5652,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2877 u117 117),(R Z6791 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z261,(R (R (R Z4829 u43 43) u76 76) u107 107),(R Z7771 u104 104),Z261⟩,⟨(R Z1127 u94 94),Z5367,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1986 7),Z5752,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z6961 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4932,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5453 u91 91),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u109 Z2334 109),Z5861,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3545,(R Z7249 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z720 7),(R Z5038 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,Z5548,Z1640,Z1640⟩,⟨Z2621,(R Z6410 u28 28),Z2621,Z2621⟩,⟨Z4245,(R Z7459 u116 116),Z4245,Z4245⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4736 u76 76) u91 91),Z7661,(R u65 Z31 65)⟩,⟨(R u84 Z1001 84),Z5296,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1831,(R (R Z5674 u43 43) u107 107),Z1831,Z1831⟩,⟨(R u57 Z2941 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z297,(R Z4848 u76 76),(R Z7790 u104 104),Z297⟩,⟨(R u71 Z1165 71),(R (R Z5387 u43 43) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,Z5780,Z2041,Z2041⟩,⟨Z3326,Z6988,Z3326,Z3326⟩⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R Z4952 u91 91),(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R u84 Z1438 84),(R (R (R Z5474 u43 43) u91 91) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2435,Z5982,Z2435,Z2435⟩,⟨Z3649,(R Z7290 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z770,Z5197,Z770,Z770⟩,⟨(R u65 Z1698 65),Z5579,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2667,(R Z6514 u104 104),Z2667,Z2667⟩,⟨(R Z4322 u91 91),(R Z7484 u116 116),(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4778 u76 76),(R Z7716 u116 116),(R u65 Z67 65)⟩,⟨Z1044,(R Z5317 u91 91),Z1044,Z1044⟩,⟨(R (R Z1870 u104 104) u116 116),Z5700,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6874 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4871 u43 43) u76 76) u107 107),(R Z7818 u104 104),(R u71 Z324 71)⟩,⟨Z1206,Z5411,Z1206,Z1206⟩,⟨Z2136,(R (R (R Z5803 u43 43) u107 107) u117 117),Z2136,Z2136⟩,⟨Z3385,(R Z7011 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z599,(R (R Z4982 u43 43) u107 107),Z599,Z599⟩,⟨(R Z1499 u125 125),(R Z5498 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6058,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3757,(R Z7409 u116 116),Z3757,Z3757⟩⟩,⟨⟨(R Z805 u76 76),(R Z5216 u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1738,Z5606,Z1738,Z1738⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6614,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4422,(R (R Z7529 u28 28) u116 116),Z4422,Z4422⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4801 u76 76) u91 91),(R Z7747 u28 28),(R Z164 u20 20)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5346,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z5724 u43 43) u107 107),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z3079,Z6926,Z3079,Z3079⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4894 u76 76) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1227 84),(R (R (R Z5434 u43 43) u91 91) u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2259,Z5841,Z2259,Z2259⟩,⟨Z3470,Z7193,Z3470,Z3470⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R Z5008 u117 117),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1589,Z5520,Z1589,Z1589⟩,⟨Z2564,Z6294,Z2564,Z2564⟩,⟨(R (R (R Z4014 u43 43) u76 76) u107 107),(R Z7439 u104 104),(R (R (R Z4014 u43 43) u76 76) u107 107),(R (R (R Z4014 u43 43) u76 76) u107 107)⟩⟩,⟨⟨(R u65 Z856 65),Z5246,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,Z5632,Z1758,Z1758⟩,⟨Z2836,Z6719,Z2836,Z2836⟩,⟨Z4548,(R Z7586 u116 116),Z4548,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4668,Z7639,(R u65 Z19 65)⟩,⟨Z910,(R Z5273 u117 117),Z910,Z910⟩,⟨Z1819,(R Z5659 u117 117),Z1819,Z1819⟩,⟨Z2888,Z6802,Z2888,Z2888⟩⟩,⟨⟨Z269,(R Z4835 u76 76),Z7776,Z269⟩,⟨(R u7 Z1135 7),Z5372,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),(R (R (R Z5757 u43 43) u107 107) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3255,Z6973,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z428 65),(R Z4937 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u74 Z1317 74),(R Z5459 u91 91),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z5866,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3550,(R Z7256 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z733 71),Z5042,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5553 u43 43) u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2652,(R Z6430 u104 104),Z2652,Z2652⟩,⟨(R Z4253 u91 91),Z7464,(R Z4253 u91 91),(R Z4253 u91 91)⟩⟩⟩,⟨⟨⟨Z35,(R Z4745 u76 76),(R Z7683 u116 116),Z35⟩,⟨(R u84 Z1008 84),Z5302,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1835,(R (R Z5678 u43 43) u107 107),Z1835,Z1835⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6851 u104 104),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4854 u76 76),(R Z7794 u116 116),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),Z5398,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,(R Z5784 u117 117),Z2052,Z2052⟩,⟨Z3353,(R Z6995 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z514,(R Z4956 u91 91),Z514,Z514⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z5478 u43 43) u91 91) u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2452 u107 107),Z5998,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3665,(R Z7333 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z777,Z5202,Z777,Z777⟩,⟨(R u65 Z1704 65),Z5586,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2672,(R Z6534 u28 28),Z2672,Z2672⟩,⟨(R (R (R Z4336 u43 43) u91 91) u107 107),(R Z7499 u116 116),(R (R (R Z4336 u43 43) u91 91) u107 107),(R (R (R Z4336 u43 43) u91 91) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4782 u76 76),Z7729,(R u65 Z71 65)⟩,⟨Z1060,(R Z5324 u91 91),Z1060,Z1060⟩,⟨(R Z1897 u45 45),(R Z5704 u117 117),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3018,(R Z6879 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4875 u43 43) u76 76) u107 107),(R (R Z7825 u104 104) u116 116),(R u71 Z328 71)⟩,⟨Z1212,(R Z5418 u91 91),Z1212,Z1212⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R Z5807 u43 43) u107 107) u117 117),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3422,(R Z7017 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R Z625 u45 45),(R Z4987 u117 117),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1557,(R (R Z5504 u91 91) u117 117),Z1557,Z1557⟩,⟨Z2507,(R Z6082 u104 104),Z2507,Z2507⟩,⟨Z3799,Z7416,Z3799,Z3799⟩⟩,⟨⟨(R Z810 u76 76),Z5222,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1743,Z5611,Z1743,Z1743⟩,⟨(R u126 Z2812 126),(R Z6646 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4447,(R Z7537 u116 116),Z4447,Z4447⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4806 u76 76) u91 91),(R (R Z7752 u28 28) u116 116),(R u84 Z186 84)⟩,⟨Z1105,Z5351,Z1105,Z1105⟩,⟨Z1957,Z5738,Z1957,Z1957⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6937,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4899 u76 76) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),(R (R Z5439 u91 91) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2264 u43 43),Z5845,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3488,Z7201,Z3488,Z3488⟩⟩,⟨⟨(R u74 Z679 74),Z5016,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R Z1601 u91 91),Z5525,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6314,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z4064 u91 91),(R Z7444 u28 28),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨Z882,Z5252,Z882,Z882⟩,⟨Z1762,Z5636,Z1762,Z1762⟩,⟨Z2856,Z6749,Z2856,Z2856⟩,⟨Z4565,(R Z7591 u28 28),Z4565,Z4565⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4598 u43 43) u107 107),(R Z7596 u28 28),(R u1 Z4 1)⟩,⟨(R u84 Z894 84),(R (R Z5259 u43 43) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1788,Z5641,Z1788,Z1788⟩,⟨Z2868,Z6767,Z2868,Z2868⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4811 u76 76) u91 91),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,Z5357,Z1114,Z1114⟩,⟨(R Z1973 u104 104),(R Z5743 u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z3121 u116 116),Z6942,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4924,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1268 121),(R (R (R Z5445 u43 43) u91 91) u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2289 u107 107),Z5854,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3501,(R Z7217 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z705,(R (R Z5023 u43 43) u107 107),Z705,Z705⟩,⟨Z1614,Z5532,Z1614,Z1614⟩,⟨(R Z2608 u116 116),Z6358,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R (R Z4219 u43 43) u107 107),(R (R Z7451 u28 28) u116 116),(R (R Z4219 u43 43) u107 107),(R (R Z4219 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4691,(R Z7648 u28 28),(R u65 Z24 65)⟩,⟨(R u84 Z944 84),(R (R (R Z5281 u43 43) u107 107) u117 117),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1824,Z5666,Z1824,Z1824⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6831,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z289,(R (R (R Z4840 u43 43) u76 76) u107 107),Z7781,Z289⟩,⟨(R u7 Z1145 7),(R Z5378 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R Z5770 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6978,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u74 Z476 74),Z4942,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨Z1358,(R Z5466 u91 91),Z1358,Z1358⟩,⟨Z2409,Z5872,Z2409,Z2409⟩,⟨Z3633,(R Z7270 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z745 71),Z5049,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5567,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2659,Z6450,Z2659,Z2659⟩,⟨(R (R Z4278 u43 43) u107 107),Z7470,(R (R Z4278 u43 43) u107 107),(R (R Z4278 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4750 u76 76),(R Z7696 u28 28),(R u1 Z42 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5309 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1848,Z5693,Z1848,Z1848⟩,⟨(R u121 Z2955 121),(R Z6858 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4861 u76 76),Z7804,(R u7 Z316 7)⟩,⟨Z1184,(R Z5404 u117 117),Z1184,Z1184⟩,⟨(R u57 Z2091 57),(R (R Z5796 u43 43) u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3373,Z7002,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4964 u91 91),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1485,(R (R Z5490 u91 91) u117 117),Z1485,Z1485⟩,⟨Z2472,Z6018,Z2472,Z2472⟩,⟨Z3694,(R (R Z7357 u28 28) u104 104),Z3694,Z3694⟩⟩,⟨⟨Z787,(R Z5208 u91 91),Z787,Z787⟩,⟨Z1724,Z5595,Z1724,Z1724⟩,⟨Z2683,(R Z6554 u28 28),Z2683,Z2683⟩,⟨(R Z4364 u91 91),(R Z7510 u116 116),(R Z4364 u91 91),(R Z4364 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4792 u76 76),(R (R Z7739 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1075 u117 117),Z5338,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1920 u117 117),(R Z5713 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3031 57),Z6905,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4887 u76 76),(R (R Z7844 u104 104) u116 116),(R u71 Z333 71)⟩,⟨(R u84 Z1220 84),(R Z5425 u91 91),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2242,(R (R (R Z5812 u43 43) u107 107) u117 117),Z2242,Z2242⟩,⟨Z3441,Z7026,Z3441,Z3441⟩⟩,⟨⟨(R u109 Z635 109),(R (R Z4993 u43 43) u107 107),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1565,Z5509,Z1565,Z1565⟩,⟨(R u121 Z2535 121),Z6190,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3854,Z7426,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z843 65),Z5237,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1751,Z5616,Z1751,Z1751⟩,⟨(R Z2821 u117 117),(R (R Z6682 u104 104) u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4491,(R Z7547 u104 104),Z4491,Z4491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4608 u43 43) u107 107) u117 117),Z7604,(R u1 Z12 1)⟩,⟨(R u84 Z902 84),(R Z5264 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1797,(R Z5648 u117 117),Z1797,Z1797⟩,⟨(R Z2874 u117 117),Z6786,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4824 u76 76),(R (R Z7766 u28 28) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),Z5363,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1977,(R Z5748 u117 117),Z1977,Z1977⟩,⟨Z3211,Z6953,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4928 u43 43) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R Z5450 u91 91) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5858 u117 117),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3519,Z7240,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5028 u43 43) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5540,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2613,Z6386,Z2613,Z2613⟩,⟨Z4233,(R Z7456 u104 104),Z4233,Z4233⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4724,Z7656,(R u65 Z28 65)⟩,⟨(R u84 Z997 84),Z5292,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1828,Z5670,Z1828,Z1828⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6841 u28 28),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z294,(R (R Z4845 u76 76) u117 117),(R Z7787 u104 104),Z294⟩,⟨(R u71 Z1158 71),(R (R Z5384 u43 43) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z5777,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3319,(R Z6982 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u74 Z486 74),(R Z4948 u117 117),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u84 Z1431 84),(R Z5470 u91 91),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u109 Z2429 109),Z5970,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3644,(R Z7276 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z751 71),Z5056,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),Z5575,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u116 116),Z6502,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4306,(R (R Z7481 u104 104) u116 116),Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4773 u76 76),(R Z7707 u104 104),(R u65 Z64 65)⟩,⟨Z1023,(R Z5314 u91 91),Z1023,Z1023⟩,⟨(R (R Z1867 u104 104) u116 116),Z5697,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2962 121),(R Z6864 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4867 u76 76),(R Z7813 u116 116),(R u71 Z320 71)⟩,⟨Z1202,(R Z5408 u117 117),Z1202,Z1202⟩,⟨(R u121 Z2119 121),(R (R Z5800 u43 43) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3380,(R Z7007 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z555,Z4978,Z555,Z555⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5495 u91 91) u117 117),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6046,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3750,Z7404,Z3750,Z3750⟩⟩,⟨⟨Z799,(R Z5212 u91 91),Z799,Z799⟩,⟨Z1734,Z5601,Z1734,Z1734⟩,⟨(R Z2692 u20 20),Z6598,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨(R (R Z4388 u43 43) u107 107),(R Z7524 u28 28),(R (R Z4388 u43 43) u107 107),(R (R Z4388 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨Z141,(R Z4797 u76 76),(R (R Z7743 u28 28) u104 104),Z141⟩,⟨Z1082,Z5342,Z1082,Z1082⟩,⟨Z1931,(R (R (R Z5721 u43 43) u107 107) u117 117),Z1931,Z1931⟩,⟨(R u121 Z3055 121),Z6919,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4891 u76 76),(R Z7849 u116 116),(R u7 Z337 7)⟩,⟨Z1224,(R Z5431 u91 91),Z1224,Z1224⟩,⟨Z2256,(R (R Z5816 u43 43) u107 107),Z2256,Z2256⟩,⟨Z3447,Z7175,Z3447,Z3447⟩⟩,⟨⟨Z646,Z5001,Z646,Z646⟩,⟨Z1582,Z5515,Z1582,Z1582⟩,⟨(R u121 Z2548 121),Z6218,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z3988 u76 76),Z7435,(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨(R u65 Z851 65),Z5242,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1755,(R (R Z5622 u43 43) u107 107),Z1755,Z1755⟩,⟨Z2830,(R Z6710 u116 116),Z2830,Z2830⟩,⟨Z4531,(R Z7566 u116 116),Z4531,Z4531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4615 u43 43) u107 107),(R Z7632 u116 116),(R u1 Z16 1)⟩,⟨(R u84 Z906 84),Z5270,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1816 u107 107),Z5653,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2878,Z6794,Z2878,Z2878⟩⟩,⟨⟨Z265,(R Z4832 u76 76),Z7772,Z265⟩,⟨(R Z1128 u94 94),Z5368,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1987 7),(R (R Z5754 u43 43) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z6965,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4933 u117 117),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R Z5454 u91 91),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u109 Z2336 109),Z5862,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3546,(R (R Z7252 u28 28) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z722 7),Z5039,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,Z5549,Z1649,Z1649⟩,⟨Z2623,Z6414,Z2623,Z2623⟩,⟨Z4246,Z7460,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4738 u76 76),(R Z7673 u104 104),(R u65 Z32 65)⟩,⟨(R u84 Z1002 84),Z5298,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1832,(R (R Z5675 u43 43) u107 107),Z1832,Z1832⟩,⟨(R u57 Z2945 57),(R Z6847 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z298,(R (R (R Z4850 u43 43) u76 76) u107 107),Z7791,Z298⟩,⟨(R u71 Z1167 71),(R (R Z5388 u43 43) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,Z5781,Z2042,Z2042⟩,⟨Z3327,(R Z6990 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R Z4953 u91 91),(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R (R Z5475 u43 43) u91 91) u107 107),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2437,Z5986,Z2437,Z2437⟩,⟨Z3651,(R Z7292 u116 116),Z3651,Z3651⟩⟩,⟨⟨Z771,Z5198,Z771,Z771⟩,⟨(R u65 Z1700 65),Z5580,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,Z6518,Z2668,Z2668⟩,⟨(R Z4330 u91 91),(R Z7486 u116 116),(R Z4330 u91 91),(R Z4330 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4779 u76 76),(R Z7723 u104 104),(R u65 Z68 65)⟩,⟨Z1046,(R (R (R Z5318 u43 43) u91 91) u107 107),Z1046,Z1046⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6875 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117),Z7820,(R u71 Z325 71)⟩,⟨(R Z1207 u20 20),(R Z5413 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z5804 u43 43) u107 107),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3386,Z7012,Z3386,Z3386⟩⟩,⟨⟨Z620,Z4984,Z620,Z620⟩,⟨Z1553,(R Z5500 u91 91),Z1553,Z1553⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6066,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3793,Z7410,Z3793,Z3793⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z5218 u91 91) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1739,Z5607,Z1739,Z1739⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6622 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4427,(R Z7530 u28 28),Z4427,Z4427⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4802 u76 76) u91 91),(R (R Z7749 u28 28) u104 104),(R Z166 u20 20)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5347,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5732,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6931,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4895 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1228,(R Z5436 u91 91),Z1228,Z1228⟩,⟨Z2260,Z5842,Z2260,Z2260⟩,⟨Z3471,Z7195,Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5010,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1594,Z5521,Z1594,Z1594⟩,⟨Z2576,Z6298,Z2576,Z2576⟩,⟨(R Z4022 u76 76),Z7440,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩,⟨⟨Z859,Z5248,Z859,Z859⟩,⟨Z1759,Z5633,Z1759,Z1759⟩,⟨Z2839,Z6720,Z2839,Z2839⟩,⟨Z4551,(R Z7588 u28 28),Z4551,Z4551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4679 u117 117),(R Z7641 u116 116),(R u65 Z20 65)⟩,⟨Z915,Z5274,Z915,Z915⟩,⟨Z1820,Z5660,Z1820,Z1820⟩,⟨Z2897,(R Z6808 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z270,(R Z4836 u76 76),(R Z7777 u104 104),Z270⟩,⟨(R u7 Z1137 7),(R (R Z5373 u43 43) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),(R (R Z5758 u43 43) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3256,Z6974,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z430 65),Z4938,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u74 Z1322 74),(R (R Z5460 u91 91) u117 117),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z5867,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3551,Z7257,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z736 71),(R Z5043 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1657 u128 128),(R (R Z5556 u43 43) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2655,Z6434,Z2655,Z2655⟩,⟨(R Z4255 u91 91),(R Z7466 u116 116),(R Z4255 u91 91),(R Z4255 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4746 u76 76),(R Z7688 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z1010 84),Z5304,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1836,(R (R Z5679 u43 43) u107 107),Z1836,Z1836⟩,⟨(R u121 Z2949 121),Z6852,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4856 u76 76),(R Z7796 u116 116),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),(R Z5399 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2053,(R Z5785 u117 117),Z2053,Z2053⟩,⟨Z3355,(R (R Z6996 u28 28) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R Z515 u43 43),(R Z4959 u91 91),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z5479 u43 43) u91 91) u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2454,Z6002,Z2454,Z2454⟩,⟨Z3670,Z7335,Z3670,Z3670⟩⟩,⟨⟨Z779,Z5203,Z779,Z779⟩,⟨Z1706,Z5588,Z1706,Z1706⟩,⟨Z2674,(R Z6538 u28 28),Z2674,Z2674⟩,⟨(R Z4342 u91 91),(R Z7502 u28 28),(R Z4342 u91 91),(R Z4342 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4783 u76 76),(R Z7732 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R Z5325 u91 91),Z1070,Z1070⟩,⟨Z1898,Z5705,Z1898,Z1898⟩,⟨(R u57 Z3019 57),(R Z6881 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4883 u76 76),Z7827,(R u71 Z329 71)⟩,⟨(R u84 Z1213 84),(R Z5419 u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u74 Z2166 74),(R (R Z5808 u43 43) u107 107),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3425,(R Z7020 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z628,Z4988,Z628,Z628⟩,⟨Z1560,(R (R Z5505 u91 91) u117 117),Z1560,Z1560⟩,⟨(R u57 Z2509 57),(R Z6094 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3800,(R Z7418 u104 104),Z3800,Z3800⟩⟩,⟨⟨(R u1 Z814 1),Z5233,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,Z5612,Z1744,Z1744⟩,⟨(R u126 Z2813 126),Z6650,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4472,Z7538,Z4472,Z4472⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4807 u76 76) u91 91),(R Z7753 u28 28),(R Z189 u76 76)⟩,⟨Z1106,Z5352,Z1106,Z1106⟩,⟨Z1960,(R Z5739 u117 117),Z1960,Z1960⟩,⟨Z3107,Z6938,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z361 71),(R Z4901 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R Z5441 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2279,(R Z5848 u117 117),Z2279,Z2279⟩,⟨Z3489,Z7203,Z3489,Z3489⟩⟩,⟨⟨Z680,(R Z5017 u117 117),Z680,Z680⟩,⟨(R Z1602 u91 91),Z5526,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6330 u104 104),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4203,(R Z7445 u28 28),Z4203,Z4203⟩⟩,⟨⟨(R Z885 u20 20),(R Z5254 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1763,Z5637,Z1763,Z1763⟩,⟨Z2857,Z6753,Z2857,Z2857⟩,⟨Z4567,(R (R Z7592 u28 28) u104 104),Z4567,Z4567⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4602 u43 43) u107 107),Z7598,(R u1 Z5 1)⟩,⟨Z897,Z5261,Z897,Z897⟩,⟨(R Z1790 u43 43),Z5642,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2869,Z6780,Z2869,Z2869⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4812 u76 76) u91 91),(R (R Z7762 u28 28) u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,(R Z5359 u117 117),Z1115,Z1115⟩,⟨(R (R Z1974 u104 104) u110 110),Z5744,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6944 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),Z4925,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),(R Z5447 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5855,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3503,Z7224,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5025 u43 43) u107 107) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5536,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2610 u116 116),(R Z6362 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R (R Z4220 u43 43) u107 107),(R Z7452 u28 28),(R (R Z4220 u43 43) u107 107),(R (R Z4220 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4704,(R (R Z7650 u28 28) u116 116),(R u65 Z25 65)⟩,⟨(R u84 Z947 84),(R (R Z5282 u43 43) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1825,Z5667,Z1825,Z1825⟩,⟨(R (R Z2926 u116 116) u128 128),Z6835,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z291,(R Z4842 u76 76),(R Z7782 u104 104),Z291⟩,⟨(R u7 Z1146 7),Z5380,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6979,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u74 Z483 74),Z4945,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5467 u91 91),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2411,Z5954,Z2411,Z2411⟩,⟨Z3635,Z7271,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z746 71),(R Z5052 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z5571,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2660 u116 116),(R Z6474 u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R (R Z4279 u43 43) u107 107),Z7471,(R (R Z4279 u43 43) u107 107),(R (R Z4279 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4769 u76 76) u91 91),Z7701,(R u1 Z45 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5310,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1853,(R Z5694 u117 117),Z1853,Z1853⟩,⟨(R u121 Z2956 121),Z6859,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4862 u76 76),(R Z7808 u104 104),(R u7 Z317 7)⟩,⟨Z1191,Z5405,Z1191,Z1191⟩,⟨(R u57 Z2093 57),(R (R Z5797 u43 43) u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3375,Z7003,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4965 u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1487,(R Z5492 u91 91),Z1487,Z1487⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6022 u116 116),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3696,Z7400,Z3696,Z3696⟩⟩,⟨⟨Z788,(R Z5209 u91 91),Z788,Z788⟩,⟨Z1726,Z5596,Z1726,Z1726⟩,⟨(R Z2689 u20 20),(R (R Z6562 u28 28) u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨(R Z4365 u91 91),Z7513,(R Z4365 u91 91),(R Z4365 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4793 u76 76),(R Z7740 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,Z5339,Z1076,Z1076⟩,⟨Z1924,Z5714,Z1924,Z1924⟩,⟨(R u57 Z3033 57),Z6906,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,(R Z4888 u76 76),(R Z7845 u104 104),Z334⟩,⟨(R u84 Z1221 84),(R Z5426 u91 91),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2253,(R (R (R Z5813 u43 43) u107 107) u117 117),Z2253,Z2253⟩,⟨Z3443,(R (R Z7029 u104 104) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z637,Z4995,Z637,Z637⟩,⟨Z1566,Z5511,Z1566,Z1566⟩,⟨(R u121 Z2541 121),(R Z6194 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3866,Z7427,Z3866,Z3866⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5238 u43 43) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1752,(R (R Z5618 u43 43) u107 107),Z1752,Z1752⟩,⟨Z2825,(R Z6686 u104 104),Z2825,Z2825⟩,⟨Z4494,(R Z7550 u116 116),Z4494,Z4494⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4610 u43 43) u107 107),(R Z7624 u104 104),(R u1 Z13 1)⟩,⟨(R u84 Z903 84),Z5266,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1813 u107 107),(R Z5649 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2875 u117 117),(R Z6788 u104 104),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4825 u76 76),(R (R Z7768 u28 28) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z5364 u43 43) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1981 7),(R Z5749 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3231,Z6955,Z3231,Z3231⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4930,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1282 u91 91),(R Z5451 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2294 u76 76),(R Z5859 u117 117),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3521,Z7244,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z716 7),Z5036,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,Z5544,Z1637,Z1637⟩,⟨Z2619,(R Z6394 u116 116),Z2619,Z2619⟩,⟨(R Z4239 u117 117),Z7457,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4732,(R Z7658 u116 116),(R u65 Z29 65)⟩,⟨(R u84 Z998 84),Z5293,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1829,Z5671,Z1829,Z1829⟩,⟨(R u57 Z2939 57),(R (R Z6843 u28 28) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z295,(R Z4846 u76 76),(R Z7788 u104 104),Z295⟩,⟨(R u71 Z1161 71),(R (R Z5385 u43 43) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2024 u104 104),Z5778,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3322,Z6983,Z3322,Z3322⟩⟩,⟨⟨(R (R u74 Z487 74) u76 76),Z4950,(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨Z1433,(R Z5471 u91 91),Z1433,Z1433⟩,⟨(R u109 Z2430 109),Z5974,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3645,(R (R Z7285 u104 104) u116 116),Z3645,Z3645⟩⟩,⟨⟨Z758,(R Z5193 u91 91),Z758,Z758⟩,⟨(R u65 Z1694 65),Z5576,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2664 u116 116),Z6506,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4308,(R Z7482 u104 104),Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4775 u43 43) u76 76) u107 107),(R Z7710 u116 116),(R u65 Z65 65)⟩,⟨Z1027,(R Z5315 u91 91),Z1027,Z1027⟩,⟨(R Z1868 u116 116),(R Z5698 u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2963 121),Z6865,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4869 u43 43) u76 76) u107 107),Z7814,(R u71 Z321 71)⟩,⟨(R Z1203 u20 20),Z5409,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5801 u43 43) u107 107),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3382,Z7009,Z3382,Z3382⟩⟩,⟨⟨Z564,Z4979,Z564,Z564⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5496 u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2487,Z6050,Z2487,Z2487⟩,⟨Z3753,(R Z7406 u104 104),Z3753,Z3753⟩⟩,⟨⟨Z800,(R (R (R Z5213 u43 43) u91 91) u107 107),Z800,Z800⟩,⟨Z1735,Z5602,Z1735,Z1735⟩,⟨Z2735,Z6602,Z2735,Z2735⟩,⟨Z4399,(R (R Z7526 u28 28) u104 104),Z4399,Z4399⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4799 u76 76) u91 91),(R Z7744 u28 28),(R Z162 u20 20)⟩,⟨Z1088,(R (R Z5343 u43 43) u107 107),Z1088,Z1088⟩,⟨Z1937,(R (R Z5722 u43 43) u107 107),Z1937,Z1937⟩,⟨(R (R Z3069 u91 91) u107 107),Z6920,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4892 u76 76),(R Z7851 u116 116),(R u7 Z338 7)⟩,⟨(R u84 Z1225 84),(R Z5432 u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2257,(R Z5839 u117 117),Z2257,Z2257⟩,⟨Z3449,Z7189,Z3449,Z3449⟩⟩,⟨⟨Z652,Z5006,Z652,Z652⟩,⟨Z1583,Z5516,Z1583,Z1583⟩,⟨(R Z2556 u117 117),(R Z6226 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R Z4002 u76 76),Z7436,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5243 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,(R (R Z5623 u43 43) u107 107),Z1756,Z1756⟩,⟨Z2832,Z6716,Z2832,Z2832⟩,⟨(R Z4539 u117 117),(R Z7568 u28 28),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4620 u43 43) u107 107),(R Z7633 u28 28),(R u1 Z17 1)⟩,⟨Z908,Z5271,Z908,Z908⟩,⟨(R Z1817 u107 107),(R (R Z5654 u43 43) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2884,Z6795,Z2884,Z2884⟩⟩,⟨⟨Z267,(R Z4833 u76 76),(R Z7774 u116 116),Z267⟩,⟨Z1129,(R Z5369 u117 117),Z1129,Z1129⟩,⟨(R u7 Z1990 7),(R (R Z5755 u43 43) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3237 u61 61) u191 191),(R Z6969 u116 116),(R (R Z3237 u61 61) u191 191),(R (R Z3237 u61 61) u191 191)⟩⟩,⟨⟨(R u65 Z424 65),Z4935,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R Z5455 u43 43) u91 91) u107 107),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R u109 Z2339 109),(R Z5863 u117 117),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3547,(R Z7253 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z723 7),Z5040,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5550,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2632,Z6418,Z2632,Z2632⟩,⟨Z4248,Z7461,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4739 u76 76),Z7675,(R u65 Z33 65)⟩,⟨(R u84 Z1004 84),Z5300,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1833,(R (R (R Z5676 u43 43) u107 107) u117 117),Z1833,Z1833⟩,⟨(R u57 Z2946 57),Z6848,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4852 u76 76),(R Z7792 u116 116),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),(R (R Z5389 u43 43) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,Z5782,Z2044,Z2044⟩,⟨Z3351,(R Z6992 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u74 Z491 74),(R Z4954 u91 91),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1447,(R (R (R Z5476 u43 43) u91 91) u107 107),Z1447,Z1447⟩,⟨(R u109 Z2441 109),(R Z5990 u28 28),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3661,Z7294,Z3661,Z3661⟩⟩,⟨⟨Z774,(R (R Z5199 u43 43) u107 107),Z774,Z774⟩,⟨(R u65 Z1701 65),(R Z5582 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2669,(R Z6526 u116 116),Z2669,Z2669⟩,⟨(R Z4332 u91 91),(R Z7488 u116 116),(R Z4332 u91 91),(R Z4332 u91 91)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4780 u76 76) u117 117),(R (R Z7725 u104 104) u116 116),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1051,(R Z5321 u91 91),Z1051,Z1051⟩,⟨Z1877,(R Z5702 u117 117),Z1877,Z1877⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6876 u104 104) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4873 u43 43) u76 76) u107 107),(R Z7823 u104 104),(R u71 Z326 71)⟩,⟨(R u84 Z1209 84),Z5415,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R Z5805 u43 43) u107 107),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3388,(R Z7014 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z621 u45 45),Z4985,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1554,(R Z5501 u91 91),Z1554,Z1554⟩,⟨(R (R Z2505 u104 104) u128 128),Z6070,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3794,(R Z7413 u28 28),Z3794,Z3794⟩⟩,⟨⟨(R Z807 u76 76),(R Z5220 u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1740,(R (R Z5608 u43 43) u107 107),Z1740,Z1740⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6634 u104 104),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4434 u43 43) u107 107),Z7531,(R (R Z4434 u43 43) u107 107),(R (R Z4434 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4803 u76 76) u91 91),(R Z7750 u28 28),(R u84 Z179 84)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5348 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5734 u117 117),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6932,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4896 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1232,(R Z5437 u91 91),Z1232,Z1232⟩,⟨Z2261,(R Z5843 u117 117),Z2261,Z2261⟩,⟨Z3472,Z7199,Z3472,Z3472⟩⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R Z5012 u43 43) u107 107),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1595,Z5522,Z1595,Z1595⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6306,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R Z4024 u76 76),(R Z7442 u116 116),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩,⟨⟨Z864,(R (R Z5249 u43 43) u107 107),Z864,Z864⟩,⟨Z1760,(R Z5634 u117 117),Z1760,Z1760⟩,⟨Z2840,Z6725,Z2840,Z2840⟩,⟨(R (R Z4554 u43 43) u107 107),(R Z7589 u28 28),(R (R Z4554 u43 43) u107 107),(R (R Z4554 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4683,(R Z7643 u28 28),(R u65 Z21 65)⟩,⟨Z917,Z5275,Z917,Z917⟩,⟨Z1821,Z5661,Z1821,Z1821⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z6815,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z271,(R Z4837 u76 76),Z7778,Z271⟩,⟨(R u7 Z1139 7),Z5375,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),(R (R Z5759 u43 43) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3257,Z6975,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z431 65),Z4939,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u74 Z1328 74),(R Z5462 u91 91),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z5868,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3610,Z7261,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z739 71),Z5045,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5557 u43 43) u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2656,Z6438,Z2656,Z2656⟩,⟨(R Z4256 u91 91),Z7467,(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4747 u76 76) u117 117),(R (R Z7692 u28 28) u104 104),(R u1 Z38 1)⟩,⟨(R u84 Z1013 84),Z5305,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1837,Z5687,Z1837,Z1837⟩,⟨(R u121 Z2951 121),Z6853,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4857 u76 76),(R Z7798 u104 104),(R u7 Z310 7)⟩,⟨(R u71 Z1175 71),Z5401,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2055,Z5786,Z2055,Z2055⟩,⟨Z3357,(R (R Z6999 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z519 u43 43),(R Z4960 u91 91),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z5480 u43 43) u91 91) u107 107),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2459,Z6006,Z2459,Z2459⟩,⟨Z3689,Z7336,Z3689,Z3689⟩⟩,⟨⟨Z780,(R Z5204 u117 117),Z780,Z780⟩,⟨Z1712,(R (R Z5589 u43 43) u107 107),Z1712,Z1712⟩,⟨Z2677,(R Z6542 u28 28),Z2677,Z2677⟩,⟨(R Z4344 u91 91),Z7503,(R Z4344 u91 91),(R Z4344 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4787 u76 76),(R Z7734 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5326 u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u109 Z1899 109),Z5706,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u57 Z3020 57),(R Z6883 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4884 u76 76),(R Z7828 u116 116),(R u71 Z330 71)⟩,⟨(R u84 Z1215 84),(R Z5421 u91 91),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u74 Z2171 74),(R (R Z5809 u43 43) u107 107),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3427,(R Z7022 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u109 Z629 109),Z4989,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1562,(R Z5506 u91 91),Z1562,Z1562⟩,⟨(R u57 Z2512 57),Z6170,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3818,Z7420,Z3818,Z3818⟩⟩,⟨⟨(R u1 Z817 1),Z5234,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,(R Z5613 u117 117),Z1746,Z1746⟩,⟨(R u126 Z2815 126),(R Z6654 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4474,Z7539,Z4474,Z4474⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4808 u76 76) u91 91),(R (R Z7754 u28 28) u104 104),Z194⟩,⟨Z1108,Z5353,Z1108,Z1108⟩,⟨Z1969,Z5740,Z1969,Z1969⟩,⟨(R (R Z3118 u116 116) u128 128),Z6939,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4902 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),(R Z5442 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2280,Z5850,Z2280,Z2280⟩,⟨Z3491,Z7204,Z3491,Z3491⟩⟩,⟨⟨(R u74 Z683 74),Z5019,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1604 u91 91),Z5529,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2596,(R Z6342 u116 116),Z2596,Z2596⟩,⟨Z4207,(R Z7446 u28 28),Z4207,Z4207⟩⟩,⟨⟨(R Z887 u20 20),Z5255,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1764,Z5638,Z1764,Z1764⟩,⟨Z2858,(R Z6754 u28 28),Z2858,Z2858⟩,⟨(R Z4574 u117 117),(R Z7593 u28 28),(R Z4574 u117 117),(R Z4574 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4603 u43 43) u107 107),Z7601,(R u1 Z6 1)⟩,⟨Z899,Z5262,Z899,Z899⟩,⟨Z1792,Z5645,Z1792,Z1792⟩,⟨(R Z2872 u117 117),(R Z6783 u28 28),(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4813 u76 76),(R (R Z7764 u28 28) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,Z5361,Z1118,Z1118⟩,⟨(R Z1975 u110 110),Z5745,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3204 126),Z6947,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z386 u104 104),Z4926,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1271 121),(R Z5448 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5856,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3505,Z7227,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5026 u43 43) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5537,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2611,Z6374,Z2611,Z2611⟩,⟨Z4227,Z7453,Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4711 u117 117),Z7652,(R u65 Z26 65)⟩,⟨(R u84 Z950 84),(R (R Z5283 u43 43) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1826,(R Z5668 u117 117),Z1826,Z1826⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6839 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z292,(R Z4843 u76 76),Z7783,Z292⟩,⟨(R u7 Z1148 7),Z5381,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z5774,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3317,(R Z6980 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u74 Z484 74),Z4946,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5468 u91 91),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R Z2423 u43 43) u45 45),Z5962,(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,⟨Z3641,(R Z7273 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z748 71),(R Z5053 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1674 1),Z5572,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2661 u116 116),(R Z6486 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4290,(R Z7472 u116 116),Z4290,Z4290⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4771 u76 76),(R Z7703 u116 116),(R u65 Z62 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5312,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1859,Z5695,Z1859,Z1859⟩,⟨(R u121 Z2957 121),(R Z6861 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4863 u76 76),(R (R Z7810 u104 104) u116 116),(R u71 Z318 71)⟩,⟨Z1196,Z5406,Z1196,Z1196⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R (R Z5798 u43 43) u107 107) u117 117),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3376,(R Z7004 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z551,Z4966,Z551,Z551⟩,⟨Z1490,(R Z5493 u91 91),Z1490,Z1490⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6026,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3725,(R Z7401 u28 28),Z3725,Z3725⟩⟩,⟨⟨Z794,(R Z5210 u91 91),Z794,Z794⟩,⟨Z1729,Z5597,Z1729,Z1729⟩,⟨(R Z2690 u20 20),(R Z6566 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨(R Z4367 u91 91),Z7518,(R Z4367 u91 91),(R Z4367 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4794 u76 76),(R Z7741 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,Z5340,Z1077,Z1077⟩,⟨Z1925,Z5715,Z1925,Z1925⟩,⟨(R u121 Z3045 121),Z6911,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4889 u76 76),(R (R Z7846 u104 104) u116 116),(R u7 Z335 7)⟩,⟨Z1222,(R Z5429 u91 91),Z1222,Z1222⟩,⟨Z2254,(R (R Z5814 u43 43) u107 107),Z2254,Z2254⟩,⟨Z3445,(R Z7032 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u109 Z641 109),Z4996,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1579,(R (R Z5512 u43 43) u107 107),Z1579,Z1579⟩,⟨(R u121 Z2542 121),Z6202,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3868,Z7428,Z3868,Z3868⟩⟩,⟨⟨(R u65 Z847 65),Z5240,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1753,(R (R Z5619 u43 43) u107 107),Z1753,Z1753⟩,⟨Z2826,(R Z6694 u116 116),Z2826,Z2826⟩,⟨Z4508,(R (R Z7559 u104 104) u116 116),Z4508,Z4508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4611 u43 43) u107 107),Z7627,(R u1 Z14 1)⟩,⟨(R u84 Z904 84),Z5267,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1814,Z5650,Z1814,Z1814⟩,⟨Z2876,Z6790,Z2876,Z2876⟩⟩,⟨⟨Z247,(R Z4827 u76 76),Z7769,Z247⟩,⟨(R Z1126 u94 94),Z5366,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1984 7),Z5750,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z6957 u116 116),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4931,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1288,(R Z5452 u91 91),Z1288,Z1288⟩,⟨(R u109 Z2332 109),Z5860,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3524,(R Z7248 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),Z5037,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1638,Z5545,Z1638,Z1638⟩,⟨Z2620,Z6398,Z2620,Z2620⟩,⟨Z4243,Z7458,Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4734 u76 76),Z7659,(R u65 Z30 65)⟩,⟨(R u84 Z999 84),(R Z5294 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1830,(R (R Z5673 u43 43) u107 107),Z1830,Z1830⟩,⟨(R u57 Z2940 57),(R Z6844 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z296,(R Z4847 u76 76),(R (R Z7789 u104 104) u116 116),Z296⟩,⟨(R u71 Z1163 71),(R (R (R Z5386 u43 43) u107 107) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2038,(R Z5779 u117 117),Z2038,Z2038⟩,⟨Z3325,Z6986,Z3325,Z3325⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4951,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u84 Z1435 84),(R Z5472 u91 91),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u109 Z2431 109),Z5978,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3647,(R Z7288 u116 116),Z3647,Z3647⟩⟩,⟨⟨Z764,Z5195,Z764,Z764⟩,⟨(R u65 Z1695 65),Z5578,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,Z6510,Z2665,Z2665⟩,⟨(R Z4318 u91 91),Z7483,(R Z4318 u91 91),(R Z4318 u91 91)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4777 u76 76),(R Z7713 u104 104),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1032,(R Z5316 u91 91),Z1032,Z1032⟩,⟨(R (R Z1869 u104 104) u116 116),Z5699,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6867 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4870 u43 43) u76 76) u107 107),(R Z7817 u116 116),(R u71 Z322 71)⟩,⟨(R Z1205 u20 20),Z5410,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5802 u43 43) u107 107),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3384,Z7010,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z4981,(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5497 u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6054,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3756,Z7407,Z3756,Z3756⟩⟩,⟨⟨Z804,(R Z5215 u91 91),Z804,Z804⟩,⟨Z1736,(R Z5604 u117 117),Z1736,Z1736⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6610 u104 104),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4416,(R Z7527 u28 28),Z4416,Z4416⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4800 u76 76) u91 91),(R (R Z7746 u28 28) u116 116),Z163⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5345,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z5723 u43 43) u107 107),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z3071,Z6925,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z339 7),(R Z4893 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1226 84),(R Z5433 u91 91),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2258,Z5840,Z2258,Z2258⟩,⟨Z3469,(R Z7192 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z654,Z5007,Z654,Z654⟩,⟨Z1588,Z5519,Z1588,Z1588⟩,⟨Z2560,(R Z6286 u116 116),Z2560,Z2560⟩,⟨(R Z4012 u76 76),Z7437,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R u65 Z854 65),Z5245,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1757,(R (R Z5624 u43 43) u107 107),Z1757,Z1757⟩,⟨Z2834,Z6717,Z2834,Z2834⟩,⟨Z4543,(R Z7578 u28 28),Z4543,Z4543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4651,Z7634,(R u1 Z18 1)⟩,⟨Z909,Z5272,Z909,Z909⟩,⟨Z1818,Z5656,Z1818,Z1818⟩,⟨Z2885,(R Z6796 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z268,(R (R Z4834 u76 76) u117 117),Z7775,Z268⟩,⟨(R u7 Z1132 7),Z5371,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),(R (R Z5756 u43 43) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3254,(R Z6972 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z427 65),Z4936,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R Z5458 u91 91),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z5864 u117 117),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3548,(R (R Z7255 u28 28) u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z725 7),Z5041,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5552 u43 43) u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2651,Z6422,Z2651,Z2651⟩,⟨Z4251,(R Z7463 u104 104),Z4251,Z4251⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4742 u43 43) u76 76) u107 107),(R Z7676 u116 116),(R u65 Z34 65)⟩,⟨(R u84 Z1007 84),Z5301,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1834,(R (R Z5677 u43 43) u107 107),Z1834,Z1834⟩,⟨(R u57 Z2947 57),Z6849,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4853 u76 76),Z7793,(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),Z5397,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,(R Z5783 u117 117),Z2047,Z2047⟩,⟨Z3352,(R Z6993 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R u74 Z492 74) u76 76),(R Z4955 u91 91),(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨Z1461,(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117),Z1461,Z1461⟩,⟨(R u109 Z2443 109),Z5994,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3663,(R Z7322 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z775,Z5201,Z775,Z775⟩,⟨(R u65 Z1703 65),Z5584,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2671,Z6530,Z2671,Z2671⟩,⟨(R (R (R Z4334 u43 43) u91 91) u107 107),(R Z7491 u28 28),(R (R (R Z4334 u43 43) u91 91) u107 107),(R (R (R Z4334 u43 43) u91 91) u107 107)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4781 u76 76),(R Z7728 u116 116),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1054,(R Z5322 u91 91),Z1054,Z1054⟩,⟨(R Z1893 u45 45),(R Z5703 u117 117),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6878,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4874 u43 43) u76 76) u107 107),(R Z7824 u104 104),(R u71 Z327 71)⟩,⟨Z1210,Z5417,Z1210,Z1210⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R Z5806 u43 43) u107 107),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3390,Z7016,Z3390,Z3390⟩⟩,⟨⟨(R Z623 u45 45),Z4986,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1555,(R Z5502 u91 91),Z1555,Z1555⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6074,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3795,Z7415,Z3795,Z3795⟩⟩,⟨⟨(R Z809 u76 76),(R Z5221 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1741,Z5610,Z1741,Z1741⟩,⟨(R u126 Z2809 126),Z6638,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R Z4436 u43 43) u107 107),Z7535,(R (R Z4436 u43 43) u107 107),(R (R Z4436 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107),(R Z7751 u28 28),(R u84 Z183 84)⟩,⟨Z1103,Z5350,Z1103,Z1103⟩,⟨Z1956,Z5736,Z1956,Z1956⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6934,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4897 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R Z5438 u91 91),Z1235,Z1235⟩,⟨Z2262,Z5844,Z2262,Z2262⟩,⟨Z3475,(R Z7200 u116 116),Z3475,Z3475⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),Z5015,(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R Z1600 u91 91),(R (R Z5523 u43 43) u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6310 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R Z4030 u76 76),Z7443,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨Z873,Z5251,Z873,Z873⟩,⟨Z1761,Z5635,Z1761,Z1761⟩,⟨Z2850,Z6727,Z2850,Z2850⟩,⟨Z4564,(R Z7590 u28 28),Z4564,Z4564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4686,(R Z7646 u28 28),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),Z5276,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1822,(R (R Z5663 u43 43) u107 107),Z1822,Z1822⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6818,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z287,(R Z4838 u76 76),Z7779,Z287⟩,⟨(R u7 Z1141 7),Z5376,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),(R (R Z5760 u43 43) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6976,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u74 Z472 74),Z4940,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R Z1336 u94 94),(R Z5463 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z5869 u117 117),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3613,Z7265,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z740 71),Z5046,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,(R (R Z5558 u43 43) u107 107),Z1659,Z1659⟩,⟨Z2657,(R Z6442 u116 116),Z2657,Z2657⟩,⟨Z4266,Z7468,Z4266,Z4266⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4748 u76 76),(R Z7693 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z1017 84),Z5306,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1838,(R Z5689 u117 117),Z1838,Z1838⟩,⟨(R u121 Z2952 121),(R Z6854 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4858 u76 76),Z7799,(R u7 Z314 7)⟩,⟨Z1177,Z5402,Z1177,Z1177⟩,⟨Z2056,Z5787,Z2056,Z2056⟩,⟨Z3359,(R Z7000 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4961 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5488 u91 91),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2461,(R Z6010 u104 104),Z2461,Z2461⟩,⟨Z3690,Z7337,Z3690,Z3690⟩⟩,⟨⟨Z782,Z5206,Z782,Z782⟩,⟨Z1718,Z5591,Z1718,Z1718⟩,⟨Z2678,(R Z6546 u28 28),Z2678,Z2678⟩,⟨(R Z4361 u91 91),Z7506,(R Z4361 u91 91),(R Z4361 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4788 u76 76),(R (R Z7736 u28 28) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u117 117),Z5327,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u109 Z1902 109),Z5707,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u57 Z3022 57),Z6902,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4885 u76 76) u117 117),(R Z7834 u104 104),(R u71 Z331 71)⟩,⟨Z1217,(R (R (R Z5422 u43 43) u91 91) u107 107),Z1217,Z1217⟩,⟨(R u74 Z2177 74),(R (R Z5810 u43 43) u107 107),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3428,Z7024,Z3428,Z3428⟩⟩,⟨⟨Z631,Z4990,Z631,Z631⟩,⟨Z1563,(R Z5507 u91 91),Z1563,Z1563⟩,⟨(R u57 Z2515 57),Z6174,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3823,(R Z7421 u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z823 1),Z5235,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1749,Z5614,Z1749,Z1749⟩,⟨(R u126 Z2816 126),(R Z6666 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z4478 u43 43) u107 107),(R Z7541 u104 104),(R (R Z4478 u43 43) u107 107),(R (R Z4478 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4809 u76 76) u91 91) u117 117),(R (R Z7759 u28 28) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1109,(R (R Z5354 u43 43) u107 107),Z1109,Z1109⟩,⟨(R (R Z1971 u104 104) u110 110),Z5741,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6940,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4903 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R Z5443 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2282,Z5852,Z2282,Z2282⟩,⟨Z3498,(R Z7205 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u74 Z689 74),Z5020,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R Z1605 u91 91),Z5530,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2605,Z6350,Z2605,Z2605⟩,⟨Z4211,(R (R Z7448 u28 28) u104 104),Z4211,Z4211⟩⟩,⟨⟨(R u84 Z891 84),Z5256,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1765,(R Z5639 u117 117),Z1765,Z1765⟩,⟨Z2859,Z6755,Z2859,Z2859⟩,⟨Z4581,(R Z7594 u28 28),Z4581,Z4581⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35563 ok35563)
