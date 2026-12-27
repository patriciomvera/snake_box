import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s37303 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 55528357437477) (lf 1026906483658653724) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477229061188648968) (lf 105558888218688) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 909415) (lf 127555160375304) (lf 909415) (lf 909415))) (node (node (lf 95118293082253) (lf 105557411561483) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 94565113888808) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 137999045009434) (lf 16040714443) (lf 16040714443)) (node (lf 141303956299961) (lf 7674728321559367811092) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12013756563) (lf 123151745466379) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 1026915279751823404) (lf 29140480991253) (lf 29140480991253)) (node (lf 1126021967331803290) (lf 1130525562327777302) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326223) (lf 7674593222366639472676) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 16643981364) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1117012562409111604) (lf 1581121) (lf 1581121)) (node (lf 130307497681093) (lf 1130534360165761072) (lf 130307497681093) (lf 130307497681093)) (node (lf 3408193) (lf 7969930285327948841008) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 7084369465202851627036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8043708269824413548682) (lf 123151745466440) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449747505) (lf 127558247759880) (lf 7449747505) (lf 7449747505))) (node (node (lf 253959) (lf 1116987274916986924) (lf 253959) (lf 253959)) (node (lf 4228259887) (lf 100062672109608) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322190992) (lf 138000118136840) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105595) (lf 828755799991205910) (lf 2105595) (lf 2105595))) (node (node (lf 100615985488019) (lf 123154631311456) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091735) (lf 1008900880974135340) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376054863) (lf 1130534358689366042) (lf 6376054863) (lf 6376054863)) (node (lf 3490077) (lf 7969849213937586257956) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 868410) (lf 12819095707) (lf 12819095707)) (node (lf 106115288670369) (lf 8265006136212335362102) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040927463) (lf 1130534361105285182) (lf 16040927463) (lf 16040927463)) (node (lf 3342667) (lf 127556503666756) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000375941) (lf 475147) (lf 10000375941) (lf 10000375941)) (node (lf 1333091880732491784) (lf 1008892084880998428) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 100344827939109294114947140) (lf 8412697194487219961932) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023635) (lf 828753600296828940) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 9329000500) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 1026932871938015272) (lf 16040452263) (lf 16040452263)) (node (lf 14497235140) (lf 1130494775330652172) (lf 14497235140) (lf 14497235140)) (node (lf 17249018049) (lf 7453250302382673575962) (lf 17249018049) (lf 17249018049))) (node (node (lf 87421711769747) (lf 475176) (lf 87421711769747) (lf 87421711769747)) (node (lf 16644571321) (lf 1008906378532012084) (lf 16644571321) (lf 16644571321)) (node (lf 12986944728738600452128) (lf 138001058660388) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3260715) (lf 936849888703545382) (lf 3260715) (lf 3260715))) (node (node (lf 123705863954589) (lf 16643981384) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161584323) (lf 8265123229802647207990) (lf 14161584323) (lf 14161584323)) (node (lf 16644907236) (lf 693631310173929480) (lf 16644907236) (lf 16644907236)) (node (lf 3473755) (lf 8191327254005001420868) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740205152083120300038) (lf 85765799510027) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 26941055131661) (lf 981870487788011548) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062963875027697804) (lf 126450951569494) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121147447) (lf 1071957875780075532) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 7114014731) (lf 14027202705) (lf 14027202705)) (node (lf 106114751783085) (lf 918828887084269612) (lf 106114751783085) (lf 106114751783085)) (node (lf 52233044189259) (lf 1130507970007253012) (lf 52233044189259) (lf 52233044189259)) (node (lf 3211529) (lf 999900283084193824) (lf 3211529) (lf 3211529))) (node (node (lf 51129505521685) (lf 119858310889516) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738356211759) (lf 119852807815220) (lf 35738356211759) (lf 35738356211759)) (node (lf 1859683) (lf 1130500274902138922) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 1044931881982099498) (lf 3522869) (lf 3522869))) (node (node (lf 3422904355) (lf 14630600794) (lf 3422904355) (lf 3422904355)) (node (lf 15369609413) (lf 1026932871938015290) (lf 15369609413) (lf 15369609413)) (node (lf 7315742765) (lf 855774093314916360) (lf 7315742765) (lf 7315742765)) (lf 3359083)))) (node (node (node (node (lf 286727) (lf 3473785) (lf 286727) (lf 286727)) (node (lf 125905692565637) (lf 7527046286976412385308) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829174317131) (lf 8486421113790339317824) (lf 58829174317131) (lf 58829174317131)) (node (lf 909359) (lf 114361557975048) (lf 909359) (lf 909359))) (node (node (lf 112710479093893) (lf 123154631229480) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577741) (lf 105557411659816) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 138000521404464) (lf 1712209) (lf 1712209)) (node (lf 141303956185305) (lf 1044957169273520148) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1243008891726479364) (lf 1008926169741606919) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1387172460461588500) (lf 864785693569187884) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241869853) (lf 1130493676758532122) (lf 6241869853) (lf 6241869853)) (node (lf 3211543) (lf 7453250307880231714852) (lf 3211543) (lf 3211543))) (node (node (lf 6375612447) (lf 12214517814) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 125351439925300) (lf 175926223028256) (lf 175926223028256)) (node (lf 130307497435301) (lf 138003206307928) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522881) (lf 1044957171152568368) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 8412535038512355262492) (lf 127005338427555) (lf 127005338427555)) (node (lf 1679437) (lf 136347495612488) (lf 1679437) (lf 1679437)) (node (lf 202317387923504) (lf 6125012663782550487052) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 81605370723245044590002182) (lf 9328607284) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 123151745237032) (lf 7449468971) (lf 7449468971)) (node (lf 123159329734800) (lf 138001863180296) (lf 123159329734800) (lf 123159329734800)) (node (lf 2105533) (lf 8191210135125922136086) (lf 2105533) (lf 2105533))) (node (node (lf 12215107735) (lf 10469310492) (lf 12215107735) (lf 12215107735)) (node (lf 105015642841255) (lf 8265123224305089069100) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008928926708908190) (lf 1130500274231050272) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244321) (lf 1044949473765752868) (lf 3244321) (lf 3244321))) (node (node (lf 14966841503) (lf 12885606464) (lf 14966841503) (lf 14966841503)) (node (lf 7121298999747529801888) (lf 100061330079798) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15638257831) (lf 1130525565817438282) (lf 15638257831) (lf 15638257831)) (node (lf 3490125) (lf 999913478834339920) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221666949) (lf 589835) (lf 13221666949) (lf 13221666949)) (node (lf 58827831894059) (lf 8043699236229295472668) (lf 58827831894059) (lf 58827831894059)) (node (lf 100344827939109294114897932) (lf 8412724216084984234060) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056371) (lf 7010528436916257636364) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 100064886964278) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622121) (lf 1008926169741606952) (lf 35737416622121) (lf 35737416622121)) (node (lf 14497120404) (lf 1130507969470382092) (lf 14497120404) (lf 14497120404)) (node (lf 3195139) (lf 8191210137324945391642) (lf 3195139) (lf 3195139))) (node (node (lf 8043492070650799079562) (lf 704552) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 32439015923739) (lf 119852807700532) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025179297) (lf 1130525563267301412) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440941) (lf 1071957877524906022) (lf 3440941) (lf 3440941))) (node (node (lf 123708011454621) (lf 125358016593996) (lf 123708011454621) (lf 123708011454621)) (node (lf 1859779) (lf 1008906379203444790) (lf 1859779) (lf 1859779)) (node (lf 61030076801099) (lf 936830091722391560) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408225) (lf 8191327257303536304202) (lf 3408225) (lf 3408225)))) (node (node (node (lf 352267) (lf 85769020735495) (lf 352267) (lf 352267)) (node (lf 59926403964941) (lf 1026906484061798428) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465227) (lf 1008926170412744794) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 1044946173620207628) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422724115) (lf 981890277923356683) (lf 3422724115) (lf 3422724115)) (node (lf 97318457409680) (lf 94565113954348) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909840411) (lf 1130534358286712852) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 7969876233336327274528) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397517) (lf 11543593004) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228341815) (lf 981896874993221684) (lf 4228341815) (lf 4228341815)) (node (lf 7181492323) (lf 1130517867088445482) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 1071957877793341482) (lf 3359035) (lf 3359035))) (node (node (lf 12013838499) (lf 136354475212896) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878448541828) (lf 123151745466426) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693645) (lf 999889283538255880) (lf 7315693645) (lf 7315693645)) (lf 3506539)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 125355399856260) (lf 8412490002516081475612) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979607107) (lf 9150566950839874437184) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449927759) (lf 130854232637448) (lf 7449927759) (lf 7449927759))) (node (node (lf 7526974222789667537028) (lf 864785690750451723) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486564) (lf 119852807651368) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436448841) (lf 138004682154094) (lf 5436448841) (lf 5436448841)) (node (lf 1153058410315186392) (lf 7010456384819777716246) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 85771907383428) (lf 1026940568519524363) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638307581975) (lf 1026915279751938092) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 1130500273828397082) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 7010555471708161441828) (lf 3326231) (lf 3326231))) (node (node (lf 4228112407) (lf 12214681654) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 918834384642457654) (lf 106115691389105) (lf 106115691389105)) (node (lf 1062975421309026468) (lf 1130511271360757822) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342661) (lf 972881985465417790) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409359877) (lf 327687) (lf 1409359877) (lf 1409359877)) (node (lf 126455515504802) (lf 1026906483658801180) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535388921869) (lf 1026943867054456904) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 7453178237092054122508) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 112159514787892) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 1008911876090232872) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 138003608223752) (lf 1728707) (lf 1728707)) (node (lf 7986864191) (lf 6125039693076896153626) (lf 7986864191) (lf 7986864191))) (node (node (lf 50029725442067) (lf 10469572636) (lf 50029725442067) (lf 50029725442067)) (node (lf 9076653869361651925158) (lf 8412724198492798189612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610177917086) (lf 1130514567882424352) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211559) (lf 828755801064947750) (lf 3211559) (lf 3211559))) (node (node (lf 53328528793629) (lf 12885770304) (lf 53328528793629) (lf 53328528793629)) (node (lf 9445602264933327044768) (lf 918834385313693750) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16577847527) (lf 1130525566220091472) (lf 16577847527) (lf 16577847527)) (node (lf 3342673) (lf 1071975470918910040) (lf 3342673) (lf 3342673)))) (node (node (node (lf 188423) (lf 14630469639) (lf 188423) (lf 188423)) (node (lf 90068884532267570048622602) (lf 918820093004709916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886871749) (lf 1026932872340865100) (lf 130305886871749) (lf 130305886871749)) (node (lf 1126035161941164210) (lf 8781415867995595816972) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 3288604689) (lf 105557411708939) (lf 3288604689) (lf 3288604689)) (node (lf 26941055115281) (lf 1026943867054456872) (lf 26941055115281) (lf 26941055115281)) (node (lf 53332287348809) (lf 1130534357749841932) (lf 53332287348809) (lf 53332287348809)) (node (lf 3285391) (lf 7969732118148251156512) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 15435874344) (lf 1286173) (lf 1286173)) (node (lf 1414162721943142426) (lf 918839882200645684) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 141302345441489) (lf 138001058676774) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211569) (lf 8191264187117543702566) (lf 3211569) (lf 3211569))) (node (node (lf 1008911880453079196) (lf 15033172054) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 55530236715075) (lf 1008911876090232890) (lf 55530236715075) (lf 55530236715075)) (node (lf 13355938164705535475786) (lf 747682203089190920) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3375461))) (node (node (node (lf 1400971) (lf 94560953106439) (lf 1400971) (lf 1400971)) (node (lf 11068532857727317475340) (lf 94561892663336) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731147) (lf 1035947768177016922) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 6125012668180596998164) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570256915) (lf 5771952139) (lf 5570256915) (lf 5570256915)) (node (lf 1466419) (lf 8264961094718503436332) (lf 1466419) (lf 1466419)) (node (lf 12765570287955624935450) (lf 1130494776001740822) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260685) (lf 8191291205416773091360) (lf 3260685) (lf 3260685))) (node (node (lf 88521223348365) (lf 589876) (lf 88521223348365) (lf 88521223348365)) (node (lf 96111964126363120197550110) (lf 112157300195380) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789603) (lf 138001058758704) (lf 15369789603) (lf 15369789603)) (node (lf 3506491) (lf 972878686393663536) (lf 3506491) (lf 3506491))) (node (node (lf 15235080355) (lf 136354877866086) (lf 15235080355) (lf 15235080355)) (node (lf 1884354) (lf 1026940568519524410) (lf 1884354) (lf 1884354)) (node (lf 15906676909) (lf 936839987327189000) (lf 15906676909) (lf 15906676909)) (lf 3408241)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 918820090991247388) (lf 30239321546787) (lf 30239321546787)) (node (lf 99740291233317385788735498) (lf 981896874993221704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040706222) (lf 999913472794427400) (lf 16040706222) (lf 16040706222))) (node (node (lf 253969) (lf 981879286095626284) (lf 253969) (lf 253969)) (node (lf 8707709976289488437388) (lf 100060390408232) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553310987325458780586000) (lf 137999044263944) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153058409375531192) (lf 6272631657866327261206) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10256632915856606773254) (lf 119856096428122) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578646) (lf 8043699245025388494892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338135) (lf 936833392740794394) (lf 6510338135) (lf 6510338135)) (node (lf 3277083) (lf 936849888569327652) (lf 3277083) (lf 3277083))) (node (node (lf 10805829783) (lf 704570) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744817) (lf 1026920777309962294) (lf 141300197744817) (lf 141300197744817)) (node (lf 13208400242012121219110) (lf 1130522266477199422) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195211) (lf 909834889216999492) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 11543863340) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 864776897476165660) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140421) (lf 1008918473160179788) (lf 51132727140421) (lf 51132727140421)) (node (lf 679987) (lf 7453223273088327909388) (lf 679987) (lf 679987))) (node (node (lf 1433759) (lf 123154631229492) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 112155286896680) (lf 11745452199) (lf 11745452199)) (node (lf 14564352197) (lf 1130485979237498892) (lf 14564352197) (lf 14564352197)) (node (lf 210014640652350) (lf 828753601236353050) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 85231410240267290920763402) (lf 10469851164) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653868811560468630) (lf 100060390408244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018337) (lf 1130534359092019232) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457321) (lf 1044931881713664038) (lf 3457321) (lf 3457321))) (node (node (lf 10625756950164884652048) (lf 15033172040) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5570650179) (lf 918834386655871030) (lf 5570650179) (lf 5570650179)) (node (lf 9076870068535266394278) (lf 138004280361054) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342681) (lf 1044957172092092478) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9740061023700435124228) (lf 868363) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 94569476931722) (lf 85769021210652) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306155323533) (lf 1117012562409111638) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 882806691430170636) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 119852807700491) (lf 11879456909) (lf 11879456909)) (node (lf 4362477609) (lf 819749693805723692) (lf 4362477609) (lf 4362477609)) (node (lf 1549291054346977352) (lf 1130493676355878932) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3449251) (lf 1044926383752790048) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 11543199788) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 1026926274868150324) (lf 1564735) (lf 1564735)) (node (lf 1013431976446263456) (lf 1130522264866586662) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375413) (lf 1044957170481479718) (lf 3375413) (lf 3375413))) (node (node (lf 2617548835) (lf 16643981398) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 5771952186) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 972865486348091400) (lf 1941613) (lf 1941613)) (lf 3539301))) (node (node (node (lf 42334217805837) (lf 3489988619) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577771) (lf 981879282806915112) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966989007) (lf 1117018059967381604) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161204) (lf 1044926382947483668) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14161191059) (lf 1008918476045942860) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 94562832302124) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 1130507970141470742) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 1071984265401319456) (lf 3211535) (lf 3211535))) (node (node (lf 846764701413228692) (lf 15033172020) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 105565935550638) (lf 1008926169741606964) (lf 105565935550638) (lf 105565935550638)) (node (lf 13134604257418382426180) (lf 1130517867491098672) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3277119) (lf 7674728336952530599984) (lf 3277119) (lf 3277119))) (node (node (lf 1351717) (lf 819740897712603164) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 123152416636986) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960551) (lf 101166881308680) (lf 7449960551) (lf 7449960551)) (lf 3539313))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 1035913683047612444) (lf 55528894308389) (lf 55528894308389)) (node (lf 12101460473106039078920) (lf 918839882871832640) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7449927759) (lf 104465953177608) (lf 7449927759) (lf 7449927759))) (node (node (lf 112710479126669) (lf 112155286634503) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 1116987273641295912) (lf 97318390243469) (lf 97318390243469)) (node (lf 1827023) (lf 137999447662624) (lf 1827023) (lf 1827023)) (node (lf 136905775456473) (lf 7969930269934786052116) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161240211) (lf 123154631229526) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461703204) (lf 94565114003500) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1126020317460381850) (lf 138004279771158) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178773) (lf 7969741127546529169444) (lf 3178773) (lf 3178773))) (node (node (lf 2214846491) (lf 12214288438) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 1026943867054456884) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307766132933) (lf 138001461477438) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440961) (lf 8191291214212866113584) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 7527091322972686172188) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 927853687049044106) (lf 125351037157448) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 202317522370640) (lf 130857453862920) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 385055) (lf 100059182432267) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 105557411708968) (lf 7449485359) (lf 7449485359)) (node (lf 114912791199888) (lf 138000520839176) (lf 114912791199888) (lf 114912791199888)) (node (lf 2056429) (lf 855785094336987158) (lf 2056429) (lf 2056429))) (node (node (lf 100066162565266) (lf 125351439925259) (lf 100066162565266) (lf 100066162565266)) (node (lf 135802505339063) (lf 1026915279752052780) (lf 135802505339063) (lf 135802505339063)) (node (lf 6376054815) (lf 1130493677161185312) (lf 6376054815) (lf 6376054815)) (node (lf 3522845) (lf 8191237164420267802660) (lf 3522845) (lf 3522845))) (node (node (lf 14966579355) (lf 16643981370) (lf 14966579355) (lf 14966579355)) (node (lf 141300197695665) (lf 8486367065097252634678) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777063) (lf 1130525565414785092) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375437) (lf 936859785516154954) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074117765) (lf 1138746) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 1035913683047874588) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 8486484170782192386124) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023603) (lf 8191102043237306908684) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 136347495333899) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 1035940071326973992) (lf 16040583343) (lf 16040583343)) (node (lf 14497235092) (lf 1130496974353940492) (lf 14497235092) (lf 14497235092)) (node (lf 17248821441) (lf 882806692369694746) (lf 17248821441) (lf 17248821441))) (node (node (lf 120407194837147) (lf 12885426216) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576115755) (lf 1026920777309929524) (lf 34638576115755) (lf 34638576115755)) (node (lf 12986944727638820388896) (lf 1130507971080994852) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3309867) (lf 972878685722574886) (lf 3309867) (lf 3309867))) (node (node (lf 123708011454623) (lf 13690912844) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235326147) (lf 8412697182392592056374) (lf 15235326147) (lf 15235326147)) (node (lf 61030211084363) (lf 909804095508938760) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490139) (lf 1044953873959813188) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1138699) (lf 864776894657298443) (lf 1138699) (lf 1138699)) (node (lf 59926672416811) (lf 8412724189696705167388) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062962225558880396) (lf 136347495776342) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974951) (lf 7453340366678639755276) (lf 974951) (lf 974951))) (node (node (lf 1204243) (lf 136347495383051) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 94563771777068) (lf 106114751766673) (lf 106114751766673)) (node (lf 51133398212635) (lf 1130514567077117972) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227913) (lf 127555698163744) (lf 3227913) (lf 3227913))) (node (node (lf 10478164982626875817996) (lf 123156845821996) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4362592311) (lf 123151745351732) (lf 4362592311) (lf 4362592311)) (node (lf 6913040483) (lf 138001058709546) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 855785095679164458) (lf 3359031) (lf 3359031))) (node (node (lf 6644129827) (lf 136354072559706) (lf 6644129827) (lf 6644129827)) (node (lf 13758931077) (lf 1035940071326974010) (lf 13758931077) (lf 13758931077)) (node (lf 893029) (lf 882795691481792520) (lf 893029) (lf 893029)) (lf 3391851)))) (node (node (node (node (lf 548871) (lf 3506553) (lf 548871) (lf 548871)) (node (lf 94569074278532) (lf 774704903586414620) (lf 94569074278532) (lf 94569074278532)) (node (lf 50032947060803) (lf 918839884214009920) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449960551) (lf 118759604551688) (lf 7449960551) (lf 7449960551))) (node (node (lf 112711552835717) (lf 94561490010123) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460010125) (lf 4832264232) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412361) (lf 138001460928574) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303956185273) (lf 6051225692985136201750) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182836931262867980292) (lf 1008926169741606923) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 9150449846254446313516) (lf 1499191) (lf 1499191)) (node (lf 6510321741) (lf 1130494776270176282) (lf 6510321741) (lf 6510321741)) (node (lf 3227927) (lf 7969759141945038684196) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 119858981978166) (lf 2080595991) (lf 2080595991)) (node (lf 175926222913568) (lf 136347495776308) (lf 175926222913568) (lf 175926222913568)) (node (lf 1062977070778040516) (lf 138003608961118) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3547567) (lf 1071984266475061296) (lf 3547567) (lf 3547567)))) (node (node (node (lf 873787397950750852) (lf 3506559) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 127005875298467) (lf 819740901202378780) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 1008926169741606984) (lf 44535388921925) (lf 44535388921925)) (node (lf 958563) (lf 6272586616372495335436) (lf 958563) (lf 958563))) (node (node (lf 1187979) (lf 105557411659787) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 126450682773544) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 138002265882632) (lf 1728595) (lf 1728595)) (node (lf 1941693) (lf 8191291199919214952470) (lf 1941693) (lf 1941693))) (node (node (lf 100066162565266) (lf 94568469331996) (lf 100066162565266) (lf 100066162565266)) (node (lf 105015642841239) (lf 8412697176895033917484) (lf 105015642841239) (lf 105015642841239)) (node (lf 123160269373598) (lf 138001058627616) (lf 123160269373598) (lf 123160269373598)) (node (lf 3277089) (lf 8191327236412815376420) (lf 3277089) (lf 3277089))) (node (node (lf 8191210140627843104918) (lf 119859653066816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602264933595545776) (lf 981884780365283382) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040911075) (lf 138004280197194) (lf 16040911075) (lf 16040911075)) (node (lf 3178833) (lf 127557308973136) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221798021) (lf 1138760) (lf 13221798021) (lf 13221798021)) (node (lf 58827831861283) (lf 8265060165114212745244) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724082885) (lf 8486511192379956658252) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 7453250294686092181516) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 981884783653765174) (lf 2214731785) (lf 2214731785)) (node (lf 3288719401) (lf 1026940568519524392) (lf 3288719401) (lf 3288719401)) (node (lf 52232775720983) (lf 1130514566540247052) (lf 52232775720983) (lf 52232775720983)) (node (lf 3219847) (lf 1044942876024799258) (lf 3219847) (lf 3219847))) (node (node (lf 981871590655615114) (lf 14630469672) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1414164371814629418) (lf 123151745237044) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 141302345490641) (lf 1130534359360454692) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457325) (lf 7674728331454972461094) (lf 3457325) (lf 3457325))) (node (node (lf 123708011454609) (lf 13691076684) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161633475) (lf 1026920777712959542) (lf 14161633475) (lf 14161633475)) (node (lf 61030076801067) (lf 127553281097736) (lf 61030076801067) (lf 61030076801067)) (node (lf 3440993) (lf 8191327260602071187536) (lf 3440993) (lf 3440993)))) (node (node (node (lf 614411) (lf 85769020735499) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 1035913683316555804) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 9150593986731289870426) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 8781559983183671934988) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 1008911876090232843) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 819749695013699628) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 50033349713947) (lf 1130488178931875862) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 8191237162221244547104) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638235) (lf 136350985551916) (lf 103914654638235) (lf 103914654638235)) (node (lf 4228341807) (lf 1008918473160097844) (lf 4228341807) (lf 4228341807)) (node (lf 7181459491) (lf 1130525563669954602) (lf 7181459491) (lf 7181459491)) (node (lf 3391803) (lf 855785096081817648) (lf 3391803) (lf 3391803))) (node (node (lf 15235063971) (lf 15301689444) (lf 15235063971) (lf 15235063971)) (node (lf 15503843523) (lf 125351037157434) (lf 15503843523) (lf 15503843523)) (node (lf 7315693613) (lf 127554354970632) (lf 7315693613) (lf 7315693613)) (lf 3539307)))) (node (node (node (node (lf 548899) (lf 3375485) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 774704904928591900) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 8412724209487914467392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040902862) (lf 999906875724562440) (lf 16040902862) (lf 16040902862))) (node (node (lf 7527046280383705464964) (lf 864785695783780396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 123151745187880) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223437) (lf 137998104625160) (lf 6510223437) (lf 6510223437)) (node (lf 1153058410315186360) (lf 7674539171474529533974) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237015) (lf 1026940571136852058) (lf 1237015) (lf 1237015)) (node (lf 65425170161687) (lf 94565114118188) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332690034775) (lf 138001058578458) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 7969786163542802956324) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 12885426234) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 100061329965110) (lf 106115691389089) (lf 106115691389089)) (node (lf 1062977070777794724) (lf 1130514569895690302) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3457353) (lf 999903583229689918) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483101701) (lf 327691) (lf 2483101701) (lf 2483101701)) (node (lf 126456052375714) (lf 85769020981276) (lf 126456052375714) (lf 126456052375714)) (node (lf 51132458688581) (lf 123152416637000) (lf 51132458688581) (lf 51132458688581)) (node (lf 974899) (lf 8191048000041778364428) (lf 974899) (lf 974899))) (node (node (lf 1302667) (lf 5771788299) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 1026926274868150312) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 16846225416) (lf 1728659) (lf 1728659)) (node (lf 7986733119) (lf 6272631660065350516762) (lf 7986733119) (lf 7986733119))) (node (node (lf 50031738724379) (lf 10469687324) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925142) (lf 1008900881645305900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 936836691275677728) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 828759099599880230) (lf 3227943) (lf 3227943))) (node (node (lf 53328528777233) (lf 136352327729216) (lf 53328528777233) (lf 53328528777233)) (node (lf 9445602263833815416992) (lf 8043699250522946633782) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805726941351) (lf 1071971068376105040) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359063) (lf 1071978769453793374) (lf 3359063) (lf 3359063)))) (node (node (node (lf 319495) (lf 14630469643) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 9150503880653881835548) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 1035940071595622476) (lf 112713566560397) (lf 112713566560397)) (node (lf 991349) (lf 7453277316283856453644) (lf 991349) (lf 991349))) (node (node (lf 5436088337) (lf 4832313355) (lf 5436088337) (lf 5436088337)) (node (lf 3288703017) (lf 1035951066443415592) (lf 3288703017) (lf 3288703017)) (node (lf 66526963769431) (lf 1130485979774369812) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293443) (lf 1044925284241145888) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236565) (lf 868392) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559213) (lf 105558888153140) (lf 12953559213) (lf 12953559213)) (node (lf 123709622460577) (lf 1130507971215212582) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244337) (lf 7969930279830390702118) (lf 3244337) (lf 3244337))) (node (node (lf 1008911880453079184) (lf 15301640278) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55530505150531) (lf 1026926274868150330) (lf 55530505150531) (lf 55530505150531)) (node (lf 13355938164705535475754) (lf 101165404733448) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3391845))) (node (node (node (lf 1663115) (lf 94560953106443) (lf 1663115) (lf 1663115)) (node (lf 11068532859376786243596) (lf 94562832187432) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449862223) (lf 1117012562409242714) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 1044925283435839508) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 9328836680) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 8412535047308448284716) (lf 3691421747) (lf 3691421747)) (node (lf 12765561280206010400794) (lf 1130496975025029142) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293453) (lf 1044949473497317408) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638221) (lf 13690830900) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691372719) (lf 119852807929908) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007363) (lf 1130507971886301232) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 999900284157935664) (lf 3522875) (lf 3522875))) (node (node (lf 12013887651) (lf 16643981418) (lf 12013887651) (lf 12013887651)) (node (lf 1884366) (lf 119853881704506) (lf 1884366) (lf 1884366)) (node (lf 15906480301) (lf 972868784883023880) (lf 15906480301) (lf 15906480301)) (lf 3441009)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 981870486713958428) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416455883) (lf 1008918473160097864) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407076245678) (lf 127557308121096) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385041) (lf 1008900883859898412) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 918834384642424872) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 137999446966280) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056411) (lf 7969732112650693017622) (lf 2056411) (lf 2056411))) (node (node (lf 10256777031044682629126) (lf 1117012562409111563) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015777091763) (lf 8265060173910305767468) (lf 105015777091763) (lf 105015777091763)) (node (lf 6376087639) (lf 1130517866014703642) (lf 6376087639) (lf 6376087639)) (node (lf 3293467) (lf 972878685588357156) (lf 3293467) (lf 3293467))) (node (node (lf 12819112095) (lf 14630469690) (lf 12819112095) (lf 12819112095)) (node (lf 106115557171377) (lf 100062672142390) (lf 106115557171377) (lf 106115557171377)) (node (lf 1612353545167495206) (lf 999903578733396030) (lf 1612353545167495206) (lf 1612353545167495206)) (node (lf 3244363) (lf 936856486981271620) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 1138740) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 918820090991411228) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162629) (lf 1035940071327055948) (lf 59928820162629) (lf 59928820162629)) (node (lf 13651122103079349665842) (lf 7674584201973245181964) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695903) (lf 125351036878859) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 5771952168) (lf 12819226795) (lf 12819226795)) (node (lf 14564352149) (lf 1130488178260787212) (lf 14564352149) (lf 14564352149)) (node (lf 210014640521278) (lf 7969741122048971030554) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 85232590831888008332066826) (lf 136349911810076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136902151184567) (lf 918834384642424884) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332689952801) (lf 1130494776941264932) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162411) (lf 855785095410728998) (lf 3162411) (lf 3162411))) (node (node (lf 87046201075363972919820304) (lf 15301640264) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6644392003) (lf 981884780365398070) (lf 6644392003) (lf 6644392003)) (node (lf 136904835916005) (lf 1071978764957499486) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359067) (lf 1044946177378304068) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205138888510980100) (lf 16643981319) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95668988559498) (lf 8265123215508996046876) (lf 95668988559498) (lf 95668988559498)) (node (lf 130305886822541) (lf 123152416637014) (lf 130305886822541) (lf 130305886822541)) (node (lf 991351) (lf 909828289194442764) (lf 991351) (lf 991351))) (node (node (lf 14026940557) (lf 119856096297018) (lf 14026940557) (lf 14026940557)) (node (lf 3288670225) (lf 94561892728876) (lf 3288670225) (lf 3288670225)) (node (lf 16711950553) (lf 1130494775867523092) (lf 16711950553) (lf 16711950553)) (node (lf 3482023) (lf 1044931881311010848) (lf 3482023) (lf 3482023))) (node (node (lf 51129237069845) (lf 105564659515436) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738356244535) (lf 105560230330420) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214564909216) (lf 1130525563401519142) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3391797) (lf 1071984265803972646) (lf 3391797) (lf 3391797))) (node (node (lf 2885984291) (lf 123159932829786) (lf 2885984291) (lf 2885984291)) (node (lf 13758931139) (lf 7114129466) (lf 13758931139) (lf 13758931139)) (node (lf 893035) (lf 999887084514967560) (lf 893035) (lf 893035)) (lf 3408231))) (node (node (node (lf 80999653353768227677749252) (lf 9328558120) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 1008900880973791272) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 16845283336) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264583256) (lf 7674638249566820237332) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403111059) (lf 112157300195339) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 918828887084318764) (lf 12282388643) (lf 12282388643)) (node (lf 120410684874907) (lf 1130514567211335702) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 6272640672762163413028) (lf 3244303) (lf 3244303))) (node (node (lf 846764701413228684) (lf 15301640244) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 105565935550622) (lf 1026940568519524404) (lf 105565935550622) (lf 105565935550622)) (node (lf 13134604257418382426148) (lf 1130525564072607792) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3309887) (lf 7969876242132420296752) (lf 3309887) (lf 3309887))) (node (node (lf 29139809902627) (lf 864776894657396764) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933166948361) (lf 125351439925306) (lf 48933166948361) (lf 48933166948361)) (node (lf 909419) (lf 882802288551657480) (lf 909419) (lf 909419)) (lf 3359091))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 85769020833820) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 8043699256020504772672) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 107764488110088) (lf 7449927727) (lf 7449927727))) (node (node (lf 112711552868493) (lf 112155286634507) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577765) (lf 100059182432296) (lf 130304007577765) (lf 130304007577765)) (node (lf 1958095) (lf 137999850315814) (lf 1958095) (lf 1958095)) (node (lf 136905775456441) (lf 8191291198819703324692) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7748434236364146507923) (lf 7114244107) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461703188) (lf 8043645201829859950636) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321755) (lf 1130534358420930582) (lf 6510321755) (lf 6510321755)) (node (lf 3227925) (lf 1044926384021225508) (lf 3227925) (lf 3227925))) (node (node (lf 2214846487) (lf 105565330604086) (lf 2214846487) (lf 2214846487)) (node (lf 1441187619047604256) (lf 1035951066443415604) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 130307766132901) (lf 138002266783818) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473729) (lf 1044949474571059248) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 8043600157037493141532) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 981897982156300426) (lf 126450683002952) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 202317522370608) (lf 7674521151578461880332) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 647199) (lf 100064886702132) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 112155286781992) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 16845832200) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056381) (lf 972878684648833046) (lf 2056381) (lf 2056381))) (node (node (lf 10604437650) (lf 136347495776267) (lf 10604437650) (lf 10604437650)) (node (lf 101717107859607) (lf 94565114232876) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195727) (lf 1130494776672829472) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178785) (lf 7969930278730879074340) (lf 3178785) (lf 3178785))) (node (node (lf 12819095703) (lf 12885491776) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695649) (lf 864791191127326774) (lf 141300197695649) (lf 141300197695649)) (node (lf 16577798375) (lf 1130534361507938372) (lf 16577798375) (lf 16577798375)) (node (lf 3391821) (lf 999910180299456586) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221601413) (lf 12885426187) (lf 13221601413) (lf 13221601413)) (node (lf 58827026571307) (lf 85769021095964) (lf 58827026571307) (lf 58827026571307)) (node (lf 100344827939109294114947084) (lf 981896876067078220) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056419) (lf 1044926382410612748) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 100064886734902) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 112157300195368) (lf 1450033) (lf 1450033)) (node (lf 118761350267028) (lf 1130500272888872972) (lf 118761350267028) (lf 118761350267028)) (node (lf 3162371) (lf 936849887898239002) (lf 3162371) (lf 3162371))) (node (node (lf 120407060603027) (lf 589864) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576115739) (lf 100062672109620) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025179345) (lf 1130514568150859812) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375405) (lf 999900283486847014) (lf 3375405) (lf 3375405))) (node (node (lf 106113677893777) (lf 119860458373196) (lf 106113677893777) (lf 106113677893777)) (node (lf 1663171) (lf 981884781439172662) (lf 1663171) (lf 1663171)) (node (lf 61030211084331) (lf 999876089398525960) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539291) (lf 1044957172494745668) (lf 3539291) (lf 3539291)))) (node (node (node (lf 106507) (lf 85771235803164) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 1008892085552283676) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027648652) (lf 8412724223781565628506) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974935) (lf 7674755338759085572108) (lf 974935) (lf 974935))) (node (node (lf 1543675923) (lf 918839882200645643) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 981879282806980652) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909905995) (lf 1130517865612050452) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260681) (lf 7674701306558673305632) (lf 3260681) (lf 3260681))) (node (node (lf 10478164980977407000588) (lf 125355869110316) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 34638576148527) (lf 126450682888244) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181475939) (lf 1130507971483648042) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 909828291207708714) (lf 3408183) (lf 3408183))) (node (node (lf 11208532131) (lf 125359358771296) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 112157300195386) (lf 125907840311429) (lf 125907840311429)) (node (lf 893005) (lf 936838887815544840) (lf 893005) (lf 893005)) (lf 3441003)))) (node (node (node (node (lf 286731) (lf 3539321) (lf 286731) (lf 286731)) (node (lf 125355869642914) (lf 8043555121041219354652) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979623499) (lf 8412697187890150195264) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833871) (lf 122058139484168) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 112711552966797) (lf 94567328546860) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 112155286732840) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465225) (lf 138002266234954) (lf 5436465225) (lf 5436465225)) (node (lf 141303956054201) (lf 6125012669280108625942) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10537312403) (lf 1008926172627337306) (lf 10537312403) (lf 10537312403)) (node (lf 34638307680279) (lf 918828887084433452) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510321693) (lf 765696606900404250) (lf 6510321693) (lf 6510321693)) (node (lf 3277079) (lf 1044928583044513828) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 123157516910646) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421881) (lf 864791188308705334) (lf 106115691421881) (lf 106115691421881)) (node (lf 1062977070778040484) (lf 16846225592) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3195205) (lf 909831590682116158) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 918820090991296540) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132727140427) (lf 1035947767908483144) (lf 51132727140427) (lf 51132727140427)) (node (lf 958547) (lf 828747003226963980) (lf 958547) (lf 958547))) (node (node (lf 1302673) (lf 4832264203) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 7114014760) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 138002668584968) (lf 6107619411) (lf 6107619411)) (node (lf 140754267504828) (lf 1044949472826228758) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1269787) (lf 10469457948) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 981879283881033772) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926708908190) (lf 1130507970812559392) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326241) (lf 1044957170347261988) (lf 3326241) (lf 3326241))) (node (node (lf 1318945) (lf 123158187999296) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545760) (lf 1008906378532159542) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143526567) (lf 1130534361910591562) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211601) (lf 999917876880851032) (lf 3211601) (lf 3211601)))) (node (node (node (lf 882795696851353733) (lf 704523) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 90067113590792198824411146) (lf 8412634117704157593628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323595) (lf 1008918473831350348) (lf 130306155323595) (lf 130306155323595)) (node (lf 1859763) (lf 8191120057635816423436) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 1008906381418037302) (lf 3288473609) (lf 3288473609)) (node (lf 4362477615) (lf 119853881704488) (lf 4362477615) (lf 4362477615)) (node (lf 12618104422856315822162) (lf 1130517865075179532) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3227907) (lf 8191291202118238208026) (lf 3227907) (lf 3227907))) (node (node (lf 981870491076804746) (lf 15033172008) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1414164371814629402) (lf 7114014772) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025113761) (lf 1130496976098770982) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522861) (lf 7969876236634862157862) (lf 3522861) (lf 3522861))) (node (node (lf 864779649745649808) (lf 136353133035596) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15235375299) (lf 105558888153146) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 693636807732150280) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490145) (lf 1044953874765119568) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1155211) (lf 85771235967004) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786292772) (lf 94561490010152) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449747535) (lf 1026940568922259546) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 5682272796012252938260) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422740499) (lf 105560230330379) (lf 3422740499) (lf 3422740499)) (node (lf 105564995960976) (lf 7527091331768779194412) (lf 105564995960976) (lf 105564995960976)) (node (lf 12765570287955625001034) (lf 1130491477466808342) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3195149) (lf 7969903254934091546656) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 475188) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341791) (lf 1026932871938015284) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 138004279935018) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 909828291610361904) (lf 3440955) (lf 3440955))) (node (node (lf 11476983971) (lf 136354743648356) (lf 11476983971) (lf 11476983971)) (node (lf 1687746) (lf 7114244154) (lf 1687746) (lf 1687746)) (node (lf 7315497005) (lf 101166210138120) (lf 7315497005) (lf 7315497005)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 864776894657495068) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291179273090748661770) (lf 1026926275271098432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040902830) (lf 127556502716424) (lf 16040902830) (lf 16040902830))) (node (node (lf 7527046286980976582794) (lf 94567328825388) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488486540) (lf 125351036878888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223433) (lf 137998641561608) (lf 6510223433) (lf 6510223433)) (node (lf 1153058410315055288) (lf 8191048005539336503318) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 47832446984211) (lf 119853881704455) (lf 47832446984211) (lf 47832446984211)) (node (lf 65424633159703) (lf 1116987273641525292) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338139) (lf 1130507970409906202) (lf 6510338139) (lf 6510338139)) (node (lf 3195163) (lf 1044931881579446308) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 589882) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744825) (lf 981884780365168694) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892455) (lf 936853183950094398) (lf 1892455) (lf 1892455)) (node (lf 3490121) (lf 127556101013566) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630585349) (lf 1138728) (lf 4630585349) (lf 4630585349)) (node (lf 126456052433063) (lf 8412580074508629049372) (lf 126456052433063) (lf 126456052433063)) (node (lf 42336231399437) (lf 126450951569480) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 8781343810401557757964) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 119852807651339) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 105560230330408) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 138004682096648) (lf 14698569923) (lf 14698569923)) (node (lf 7449862207) (lf 6493992588950267789338) (lf 7449862207) (lf 7449862207))) (node (node (lf 50031738740763) (lf 119857237147676) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076626847213796245654) (lf 1026915280154820652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690051153) (lf 1130517866417356832) (lf 53332690051153) (lf 53332690051153)) (node (lf 3260711) (lf 7674638259462424887334) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293661) (lf 13690830920) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 8265060179407863906358) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 1130534362313244752) (lf 16040911015) (lf 16040911015)) (node (lf 3408215) (lf 130857454469230) (lf 3408215) (lf 3408215)))) (node (node (node (lf 40134925950981) (lf 14630871130) (lf 40134925950981) (lf 40134925950981)) (node (lf 783720904639398026) (lf 981870486714236956) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323589) (lf 1026940568519524438) (lf 130306155323589) (lf 130306155323589)) (node (lf 958565) (lf 8191147079233580695564) (lf 958565) (lf 958565))) (node (node (lf 5436219409) (lf 112155286781963) (lf 5436219409) (lf 5436219409)) (node (lf 4362477613) (lf 123152416636968) (lf 4362477613) (lf 4362477613)) (node (lf 66526426882121) (lf 1130488178797658132) (lf 66526426882121) (lf 66526426882121)) (node (lf 3318163) (lf 828753601639006240) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236557) (lf 16643981352) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559197) (lf 981890277923356724) (lf 12953559197) (lf 12953559197)) (node (lf 141302345375905) (lf 1130514568285077542) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260721) (lf 8191291208715307974694) (lf 3260721) (lf 3260721))) (node (node (lf 1008911880453062800) (lf 15435874390) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 55530505183301) (lf 105560230330426) (lf 55530505183301) (lf 55530505183301)) (node (lf 13355938164705535279146) (lf 855768595756695560) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3424613))) (node (node (node (lf 1155085) (lf 94567328481320) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 918828887084204072) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 8486529217773582450784) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 828753600833699860) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 981896874993221639) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 819749697295401004) (lf 3959857203) (lf 3959857203)) (node (lf 12765570287405265141786) (lf 1130500273559961622) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326221) (lf 8191327234213792120864) (lf 3326221) (lf 3326221))) (node (node (lf 103914386137229) (lf 704564) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691372703) (lf 123151745466420) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007331) (lf 1130511270421233712) (lf 15504007331) (lf 15504007331)) (node (lf 3211583) (lf 127555698294832) (lf 3211583) (lf 3211583))) (node (node (lf 15235113123) (lf 774704900767809564) (lf 15235113123) (lf 15235113123)) (node (lf 15436726466) (lf 1117012562409111610) (lf 15436726466) (lf 15436726466)) (node (lf 130307430383788) (lf 127554489204744) (lf 130307430383788) (lf 130307430383788)) (lf 3457393)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 1008892084880834588) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410282221763) (lf 112157300195400) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407076245678) (lf 999917870841004040) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253963) (lf 1035922481624170540) (lf 253963) (lf 253963)) (node (lf 3288719403) (lf 981884780365135912) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 137999715434504) (lf 123709085556881) (lf 123709085556881)) (node (lf 893021) (lf 1044925283570057238) (lf 893021) (lf 893021))) (node (node (lf 10256777044239291965446) (lf 1117012563684425818) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107957927) (lf 8412634126500250615852) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087631) (lf 1130525562596212762) (lf 6376087631) (lf 6376087631)) (node (lf 3375389) (lf 999900283352629284) (lf 3375389) (lf 3375389))) (node (node (lf 14966595743) (lf 15033172026) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171361) (lf 7527136373262611120182) (lf 106115557171361) (lf 106115557171361)) (node (lf 15638257891) (lf 1130525565012131902) (lf 15638257891) (lf 15638257891)) (node (lf 3260747) (lf 972885284000301124) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630683653) (lf 12214951990) (lf 4630683653) (lf 4630683653)) (node (lf 26940786647049) (lf 85767678918684) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 112157300277324) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 7969732107153134878732) (lf 2056439) (lf 2056439))) (node (node (lf 1695919) (lf 125353654517812) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 981896874993221672) (lf 16040452267) (lf 16040452267)) (node (lf 14161584277) (lf 1130491476795719692) (lf 14161584277) (lf 14161584277)) (node (lf 210014103650366) (lf 8191102050933888303130) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 85232590957989897477251082) (lf 11543085096) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12886417590) (lf 100061329932340) (lf 12886417590) (lf 12886417590)) (node (lf 53332287299617) (lf 1130496975964553252) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195179) (lf 882806693175001126) (lf 3195179) (lf 3195179))) (node (node (lf 10625756967207516225552) (lf 15435874376) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1614019) (lf 1008906378532274230) (lf 1614019) (lf 1614019)) (node (lf 15638249700) (lf 1130534363252768862) (lf 15638249700) (lf 15638249700)) (node (lf 3391835) (lf 8191291225207982391364) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760605864921497911300) (lf 85765396856843) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 8412697168098940895260) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697860) (lf 125351439925334) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8121147495) (lf 936849886958714892) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 123154631229498) (lf 11879587985) (lf 11879587985)) (node (lf 4362477585) (lf 864785690750517292) (lf 4362477585) (lf 4362477585)) (node (lf 16644833497) (lf 1130496974890811412) (lf 16644833497) (lf 16644833497)) (node (lf 3383707) (lf 855785095008075808) (lf 3383707) (lf 3383707))) (node (node (lf 51129237069837) (lf 11543314476) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738356244527) (lf 112155286896692) (lf 35738356244527) (lf 35738356244527)) (node (lf 1153045214564843680) (lf 138004279902246) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3424565) (lf 828759099868315690) (lf 3424565) (lf 3424565))) (node (node (lf 2886000675) (lf 125358956118106) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 981896874993221690) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315742821) (lf 127554086502408) (lf 7315742821) (lf 7315742821)) (lf 3424615))) (node (node (node (lf 81000833945388945089052676) (lf 100059182333959) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125925) (lf 1026915279751708712) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695947) (lf 137998105485324) (lf 1695947) (lf 1695947)) (node (lf 206716307144792) (lf 855785094202769428) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 12013723795) (lf 112159515033676) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 981879282807029804) (lf 12282388627) (lf 12282388627)) (node (lf 1126021967331868874) (lf 936831193717538838) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260687) (lf 828753601907441700) (lf 3260687) (lf 3260687))) (node (node (lf 846763051944411276) (lf 15435874356) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105565935485086) (lf 1035947767908483124) (lf 105565935485086) (lf 105565935485086)) (node (lf 107598678076771388835266596) (lf 127555160940592) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 8191237171017337569328) (lf 3350935) (lf 3350935))) (node (node (lf 55528894275619) (lf 918820090991149084) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852041) (lf 126450951569466) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449960527) (lf 936845484885409800) (lf 7449960527) (lf 7449960527)) (lf 3391859))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 774704901304713244) (lf 125905692565667) (lf 125905692565667)) (node (lf 50033081294923) (lf 8412634137495366893632) (lf 50033081294923) (lf 50033081294923)) (node (lf 909391) (lf 111063023042568) (lf 909391) (lf 909391))) (node (node (lf 95118293049477) (lf 119856096297000) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511117) (lf 3892740136) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 138000118751274) (lf 16040845519) (lf 16040845519)) (node (lf 136905775325369) (lf 1044949472692011028) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1220629) (lf 9329000534) (lf 1220629) (lf 1220629)) (node (lf 11363716796102272647188) (lf 8412580083304722071596) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6241869901) (lf 1130491477735243802) (lf 6241869901) (lf 6241869901)) (node (lf 3162391) (lf 7010528450110397169700) (lf 3162391) (lf 3162391))) (node (node (lf 4228128799) (lf 12214403126) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 1117015860944044084) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108474179749) (lf 138002669437008) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506497) (lf 8191327243009885143088) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 8264961085922410414108) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982089117834) (lf 7114244168) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657385143260282928) (lf 6051225687487578062860) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 647215) (lf 3892740107) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 119852807700520) (lf 4228243499) (lf 4228243499)) (node (lf 123159329751184) (lf 138001460477960) (lf 123159329751184) (lf 123159329751184)) (node (lf 2105581) (lf 999900282413105174) (lf 2105581) (lf 2105581))) (node (node (lf 12215050386) (lf 136348770959466) (lf 12215050386) (lf 12215050386)) (node (lf 135802102669479) (lf 1116987273641639980) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160269373646) (lf 1130496975696117792) (lf 123160269373646) (lf 123160269373646)) (node (lf 3211553) (lf 8191291207615796346916) (lf 3211553) (lf 3211553))) (node (node (lf 14966579351) (lf 112163071557696) (lf 14966579351) (lf 14966579351)) (node (lf 141300197630113) (lf 918834384642572342) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805324288167) (lf 1130517869235929162) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457357) (lf 972891881070067792) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074183301) (lf 589831) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 918820091662532636) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939107644646129676) (lf 9150566957436944203852) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056403) (lf 828755799320117260) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 864791188308672523) (lf 3288473613) (lf 3288473613)) (node (lf 26941189365801) (lf 123151745466408) (lf 26941189365801) (lf 26941189365801)) (node (lf 14094467220) (lf 138001058463756) (lf 14094467220) (lf 14094467220)) (node (lf 3187075) (lf 999900282681540634) (lf 3187075) (lf 3187075))) (node (node (lf 711654513434574986) (lf 13690830888) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 34638576050203) (lf 5771837492) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345490649) (lf 1130517866685792292) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391789) (lf 127555698212902) (lf 3391789) (lf 3391789))) (node (node (lf 123705863938193) (lf 123158993305676) (lf 123705863938193) (lf 123705863938193)) (node (lf 1728707) (lf 8412724203990356328502) (lf 1728707) (lf 1728707)) (node (lf 59930564976683) (lf 127552744161288) (lf 59930564976683) (lf 59930564976683)) (node (lf 3318163) (lf 1044949476315889738) (lf 3318163) (lf 3318163)))) (node (node (node (lf 221195) (lf 981870490002604060) (lf 221195) (lf 221195)) (node (lf 59926403964965) (lf 9150593952646429409308) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 8486511200076538052698) (lf 1695823) (lf 1695823)) (node (lf 974903) (lf 8191264172823892541452) (lf 974903) (lf 974903))) (node (node (lf 1812111379) (lf 981890277923356679) (lf 1812111379) (lf 1812111379)) (node (lf 105564995961004) (lf 1008900880973856812) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232909905947) (lf 1130525562193559572) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293449) (lf 8191210140623480274976) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397525) (lf 126455380754476) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576148511) (lf 112155958018100) (lf 34638576148511) (lf 34638576148511)) (node (lf 6778806339) (lf 1130514568553513002) (lf 6778806339) (lf 6778806339)) (node (lf 3424567) (lf 999900283755282474) (lf 3424567) (lf 3424567))) (node (node (lf 11476967587) (lf 15033253984) (lf 11476967587) (lf 11476967587)) (node (lf 15369543813) (lf 119852807929914) (lf 15369543813) (lf 15369543813)) (node (lf 892973) (lf 972867685371379720) (lf 892973) (lf 892973)) (lf 3457387)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 8264916049926136627228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 981890278997311552) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960527) (lf 15570763784) (lf 7449960527) (lf 7449960527))) (node (node (lf 6346382602072256233604) (lf 94567328596012) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 5771788328) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750395977) (lf 138003608412254) (lf 53331750395977) (lf 53331750395977)) (node (lf 136904835801273) (lf 828747003898052630) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10537312389) (lf 1026940568519524359) (lf 10537312389) (lf 10537312389)) (node (lf 30239992635415) (lf 94563771940908) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241755165) (lf 1130496975293464602) (lf 6241755165) (lf 6241755165)) (node (lf 3293463) (lf 828759099465662500) (lf 3293463) (lf 3293463))) (node (node (lf 6375596059) (lf 125356540198966) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421873) (lf 100060390441014) (lf 106115691421873) (lf 106115691421873)) (node (lf 1044961022799544484) (lf 138004682702958) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3227973) (lf 936853188446388286) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 10470121500) (lf 872488965) (lf 872488965)) (node (lf 100067236438178) (lf 981870486714007580) (lf 100067236438178) (lf 100067236438178)) (node (lf 59928820162635) (lf 119853881704520) (lf 59928820162635) (lf 59928820162635)) (node (lf 974947) (lf 7010456379322219577356) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 112155286732811) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 981890277923356712) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 138003205521416) (lf 1794259) (lf 1794259)) (node (lf 7986864223) (lf 1044957169407737878) (lf 7986864223) (lf 7986864223))) (node (node (lf 32437539397651) (lf 105563585773596) (lf 32437539397651) (lf 32437539397651)) (node (lf 7010591510958326464662) (lf 9150566939844758159404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269275294) (lf 1130511269347491872) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162407) (lf 1071984265669754916) (lf 3162407) (lf 3162407))) (node (node (lf 35736342749213) (lf 125357211287616) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933595480224) (lf 100062672257078) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007335) (lf 999913474338046032) (lf 15504007335) (lf 15504007335)) (node (lf 3244369) (lf 127557845844056) (lf 3244369) (lf 3244369)))) (node (node (node (lf 73735) (lf 1138774) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 8486421093999130017820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 9150593979034708475980) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 1044928581433901068) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 100064887128118) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605737) (lf 1117012562409111592) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777753) (lf 1130525561656688652) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 1044949473094664218) (lf 3252619) (lf 3252619))) (node (node (lf 981871590588432522) (lf 15301640232) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1414164371814563866) (lf 105557948629044) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 141302345490593) (lf 1130500274633703462) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178801) (lf 8191237165519779430438) (lf 3178801) (lf 3178801))) (node (node (lf 1008894837821505680) (lf 14630469718) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1613893) (lf 981890277923356730) (lf 1613893) (lf 1613893)) (node (lf 58830516477995) (lf 720660604922314760) (lf 58830516477995) (lf 58830516477995)) (node (lf 3514795) (lf 1044957173300052048) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1269899) (lf 1116978478823964700) (lf 1269899) (lf 1269899)) (node (lf 11068532859376786292748) (lf 819749693805658152) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6375989323) (lf 9150612001129799385178) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 7674521155976508391444) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422773267) (lf 5771952135) (lf 3422773267) (lf 3422773267)) (node (lf 105564995944592) (lf 8043600165833586163756) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765570287955625000986) (lf 1130493676490096662) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244301) (lf 8191264183819008819232) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186389) (lf 12885426228) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228309039) (lf 1035940071326974004) (lf 4228309039) (lf 4228309039)) (node (lf 15369789635) (lf 1130534359763107882) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 936849889374634032) (lf 3473723) (lf 3473723))) (node (node (lf 12013854883) (lf 15435907174) (lf 12013854883) (lf 12013854883)) (node (lf 15436726466) (lf 1008926169741606970) (lf 15436726466) (lf 15436726466)) (node (lf 15906676941) (lf 882796790993436680) (lf 15906676941) (lf 15906676941)) (lf 3375473)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 85766739230748) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 112155958018120) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407076245678) (lf 127556905418760) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046286980775231620) (lf 981879282806915079) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 100059450884136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416017) (lf 137998775795720) (lf 5436416017) (lf 5436416017)) (node (lf 1121531562716496056) (lf 1044919786011836438) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 47832447049751) (lf 119853881704459) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512784544503578662) (lf 918828887755554860) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690001999) (lf 1130514567479771162) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244315) (lf 855785095276511268) (lf 3244315) (lf 3244315))) (node (node (lf 10805829787) (lf 13690830906) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 1008906378532044854) (lf 106115691323553) (lf 106115691323553)) (node (lf 1612353545167495266) (lf 1130517868430622782) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3162443) (lf 1071961177267748926) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 11543085067) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 8486367050803601473564) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132458688525) (lf 981896874993303628) (lf 51132458688525) (lf 51132458688525)) (node (lf 811059) (lf 7453205258689818394636) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 123151745187851) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 1116998268757737512) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 1130484879725854732) (lf 14698569875) (lf 14698569875)) (node (lf 210014640652382) (lf 7969732114849716273178) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 50031738707987) (lf 125354795368476) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651826838) (lf 1116987273641803820) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690018385) (lf 1130525562998865952) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309863) (lf 7969786164642314584102) (lf 3309863) (lf 3309863))) (node (node (lf 10625612834976808796176) (lf 704584) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033730115) (lf 8412634131997808754742) (lf 5033730115) (lf 5033730115)) (node (lf 16577781927) (lf 1130534362850115672) (lf 16577781927) (lf 16577781927)) (node (lf 3277145) (lf 8191291221909447508030) (lf 3277145) (lf 3277145)))) (node (node (node (lf 40134926016521) (lf 15436177510) (lf 40134926016521) (lf 40134926016521)) (node (lf 95669055742090) (lf 1026906483659030556) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724033677) (lf 119853881704534) (lf 114912724033677) (lf 114912724033677)) (node (lf 958517) (lf 1044931879968833548) (lf 958517) (lf 958517))) (node (node (lf 10805715085) (lf 5771837451) (lf 10805715085) (lf 10805715085)) (node (lf 35737416572945) (lf 126450951569448) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526963769417) (lf 1130491477332590612) (lf 66526963769417) (lf 66526963769417)) (node (lf 3416479) (lf 7674593220167616217120) (lf 3416479) (lf 3416479))) (node (node (lf 51129505521691) (lf 11543150636) (lf 51129505521691) (lf 51129505521691)) (node (lf 12684992669) (lf 1008911876090232884) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564909264) (lf 1130517866820010022) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309873) (lf 1044949473899970598) (lf 3309873) (lf 3309873))) (node (node (lf 1335331) (lf 868438) (lf 1335331) (lf 1335331)) (node (lf 11953832472922519257092) (lf 112155286896698) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13355929156955920744490) (lf 127553683800072) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3457381))) (node (node (node (lf 24740957921293) (lf 3489988615) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292621) (lf 94563771711528) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712335) (lf 1026943867457142880) (lf 1712335) (lf 1712335)) (node (lf 1693419988264583256) (lf 7674593213570546450452) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013707411) (lf 981896878281670732) (lf 12013707411) (lf 12013707411)) (node (lf 3557187603) (lf 864785690750566444) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066907) (lf 138001058545686) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 1044957170078826528) (lf 3162383) (lf 3162383))) (node (node (lf 720662262378037388) (lf 14630469684) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 864796144030826654) (lf 7114244148) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876069) (lf 1130514568956166192) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 1071957878195994672) (lf 3244351) (lf 3244351))) (node (node (lf 8338730055520019054755) (lf 85765396955164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 1026943867054456890) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 101166478606344) (lf 1957999) (lf 1957999)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 1026906483658752028) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416439491) (lf 119852807929928) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449976913) (lf 127557845057544) (lf 7449976913) (lf 7449976913))) (node (node (lf 385035) (lf 94567328989228) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 1008906378532012072) (lf 3288719399) (lf 3288719399)) (node (lf 123159329751244) (lf 137999849668616) (lf 123159329751244) (lf 123159329751244)) (node (lf 208914994790492) (lf 828753600967917590) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 84023517546408279781031942) (lf 123152416636939) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 918828889097732140) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376087583) (lf 138004279803930) (lf 6376087583) (lf 6376087583)) (node (lf 3473693) (lf 127555698196516) (lf 3473693) (lf 3473693))) (node (node (lf 10671579287) (lf 15301640250) (lf 10671579287) (lf 10671579287)) (node (lf 106115557105825) (lf 8043645207327418089526) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108608643239) (lf 138004280098878) (lf 128108608643239) (lf 128108608643239)) (node (lf 3293515) (lf 999906881764573252) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630814725) (lf 475143) (lf 4630814725) (lf 4630814725)) (node (lf 1333091880732508196) (lf 981870486714122268) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 51132727140365) (lf 8265123241897275113548) (lf 51132727140365) (lf 51132727140365)) (node (lf 2023651) (lf 1044925282898968588) (lf 2023651) (lf 2023651))) (node (node (lf 927837191354318986) (lf 7113965579) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12819226791) (lf 1008918473160097832) (lf 12819226791) (lf 12819226791)) (node (lf 14564237461) (lf 1130493675819008012) (lf 14564237461) (lf 14564237461)) (node (lf 17249018081) (lf 828755800259641370) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590957989897410068490) (lf 426024) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16644513974) (lf 981884780365135924) (lf 16644513974) (lf 16644513974)) (node (lf 12986944728738600517712) (lf 1130500274499485732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244331) (lf 909828290939273254) (lf 3244331) (lf 3244331))) (node (node (lf 106113677910173) (lf 868424) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624713411) (lf 100062672371766) (lf 13624713411) (lf 13624713411)) (node (lf 16644907238) (lf 138004683096174) (lf 16644907238) (lf 16644907238)) (node (lf 3440987) (lf 1044949475913236548) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205152082650513412) (lf 819740903416971292) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941055131685) (lf 8486484144393913319452) (lf 26941055131685) (lf 26941055131685)) (node (lf 936861435992506508) (lf 1117018059967332438) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147479) (lf 999900281742016524) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027071633) (lf 125351036928007) (lf 14027071633) (lf 14027071633)) (node (lf 91880723694654925561987088) (lf 94562832252972) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1794139) (lf 1130500273425743892) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 972878685319921696) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 11543429164) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592315) (lf 5771952180) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214162190496) (lf 1130534359494672422) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3473717) (lf 7674638261661448142890) (lf 3473717) (lf 3473717))) (node (node (lf 6644097059) (lf 126458467762266) (lf 6644097059) (lf 6644097059)) (node (lf 15369543875) (lf 1008918473160097850) (lf 15369543875) (lf 15369543875)) (node (lf 7315742797) (lf 101166075904008) (lf 7315742797) (lf 7315742797)) (lf 3457383))) (node (node (node (lf 81000834017446539126980612) (lf 100059182333963) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 1035922479140667432) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972619) (lf 137998776573974) (lf 14966972619) (lf 14966972619)) (node (lf 141303956300009) (lf 936849887495585812) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14161207443) (lf 119856096297046) (lf 14161207443) (lf 14161207443)) (node (lf 100067571941522) (lf 1008900880973905964) (lf 100067571941522) (lf 100067571941522)) (node (lf 1126021967331868826) (lf 1130517865746268182) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293455) (lf 7010510435711887654948) (lf 3293455) (lf 3293455))) (node (node (lf 846764701413179532) (lf 868404) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 105015575691422) (lf 119853881704500) (lf 105015575691422) (lf 105015575691422)) (node (lf 13134604257418382180388) (lf 138004279984176) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3375425) (lf 8191264192615101841456) (lf 3375425) (lf 3375425))) (node (node (lf 29140078370853) (lf 1008892084880736284) (lf 29140078370853) (lf 29140078370853)) (node (lf 1477229061658452036) (lf 918839882200711232) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 7449960495) (lf 972874282441244680) (lf 7449960495) (lf 7449960495)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p37303 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x431607580a921871bdc37c86fb0d8e1b2c36787250e2a1c2c0dc813b0a26046a860c29d00d20dfc1be831f0702357c0ee90bca17f068483d50998216282c6b78069015e02d414d82bf056a357c6c081dd04be09846a58cd10086023c0a8909906f20e041c98d39196a42f611d80d1215a014c0db87250e521b1c36786f70e5e1b8c054822100c201642ca848d006a36d48028da4a133282c6b7810b056a360412f8d4b04c2334415f8d5f03ba0a6c05c830b0642426468250bb80a6087c39786c70dbe033485686dd0006016284cc0430416009483d8d21031603ac65a86dd80a608ec08c821f0d7b1c343f687348497046402c8707101e1b7a085c6bd1b1e0e446c0810b04961b741068d4b046e357c84c831f06fd1af6085909906f9042e35e810aa133092c36e82bf056a357c6c08237041a352a085c69b1132225c0858a0b1ade02b40d481a50342066c6de8d051a4203ac84c9090a17310a420950b19a72426e1c98d8e94ef0e446c74a0b80e242c243ac44f08491af635286a10d3602b405980bb035206840cd8dbd1a4234e428d851509d2425c6d6842514162c840bd844f0ab9092e34d8a79049606a453b8dbc84972a045388875216235bc124824b0dba25942ee856510e221cc34d8a7902160d6484d837906fa0c2c15f82b51abe360410f87330d9e1bec35e80a9019a32d235ed093081e1af42e88825216f205c3f1509b9b1e0e045408a7110ea42c46b7824910e221cc34d8a7902160e4c1c88d391b0242740688db52142119c849840f213636f46d6852d093a109285ac0d905d142ce39b80a90daa1bfa851c69b214542c615d8256a15f40046de410ba15a34e40858d21031634148528d8e841b083400d8214a14b0c841c98378821742b469c8181013a026436e89650d3601bc0a5814f02ce05440b48019004a038c6748cd1006e01ec37686ef0d961b3c3a88705214a083c6a58203021542968568d390302028c04c90a506fa0e041cb82df1b0142b60c0869b030606146908d05215701bc85140a181460284854c1dd043d42960c0869b016a02f485290a78a6236f2837d06f1a09429634d8193031e341469090a381f6053a850c2df01521d3c84fc80f0ded427634d80d505be1d3c36386f7015211a4848509b8d36034416f874f0eaa1b1c36886f70e5602a48498dbd0a5a14cc0dd8151212e052c69050999a4234e484b909300ce1a9434d84e9165a2bf41248a0d027605ec0bc87150e32010404986cb0da210a437c879d082602a41db80d31b4a115c6da509782a2054c0aa8ce919a24256020808ea1271a6c2379091a07236b2847d08b1a9529de28d8a76a11b02b4057837ea11707941175089847624f2841c37b1abd1b766df90830dba1a3c6c75087857e42160f282308feb189436dc6db0fe9420e4b586dd099e0d64836508187660df2836c65b0d722c9e7ee86768dbb36fc8368b270dba2cda593c5bb12ba36dc5938db507ee369483fc3bd07e12c9e3518645200a0fc42c88b15803a00a410546dd8d3641b459783590bb62c5431187ef0dba208435e851b164d2c5658a8db707fa32d283ec8210dba204e409869ea0f71a6c83cc06f029d41b61ac906ca0ef120c2985075826634827efc65b1fbd41ce1de86a1200a0fbc2418556a0db196c8365071863e363a837c3211b1d0dee11d8cb486f30dec05c8378a0db1ae441086dd1002324433c506b81760df2834c4d7092a40fa827d04f0ed107c60f781f10ca1411e1aa9046a0cf197433b50658cb61aea826d04d0ed1418e4019061902e1d6a36cc8050db21e0c1c346698cd2133282fc4af0985414e34f854120a6205282ec6710d820cec34a505b83d200aa82cc6dd0efd415e33386ba8ec7208c3b15055817a14ba829c8170f914146410904f90461d623aec30503d71a7c0f5875c8f77208c3dd504d90462002825c1c90abd1ece41187b2a093201c3ae5047838a020c0bd50458bde0f8422e504389b61afc34850418d6e188c41088230fdd40fe33b84a98a7e201440387ca893f127c05884a8a02f120c80b503d81ee044281dc3c5201140e6039847d078a109a34cc6bf0d3140de0888025042140d6397880f0e9d40ce05680b10a5140c61a986aca05f02c405d81cea05b1fb4386502b88fa40a61f790278b3a16943285025816e00aa811c5e3204319542bf901f8d3e1f540f5c807103107a60f481eb0ca1407623e83eca03701cc658847f084d406624380bea02f067429450158cde1a5a0eac4df2002401a0e8c1d5015a0742809c54d202311e4253500f81ba0e84176500d901e1eaa805c2b70c354026039847d084115562aa86ac8a97152c3565007995613a46584fff80e60efc7ff500588ee14ae1de83ee8a4f14ac05d8526a00711dc2535001833a153423c852c9fff112c23a84209ffb11dc1f64ffb8d3e0e1c40a88170f013fe62f986471fef0d5c3564ff58c8e3fce1aa86ac9fe3141c20685df1fdf13b434f87bb1fdb208c4094feb8ca619e42bd8fe990061f4e40b87d29fcf1a7c3a587f710353f963238fe38be61ab27f0c50509dd3f7e33c86b91fbb20047edc82310413f6608181489faf194c26b867c8cf7194c330867a9fab12c4259802a8bff17f42ff80a89fa7179c16a86289fa3141428984ad09d92ef67e88ba909ae2ef27e8c4d309aa2eb233bc6530ced) (ReplayFast.packedGroup 6 0x16484fc0a9213e1b7a53fc10b057e01b485d812f0da2076c0cd81a1034a06a40c080bb0d4a1a8c148825f0dae29fa86accf71b16014423980a894ff01b434d862119ee361c02890ad10ea361236bc31f045d1b4615f822f063e358a097c6a50d460afc03690bb0522042c34d801b004a00a485f86d7210202b405d81810352066c049808f084e10a40a8812f034a1b42097c025217e075c35286a3057e42ec1488069055229fc028812f21b234446bd8d7701d611cc27485cd082e435409d50e78fda1c6286cc23d04be32ac856c2a900d21a6c23885cd165a093c39e86cb0df202a40688d0709d234da097cd3f1a12348c6a48d4501d603440975081857e0dfc18f8d41155735c411e8ca494ff1a9435182bf21760a4444b837f063e0cb467b4897804a42fc014869b017606a40d2842719ea33bc6758cfb1a02097c2e684e916591b463688cf28daf1a9435182bf00da42ec148810b0dae0c7c1158897155629fc6b14ad78d4a1a8405680d721012aae3008ad694ff091c3058aaa912f2a043058a7e8daf009485f802900361a9435182bf00da42ec14882170d360d641bc908d06fe0e04049808f017606040d481a5033610a40a884270dae33d46798ced1a0233bc6758cfb054601a4068847309d2097c44b90a08daf1a94351829100a21b443b285cd0dae2a823b2c2a900d235dc6a28d311b52097c068847321411b5e34d85cd15022ab456682f90cce0c5c3b286d70ed60d342748d4904be35ea368cd271ac2343c6b58d6701a20a8c03380eb025f11cc27486d082171a94351810b21b201b40978085057e42b414890bb83da096a856c08520e2363a84dc1db00d2115c2278da51b5a00fc1db8014a1070e040db507187220c7c1bc4085825e352c6af8085047232d2042c12f1a96357c0ec80530216097435286a3010a02640518181215a34e486b8d8105220aec1bf837d206b0c2c1c090e294ef40d416f4085825e352c6af81d900a643640368085021641c46c082b504ee35bc03482a5210629dc1bf830b043e1ccc3ff86fb017e119c0544a778216436413b8d6f054a01a402981a91b7a424c05486fb0d9e1ccc854830b14ed420e8388d8121ae34e40658cb494ef29dc1bc5071825e352c6af81d921b201b4085825d0d4a1a8c16282910576096c01290bf1a42019c838837b01a234e436e8d8ea0e30aec86c806d010a119c84980bf035236f21bdc29f00a602a485086fb07021b3c1bc87330616087a097d0d90216097413d82831ade3604034829d025e06040d481a5033636f46828d392126014406880a90df61b3c39990711abe0dec85090a920df0e041858378825f436408582831b0209ec6b7829d00d2097435286a1213605448668d21210604bc15f837f06fa0c7c196838107663414028818b196a0334857412fa13605440428d8f025e34e41c981cc825f436408582831b0232d4066827b1ade357c0ee80532106426c0a890cd1a42010c042806d01220a74034825d215a41bc1bc838105be42743a78db50d8e115c22786c50e7636946d6824d006a0edc0978014a15f1a6c84e90a11b6a424c8575083a1b2042c1418d81210641c615f81e520e208ba858c18b0231426e84d830b21b2042c1418d81196a033402790bb1a7209ec6b7829d010a42c41be81cd057e05c46af8ce9047642a4018872f0d8e1b7c02c50b1a17642c2860c1692199426e85d8d3921360de285dccb521b2042c13d8d6f21820afc6af81dd0506360414e806920de0de41c090bca0df436408582831b0208ec13d8d6f03ba0a7418590bb20dd438e16f9035043d43060d690d902160a0c6c0827b1ade1a94350837d0766430465a50d9a1b202cc87350d999a2042c87090d71a72031415a806521c635bc86c90e7035206940d08dbd1a0a34840aa80eb00a2424c85690c301520a946af822f0616046438387090d8e1b2c39287150372145409d50e78216438415a90e6a1b3042c87082b521b2439e53b837ca1b3334408590e121ae34e401290bf1a4205548718d6f0d4a1a8c14b81e51abe0a940298029018a42b4032869b017606a40d284271b7a34146d6909301d613a486c50e590221c52871ccd10216438486b8d39018a42b415a806504ba1a6c13a825b1a9600940148039217e34840aa807b0dd61b1c38990e306fa02ec0d481a5084e36f46828dad01d613a409d50e3821629dc870c6a50d460a5414c807105764372042c10b0d4a1a8c05580ad015e0df41718085052a437e14c90dd83ce096a042c10b015a02bc1be82e31b020e0484680b10156097435286a10d36021406d80d7084a36d469c83b3196a36b4856831f009e01ac6af829f0476427286dc69b2071436609d80a90e2a1e7640886f88da304ec38a87190d961b4437c879d0152002c20950d783360ad41cb837c8217042c6c750d58e321fb43ce50d38e4a06e2861c0eb00a2430a868c37d017e0e0423381b7219f02a484f8724a19b1a6c865c06f0295425e84b815500da3342864c6a50d420de484cc37f056a0eca085d0990dba042c6c0839106fa431e05682e48dbb066c1c9837c8217282c6b7810b04be352c1308cd1008601b414e90990d3634e48568cb52182054404780ad211a052c1858321063e34846828d5f01d6077436e50c1809e0344856829d00d243040d481a5034236f46828d212126)) (q (ReplayFast.packedGroup 6 0x9400c802701c603d439f820f203632543ff858719561b3465483b7007a0052892d12519d6060c67651218302349c0c181851a1e1b5c6794cbf8bf6042a0eac2c503a92b5e08c80eb01ca3352308c0530dfa1cd40548611044d1b2e12780a90f3a1cf2363d149197e330a0eac1d50216356436386cb08e24482365c10b1ab2075436380d100a60a8c56b8ca100d202a444b86f90d961cf415182d303ba01a412785cd22412b5e03882bb04ae096c12e90e104f600940eb914b217e0dec0338c988d8f08ec41986c70c1e254a367c69b2072359a363c23b01a2014c15180a90dee1bec36386cf0dbe1ccc02c8953000a182c110489780a60a8c05486fb0d9e1ccc44b41d59ab2042c34d81d52256326c11d8ad7228b40e46984ad780a60a8c035847101521bec367873315ae349c875c0710576095c12d825d03ae0dea56bc0530546225e300910483ab4514151869b03361b741c980af016a02f415d8379039a0c2c0a89155112e438404690c1084a43ac8a780cd15ae328464c81d50b9a303c16b8acca29f42048a750eba102345c67d8cab01d6033487551558d3611b4238847321b6369c8008da8912f1a6c81c839306f20c2c36e82bb00a60a8c44b8cab1ace033411d8069015243cc85451278ffe1cca44bc15107260de418586dd057602f40cd914500a60a8c03591552182225c2e69127229f453c11d8c97193203ac87551278d36033456b8c9903aa2b341688b2ca1d7014c34d80a9229e1be411d86cb193214c438a90070275225e6798897224e43aa8aac06b00a60a8c8a880a90df21bec36586cf0e7a1c2c399915519e6225c8a9515580d6014c15181dd2152173411d824f04c2324a8a9c11919e5454606680c71925453e840805301521bec3678733215233cc44b90eb1acd45362fd8a80a29708dc11d8c9ca29309ac1308d3ca28f188469a5145834a0c8409451438e5244fe3ff86e2a2431a6c81c8caaa14b014c11d91209ab3042c151812f227e43fc6ac81a5064242941bc837f070202d405e82bb1a9a048c36b8d0b1a4a060c89d86a50d36009c079842719b605e46aa81530b9a21a453080a909d21bdc6ad86c70a5a1c9429981ba9ab304bc87f913f02161a6c6788d59030a064c6928d5b2002450287fc06300ce01a46858d4d034243fa89fc0cd193d35660978cf1225e0144085913b05461a6c05486f70df61b1c36787250e1644fc692819b0dba0e4c05780bd06f20c2c89b853103a6356c2658d590aa645063108d56a27f44bc028869b0232046c1858379070206f429985270a32356a89ec5cd1aa944ee34d8471227340e46aa513780a202a487a811ea25f038c075912ea26b035405451338606413c1a6513190461da2897d0bf1a1544b605d837ea25703440668c9aa253195c18190630cf143ae035869b21d6343c05486f90d961c5409d84e90a6235aa893ca0b019a3282892c1850316341a891c4cb18ad32fe12f8cbea24300c402c511f8c9218f40cd86dd066a0dfa88ec8110dd9446e18590a89fdb18ec34f8fed0ff541f683e86baa2333f6c3e841d583aa326a88bc0db222b010c04750f3a1e61cca889c1c9076544462419100a21f060c0aa910d815201f4885c6f7101e1baa5fec5fb17f921d623a8874a2131bec054510783ae096a882c1dd044121d6036869b10e9440e35286a10c9218f419a83b306f1440634d8530a1ff41ec15d90fd804a096a87dc2bb04b5428e8608d288ecb1a6c23890391aed1b5e03790a2801301a413080c7001104be09790e11416042c36b87651ac543563858118912f038c07590bf1a1d1d96085812f0dae0afc35286a100d21d9444b83b306f20df4185832d030206a40d090d4a1b340e468b50ad81d643c244bc765021604bc36b90e1057e066c44b8cc69ae301640018118912f098444b8d71017e18846c6c4771b0d35c606f86211b0d225e039889f0b9a36123a8c8110ea11d96085812f1ae21b5e8708a0b057e1a9434d831f0dba0de41bf822f070202cc05d81810352068401481d703ca05ec21386d70eca34a46888cc51a7e35846bd8d7702aa13a41328a0c8ecb014444b8765215a097c1308cbe8ecb01446a290d90ec9225e352817b0d36330c69e8d0f1a4e359c6b5826b02aa13a450646d7834a02cc505889719e504be15f812f03ca1b5c6c650f9a1ea02a2878d0f1015143de3ff870a956b17ec55a50f58e1643ce3ff86faa1ab33dc65280510546033468990d501d643c637e902d0231363615f812f03ca08c42d48d8ca1df188465646d58daa1d5a39dc73b1a3a064c675473b8316063c680400985461a6c16f90a10e9e002402886c719e61cec81c824f21db173467d508180ce01a46874ad781aa03346564a7f8086082a097c2bf00da42ec08586a50d4204bc1be837f07020c7c1968ad7076602fc860908114fe358c67b8d711a260aa40c5806708ce014485080cd194943ae687818b19e529fe6b88a7f1a8133660368171212929fe12f8d628da3203c383412f825e1a9435182bf00da42ec148810b015a06040d481a50342066c36880690552336453f822f063e2aaa66ccd3f19de34246918d4901a211cc862806d02a2054c047804119b129fe08582bf00da42ec09786d1055201a40cd81a50352060453f8d2919ea35ec23990eb1945431602890c4a1d7014401980cb21d3) (q (ReplayFast.packedGroup 6 0xd343b488231002318c4f985a90d25318e32b8b4497db254c8db89b117da0e1c11e91bd12fd2fb64d087810f12205c3c5876b105a0d34319918d0d752dde05682ec8eb71dfc4a986a50d424664688875b193208ec6898d0b063e34541d791b68eb73264689875b1a3e32048ea868f234a2fb463191d916ed46968ea869b13c2146c68e819d0a9246928ead1991a22254c11e8d091a3e1d6c66a80470476342c0f282110b0e191c2605199993246648bb91990eb632043bf86490c7a4754199833b134227cc4bf91d985ea0c143b0878b101a2d128eac75b19aa03cc8ea91d7817204928ead1990eb63354079877f12a61a94324863d23aa0cc468583a104723424023811102f603648d851d58efe0c9468951d381ba0bb28dcc7b10efa1bd28ccd1b9056a46641be51d188ee473e1de83eca39b1d0c8e5c7c70de5472668491c781b20a0c17251c585660bb28e1c7ed0e82093a8e0c06d01b20a0c88a51bfa1ae34428ddd1890f051d6e4bf91bb0eb646f64d089b106be02828ddc75b12a6344c64c823d047234446859071237334548dbc9a106be26c23adc75b19312b5e0f682b904b51d6e3bf8d130676041c64089a110b225fc4f9875b102e200c5a2475b85ea013c640877f0616254c3ad876b06060d341a881fb03fe08e41b5836d049e342c39f83250ffe33ac3858ad6a36b14cc29351b38e8600543e386d2a32f1b5c8cb51b185060ba28d7c2b3045d46b633c91ab8d3e200c40b8814a3530f842c851a78ebe1ce63fb8738a34b1a6c241852ca19f433c0dd477f93421dfc1b48990a34703cc09351a18d4a1a841d7855d233b0adc43851978176068c68086b522671864682477f8efe2682864c39106f11dfe3bf8990968b196c33c477f8efe0be45a281f921920de4645913316b543265a291971b064324689919b8336435c85f90c1004a0064870820aa19343240d08d12a32f2d144a986450c7a465c1c8919b06fe0afc161918f043a467485f80250032084419f89ef233f16ec2dc519d9a2208ec64c519ba32e06848ccc1a9231a34728cbcb4512a634548cb8d73074246648c8c06f0d36053c8c8814aa333068c8c68d9ca3231a94012801901ea4644105519780de1a9434d86a10d460b141d78197029e4304012801904160a54653825b04760ae46a95191850605fa8c7cd591a9d318641287bd902e1ef25a2c66705f2254c8c88b450cae0d343b4876d0ee6208c403878b0eb21d9c4168303062e080c10e8c61231e1aea630d0570c8a1a8c8cb91950d3631c428d8c60a32f1a6c636851b18b946562dd858ca32717dc2dc4b4596fe415c5a2882496ff1a6c5bf851b16ed464633386530cf2200c5a2c8170ed6455a3bfc953168a0be43bf518f8d3631cc28d8c62a31b1a6c4f0851b13ad2d164a98b4505ea1dfe1a6876910461dfc8c5c2d9070d46264038804a30f1bfc05451859a2a1b5c67c5183a1ae43828c0ccf722ff1b5c689517d8cae0bd4182517584b635928b9c38122ea45ca8bdcb0306be2c228bcd17517a945de1c88d12a2eb0da41af8ba4a0b30e1c82c8768a2e70d8c5cd517183920eba8b7c2530e7e1ffc399910522db1654309516b8cca146435d516985ea0c0a8b3cd9308e236828b1c06f22c545960d0837ea2c7096412b8025017241ea8b0c243074243043638cc504ca34fa8afc19721811b5e0cf86d6a2b701bc34d915aa2bb01bc34d802f00623324670915b81ea05b40a6515785f20da41a64cd981ae33628a6c2c310e311ec30c482190462084832409d90e2042c04e914ca00f343c2e68d16813b0b14438812f013a401a438c09d22ae21c4803cd5104763292642d007193129c6249840d1b4d21c65058c850c7a1924161837f013a455c19a86d7210208541be83810d3629c453c88710c32119c240847b090e147c85080d51b62369c2748d1a8a3f04d428f8d1ca2af0b0c2da8614a113121c30c4c858586027416280bb034a066c30e85b522050dee23d80be842b0a7414f8d4c813b0b1404e8d590bee0d64844915706f6456c18f8c85193e08f469d8d5d008e08528adc09d058a35648acc2c3229e0dfa495c46f22710dee16186dd0d4a05e48ac831f211a0dfc11780b30036023c1bd892aa2b31a940bc8d251a16336c0a9892a86430694190837ea2af0b146ac82c3034242fc1bf802500320c7c64f820b212b08f469d5089813a0b146ac90890d3629e416186dd0d4202ec23d848706fe157418f8a7b0a2a356a844c09d058a356465fc2c30c3132de07a90be90e702b4059909486f70dec4398cb702a632ea439c15f02aa33521bdccd71a0e056465e40a18cae32fa04ec0a1013a0b0c36e8a0b0d4a44ac4398019217e4204844837b0476452c64d8043008e05ec6498c9502be24aa439ca0b10e642fc840809d05861b7489580a10bee0d64844837b0476452c63d8cb3042b191c7ef896b0d1e08548aac587098142268448ca086f70b0c0ee8a7706f521ce04e82c310e6453e05d861890e7009404e82c30dba44ac050829f00a60df41c0820b229621cc8508a7788ce1862050c09d05861b7414f8a0b03020264890837f06fa0c2c1908381224a41ec01280190416452c53b80a0a29334c40c28cfa997f0bd4899409d83aa02740c0829f00a6282c34d8cbf165a2a04581823b229604d428f8ca1196632640ee907b049e) (ReplayFast.packedGroup 6 0x422a6b8c30b1ae1423e18580b9211d35c605c82350b6a16a46df4d038dae068c68081a119f200346788d030d6a341404fc0bb0172168c30e400da32e065c006809f10b3032c8958d28813f003404f86d70342192431e8217067204b40a581970346060405d80b9009e216411d82391ae635ec6948d3f23fe1fb4386872b243648749054859813e060490982ab04951af605c80b32152087c8838d268497013c3b487c70e6e087c00780050495003604f81a3030202e4059804f10b2484c15586bd001a1da43e387372152087c8838d6a8ed3013c373870f1ae11af642c92130556027c0cb81810172013c06580c3197a456c8f28cd71a4e039485486bd0231003642c92130556027c0c080bb0172013c3b487ed0dfa1cd410f8225001a1654054861d243f11cc849476990b2484c04f921f24361da2879d0f304491da60cb80bb01721da290fc859013e1b5c0d086490c7a085c19c869b1539484e04f81a1032e068c0c080b3009e1a6c8ae8d2d1b3a032c02c86df0dc6203c3ff87070e52046408e80e30a32484a90ec69b06be2e5290dc72b0e1a0604059804f0d36046408e80e30a26484e0a681510371216605c80ad05da065c11c9215034602ec05c83812426216490d8d490c321ad46a5521b834609d46b58275017602e430c92198d6a35ba90bcd2704ea348a90ac0ad0172032c0618d23236232f242cc09f025a052c0cb81a3030202ec05c804f23fe1fb4386872b10b2482e0c080b3009e1a6c9055213813e04b40a58197034606840c080bb017202cc027869b1a5a350c06582751aca47fc3f6870d0e56482e08c81b701c6482a04fc12d0296068405d80b90d36465c188809f047608e46b98d4304ea359430c8da124231734907d0391b25465e36b81a119f202e48cb520da3ca32e2904c69b08de40e467d409f832e068405c80b3009e1a6c188915d1a5a032c02c86df0dc2203c40886f70dda482404f829f054a35cc6b2916323ca096c12e8cc9004a01ec905c151029948260d081971a5a032c0d18d9d0302013c34d90391b2601ac23780a8a40f11bc902d0db1b25480e6b9831119e9420e0c080ad01721a9435182971a46420c17251ff854a077403486fd0e6a02a411385950c1a18748ff52018182032c0618d0719760e8414182eea3ff424c6de5165856a459287bc0eb031601a41a383110272469487b8716a1bb45cc5ea479d802a02a43ce86c88e871f1c3a14d3f9a7e358403890dca3fb07748fe8371068e1ad48f08d20a3fb1ddc3bd87ff0f8e1ccc37f822701521654239900b212547ce8f98d2084eb079c13a51fb856218628fcc4271a8947de05e84a6a3eb069c09251f3868e35ba8f8c4271aed47be07991ea8f1f1ffc3c751ed83ce0a528f5c199024947a614d80d923ca35341538d5323cf0e4417651e580da09dc12b51e388ce44ec6af91e1856e18628efd10b0151477637c80a8a01b02a424c900d0ded457e06580c31a4a457c66051db81ce039468586d719e147666b083471ae547560388ad6a38b05440aa91c1198d09d6038827504b1470e18f83aea37b013c061807b00b646de89f86eea34b03ac08c51a1868e09328ccc505095a144c27751918342458615a837c97db18646c04aab81722dda3b5c0690499052e3bf875b0ed62aac0a54b8b968a2dfe11f873910112aae36b806f0d4a192431e86a3032e43048c18aab06652d163298b4496b741ec07a817e8ed72d6c3b58d410ed62d6c0a5875b032e458c69e897f12d245848de4b5b8eb61dfc584820b0dae192431e802503ca42fc19c4b37859e0e2a584c06f0d4a1a6c00c8047008605340a7819702fd2aae19c8ad7052a03741d091c48ed71dac0a5480586be0e1a3b5c9530ed6194c5a28805100e1e0c11e81f90eb61b5c037877f035a065c555907b218200945bf9163161207fc1c58b5b22c20e846b04b098eb601bc0fc8197218241ec0128b7f12d11dae4a9823d03f21d6c36b806f0efe052c0d6819720f643040128aab0ed607fc5bf8b03166e2fb419d8b0896ff1a943518299052e2d36158825a8ed71dfc5c58b4d16fe0cec5ad838b06be1e043c488170f161dac416834d20b318cc35d4aab8c9218f419990d715552fb61af82f501420d3411e905890b334dc3b4c6b503f7186469c414b8eb6052c0d181a1030202ec3bf8bed0ed20cec1c086d70d3627844bf89f303f621648c28d010a2a1ad44f391a11a0921664d0865710b203948ec485981961a6c4f088591342013c3ad806f0efe0c2c32381190e0e1c3440787ed0e4a1bf464081bd02a214540a68d9d004e03d41b5842719ce02a46d4815f080e11a466784c7139642ee22b8db083f71a6c4f08d2d1a6e145435a89e7234234e20a5c77f17da1da419d8381009e1d6c037830b0d36052c83d815101c603d44d0897f13e60bd40fd8c8119ae464485d8118a323064c0c89065069a20948c6c8170ed542ee01887038e0e203c38181089903013c0658185036e0464631d0f70e5107ee5f687690eb625fc42c89a10dae254c35286a119da032c0fd8cf5075e08f41ac80a083f71d6c36b8ced00de1a6c0a581510efe0e044a986490c7a0e448c88339230a33bc159818706d607ec0ff90bb036e33cc8e1872a8ed32fb435286a10766192431e875b0dae1dfc19982b5066a42fc012823106b21a844d0897f05ea)))) (q (q (ReplayFast.packedGroup 6 0x32c05d804f00b61b1636f880f0d8a471e00a91b5876a0fb28afd0d5001a34540758067035a044c0d580cb017602cc027869b22ea016c36f880f0d8a00541da84270a4e364c299915ea2eb02b4059802d005e00d466490f71b21457e0068d1500ce032c0c0804f00b61b7c371880f0ffe1b14394801503720edc8af8d90a1f302e405981d703ba45d286ac1ad022600340d5869b21f2365c86a8d9107f636642a28526a2bf02b4059815302aa3384664804121ef115c04850d58176473a42cc00d06160de418881ad022606ac065818101761a6c0a890d503721ca43ff86e310b2149c87c8d970a8a36641fd90f6a1f302ec1fc90f7a39e364286ac1ad001a0c2c1bc811303561a6c8da48598d4a06b4006817b02a20c2c1bc83111a2a044c0d585110196013c02d8061006608ec42c92029a7b1a6c38a88110e4e2c268da81b885930e0408e830b06f20d8c6a9411d8702032c0068181015a02e4027811d0446342c03391a50e0e1c3440787ed0dd61b7c37e8d3d01520b2469d803300b208f46a78d5105ca47a412e8b0919810b2606580ad0166013c1648059005a00bc66091c1011e353c13d82148593003468580670702032c05680b90592353c8e082e519820974841c02f161134f64958d5b0352354c1c191e31a9d088e0068181015a02e4681822305da3442111c1811a06088c065804f00ce4694383870d101e1fb436f86fd0e6a2aac662835d005e08e402c4d03819608ec14f824a99af165430e4b0982aa01ea1b0cd6f04ea352a111c0cb030202b405c804f06c2019c8d287070e1a203c3f686df0dfa1cd4111823b04720bb41aec181017602e469f81dd054a02a411387650b2a18746c0411d870206b400686a502f604741b080670d4a06b4006817b009e06041b091a50e0e203c36f870d0fda1cd4111823904761c2c3ff871701d6054405c835d027604e427488591a7e35ec12181a923b1216605c91e5238e352469e81a921ee350a111c0cb030202ec05c804f0496016414f82a5055a00140198d3f044647942ca861d1add0d86065800d030202e41b0824b053e0a9468891e51a1d0d8600680b9047608e442c435d801a0604027869b06ba1fb438691a521b10d760d680cb0dca0d741b04859a39234421aec7350d4a06b4006817b0d3640e401980050172351442c823b06b921660658181017602e4027824b04460aac15685951b26187404243618d4a00340bd80b9009e016411d823921b635141aed1c71aed047600681510196044c0c0804f0d36342c03380eb234a1c3438587ed0ffe1bf438b8139027644e403381810c9218f42748d5b03520ce46a9917306ba103c054400d830202ec05c80b30d36192431e86d70342068c0cb800d1a060d8408e833922be354c6ad8d25244e48ac6a6916304b609740128029029a109c0a88d5500d621641c1921d1a9e486c8f287ed19821bc403d4859a44e457c0db8c810e56476c3f68cdb0de2456c03d8cc0823b02ec05c91d5246216d4912811c8b6b01a403586ce823b47541b08d03032e06840c0804f023a359469380cb10b202a437d85b50ffe000c86a4859a3aa02ec05c82af0c3235ba2dacd03032e475469380cb034235949188361030202b405c80b3009e1a6c37b86fb101e1ffc37587250e16046490580e307020e0c0a68d6102a20b9466b825d00f5047642c83611a0606840c0804f023a000c8ae8119054e43e208ec85906c2340c0d08181017202cc027869b023a053401280e302321c343f686fd01520a9c15482310b6a368242cc0c3210504760cb8b0910b20684584923902a248c41b08d03032e060402780a90dee1bec66b880f0ffe48d4392870b04c204749108d28a4730a9c14e8d729613054491881a1030202ec05c804f1612420c66b80a9054e0aa491bc6191b41335e1b08d03032e060402786f70df6203c3ff87250e16046408e80e519ae488628c81b899af32f48ad8cd6a10704b40a58197017602e406580cf1a6a32f443a92211a612c260a891d5025a052c0cb8181009e01d4061923504ba091413280a90dee203c392908303ca2c241055235818606840c080bb009e01ec37688110df202a415382a91b4248ce2da83f2a46347541b08d03032e068c0d08181015a02e4059804f0d36367469b8d6b019601a4153923101521bdc37d880f0ffe1bac392870b241604641c0838301c6000c0728d7b029a339c172815122b6097403d8ccea463068c34d922da45a48be81c8da8a45b02ec05c84711b7a36e62da861c86c30d840d1830b001a356c8ea8d6b025a052c05d80b901661a6c1178db90052027c2138dbd1ae317346d44361801a065c0d08181017602e4059804f0d3635c48af8d531a4a24ac913922b1a9a458c12d825d004a00a40f3814d084e34ec0a88d5500d60d8440886ed00f633048f28d4f07060a8411e90a086c31be439380a906c206da915c00d025a052c05d80b921b635542e692298c32357a913c02f006233048ad8cda92571a6c4954d71817602e46b8922588e618648495223855e35ba910c5cd03f5484e34d90391a8947fe8ea91071a7935c66b891d50616065c0d08181017602e4059804f0d3608bc0128029029a109c0a88d311b26359c0658069054e02a437b880f0e4a0d8c0db4d71a3aa0c2c096814b017235c42e69197846a16a46b651078172) (ReplayFast.packedGroup 6 0x341c0338181017602e469583911a5203340fd8d2908e643ac44b8d2687df02b405c823b1a56479c694430f8002044c00680b90c060e141878d15223e341a1c2c19d035234b2187c603070208640008113015a02e4187823b062a447c5c94315815a02e41768d72861f02e408980010c0635d41c08219017642f486490f901d6019c0c080bb009e1a6c1878d97019e11ac05486f90df620443ff86c90e2a1e6439982210b2a40e46c984e90276054418a83b507dd0c5605680b3009e0054209802d005e10a40488cc8861f368c18a830f21f203ac02786d304421cdc3e390db1b2611bc27483848da702ec36243859916019c0c0804f0dfe1b4c38d80a9027603340a89175070a00543c083b907761ff640b87fd0c75368e87c8181009e43dc6d1821ea1ef02ec05c90c9855a48da85ec2190002044c05d80b9223e0de418590bb055a07ea85dc04f03021af46d1c7370f8e1c3c8d24d759b3a447c69b4603870208640008113001a192431e835906220ce4301875305ca2f346634d5980ce0aac05c80b3009e0d1c0998d6b04b6095c8f281d704ba333c10f80c3005e01ec8e58736998f0d7c54b4bcd815a02e411d82ed1af50b9603383110556060405680b9009e06748d2870d0fda1cd43a086bd047608e4694921705ca07741a38b9f84ba09325c9c2ed1a511d5e3ff870b23491d4e68e819d1a0d180e18886028dc7154c2534603a43a0d7c245c51b17250d761b1921c843302e405d821924510b2634d8b9f06d22f3a111c51b179908660008d25033a356c05c8113223e047635a8d528003047416480010432088c18590c91aa1088e10c811d059200040d48d5b125644bc87f800d1a16032c0c080bb0172013c8d28c810e1a05543f68cc10dfa47940548d4d055248a210cc2c9023a00040d68113017602e46a791030c323562000c1a9019600340c080bb0166013c34d822306ba331c24587290e561ffc3f686cd0dc61ccc37e87550002016411d821b043234446bd806701d602a400a846f076a47c2000c0cb0302013c00086030476086c6bd80a908de1c1e86d8d768c0702ec05c804f0c0634fc15291050d8b16541f94603805e0014000802d0196060405d80b9009e0a7c3ab80a90442054430186192179122e1ae82230352032c0c0804f037a06dc0a8848b0e0e1c3440787ed0dbe1d3c37e87350d8a01640168001000a00bc01a87571af614ec3a94757830202ec05680b901660a7c16f80a904420974301808f0c3233423a9c0ad016633146ba90f71af11b160d480cb001a0604027823b043634446bd80670a7602a46bc8765229a3602245c181019606f41ae81a9001a013c245823b1a2235ec07585190235122e0c080cb036e05440de8cc706ba06a400680ad0166013c8af806701d60554362811b0ea61d5c28c87ff0f8e35ec6678d490dc61bfc14f80430122016403080a9006a122c85d8da2a2bf342468e85190236038c0728cd52187011c0884cc786ba032c0068181017202cc027823919b61b7c371880f0ffe1c1c3948753037a06dc3628d11053e0b7c12e825f04ae343a362c15103520604075815302aa046c28c8d7b199e339c14f82df04ba21ca1aec223061606a4065800d0176013c8648d131b16019c075835d1a8200cc0ec86c519b50d760068d1300ce032c0c0804f04ea47146b190c3054a02a423790db1b09088e00681811a060d746888d130722088a1aec1811a06032c027806701d6469464087070e1a05440aa880f0fda088c36f86fd0e6a336c1ae8391198d336e027823900660162663ccc723823502164c11d019600340c0804f0592336c681915f1a2a35cc07591a519021c1c0a88155101e435466486df00b647040198d42a2bf336c16481130c9218f419c811d001a02ec05c915f029618642fd8d20a2bf060406582ab049608e40d680bb0172013c352869b0d42019c07591a519021c3438587ed0ffe088c37e8777075e02a41b88619068e04cc1b085fd1789336e16481ad022600340d5811d0196060405c804f1a16354c07591a522be32043858cc102a2054c3ff8cdb0eee21cc8e48d4d054e34f61a38370859306b4089800d0356192431e8339023a032c02782c91a16354c8af8cc12362054469e8d530d4a1a841d7917923b617ec6af51db817602e430c51c984ba013c8f2827b1a9e34ec150823d00660b7c02c913f0ea546c68af8cc1001a342c08e80cb030202e405981b710b21cac1b283470fda35343aa825b04ae47940f3825d1a9e34ec11e82dea2bf00346858067023a032c0c080b9016605540db88590e560d1c3f68d4d0de2095c12e802f00f534f60338181017602e48f291c11a9a34ec153834703b621640a98cdb10e6097412686190e7a357c408913b23b9216607580671a7a04e2164c1ad001a032c0c080bb009e1a9435083111a2a43e403380eb059205440bd8859036e0ebc39487ff0d9a471c05680b9006646c46a142c9801a0c4468a806721f2032c0898181015a02cc02790d522be365c8e4802d005e00cc01a8cc91a86364404780912382097422992031b2608ec14f8469214104760658113001a060405680b3009e0e0408e830b06f20b241888d1500ce216486a90f922be365c8e4802d005e00cc01a8cc91a86364404891c108a6480c6c9823b053e11a484f8060a393003468a80eb00ce)) (q (ReplayFast.packedGroup 6 0xd1c57b46039a86360c19291068bff48e41508d64800302ec05c861900010c3e34d846f21b1055e2d08d7e80130d1c5f7400180020694004811382260ab41578d528227357c1558da08013055c0008199034a00240068181017202cc02781131abe348469c8da11b7a424c03380a90dee203c36f830f1ade096c0f38cdb1a950c3e0068d2100ce0604027909301521be4408873d0e2a02b434d834703ba093412e9097027a047627490908227055c00081a50012003434d81131ab6367468e811d1ad60d1c18783ef88e248ba187c11d1ad607740068d1d00ce0604027869b01521be4408873d04a608662e6922e823b003468e8067030202ec05c80b3009e1a6c12d802903ae079c2138d491b5208e423882188227055c00081a5061e044c1f7811d0172180c2ff823b047234fa301c1a50d6a43e22ffc4730302013c03381a503f61ad42ca80bb017202cc6b2825b091700a41fa43ef8002069400686b51a29044e1878473001a060403481131a1634440ee823b0c050c3e2398157001a1a6c187814b1a160fbc81c900687df00340c080bb017202cc027825b23ca09d401481d71976342403283158472086610c81fa861f11cc0ab80010332060405c80b3009e019c05486fb0ffe1ccc089830f1a4a349c90b825b0472009435e830b024d0c3e23981570302013c03380a902261bdc40786eb0002069435a8067017202cc6b2825723ca09748418cc885cb1ad46b2411388e6055c0c0804f00ce02a437c88110f321cf438a80010332069434d903900ce11cc0c0869b023e1ad46a990f91916364c27485cd17e6093c20b841906921abc089411f8d36047c69642218b9a2fca0abc00103320694004800d01721a6c06580cd0186033c6838d2d1a6e34e46948cbd1a6a479443a8d27023f34c41a385cd09d22fca000c009000200340c080b90166013c6758cf11a02019c08f920902ae33cc12d802903ce33bc11c91db1a0a0ab411081fb019a030c9068cf4844302ec10cc59507e907ee859822082af000405d80b92266000467882a500123404904811f001a33ac0338c7f030202e4027869b21b633ec27485cd17e61abc35a834919f2447c67680cb01521be440887150e7a1e6412784170832044e2f6801107720eec7f681570275002600081a719e2002411d8cf523b6003467581a919f208e4677827519e60d1c08f80670556067467680cb0302013c0898d050d36094c39e881120721be467d84710151044e0d3800123b617ec68240098002069c67881a919f2067467686490c7a0ce4004917306ba047c0068ceb00ce0aac0658181009e044c39b87c70dfe02a420790db19f5044e1558363043d002600081a719e2047c0068ceb00ce06a467c82ab033a33b406586490c7a0ce40c080bb0172013c34d8113044216540fd861d19ea341481c8cfb08e202a437b86f9101e2044375873d001233cc1a385cd04a507ee08f800d19d6019c67c81810d4a1a8416283af22f2476c682860d0c05047e05c80b303ae077412d8cf28227013c00081a7035233e40068ceb033a33b406580670c9218f419c8181017602e435286a10e6e1f1c37f8113075e45e42ff91328227069c000819d19da032c0068ceb00ce33c40d48cf90556060402787370f8e1bfc05487330ffe1cfc37980bb0172002467981dd068e094c3079132801300340d38ceb00ce067467680cb017202cc12b91e504ba420c65c4001830202e402786490c7a044c0008219061e00241ac82ab06220ce424586110da607ec061811f033a0b9435e8cbd0e6647943ff8d270eee34f208fc31106b2044c00681ab118e03ac18882ab017602e4059804f062a0d1c08f8225043e16540eb861d04b6486208fc1810d361cdc3e3870f023e146428d82c903862f020fdc31109161844075806705560d64089800d0302013c0fd81ab118e0fbc0ec821f0e6e1f1c37f870f0152148408f41fb83020c44155848b0c22019c05d80b9009e067435e87370f8e1bfc05481fb14431a6c2389144918f0d6400681ab1b1635ec1d082c91ab22e32369c00104320c3c00483110226192431e83590672122c308804f058a03348ed86d305ca231c6de42e58c220d6435286a1033a0ebc17248c780ce0aac4638d6b068e2a5a463c181017602e4059869b04b6095c014825d084e42842388da88da7013c1558311091603348ed861100ce00340c080b9016642ec18a86b5215e47cc12e82568c23003405d80b90ea61ad430c8d2089170c44155800d030202ec027823b0472122c68387531a26344468483a104ea480446391fd1a1d122e11c823b06220aac0c080bb0172013c033848b1a52485490b81dd068e0dc43bb87790ffe1fb43998611044e335c69c448b847208ec188819d07de2f346c583a11af50fbe05c8315068e34fc1f783a1059204cc28a8a2103822e821f7cd6304ea350218ac69b09162e52004c21900020fbc69680090476360c6b983a10629002600683ef1a2a00046968219022602e41c28d75061e368c6c18009001a1b4c68a4b938b9a3592369c69b2072364c2748aae8c070ab402780cd01521bec3ff87330c020882004c00d1a2a019c0c080ad017202cc02781bf0742480c066829f23b6368423990a104ba095c6b2800904be332488a8d4287df02e40898001070a35d410c800d223e341c1f790bd001a) (q (ReplayFast.packedGroup 6 0xa9e20382a7055236e46d04407a3aa35946dc860c86b7029c0d581a7001a00048ea9081030202ec05c804f0d3602a437c88110e2a1cf481c8db9061a0d6c09c800f01d6094c8768d0486b706ac053830d0dee203c39281a903021a6c1a38b091a590c3637d87ff0e161bdc4078725035200048ea8d6506b6349a053c30d23b6029c189c3131a71029e00091d50b8a029c098813302a2027c0069081017602b4027815302aa101c23890db19c6332c8e088731a8a097401981db049a1cfc3ff86cd238d101e0aa80a7026204cc66b909719a211a4207840704ba0a0c6da8be504a2352c84d873f0ffe1b322e2c6cf08e235ba186c1ab035200048ea8cdb061a0e163068b9e861b06ac0d38cdb02660544006800123aa42040c080ad0166013c34d80a90dee1be437d880f10221ffc36f87250e2a1cf43cc870b043240e41868d39070a34c420885cd082a0944214807904ba025465e430d826214240998151034e06a404f800d000247548408181009e1a6c0a98155152e28848d284ad0616149c29981bd15462ad42e285cb0b9a364c646830c956b003400091d52102013c1299173000a435402d4aa3861632446d08cd722e6173c2e3830c952f334c65c91c1152d0866006800123aa42040c0804f01521bec3ff870b017233cc8d2830b232d06ae006800123aa42040c0804f18fa33c410c81ab19b6042c15480a90dee1bec40787ff0e4a1c2c5518cdf1a022ad469b4cdf954600048ea8c7d001a08640d58cdb02160aa4678908103021a6c27490391a62431467d4aa3801a00048ea908119e206040278c7d043206ac66d810b055202a437c88110e7a1a6c0a8813319ce04cc0a8800d00024754840809f19e206040278c7d043206ac66d810b055202a437c88110e7a1a6c27490391a62054c0aa8ce319964704439825d1545336e00080bb017236e210cc00119e2475463e800d21020604027869b034a31fc1a382a70152337c37c88110e2a1cf48ed8139001e094c66d82191b7933c605d80b90d36186490f922c99bf054400091d518fa069463f82a7068e00348408181009e1a6c05486f910221cf48ed8cdf1b7a339e69b903902a605546d48ce7199e1734439825d04a1337e63f8cdb89d21ad466bc69b212131fe34d8d9d207213a46c94c7d8d9e13a46b54bed8b9a364a5e6c0eb19e52e7e6b282a91b412ad60db906f23492a8e006800123aa4204126825103b6352c2e692128d7b1af46b74a9799e632e4677887303b62e7a510c04f0235231e056877781720ba23abc00123aa00343a9c14b0e1f401c69044198b9a1062379c3451fd90d6e006800123aa343c0c0804f034e33cc8d2885906b606da306c2a724450c96185822e83c741c46c5411da27e1eba04fc001023a078c6b9812f013e35fa0f1c11d017602e4192876517d907860f181e10c0717b47f64411854e0d1c0088013027e10441294325801a00048ea9081023a35841538181009e02a46bf86fb0ffe1c2c006811d1a2200048ea8d61068e060402786a50d46027c6c083251a521ad46bd81a719ea03ac08c8859061605440a9815519be3314883829110e50c960ce82638d6a35ea08ec0bb01721864192800d000247548408181009e04bc2ff8603023a00048ea812f0bfe0c9400686a50d42183418982631a0e349c1d783470e1e2f52189c4710625098e0ce8325000204bc8ea85ff023a183400690810302013c05486f70dfa203c3f6874f0ef21ad43a98d6b068e0dc4185910704c63522306c00d000247548408181009e34e46b791f3033a36f484980a90dee1bf440787ed0e9e1de41b8908f04c708f412f82de823b00048ea812f0bfe0c9400690810302013c34d860d04c6348469c91f3033206746828dbd01d6424c05486f910221c5408e813e84c7013c0068001064a04bc8ea85ff0c1a098c379870f8b9a1a6c35a86d3033a4512369c69b245d0c4e34d8a2108e61b4a186c313061a3fb2131d0810eb6098c379cd27033a1af635a8d6a84c7060405680b30d360d1c35886b504c61af439e88110df202a451086d3833a48ba35ec251059e2ab2131c69b17e611c427184eb01521be440887150e7a1e6412982510026003c0f181e104ba0984131841502723fb42148151012a31f2306d1d521020604301c3851a5a34546458da11aca36740cc920719f202a407586f910221c5439e8799240a17342748419077204ec20b8013027e0eec28786af049e0d241318fec864b00048ea80bb017202cc352869b0d421a8c0d68619025e0ebc35e832507060b646d08d651b3e180c01481e5084e0a446c985cd1501180e00080b90b5208c2192c001017602e430c812f0d421a940d683af0d7a47542ff800d0d46180c3698d211ade183414881e50002475400691f31a42060405c804f045e363c185832506e234143ab87768da7003400091d52102060405d80b90166013c34d8607214208f4369822f23fe45e401481e50b9a47e2369c00d000247548408181009e181c05486fd0fda1de437b880f0e4a1a6c18583710bf61d6c6078133036d180e006800123aa42040c0804f1a2a368430380a90c06428235ec0bb0172186416a82d30d7a2ad46d046bd85a60b5455182d305aa02ec05c8619001a00048ea8ab523e5180e11e86fb1a86180c3ff910719f21c2c18591a48c231bdc054460d8706) (ReplayFast.packedGroup 6 0x36423245c588ea038405f43218216368209bd0db026d0c4e017807e826f13a404f921f031e019c6d681370626359c1908d93057e0ad409a85c4864313a404f8180862704dc04f84e91b5a0aec35a8d92826f027c2748dad243e063c0338001009e04dc6b382a90d6a364c1bf830b026a02a437d87ff0e161ccc1908312826b032c06681351a610c5605882ec826f027c2748dad243e063c0338603026e0c52301c0cd018635dc8f28cca8b8b35546bb851d8476225a189c2a90002355435a8d9306fe0df41858312862b013c0388ad704b6355401481d703ce0ab418a8d448627013c854823b1b0a0e446bb41818d6a36b209bc0b7013e13a46d6921f031e019c000804f15ae096c6aa802503ae079c1568d45015208e437d87ff0e66087c185812306fe0c4c1888d92813f1a6c81c8181013e019c0278da90a3a11ec2e2829b056e0b0416182bd1af6356c6ce8d6b019a077411d818d026e103c8b7413788f6013c09b45c590e214760c08da900ce013c6d880cf08d2029c05e829b056e0b0416182bd1af6356c6ce8d6b047607740c6813688130e446c54321865a46941894181814e13a40c780670d3640e40c041ab819a030c6624181857a0b0415b829b017a013c6b38d771aaa033411d81dd0c26165428e81fa826f45b40fd4135a1ae35da08fc6a50d4601c412b825b017e079c08f40a7890a186204fc135026604dc0c0809f03560b0c0538d9c8357340400080a71b3a0dfc1be830b0702320469b86dd1b15027e04f81ab058631fa0d5c1ab0641101e12f809c8643027c2748181026e04cc00083131b260b0c1bf837d06160e046408d310dba36120c0c1350302029c6ce82c30642362a053c067068e35ac0388ad7057a029c12d8d5b1b52075c0f382ab1a9208e420388711b61101e02780cf08d207ec186c595090a18720c0c09f18fe0b0c27481810357120430c41819b260b0c1908d84813f13a409a8067068e31f40388ad7057a096c0eb81e7014e21c404f411f81b60a62053c071057a096c014869b0902109a04fc04f1b4e35546a28485019e11ac15582390c3a16540fd400d857a1862000c0b90176003404f80c3019e000465d8d1b10ea18643ab4001817602e434d80a70336067486d81810c32000408f8d9d1b5236f41a38220823f00040c090db014e066c34d811f17e606ac35a8bec8357060434d811f017202ec04f80cf0c32029c0cc8d051b6a2f9c26585191b6e154c5f7411f800202e405d86190302436c053819b03321a6c1a38cf91b42364c2e6811f2246366208fc0a7033602ec04f80cf00020d1c08f8d96800302e405d80010c32029c0ce819b23aa101a0c0c0bb21b6029c0ce819b017231fc30c81ab04a2029c0ce80b90176000430c81ab23aa31f40cd8c7f068e17344d0411f815a1b8a053c09f019a032c0008d29014e41c469540a7813e032c0618cbd019e34d443a8d310002475469391db1a72173434d8d2d014e0d1c1db8bf31a5e102c22b8be4814f027c06580c3197a033c69a88751a6200048ea8d2723b634e42e680cd1a52026c00690811a5a047c1a38d37034e33b407580a71a4607941418a7e814f013c01981db2366094a04fc001017602e434d809f207236e43ab409f801a00048ea9081030202ec05c804f014e027c0cc819b033a0a9c67880a90df2204438a873d0f3236e4186813b08122f32186c69b2072101c10c8a2101d604fc1a38349191636746c985cd0832105c00983b90776143c3578603049d08666828da101d60d1c09f409f814e003400091d52102060405d80b9009e1a6c04f81a9034e0a9c8ed821920720c34204871510221be4054887322ce0d1c5f988590c1e34e2204c13b027a03ac1a38cf8861b02e405d800103520a9c00691d52102060402785c5061a02a210cd1db013e069c0d480a7001a00048ea90810302013c34d82190d7a40e4439916701d60d1c5f9813f0c1e1c5c69c8cd70ffe055423484090d9a1c2c66891a51b6a2f7484d908e8d7b08648ed80b90176000404f81a9054e069c053800d23aa42040c080ad009e1a6c05486f70df2203c40886df0e2a1cf43cc86bd20722884075813f068e34b46c990d50832001c02d4a2199f233ec20884188433476c05c80bb0002027c0d482a7034e47542e28218813f00048ea8a2123b602e405d82a702160aa404f90711ac528868ed8001013e33c4053800d23aa42040c0804f01522884838810b152e1a6c81c800d000247548408181009e02a437c88110f32029c55184191b092a8e05d91b4952f00048ea8d6294431be440887990e7a1c5484081810d36288409e813b0022101c1a38da1207210646c94a21830202b4059869b02a2101c35e8a211a5a40e40a981551b26338466485cd0082105c214809094431a6c1a38bf320721c0635a8d708d7b34e46d09097068e097409f800f0499101e35e8d6486b71c0405440a7801a00048ea9081030202ec05c804f0d36029c0cc819b033a31fc1538c7d19e20d1c05486f910221c5439e879923b640e40d5831306b603ac09c435b83c2094635a8da883c314241a385cd09d213ac208825104a6105464786b103c10c4e68084e919f506ae6de84e919ad029e0008181017602e434d81ab0352069c05382a706b6101c81c8db922ce0d1c4398859062521ce682847119f5101e8ea8db90b89))))) (q (q (q (ReplayFast.packedGroup 6 0xa9e8ea809b00021a6c29882218d3635ac6de9039068e08846d4400980ce013c1dc80f105660a9c05486f910221e648ea809b0d361b240048c8b1aca0c8481c83491b2500261dc80f10566475404d812d00021a6c00480dd017e236c35a91f28013144435a80088d930ee453f80f0877303c415991d500020ee41ac90d706fe41c465e830b065a121408586af80ce013c6b182a901521bec3ff870b234a33da217cc690a32315a1dcc3b9090610221dcc0f123aa12141c2809b00ce013c34d80a90df220443cc86c91916359419090390906364c6ce83498b9a350c5f9841707720eec1a486af085a10bc7f646c981e24754242838500ce013c054809b0d3633c435a86c9068e17ec5f946c9890635aa204c18d031e3672078c0f101361b2420491e102160ad4000837d07221a6c6c3903901c2361405f8071123217346b144098d9203c40009101056a0d642048ce78c320c82364c6c901e20ad4000837d07223632364c0f1090a042c000911108132e4c24490d70d42157436484089727000415a837d0722435c69546c981361a6c29d8ce684a343cc05440f18d3603c4128846723c20fbe81c916684a309440788d9700021a6c1f786c91b390fbe12880f11b2e03846458d530136019c000804f0d36063c1f791e102260c8405486f910221c5439e87992072364c38080bf056235940ee85cd08322fcc127841700220ee41dd83490d5e17b409d850f1fd91c0634d8071172624621f7c25101e20d8623b8d9681e3000434d80f108ce14c434d8361243e0fbc6de436188ce4782078c51f01e2478467c825101e24784089809b0d3640e41b08d59068e1c045f94d598002352635a8db11ad603846a44361831a019c02780a90df220443cc873d0e2a026c34d8db506c2335c070834703ba104420988db027a0934214807902a2097404a8cd081e3094424284771b621ad46da40ef827a04fc20985c70b9e1acc28780f101de3fb2697c8110f31094612880010d3634bc2984d4980e20ac405f4d4580e61092697c48304a3026c033804f0d3634bc66782511b3a063c81c8d9323c2044c19080a90df220443cc91b51a85333e34d846b08d248ba128cd2f23c2044c34d903900ce063402780a90df220443cc809b236a333c128818d00ce026c37c88110e2a0d1c09f80e30002049410c4ccf8df220443cc809b00ce333c1b04d2f8136019c027869b016e02f42338d2f1b3a322c0c79039090a364c089832101521bdc37c880f10221bac38a873d0f32350c003801100260ee41dd813f1a8a35941a485cd049e105c35785ed085a3fb26a2c1e104ae332412e843100fd350e20c84131aca10c40f08cc89a5f119c04d8067009e1a6c0c68485022602a437c88110f3240e46788d2f199e094620c8250999f1ad46d48d6b082607842188cce9a5f013c04d848508ce019c0c6811301521be4408871519f21bec3ff8733076a0044009813f07e216541b4822699e31be4408873d0e2a06340338cd706c210446784cf99ab61ad46af4cf18df220443cc8715031a119c05880b70136019c66b836108260d1c214842b086204f46d28cd102a201140484ce78bf631a2004c4890d42157404d869b1b7a34e41b0853b0011338e66481e11ac9337e23c80be99b732fc1904cd3815243d408d4cc58d36365c8008d2c997b04b40c191251a5a0cb41bf4c918d36400486b8d96991f1a6c646c073084d2ff63008bfc98ff0a8c1568d4e98fb0c445f6c5cd17352f9e15980be979b1a6c69490011af12e7e34d8b092002349c0f08cbc961333340f08d68956b35bc0f08cd095470fe424c460380e61a6c21383bf084a1a8c15985c50c0602fa54bc38317a929fe159861882af013c2ca81fb0476055a04fc18d00ce027a510c0b1017a0ba244bc48724651f8e3f1881710e7209435b485988f2121c6da475780024402397c0bd0a611b2623c85308137026c28fc0012221102e23c85450a590d8637d87ff0e6635bc0388ad71abe0d640898001009e0d84158823903b2096c10f802506160c440918d0484970c4412541e385420aac6a741378d360004098c4870a61027e0758311226d026e34d9039013e04dc6de80671b5204c406580cd018634dc6bd8ccf21ae36740f08d6b0b9a0d1c04d82b3201e362a04dc0cd1af6030c66781e11ad6026c6de8d5b03ba094c39f87ff0e66180404d804f220a015c5ed41e185624792098c09f026e36f46d48471026236740f08d6b0b9a102c6ad81e3025d102e04f81371b7a07846b58067025a10246bd823b112e147c556440980020ad4204837c83c3019c000804f00e22b5c15d8a0b1ab6096c1bf837d04ba0ab40eb81e706160e046a48239043e1cdc39787c7101e1bfc3a780a905be060c6bd90d71a6d04c604f81371b7a11c4033804f031a0abc05486f910221c5439e8799026247546b585cd068e0784129800f027104c604f81371b7a11c4033818d009e0abc05486f910221cf46ad81311ad617341a381dd04a504c609b8d5b013e36f42388067031a013c15780a9026235ec11d86211b62102c05780bd094610a423880a90df220443cc85fb0c02105400981fa8817000423b811e826301c437c88110d921bdc40786eb026e019c02782b123ca095c12d8ccf04ba075c017831300f6102c09880148dbb463c6a845c580e6171235ec3bf0c07) (ReplayFast.packedGroup 6 0x86634d85fb159904f600882c3005a04f44388cf71aad04f610a813d053a000400882c306fe0c2c0168067009e08ec85487370f8e1bfc054818f0772186209ec215005a0044161914d00020dfc185837d0702013c6b4807115ae282c12d8d5704ba075c11d829f21c5004610a802d0012026c0338001009e1a6c204821923aa17fc05486f910221c5439e879904c60d8409e8d97064240e46c987010b9a106420b8011002610a409d824f02a209741308cc901b6025209ec5ff0812019c34d834711b604fc09e8385001e039c0a8824d04ba098412f851f0d6a0d2228fcce919a2352c02386ae870b1a6c5f985fb1b690d86016821923aa026c6788d6d0b520fca131c02d0812019c0278215001208648ea85ff01521be4408873d0e2a0b0413183611b2e11ec30e85a31b3d0d86160802d0136019c34d834711b604fc09e800f01ce0544126825d04c2097c4388ce5199a351c91980470162023a131c2c123aa35a423d861d0b4635b210cc02d0812085404d8067009e1a6c1c2811301521be437d88110ffe1c543cc873304c608646cb8d53064240e411d8d93220a10642ca83b7200a364210cc09b02261a6c1a38bf321b6086489e8d5e843300b4204806701360d1c09f80e30002013c11d90a9220a0c2c30081230431098e016840900ce013c1c28113042a002404d80010d36098c6cb83611aa6359481c811f0476364c05783f301521be440887990b2a1b740fd4263870a098c6af851f0c25098e016840900ce013c1c28113042a026c11d8c7f04c61d3c05e86c498ff0e1404d8d6f0a3e339a3a7c07101521bdc407874f04a207ec18581d706ba096412e82de84c701c413182148d5f036c04746138d6a356a131c25b04c6095a1c2c02d081200240338485070a48e430986af18fe354a357c067009e02a437c88110e7a1c5424282150012026c34d834711b604fc09e800f02a2093412e826104be1b243574613805a10240338009070a48e42428c7f1aad0e162428385001a35921c2c385005a10242428215054200343678d4d00ce013c05486f910221e6424280090136186430980af02ae1b762518013217110260c68183198a1022357ccc1222e34ea1c2c215005a355c6b48d97055601c415e825b04ae0634131c1d704ba350a10ac02d0012026c000869b1af208541318d810e0e11dc1728d610b9a2782172c2bb023d098e10a8359005a00246bc85f708f6336a10ac0091922098a016c02d08da11a4667813719ad02161a38311172900b60048cbd005a04bc04286210429088611d86dc842b002465e802d025e021410a80670002013c6a782210152063c153d1111af50886000804f0df21bec40887ff0f321ccc1108d6100e20aec12d837f1a7e075c1858239043d088634d90391aee026c03385cd082e1244617402d99fe188465e802d23aa0e14033804f013633fc172818d01521be440887990e7a1c5437b880f0dbe04b4153402d8442000434d86af197a33fc1728cff0c4234ac0388cbd0226019c02780a90dee203c36f8cff0442335c6af823b005a01741fc91cf1b4900b6033804f01521be440887990e2a026c01680070006001401784130276350c668842902a2097404b4d2b997a044c6958cfe844333fc65e8d5923aa0e14172818d00ce013c05486f910221e6439e87150dee203c36f91d5197a026c096848304421ad41534d598906102465e8cff02260b9465e80bd016e34ac12d825703ae09746a186211abd350e033804f01521bec3ff8733013608ec850821f06160d72695c067009e02a437c88110f321cf438a86f7101e1b7c65e809b025a1884153ccd71ade47cc20882a70922104a67fc009197a098e6b98d8119fe1d5c1314cff8012120c1314cbd997a33e62428cbe997b32f467bc485246532f6000869b090a1abc64884850012019c65e8d53001a0a7c63f8d64997b019c0278c91054202a437c88110f321cf438a86f7101e1b7c242800901361a6c3098cbd068e0a9c09f8011001e12440ab8413227132f624286130c320af42d08d6c992300240338d73031a121400692331ac2353c0f18c7f83ba1b260ab86128c0735cc1318d8085cb188419042a78136019c027813f0006003c02e82d3049908560898c7f010903c610a82a51a9d002604d80010d3603c48ea82b30012119c15386190c060c8423882e501c202fc30789188c07487c04d80010693444411042e58c06369a153c46708da11a49198cd6801303c4159800100120a9c0c68cbd21ae324420442a7801203c415991d50136019c0968001009e1a9434d82a721ae0df41bf838106160cb41a4861902161b2415480a90df61ffc38582e501c2171405f806d123205ec2e688671a62055466546c9800235a46938cf301c203ac05f8c8100da0554661434980ce013c53f8c8b055202a437d87ff0e1611dc172c04f234a33fa153c00901e20acc8ea809b000233c430c8349054e1b2417243499b2e0c8407085c5069202fa364c69b0d910b961728d6e99e3120c2428c8b06c2339e35a82209917121423b8db494ff11dc6b446c9868e236c35a80bf01c236d21dcc48708f636c2004c0f10566000434d83b90012063465e90d70d5f14c42044009801203c400082b306fe0cb4185907106b20ee48ea86af19cd00261dc80f10002002491982a7222236721a4c7011b25)) (q (ReplayFast.packedGroup 6 0x9c012802d03561b5c306804f026e33ec6b38069044a02a4233921f0a6236a2112c04f0df61ffc3858225023104de006801123aa184c34d806f0002053c0718027004a00b40d586d70c1a013c03581370152119c2378471214d04de004814b23aa013c37d87ff0e1604dc2e69153044b0c2c1178215817a0fb209bcdbf0b520fc2008c00900021a6c09b9077002104de016800d022609440d586d7026e17143834137801a044c016825100de1b5c0d5869b0002053c01280e3026e192431e83390012052c1878243044a08542378471081e11a41318db4844b458c12e806b0d3601bc000814f01c643340a881ab0dae013c05486f70df6203c3ff86eb0dbe1c2c3018349044a489c03d8cc100b209ec84a422580d6013c05486fb0ffe1ccc37b880f0dd60974004814b047642842fc835d03f60894206800503b20c4403f8cef04f632e21a4c04f19ea0dec6a7430f8da61d5c1a44251801200046908d111a2e342c035847104a24444008425184760334004814b009e02a437b880f0dbe0c3c67583110bf20942187c0cd00120c3c07990a519a90c3e000812484970ee468241579aee35842e68d80826f02f412d851e801b12149198485084e1214000869b0a6200b4242800d00de000434d814f004e04dc1fa85a11ab904de0168485001a01bc36b800103561a6c0a78619057a009c0f1813704760c3c1fa8157049633ea0abc1dd00d2013c2ca8157220a11bc39b8d010f8e0c443b44137805a35dc035813707e90c3e1258cf2826f358409b81dd02ad00360f1800900021a6c68b8d0b0a6200240068d0f03ba01ac68880cd0022347418786c889c313942708fec8b8b355467d823b0495109e00480010d3614c400841ab8002032c06690a30355109634d806f0002053c07a8d6119ba42946a64419a47217fc6b0402d8012052c34d82e508320c849088419005a0ac46b2441985ca000434d86a308321b148ea82b3023e1714309848900e6109421386bd17cd1b1634d903905ca044c20c80010d361b1408f853105621a6c0378001029e038c36b80090296013c00883490da61b3c6aa8cfb03ba0c4408c870d0fda1cd42fc82268da71a6c0378001029e038c36b80090296013c03584710b9a3534679831102321c343f686fd0152032c0618d272182330a1a4c00900221a6c0378001029e038c36b804f1ade36f43018069243e1c343f686fd069202a2362c009029600040278d211a16345c309806b08e209d40f091111a1232ec00881d90472030c2fc81fa8693032c0618348823f1a9434d811e8c2700243a944198012052c34d84190c2647546458a7f0b9a40e423b8da68d5f33cc6408d268b8b00240a580011a3634842e290068c27002420c8613002202f405b82e500021a6c08986af0dae053c01280e304b640e428f847704311abe23b8d1a8c2702f405b80090296000434d847910b211fc68d8da7029e1734012825b1ad1106605e80b705ca0024000869b0906004430991d50c1a10640a78025046240e48ea8009029616a46b68dbf0b9a36aa309c009090600441728113019e02f405b80010d36106436b814f004a038c12d90390a3f119c004814b009e147c03480a90df61ffc38586030b9a35541bd8cfa8c07013c682837b1abd147e23380bd016e013c04d8d4d19e601ac18880a921ea454a20cc0cf08ce02f405b80090296013c34d8d212072401c68b827503c2095c0358d091976097405480330862442c03f44098322341467d83b98b9a33ca1bdc31102310d2669c90c119a1047e03790cd029e03d408f80be85cb0adc05342198012000406580c3019e34d466690c11a35047e06c80dd02fd00b600480010d3634546b2806f0059026e00480010d36345c6b3802da1fa053a008c191032a340436b8d1c8013000434d809b0012030406680cf002200b40d58d7900da21d409a811f021611dc1728d610b9a0d24566411f85860dea016c0110012032c5c940118432026c00480cd0186033c016811f0d360044664832110ea364c2e68acd043200b4190809b0012033406180cf023e332443a8d930b9a1a6c1a4c057185d08863fc878b0f120e2a008c0110433002406680cf005a032c10c8bcd0c05086600480c319c6002406180cb019e2e7c0168ab50002352404d8009019a030c067802d08ee047e34d8d791b2e36d4584834717e61734110402d805a11ec8f08009019a0004067811f002235ca016c009019e030c0668d791b2e2c24008c34701361a6c4cd400981360024008802d0692042c0978215227608ec10c4349805a00442338cbe826f35dc2378d7a805b0044004809b0d4a1a6c35081370692487c10a802d07720d1c5f9860f1b7a40041d78d3907df0e0c5e743b980220d2434d83ee869300441a48385858229da1a4c01108ce000434d8349240e0d862988d9c8693000488883610d36026c09b83470692356c11d8aa686c300441a4892b047604dc1a3809b0d362a9a1a4c00900220004383846f054d0b261ae82c8826f0044004809b000204dc90f8215005a098c23891110da5098e352869b0d420c846b78dbd00e22b5c8008d5f075e34e411d8383155d00b6008802d0d3636d42388221a072369a10ac7651b0104de008813d0d9e11bc09b8d6a827b119c006411f9af2358415e811e8023002404d8215002204f4085812f0442) (q (ReplayFast.packedGroup 6 0xaf412b825b03ce0a6405180d7090a02fa051c02d002201c415e825704b6079c12e813d03c6063403382530002327c64d912b2296014c1c190a08023476c00080111955021634d8bcf044636a2008c02d014606ac0048253068e1a6c800802d03c606340338001193e02146428cb100a60774237801110221be439887750152048c1648bcf06160b5c8544123868e0634033869b070234f4185812301c604fc38c87ed0e8209341688aa684a7000465141ab814611ec34d85310355089637e80a883571a84352802d075e04c6000869b1942328c64d8c85068e0fba051c02d0145044e23491348147078c0c680670002327c6568ca11946014c06a8469068e077405486f910221c5439e824d04ba098412f8c93193a01b402180a319b2035c64a808f01ce054409c40a3868e1a6c0988250805b03c40008ca7000232ac1298113005a1a94324863d03560ce4112819d014609d40f0817b00ce000434d8c9f192e32d464d8c9d1926014c1888471007205540628a2b221e103451240a38c9218f40d583390146094e8ed802c84a31a842ae80010d3632146588cad193614ec5f742498d362e6c5ca840d172109160008cb4844b00b405d91e1026908661a38bec814700040518ca0835700b405d91e1034e04d2016c02d01e3000464c402d805a03be0008ca6805b019c078802d00e20ac412b825d03c209d40c681ab000203bc65541ab81c211dc05f40ef800232d42388c9f00a603ba0a5c3450d623fb209bc0e119bd04d60008cb5023f1ad465840f1805a12148fd40ef8002327c6568c9d19260aac01c84310192029e8ef807e81470d1c0008c9f192e31f465a409b8d660d0c27040858c9218f419c80010d36327c64b8ca7190a0212016c00905ca00b404cc70f0eb500b6000869b194e32ac65a83470b9a2fcc8888c8480231e6439e871509d2000464f8ca718f607741a3841101de094a006c0011936034c656400999420006000800d0136002415f837d06fe0e04185832d005a004486b9125014611fc08f4011805a0024008800c805b00340048001057e0dfc18f837d23aa1a94350802d01320ecc86090e1014e02748cd86c6814f00240068099025e0004016806f057e43341be86a10d4a0dfc18f83b3038a02fc243832d013633d40c98d7a813300b4006800900020afc1bf832d06160df41c091d521ae047c07880a3090e042a016c00d0012000415f837f065a475404d873b112e184a004c69b20720034000869b013201bc0a7802521f61a6c04c806f0002053c00c80250dae00b400680090296029c085815701e24304870809d04161b1a078c09b0012052c89085cd2291029e00680010dae1a6c161837d06fe447c1c0830b0262028e34d806f0002053c07190cd02a21b5c04d80a31902064c69b40a399da06246804099805a026c04c80a3001a0024000804f1a16344411d80a700e2282c15d825b04ba0df41bf81d72069029e0068cf90c250046008812e8137436c00680090296000434d80f123aa0afc1be837f07020c2c196809b043204d409b806f219a053c0d5815101c6435c8ce86af0b9a042a04dc00d01e2000415f837f065a475404d80a7025e33e400640a78d36029c0378001029e038c8668151001a32dc1bf830b06fa0e04004814b0d4a1a8486b811f0d5e05fc1548249048a042c4cd8959233a121c046855d132e29c44ce40a7814e184a04dc00d01e2000415f837f063e0df402786a50d361a84128806f219a053c07182250766071405f846704c602a4034806b0135098e0068001057e0dfc185804f0df61ffc3858119001a000415f837f063e00248c042258d3601bc000814f01c600948668151001a0afc1bf832d06160df41c091d5009e435c08f86af0162119c03490d1015208946764251801a03c400082bf06fe0c7c0048d1281e30034324863d01e204dc36b81ab232245941c88334826f0334065800d001246fc68340f1801a000434d86490c7a04dc14d837d06fe0e04185825100de1b5c866814f223e0cd40a8802501c60e4412d80f10d5d0946006800105360df40048d0b053e45dc6884137826e0034004814b04a217f40854251826e119c65f800c826f04dc00682510576098c034806b1acd098e004814b005a003409b825105760b0c0ab810b009e02a437b880f0dbe10942e6851d1aa9094634d806f0002053c0718025219a054436b800d009e0df41bf911f04b60e0418586af00d202a437b86fb101e1ffc392870b036e04646764137805a00341ac80091a22345c685813708ce11c466d41378476002468b806b001a000402780a921d61bec3098d0f0ffe0b0c399911b06fd00b600680090002192431e82b506fa0dfc1c8917f0669003634d800d241e002400691851a2a1a6c0378001029e038c012802d0356052c03581371aa647546b284190b9a0c84160838504a2064c44b8d9c84a3013c0548225809e1bec3ff870b064a046209bc06b001200348c28d150d3601bc000814f01ea33848668151005a06ac8ae8d73214a1b8440886ed026e064c0c28d9d1a5a33148608cc9086201f209bc02d001a35cc0048d150d3601bc000814f01ea33840d590a50dbe203c37b829f00d6013c054846708de0d82008c4812465003634d90390012052c006801123aa184c36b8409001a00448ea86130d3601bc000814f01c6) (ReplayFast.packedGroup 6 0xc22181c657060519e632986788cfb194c33e457f8caa15fa2bcc6550af115ee32a857a8da7201c3ee46cf900e1d9a366c8070fa9138640b84e08d93205c3d246c7902e1d1a00ac7ff00291b163ff87048c23203c30846bd901e1e5a359c78b0f111ac63c587728d5f1e2c3b0469f8f161d3231dc78b0e45184e3e787cc8c1f1f3c3e1460d8f9e1ea2301c7cf0f2917fe3e787208b9f1fdc3f345c98fee1f7a2e3c7f70f4d17163fb87928a931fdc3eb442590461092296c8230fc1147e3be87b88a3b1df43d845038efa1e42280c7ed0f6d13fe3f6872a89fb20443c644eb903e1a7a272c81d0d3d138640a869e88f7206c34f442790321a7a212c7fb0c7500563668014884703ac02890b08843195c8b44419808e40f2208c0df2025103e0398420812f01b404b409380da024a204c0730845096e038825a84ab01c412a425780e2095a12cc07104b10fbe34d84fe87731a6c28043b18d36140a1d4c69b09f902460368090811f01b4047409580da02521c2c06f1fb105260378148828f01bc0a3414d80de05321bdc40501510d860388b4c86bb0f1480e4349800232c21a2c001195d0d0e0008cac864b0004654430f8002327a186c00119390b960008c9a85af000464b42d18002324a164c5ef0d590a9e3af82758fee1d2a131c4590aa909460cc8128849b17cc148424b854203441c182de84931d4439e42278d86088e1a98fe2843317cc22e41e3808204420d5c19d0a6106062a48157833a14ba0a7d02f0a5d04f63e3877a826b0ec435483a88247180463841138efa1e82054c085001a0ad41c88b7706f9026e4078712801b0034042401180ca031c135803900f5003600680110002026c6558ca700d6065c866816702a2430436b80010d36328c64b9151192632541508051032200dc091807b0dda204437c8113015232b423790011961048e000825d04c2458c650409b8002329c0008cab001a048c8ea84190d421a941d7801100d61b5c0008ca32256325c64d805103220e0c04d8c9501ca04d40d18cb108de02a437b86fb101e1ffc392870b037a046408d830b0a260b2209ac0010dae325c028806b0d3643340a881b70e561fb437e80a908ce11bc2988cb0813700046508ca318f61a9434d86a322b603d4649829520f609848bd8b0503462bdc2e385cf013632c2091c0110dae192431e83390d421a9400683af0679047e0728118801b00340774099852e00b606c82ec801b00340088001005a026465a40a380de068c09b409980021ad465881a3222100b6091813e801b0044037869b001a065c0a78025169a004400686d70c9218f419c8001194e065c860812d0efe1b5c016808580023292016c3a1059200043518c9f1956325c6508311081a17340168cb5233a1182006c0ef00221b5c324863d06720032016c02d17390036096877f0dae01bc0008c9f1956326c64b82ab030e0c440068cb50b9a3284158825b004a41ec0d1811e801b01ac0298001056e4674656800d08d202a437d87ff0e66021411381d703ba096c6504085856e0c32008c01123aa021404c82c10c2a168c68f408581de04d4042801119ee0004651869b196a04f40514135810a004406e82b305da00041d08ca482470acc2d18614810b000465386a10d4a04d41d7801123aa048c6bb8d311ace0e0c1a38bd5010a225c2fd8dac8247004409a86a10d4a0ebc0914131815a02c42984123a3aa00046518131112e048a09ac13501dd052e0008caa826b04d40088001196a00048ea8ca1068e2ff42d48cb2826b04d400882b3211104fe0008cb2826b00046538135002247548ce800119420d1c128401181e20044077409f857a1872016c35f049100460168011013e06ac12282530d3604f6800800121dd028e000811e813f004401686a50c9218f435083af0146027c6bb8dad1a620e0c0c08da9034e0ce410c409f814602e405986a10d4a00b41d780110c9218f40d581a70672027c12b813d04f6052c6928c831a5234e46768d23062208dc663813e82970974324863d06720b240f1818d00ce052c1c180d122f2103c0ab82198bf645e20abcd5f1a96014c11b90a08297192431e83391a9e32246c09203027e17ec8b9413f8592138c275814b22f1027e324863d06721a8435283af03c604fc04f8d251a4e34e467683110431027e16484e309d60634033838301a245e4207824b00a202a437e87ed0ef2055c2e685c90b86321c6a68311013e2e3433286f282af06346af8d6f062234f209fc15723b24372051c6a10d4a00b41d7801103c60634033869b014635546bb8dad1a62014c1c180d1027e06046d482230a62119c12642239aee34c406880670d4a1a6c665817b027a055405e8a390a5a183c29990ce827f35dc69883831b5a1a8435283af1ace0d1c2fd8bd4814700b4008869b0146094c0d5813f044634e42988479228d052e2e485c302962e32111c1e30d36088c2988d5f08f24502111c0d107060634033869b044611c4298824d80a601c405e847904ae097413d8621214208dc6a3422387060634033869b0a62014c03880bd10b2095c12e827b213a08dc6a541ab802204d209fc69b0e5e04f603886a50d46437c12b40a38d421a9401683af0022028c091c001196a328464d85cd068e2a5a051cd810d6a0a9a008c0a300220af48a740a38d461a94016801100e2)))) (q (q (ReplayFast.packedGroup 6 0x215c18286af00e600341e486ad11961764688485780da01bc083817c906b02d4010822f1a123454417883d0792007c00b8111015602cc41d8843106a2154099884f10ae345c68e8d1b09b6073c6824857906a005c010806f1d1a373410e823910ae3a2c74b85bb0421347605b80b300de345c68d8ebb099614c475e4d1b862208e40504d1780da01bc6e88dc10622057c6ea83931b9d345641783c9003e005c08880b5004208bc684883d10860be4037883b10aa0c1409987591cda39c489883110699344e48e83c980e601bc1e44d118a0a13aa687c06d00de05ea686c06d00e201bc7138eb304c23ad2685c35500da01c4037828f074205ea684c0b3003e04aa683c02f00b13416036806f1d6239c40af8e289a0711ec36d86228e6f01c403783511a1a1cda680c5cf0edd1fd63fa847a99ff11ec2a4857899f70da44654cf9852a02d405582ec99ef005c010821099d31abc6744cf58bc2233a679c4a708c11d7617a875c99e300bc02d91b706251c4e33082f9060a1c4c18c4cef816a02ac1744ced8db611ea675c6530fcd33a6406867899cf0acc8424ce5808a024a671c5e1048e204c898834a99c31a8466fc1f303ea194266ec069053a461a66dcb0906ae024266bc52f015a129264dc0eb19353356035846f0c21334e15581952211334666885370a7a3baa668cfc10a763ba2667cccf1f9214ec7764ccf8a6e14f47774ccd81b209dc0494cc98342051a663c6630d71331606e8cc1833a02fa65ecf9d07f23e9a65dc48507e532e623b84a2996b0e5c1bb482190422002659c57f19633fa433c457d8aca15f2657c625195b1b6c4044c6198c213ba655c02f086201f2654c4e90825329e130807b239a1daa652c18b01d604e2651c61309c9328603882bb017d327e15f822e993b040483c4c9b80a2334a64cc04b0055325e2b98c958ce61942124c29d05be09243b54c938b2217bc2f880969923067c07d812a973b11f45ce4c8b83420aec1bb47c18c1e20ac3e085cf0bf6174431786b699130a24177c0d901250b9e17780af05cd1e0e824878281df0a4414a81690e7603c4004834701dd321e1b4867b1fba1aea642c08d02fd320e15a837e826f0ecc09b855e98ff158c2bd4c7d8c2620aa63dc6c10d59318e07a814697fb17ec35c4bed8c96162a5eac5cf12552f3625784c0973f136c82f461b890e186a5cec3c507e91f962bc86cd0fc92e4e3fb889708852e3632b847a888f225c2234b778896127a5a6c47b0db618a2584c0db01252bde4018b4495af17743fb44f58a3613d2495c5db12552ad625784c695470d7c1a74a97968a46243298a7f8bca109a53bc4af07c2131a538c6c30aad28e63b6904922f9256628883ee925717ec2ea48db83920eb244bc52d0f4521663e4853e904715c401544f18a2a13c240fc2bb06f9111624985e50889207608784c6903715c42b7802a82c714340b14819895e0ea240bc4af07dd20560e381c1017d204616a826e901f204c17a913106a1201e2e387c08fff0bd41a847fb83ce09523f0c06b00ca1f823fbc06b00d21f7a3f6d1890fc91f9e8d586768fc3124c222416380ce01940da81628fbf15942eb47dd80da035c05f47d78032082a3b3c1b70ece01ea3eac04501211f3e02382108f9b1f3c0c587cc8f9f1f3c74881931d911f3e0c8818d032a3a523e6c18f031a3aa23e3c19d01be337a3e1c0c7086a00ec03f47b9818e10d401d80a68f6f067c07d81468f6317cc231438589ee0e123d5c2b505d11ea603d876703711e9e064803b087a01fa3d2c1472196040c1d447a185d21e6605e84a28f2f02b41744795834a04922d8c4790a5d16ae01380f701f20fd42d585b10ca11e4e26f8530879312bc1d843a787920f1c328417382e60e7e1d3839f0d5905ce0b9855505da0bbc05e808d09491e4623b83f4843f449c10f478d81c20bb23b4c0dd0ed11e2e2c385c08f130094088439b87361ab23bec02f07f210f402d91b700f91c0e07287028ef702e40e6477981c2128a3bac2a922111dce05e84a08ed30e5c1764263850e098a09bc2b5035204da3b0c1a90ec11d9e88e87268ecb120c1fa4761858640623abc48307e51d4e0d287068ea30ef43a7c48307d91d3617a834a8e9710f403e474787d200a41084741860641843c0838684c7035c131473d815e02b41be473b851a0a2c3564737a262204a1cac3950d591cd601483e88e6714e426581b918c6046a398c61121a51cbe056837e852707a4109428f85261aac147472b8bc61382391c2c306f91c863d584988d8b036c22b809282131bbc3628108878713ac359838887830f0c1e086508e33010c146845b01251c560c786108e271d8c3ac470f89ca1c36309853e8e17037c250470781e6049219bc68f0b7d098e253826309450cbe1978643066d029e03280a683f7014c0fd4705818a443a380c3c520551bfe03491a08dfb033c55146fb80ca46f237cc047206d047e0c2811e8def0614681431380ca0c4a379c00119091bb6023820a8dbb1a6c80d405d809e017202cc04f00b1017e027805e80b7013c02d4061809e01822bec6550af904e60338138843f014c10f407f80ca01fa127c069049d04ee033813a80f7019403d441580d6105208dc051023504660288118882701ac209441780d6105a03ec06500f90c1e32b8306860b195c18243098cae) (q (ReplayFast.packedGroup 6 0x35a601280190421359e18e82329acb18a4656867c9ac7176c2f285e318a130d630085fb1869358629486248273040c09c420f83ce083a6afc1a318c5029e064846d014d357632883c11ab715d401541fb8cb607ea508c3b70856104a38dc5a10e3527d64fa8d5b140e080c5084d5b83fe080450f49f593ea280410289f69ab3180435c88270d9e1b4c18b86370b31355e022808e90cf17a42bc45638cba158c43386789aab17a47f54d4b82be352a593c5e30c4507ee59386b683b307640fd4ca39946150a6a9c4f9029115462a886ac99bb1dac3a18cdc8ecf057c06287668f0f0e2c2a186130f0d353e08384c89a9b190432783389a9709ac03d411983260462686c037018a34326a4c58b1a8f192c2634d438cfa32b43114d3f84d601fa1d1c56d0b150e6e1d1839a9a7b18042cb46038c060ffa69dc67920c60c1269cc6c30d5a0e742ad4d378bd608141848d35918215fa698c821168907ee11b81fa9a5b13042578530880f101c0044d2b9a0a45f2694c2391e31349e31983049a4b200c83088bc9a4715942ee857a9a4315b42c64921924237d2301c6031015347e2e085bf0ada1642382c0670e09347683083089a1b057c6864d1b8cb61ada68bc5f3011a119268ac35f20c9344e4018d11a0c20c0a685cd0b0cf93436084807c87b300d402d83d909fa1b82134c5eb04d101de338833b00ed1d0617987409a130b641c54cfb846e08e46ff4cf591820c0a653c6e109fa0f5a64dc6010d6d32161c389278d6620b2490c2371c0124661ab8c848f9741243e54907847608e478749038472386a0fdc29f03f523fe325864f03ed233e0cf8124919b007401180291faa13123c7c4690856104c1eb878f0f351c6e24283f48dff02ec05881d289ef0efc20743478546031c884413989ee41e2002c1f1045d000e1a38261000a04e4001800f1199001638d90e70e861bc437f800500f5233614e8ca691970f3432848c981ee006c08848a189f240ea44fc16d18c522760b78c62913705ec44ac17f01ea41e21dcc12d080a0ee240ac8150ab9223623d85cf0ba121be092833890cf200c3e9857890cb1b0c818485f8c6e0c1a41ec5650af11f8e35586a722e118562ed8515107a18d431887e30ba10b0e08582c30c2920f628a85db0f8220f242ac7f10c511f962f185fb0aca1f942e84843821a05fa41ec5050a2a13b241cc5f90ad21742417c3570be6023414a4097808a025a39bc657111918767988f3f0b9a3d22294c6cd0fe5138e33780778d821a4a010c84301de20f403b86c30042138c26d8695113e02dc05a80b30cde227430e837f0c160da47cb44e381de20d405a80b300e2138c436824706fe0da47b144e381de02dc059806f09c6137c09985311d8e14a4123851b120d14a6038806f1d7d138e077852909c6091c1e489188a530f2467d44e3816a02cc038837f1ec50d9e26d8694804301dc41e80211a2622842f3883510de0be409985090e6e249a134c2010afd01de077826906ce01dc1aa80b7016601b4038806f079205ec44a85291cbe3b1c7b3834704c23e4c1cb8f7280ef0d9c13480ef0792219405b80b300de23fc294807686cf0f241348366894b1244311436791fe1454481426986ce1444134807300de0ee21b3c83d01de02dc05a80b306fe14bc1b48f9284d3146c28c890c80ef04cc763402181de20e403b83670042217c1e488cb026601c40378ebf048e233a010cd0901de20e403b8367094a226c32980b500da01c4010806f0a1204cc17c8ebf1c5a3a3c13484eb0d620d34188822f1d7112961e488670cc203bc252865300e601c4037886d048e19e475f8f651006138c27045419fb61ae21b3c835119a0be441a835500da01bc0be8107117245f43ac91311242091c1b4834a80ef20e403b8367105d12962f0886c86cf0f24299865300da01bc1aa817d020e2154282836709d61abc8be883a86cf02dc055807300da17642f68cf3094901de41c86530a1a01dc67a881307921eec46581332332232203bcd0901de20e4330850d0ca601cc036806300e201bc2f384e509c2184c401867709a6241c17c850d048e338c75f8ea11c8e3d941b3836500ee055464d846908de1502685c80320c245f2682c6af101a19da489c50f0a1223da47ec5f10d5923760368071052a0a3c2f88cf6918315243af48bd85e60c12454c06d00de05f241ac35500da01bc41a489b8792215244cc65306d23f7a446c1eb0841222605b80b300e601bc29783b8910f200c830842081df03bc19f4737848e1cda43dc66110af194c8d64835839205ea252c5e111f903be68480b500e6005c01086c1045e20d41aa8d0f07420e4c0e4800d10ae221c454887b01de082c4468889040222f446082470d5a22e405b80ab00e217bc45884a509260b4c7af488980e22372077c39307420d54038888901dd221e03983551a1e0e4c00681c907421b04036806f0cae0f24356817d0bb2041c4438889111e226444d917d0a0a07aa444c0170042342c2f88210910f17641798657002e008412e820b060a1d7c35790490a92221c44484ea91bb343446e83471dfe378411d8f1091bb3c1c74c83111df5222603980710a0a237444481ff1a1a248427182471e11221e2ec8657110e24340ff84270a1623dc2f78913123223162b2857a914b10342764857918a2294466865705ea) (ReplayFast.packedGroup 6 0x445628c851516e544464bc84d312e9443e0cd81789af3194c6bc510b89ba1302883c4dd09912dc62f68b709f6f142c2828b68936f134c26b89b69dcf02ac05981d31a1d3b964dc84d513a114e629c8fb70a7a3b9a29cc5390a6e3b92457c50b115d44164eb840d1385440e0bc817d01ae074a880c50b0a0a2eca759ceb308c543fe06d84a6a1fb124c285870ea1f70efc2044615881a18527e8c51310b23f42856c051215943e628c86650bf61ada386c4e50a32134438650f78bf6346a34bc5bb0d2d428e2ed90a2a1eb179c57a50f3838a0eba877c601208139b625586391cd943b61798661217543ae32084b90d21438e64286b8a1bf07fc18150dd8956130286cc7f3231219e286ac51b1a35434e6578b44a1a3180431150cf845643362dc90cb890a0fb2864c51909a607ea862c51b0d6d430633086789cdb39b426350bd9782141c5da50bb83f244a285cc1e9041542ce2f783e1074542c626b8d78a15f07fc7b24efb8cc23bea810c205204142a61028d118cb63442853c50d0a162942852c3bf2011428e2f285e7163d42762f385e31669426e15190a09a232d147f588030c6e344284bc041011d425608384cf1b5a19f2849c50b0a0a3112848c4d309ae309a847c50b0a0a3102844c205040629ea627d0890a0e1414627508998d6142c623485fa092217a841c6730aea1942840cb6b0a0e2de2838d071143a14245bc50718a0a143450d506f891e14fa836cf4104763822834cc490a0e3192832c20514f13fa67f48676a09f0f54658504d877e40f602483e8a06f041c45e50358ad23f02533c1ff15a1294e81a8a530a16299a81ac50f0a1a313a815d02b1179076606881d8a057041c82f501f8a1e27fa80dd01b16d6143c50e501b8a16143450c501996da143c50f5013895e403e0258047098d1b6636c8678895312a433e474186c61d02658c5dd196220f2803c5eb09c13afe75f8676a00b407c41e4fdf8d5e3f7a7f6c2011fd53f7e31983029fbb08147764fd981ae023a7e4c5190d6d3f0626a86770b2f20242e485969ecf15a430585969047164c2c683e51045344e33983348cf7344c33d4f6585e60c0a465c3cb11953c262ee8f089ebf17842ef8ae09e233c442f585e9163d3c4659a85ed18a13c262f085df16393c1e23a85569dff11d42044efb8cae1f9a777c3c508fa1022776c5650bba3ba680f857a9a270bcc689488d8aca17744464ec9889611d426084b1095e3232763c4d50ced3afe40187bd1fa13af623a84a69d7706d44f24eb598fa14fa759cc8d08ea119245dc0730056044445d4eb193ca135c4dd4ea9836a24e2750c027191920761f1881c9d330d4c63d4e9781ea044274ac4d709aa316a748cd1f0b2535de32f8d769d1f0094013825b017a32326eac0b901763752746c1a106f921663de88589d17041c8be4e71825a1ffa736c1070609397e17983069c8f1afc35647df8bba1f7a716c52d0fdd38a633383630d710f361e68c8c9c4f413c3a6475d8cae1d72700c35f168a41343a64df5a2fa418c5a24de189020af46ea41f583ea079c2c64dd584b600a46464d939b26209a6e8d0510d71373e300906c9b9b037c2534d2789c2109c40190491a4e19e21d1c5bb0745370685b8dbf8fe2188a6dcc4950c45326e3318c9a9b6f15942214db5899e41726d8d049061136b668e8802997b32f47054dab803a08426d4c197075d369e17182989b4b02e40e94da38ffe413c2104821904219da6d0c5fb03f5367e2fd906c9b3b012c2324d259a4a19ea6ccc3e51b2f08242c84d93a3122d12663c601198d2bde2708af69b23178c2754d8d8cb6215a6c5c65b1fd5361615882ec9b071fb44954d818a3241a26bfc5fb113135ee2f18c789af346ac33e4d7789a61f9a5c4c5e30bb62e22001c2a10005321e3338c868f5303143d4473383121cca6a5c0d11a9534f63318d3c8f1f0edc3c7434780ca0d1a669c05319a5335e23c8cd68b5712142d544438bc6110a69fc0391a7d18562fd86148f83176c3e0474b81921d2a27ac4ad09e913c628284f08fc317943f0477d81921df237dc02f0df5359e3298fde83df07bc6b34a1188d228426b9c1a31aa515f62ee857c919f03ec4674d6f8bb620e266dc0db19b5047e028811e8627030c18946dd80021b726b6c0670d3601ac86c4b938d36053401390cb017632340d0800c8273068c09c438583460e1245fcd45081212bc45dc3bf098d22de03380690ffd22d624382bd017d22be249853e9147081413847f7820e0c223f1c1c90ab9111e03580691255110e101857a869f06b416283b284df09bc6b6834f115a176403580650be217cc45d88bf115e0f5422387f6869f22b413785d900d601946b788af09220d3c45582d5111617c445d88bf07aa2e4a1a7c26f058a35bc457850f10ba35cc45b87e306b2019c034844311862d14401918d069e229a221cd6f115e143c42e8d73116e09bc16287e306b21a9c35581c90766141c45a84af115a12442ec806b00ca136c19d84c10ab6228c1e785110886415c7ed87a29adf35bc1374d758982190434a4d73915a176424a850b115e17bc45d88bf0fee42dc3f88d718bf6188a6b7c5f31adb222c169887884df22fc2fd8d6d11161764035806500d209bc3a2852d125535b62ec85f1117622fc3fb90b70fe2189263fc2010bd631fa6b5c2b30469))) (q (ReplayFast.packedGroup 6 0x14a4433527b9faa13028bcc46b032a45e2301c6030ced49e62f185fb24c149de28484e095ef194c2878af68b2f17ec32d85690b2e2d1293ac0d508d64282930c5650a92173c930857aa43f17ec90f83af058a434a6e0cdc10ba149ce025921aa2a7176c2f28ac487eb065c0a341ef83de0fd48a98029064e08ca932d2650f0149c67a183111f2149be32f8d2aa4db19d419f526b924e484a934c50b09c1499e26e84c2a4cb46348a15263826646628a1c2f5069906de06581b72286016a736d06105ea39b42125261a2d207e41218290a4bf17c492ecd470b21496e16985e721a5352e01b8d4aa4b302343d851a18bba46828b4c5dd22d11f8e36187e29b3317cc6cc483d8bba20f28d4c5ef235134fe0638d3e8fc3142c3f052378be248da92bd039001943c602890f082e7036c0b9525587f200d402d50078caa401a929c53f18fa1aea928c2e305c202fa927c507084d493683c80831085492e15b8cc49fbb3f74909524985320a5c170825aa48f145482b4da78102369a922c045009205da921c06d00e6118a8efcb9d0f221172840c06f00da02ac05991de9f6f3edc84052418ade0f7c2c54003818e000a86bd0d7001916ce2d98650a47f0d540e4817e93070d7c4c1523d83520df291dc50b1aed48e625784b320f148de2b882070b1907d60fa825a9b4b02bc6d25235832e41e2919cf3b0472380a918c50b151937461af8dd1084109b6123826ca45f2a2c26b8a92813b094c04e82d0a45b0bd49124437886e1742908c1ff24213f462828fd0a4570f7c914c4b1098d2fbe9148bef0a0e2f7a914c5050a162f72913c25f0e99066e0cd873d03a5486e039921aa44b0d7c1a6440784a60034203830ca3b305148ec52238562095a5adc6ad16b605ea910c2470695128605684a0a43f0d646b350c78172431a04eca0b013a0984004474b80761d2a90ec1a120f11f5e01287d6996f05ec0bf806f217e03d465b8049001a486e1df802aa43340242b783bf0b21485e15d825a880f282c20350bf8052009434d9079217e02ec90acc8f00191e5619a87950661139e7058f7104763d0a0a0d18d0ffa139c1a64105828205e40cc8104a4270d7c1c45211a24a1e0c210520f9f223eb435a8fb0a3cf12dc0a291e7241b3d7c1d851e787520fbc20481452049389e1238e269dcb19cc90186509bbf00c402d4907a3ce377c4838efc936f26dc772423f83fe08fa905c1ff0841482619a920781fe1942901c2fb240d1b1602286c4a3cf480c8f3520785fa00aa37bce211d5e3bdc7c486f71eb13dce16082309dc312bc1d8816d20bd150e28585429d4f3d147068f731d4e1bdc7704543891e150a902c51107512e8e5d2860b1745480e11e82371bd948067078f7504763d1a334c4ad0a3619a28ffcfd50056043426151fd8a22346a8fdc08d08c147e63278330901f195c40751f392ee146c4ba4edf9f223dc41c18edea3e30d7c1a551e985b22a4a8b6d16d13b6146c4e851e79e66241c6fc51e585fe0f02367c6cf104d478e07b80f90ca147860cd837c9c4f10841af8e26a3bf074c0bb5051910e2d12714d0511c5113b628a84eca3b312dc1f751b7a36e2d528e6c5e51699364e24a84931831346e6c98d1aa39717ec82051c98a3645fa8e3cfdb17f944a61b19128a38b257c26a895ca37f34d41814c2f983a141c61751bd8a2234c28dcc51b21ed46de28d8b529f6b17ec7da51a5848646928dacf711f4e18847d851b3896246c61ed84c0a35b278c28389cca34b10142eb51a18aca17428cec6730b71466e2fd8caf0cf936fe3e98dbea32f17ec462518f840223128a0d1411025461616a90e298c3199428d84ad18c21ada134c3d504d1127624e849b017d35de3298d769ab7141c62645738ae6356a86ec3cf21b946061ed84c6a2ff364c87b517b89a6257a6b0c1071ac13fb62b285dd1fd9208632d8820a2f30a8406a90a0a2ef131c1e78cf599ea15f26b0c3cf099133768dc84988493035412448078d7a1baa3f7c29d19b9110640384408a8315043f748c58bba0b646b088c4a2eb1994256851b18c21aea8b9c51b187145c655f8507159141961019064a2df04b40bc51198bf61adc88c88c49947124c6515051a0a23d928b6c5150a32273a8b4c5650ba5459e2fd85d2a2bf080c8af509d8bb642728b2c201127d457e7b288c111894576102915b99ea2312110c2210c5145468a883869fbb1e0c18245998ad219ac2fc821d0b313c4632a8fdc9e133c247885153874e0fd2776c6551dd93f0632f8fc0a2a31b6c3c244a181761282557c0ff024d216616a82d3155d13b6282885909d9453e1698624a2970f3c68f514985a635928a3c5fb21a5451620283cf08b91fd616a87f4a2831eec277513d85b229e264acc95227701140be511ba2360ec289cc663184944de16a862490e713844394f5f88fe102239fd0d1195a419a0edc2c1045d00560ed80150e7e1daa5b8c56d0b1d2ba67af8b7115d132560bc817d01ae024a3f3c56d192918ce27586af060618cc3f35135a26a177c2f08b1aa26b31342f68b32a267199c35c43e58bde007404483e51d6544be169826c9ab3199c6ac51298bf6359a893c2f30cc20c5a892c2cf070d33ce0368073015602dc6794fc18ad217e47e05123892612545ae5121821a131a88fc5690bf2174a88dc47f0a5d445e4b884d112e9) (q (ReplayFast.packedGroup 6 0x17ac10287d320c24d6e181857aa6b3221c33e535786be45aa837c50b20dd4d560c281b8a37f0bd48df414d828e05340d183a8a6a70e9c1f6477b815e1dea9a8c0d701294d3e2fd9168995311bc654534d82f601040bc534b848e413a680c5d31a020d2a9a4c0f502914d1e07a819702914d1606b934380820242110c49104414d0640d858e9eb7124c3114f578bca2bda794cf5b1e5e08e4711490392063b4c796853b1e51240e4818f5704723b6429d8f589eaf377429d8e209207240c7ab4b7f8cf20b645bf515186ae05e253fc50f14fd395e8a886249c9f009c00e8110998301cc23f8cc084cb099472b8e3f04be393a99fc6a70d560eaa7c4cfcf0c423e2299ec5e50bc6310299dc6410c9e0cca46dc6c306aa236a99cc5f309454cde960810a8883141c2ef840d0882229293cc48326613fa6257865b20be131c26783cf1fd1413e2ed911e9d1717e43114be98be21642389c3df2215196633786590c821c4c5f48b7509ba130c4db81071a551c4e4ce904f0c821c4c1b4916d20ae208441284cf20c2130c083917d12f11c4e82783690c821c4c82b8821104a133c83084c31d164442389d04f06d2190493c84cf0996130c88881070e2549e6320904f0cfa200c8c6927883d707ac8575335879e101492c5279a2ae0da4096895992b22082827c673266a2f1c8278af121522d02827c6590ce64cd45e38bad24f217cc5e4904f176949e63398bbd06ae4cd45e38b4510122f242f1919b058a49e299acb4510121b6c339866f0c822eb499a8bb50bca124431185fb17914cd626e8f38a66708f42015331835214ba997c02b1faa4602996c0db011d47ee2f991fa8c7f193431f83309ec311ac0ca86109e2b114c852498393060d8c1b489929e1b0d541d742659e1a3d841328f149e1b09ac1308f0c878307941e0532b83e208c294fc3bd0e35040e08081030b6516de2d3929e8b6716bc2db86508b5b16b42d9532988da0abc88453278196016a28fc7110a3e1362174c0bb015a02e4174878d094e089c94a532599be096a250c44b09414c8e8e7922907d94c860d4837e82570694095531f876e1052903c0fd240d32660c382a10c210f061e08c988eab28e48a1424b84960e0c0c387549a3f17c468f512586ae02040bf4bd1a24a1e0c86f4ba197420da45e8531d81ca43c2678c0c319e11e1e2868786930b3c7c7a382391c1d260e4c18984a6370d7c1b18b96a63325344a181b51251490e0808146a273199489c4ffb86be3fea651c50b194523e62f788f8921b01b403792aa91f30f8492148f7921a23e428288f6921b141c285890ca62f01b403886a70d520a5a446c65511194c562f98ff6a62701e42244fdd85ea3f72988c5f110c94c3e2f78cf29a1f0d5c687530d86d241f2985c15503714c2605b80b30a5d4c1e176828e904717bc4114dad9b5a2d12982c5fb24b51e465ce879108c14c0e014802705fd4c062f7858a9a8f0f846a391a8a5ff177c28784e0a2bf17748af52fd804e12d4945c3b125160ea27f4cfe910794bee232846125f30f3c20287e4a5ef0f6c20e87b08837106c29283a8a1271a6c5f94d5ba126356c6344d978be20f9c6cb52f5852e036404852f38ae2081c8d452f18bb633aa977c50d09c149969329212a5db178c3124ce98cc233a47b2508995262e0c1008ae694cf42245338b309967178c65943038c6e0c0a975c5e31a214ba60e4855aa5cf115c3ea5255819e4952802c5dd20094b964c0820513d94b8e3398338a5c30bd41238350a34f080c828423fa34e08fa930c2c524c14b7e1008d22a4130afc002433586620cd40d2920902494b761d88d5f075108be0f8822e8e6b006c39a422f857e0ca411752db8406344296cc56d25af17bc1f0858aa327085c8c952d58be21632925c4910c513dee1fc8f7a9e730f842604f05890e492a490cf05124237aa782cf05047608e478a4f059e0a08f479c52d38d4a1a8c1488406837714ec0dd52d1809e033414e8224a59f1aac0bd47cf83ca1f3a966c69b0d5940fe32f8513207d4b2e0218b08a59348541df800ca58f196c65852c580921302961c36905f20d2a452c4ad11494b062438cbe8b2717bc2c952bf81ea03e41f751f98c8247e202ec0c300b94af623b83f2a577155c06f855aa1b343643144b43a5762d0c0ff8af2a577080c1008ad8a57300cc02d4755837613fc3aa4327846a08c419381f0a56f34d4183402380460fa295ac02f00f54ace075811aa563478c08852af83d21f3a956c0eb02754aae1aa817aa553337c12a52a788fe13e427b506389aa197c33b906321bd4a960c281b6a527112c94952a389be0522950c6750b814a7e2cf8650a53b0fa40138110a5372e4c07852998ab61de623c8778a52f00bc02d5295815a02ec251529388ea43ea948c07912d54a3e0a3928780324a1a946c2f906994a2e0d18146a513069c0944213809600ac1ef82129c5701a40338e2aa50f009c1f451e58052009c8f245038a061bd2942c9790a3225d2941c6bf0abd46562b69194857307b415c822ea207440c0cc8178998f10fc1394c85998e0b64642500b935206d449942b7856e0c548055281877e3d7a93fc47308da14fa160c2c104693c1e2928f07075149f616286288427012c109465d8d4e0e8a305c65d0c161ada854c5e72151219e2fd8dbf1a4514a624883d50c46) (ReplayFast.packedGroup 6 0x4de426152c5a58a130a0b0c16122f950062028818a7ff11dc9a941a9835202fa7f3c51b1a293bfe2f68fe68f0710843c18804883f1794927441b8a4a0ea420d87e3083e3bfa651c5e51945306e9f38c1b147d4ff616290d8a7eb0b149fa53fb983a143c52250bb85e642ea9fcc33f1f5d4fde2fd8f5aa7eb0d6478653f386d2491c28a8133069a20929c0d3810a2a146c61053f186ae4a36046817aa0af0da47ed913120ae1444946513ba27602349f04f0d8d86072478653ef82b637d29f6c5e31b194fae2fd9260826f072441a813725d14e9e14a81e9274d096666f8258a7d3143442b51698fa214b48b452bfa57e4ad29f3c5090a1e306260dc50714752906520850f0a1a306a520ca410a1628ea3ccc0af0f314a5694a855ca7cb02c405d81cca7c7011464453e1a0be130c25992348f571eac1d64e5d85ea457272dc6211c21396672e8e5b086210ac72c4e5b9f3210f472d4e5d9cba3e8c21a8f9aa46b48d40be4a7394e62a2a89dd05f0986132425984b107d244ec0229234a7bf41e49554e2d848e17e48278e2d226d47968f283e894e70814539513ba2760fa281fc505207d4f6e11593daa7bb0b149dd53db8b8243329e5c3572795026604c8290a207233c8815303a6064d4a9ecc64f26a54f5e91c8178a21f068488753d58cbe215a04ac0d901291f6e85b87daa47717b491d478f8f1e188a9e9c1f91a454f4605d929510294f3e1c38243058a20ba9e6c5f31d311a7e34f8d22a79717cc0468296a4c31b6c2f192610c491a7e34f87d8a7930d4c1d94fbb81b6128a765cfc51f7613a47654487890e14ba9e3c1b5137148d691a817ea36301b40158fd52361361606e8d84a33b08ac8ce4cad8cee32b42525207a40e04929e2c2f32787041c69d51138d860d5488946f78bb635e2188cfb90dee3d641888eae9ab308746ac421b85f2086c1b28316a78332c44bf4ed98cc243626eeced31bba08e476c53bf89be103a9dec5f11fed110e1ab829086071f4c830830308854e561799394a7770d5c04685f305314ee61ab85f11c8d49c60c481b89d4b49c475253b78cde1a52745c5db1d154ed611d8e1ca76708f46f9513b809244ea844c2f905ea2d026a4c5ef07c235222fec5fd091a188a21dc43b0c4512962f284a4862710c41894a6794ce42227b6c5cd1ed94ec688a906716f11a7e34f826c9c6301940358e30a15b019c856486d8bf621b29d7c06900ca01ac72544b79faa131a25ac4b7096a00aa55bcfb10c423dc2541ca8305aa2ada9d6c78d017a4e629d5c55f033a155a99bd33700194ea633c8803216e32bc12f85d2a74f010c108501f8a16407a9d2c1dd054a093a9b9c0b126e522d603888b48e2b019c38a53a389964aca9d0c1a124854e7e05680bb094d419e28d8b74887710ec21585d0910f221c33b47eda0ce1fb4827539da3ea0ce29cdc2e71edd4426034829d22114e6607084a6a72f04e46af84c2a4ff190c32685b8a4cb02342f98eb2a00b3ce432591a89fc304b4932472b8caa1caa31cc65520090d368c687bd069a18e47f050a1854649fc85053958cc234ea9c9c4930c51349e3298d268047005c011438986be0e229c8c0d10d9546ee2b087fc87130e248dd8b44a71f176c4bf401f803e0442912c5e326bd416610191be9a0f030c6834f8f86be416491240c5818a01fa7b5cf8f1ed618847cb538d85ea456a9c5c5e30bb627aa958c3570d4a365c9584ea99d52279a909c15324254e2632186490c9e4c92095c0fd02554e1e256851b099945ae1b4916aa70b0da482b530b892a124461f52fd83064c2a89bc5e7226d3f263328fc8883b107497e50f386aa43ca8b3c5db22cd09b62f0826c914b141c45252d180d24b428f3c02523cd369e1aa8da68007063400152e98d864ba2870c48303010276870809ca52f030c94b405d805e01729a2c17126894d1e0b393469c57019471550ab833e42aa65fc4850d3640e465f800ca5cf036c973524986a649228adc5dd22b544662ee91188c67195c31951e78032479a65bc6a5196d45762f0915c914717ac45151498bce4522222c50b0889420e17d9082a7070ef49145381983e1464615537f86ba4744230537d8ca6195c5c0505b808e416a985c0c526154ad6088804917994ace0c592b29943098495a419180a206448c34399834232821c7c38f07321ab215ec2bd0ff54dee26d86bf0aad4de6087810d0ae50afe15f82349d533aa44d853778d960d42302c2cd0c0a18923c3c1b50f0d4dd624f8daea4a714649295205880a12bc902528da51a04b440b4ce78462339c2b8858ca61b14649865011a02211e49b9c0ad0a5d053e0ce814e9eb717947ad5371845607da9b7c33b11b508862f28220924f19941af8805124e1aea09bc6c306aa04dc46d51418a1204cc8a04caf995e19e28b7c10722dd4db61ae8218a52715b48d4519b979a4a4c40c512f8b7601da7b4c5e7225d230695d84a30aad15ee2ed919a860f15ec46083069cc33da473082611eed27be30089eea6d717bc20e83dd08c53f9e03c850f1fce09ca6dfc5e30bf636fc41e45418a82188a365c0690d95074e06e81d2a6d34c0c1d3536789b62f32183c2f5060d4d962c185bca6c7144440b469989b61a627b9c1f11ee54d86285849323994d7e101935a8a0700ec1eb850300f94d6e32b847b09d61524357935aa6bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x60c0c280f10dae0b5a94cd2990abd4ede23c84a29eef0acc0024e1789d2385a70fcf7712a9385670f8e1507f60fdc70d4e159c2a0ff47df53b3892a124455f4fc392aa135c4a64f8184ae07da70fcfc31f9a0fe470f49b5936a124c4dc4f7b8a1e401a7bbcd9f12a53db629389c722da3f2a4e3c4950922271a7aec49317593d4e4ec851b13c53d2e26088f91fa93cdea0389549be31b049db4c2d984a146c6164def9bde37c41fd8f4a9bdf0ff41fb8dee9e0746bc64f83ae99f73c0c67d8de704763c4a781cf3727663c0a7a6cf7b1f0137ce6f98f4d07f23d4a6fbcf5d047637da7aecf5d1eda3dda232c4651a89476e2d29352839f02bc05c81ce874f0e9c81293528757032c0de409d813a0eaa896c4790ab51e8607087a09f433eac70783f91f4115062fd85409f2f124424a8bb4890f476c2434f95817a44b27c6c22b06693d8e78c8e0904723d02641d02f1b991e5e1d983ad19060ad43cb484f8d3623f2425c84f09aa212a2d1cf631f1a3e542e685a31f2d507e1f3810f1569448647c83e12241291e61b8509148d3d9ea4c8d469813507c5274a379812143c7b38a36a937142c283850f14b530267b38c08a93323e41f085ef24563acc02184b725e6023c05880db191a4112a41c4d513a5518ea41850f28c52836a4c850f0a0e2832a4cca090a122c62a4bd4970a1e141c517549797ba14245164be197c2143c51851458fa642dc41e91452341525625783bf95420efc1d854938a12141c52550358cbe40d2a48d3bb105e345c8fd81e724e64764747548f847a43a2a46c5e51771484e916921322f950b6a168a230a0e28925e0ca270a122f02a42c42117294406a42925ea17b440485e548b8bba177c5db54898a0e2982a33c6792312519a67cc07100da33e2502d47d1409521e6a383e125e6521610484b6a8d3159465894691a451f7e2858856802b2b5c8d087df0552005292ec6ab24b923de1e488f69c2319d42df4df79c0e38442e68df6a90728642838a1aa8f316fc91b543d8bf6129286ed43d08bd10962b2857921ba1092a2fc5db09c148361b48d9e954312bc9068816846f2a8411b9129a8be26fa550caa1046e262426a89869aff25c426a8974974b270c26a89b4973724cc26a8930954344a46bf8992846f51e411b8ba517362a8433e880d0d66520616c8804846f51e44d889530cc219dc40087631006418411b897ea8ff2b149278acc846f0d8c11b547d84063d929f5c5f327d551ee24a9148a8f3260c6cf54778b0e345a11bc6611eca1b6411b91269b0b4eec6c293caa8eb0f8468b547389ba417aa38c10f021a206a90dcd17243647eaa37c50d1af151b62ed85fb0af6367c87b9179a2f2188aa35c50f00f212442244e8b892a3a2a216cd6f085a3a2aa34c1f9079e159aa22c50b10f504a605c93d0820b049c09480fd02092926a228a489d7724dc75d89aea70f0f1c26053018cae4bfa8cec665270d32860618ca0a07f134c81f41bb81a606ea411c56f1045412e361904a8aeb15d48ce51e7804e479a2b7c56f260138c60338e3082570cac0955181896246021b0c29906c20a5a736c6571cd9519e32a8426a1d3013c8744dc18bb63702858c6532161339e1598ce69933034464c424b81a2092a294c5e90a5106ee0c481ba90cf178c43351a58bc6176c5e54567a796469492c43d187a2159c2bc546585e64572a31c50916d1518632093d8a8bf13544eb541786ba117296ec01d01160124759508f9396143c49c5069a11e41a2853d0a714a1318e96e84090176318ca0b545d968a4fac404528f81764a3aa2dc4bd0ca1516647b8d78a8af02240264bc3945214245e1545585aa2012a29c35f1b3d43ce8538a610a0e2942853c5090a1e3112532d0a714ca143c626437f815e02b41bf90f2a8a3072491f80f525551dce3b98870968f0da45a3544f867e04da367c6cf17f951362858632a8970da45fe5231a4622a4aa0ac0ad2829512654685071521511e35386a905210bbe14182eea857049c8d184b309854506256851b22813106a15850f18812fb62f78beca88b14145254a019402143c5605443976e143c51452b581ea4ad2a20c9370a1e2722a1fc64f0c86001493f51218c96448440d543b899233949f0501fa87614342878bb493fb407c55f850d13f92bcea1f8af30bba2bd2a1fc5e10bd62f2aa1ec01d011d50ee511850b144d29968538a6495872b142878a049407280c2878ac2a8730cfc042543783e24332a1ac50f183950ce87b920512552c4ea198b0d0bbe2c4aa19c5e10bda3072a18c1310ab950be06c837f1e1950b62878509176550ae52e8507149931062848c4097ef2fdc2858be0a8530f7c8ff530187ba4c02a13c043008e05faa10c56d077a43329a0c10d021e4d022eac3df28410ee612392e107721752a12c6c31fe5508e05787d48ee702bc3b94395871a0e52a10c56d07ce5022a0fc5090a1e310a5a5cb4b06be2d5a391c1a10e454d661f3881a97db0f845f68f38a44f19f440686b3100646341af9359244e2012a0ec8ff096d506e00c8092a833482c565532ba6764caaa0bc81708fe4b72a0ac1bf06aa050ca09d34d01264aaaa08c1bf075942468488c32a51f2ad49478816a5bb12bc96e540fa0ca2a42a06c69b095e1942a05d2c5005550267ea8ee4a80f13544a454058a5e068c1d854038c96) (ReplayFast.packedGroup 6 0x19d45d684910c0518ce2f28543004218cc43bca411df518ce33a842d0a8617c4748867d1006179440485c520c20f3c0d886611eca124499990d88a8706c411b842d06a6008480d854316762d0459c8fd709ae123c40186c90be219d4301c5e50c0635922a1c0212222150a301c2c500e9150e21685f10cea3a441e785430cc218cc5ae91230c0518ce21680210a86198480d81b1046e1794a5686750be219e440186c906a6123c2d3d3fd00eb0a641488075057211248a589208a87198433c8021203606c4216823706a62dac40186c90be219d45018b0d1aca0b1414c829100ea0ae42248921079e347a0d8c42d0c6621dc12e8021046e0e042d384d7276619f443c880910162a6c43f89f910fa1b6c30985e50a8641bc7ad8629036206cc239909a8b4f27f455c85e50b4d21e6319802113fa454c77d4877804227fc54f8abf0cc219e4401930115a918ce01089fd085a097411b8381245e2a4c43b8879151627dc5428a8d0cfa198440586130a8606c40d9867d1016184c24785e51aca4284656442d804218cc50482c50ca610b426b8a41141e2e9c6f991cc941f135c52094a110f510b6010849f085a18cc5048095058a2ba45078af1176a289c5d681ff092201e471d4a0f8cc219e44019061215e44d45074ae9a14e280c5a08b0d1db118ce0108ae9085a18cc5b84a998cc234148574a09885a00848518a990c662824507ca0f09ae290443d8aea941f283c5788b1b0a1e21ea504c67505a607fc19f8f0e8c6719f440190610c662c5c5048d78962f283c5788b1b0a1e3bea54cc65320362a648538b0d169a0b4c56f84d715cd2c36248912316c5282680f8661141118ce0ff90af203e18ca574c021226a1a742f285e715da2c5c58686611b012a66574901b1af1280e2f28b6a8b4f35e443d8a9f09ae2a62216c021246a27f433a842d1f8621ec54c442da46a27f46bc41c39e36382c11e8f70804319d419f82370d8600841a9808511f9008601084cf03860dee631905e8387428c5d58bae804308dc01083530be22194a5492190c8a00345f4908d0faa052c1bd82988043008485182c51af215ec8474021a14619d419f8237085a008478f8d211eea383c99f823d16cd0086851867d100646245b882370cea0cfc216856d010a46348308653004235e450184af18c648ac55a8aa107ce070c48385a703e25034080802a8387318c55a8583214619d411b833f085a15b42c89495038604d45b3c3591c3d070e25780850386490c8134a03941a525c905947f048e40d2216c67d10121b6c40190b70cea16fc78f8f751c1e08f46bc8ac3140610b45b38ab896e325fc5b882c50af52dc67da867d10061b248518675067e51ac78f8b711eea383c1e7823d177d51ae8518fb50cfa200c364946b0ada19d419f84af2912131c631ce4f18c552262578085079e52545df89070b4e0014a0680b9248551aea318d789f6b19d419f85bf12fe32ec7da5035a85a4b0ca4b4bbf951a29b4545946b13ed2ec62ed85e5183a135c6264bafa09e21ec5d784d5174d2ebe43d8bb09757194c5d7903510f613844128bbf175646e45d44bbf89222efa81ac50f0a0e40d25dfc6530bf6340a5d7d48910f62ebc26a8bbea913143ca444bbf90f62efa9e3cc3f176a524c43d50a796d6135c5ae504f948e135460d5035947e135452a4fc18a6a188a604d3c709c12d9e2fc904f206a18945b38b171762097c33d43ff8a1e0ffc9fd8a43885a290a1ffc49107fd297e33b918919d6306c52f90a718123f045234a5f8ca6143c20f8cad14be17e453054a18bca179ca508b0ca963490c7ae54af855a029aa56ca411af1508e5048b1a93df4924a11825a92cf259c98289ef24b5259e4b3859712d143564a9893d12a24d2c4a04c03980a435460149fb8a1e27eaa55c5bf0b1d52a636192cca1eb176c87a54a78bd217ac576531b8bd217ac53a5233968a200432d92331e12215a919cc4117c2415ca2150078cb62d1442b88031e2e401c2f48a749e2f29f42f68ac0950748cc78b44fb8f1a13ec8fd43d387a62a0a0fbc1f70ca14c1e038806d015602d498341f783ee3f524b1c96312d54a564f1840d139948f698d895487a70b641e951718bce48f28b4d1691a450bbe02182ee96174a548b843d385a62c2a00ac3d300293d9e7b3899ca8df041c53b47db9ade1f6c2cc4f6789a6266253bca771ecd2826a378ceb0a1628224b1d17b12c54c6e4a684d312914a56282850b157948f61698cae828f02ec0a34fef8a263fba91ac5e70bca29d28f0d235263632523fac5e70fe935ee2ed8d7a938f47d494a48bf917e4a1c94549b5a3c248f494a837c879b271c4da408f9d660104996808f08ba02c41e654a5941a35e2a51c62f1dd1526631191458912451298dc04529312e8698d8ba0a943135c58d549f927614344f4549d8bf627ca947c81922d93af675e8462917f4294940928f117d526691a8093015a41e20c0c6ff03014bd697a8290a80f14c42ae53c78a124e662868c3ea5934f1c4d24ee98caa3ba288dc4d113193de62488c069ebb446c1f74a5394ca15ec5294f4da64a0a3a232c69b0d46003496484649bff170409f4df79bee18726feca21273137ce7ae8ba69bdf37bc6f94dfb9bfe37ec1fd83fd1ef137ee6fe83f71bf537fe7a68dfe8daf072417280f11e1a094c8ac81d481e3)) (q (ReplayFast.packedGroup 6 0x35e4506891310da3982132c6c3000223dc2b690a30ce6194c17d86a30d56095c13283a7075e0d6418d940d1af2518ca4b8a0d0cb619f44438803100246240ff918d1cda3f6ca3f874d0b961ae21d3c8f7214600042b682fb0d46095c13282590ce60e761ce810718c635e4a318d0b292d0e769a884c7009a193c1c6c4b3074d0996000856d04b21a8c04b85830baa09941e494a485f715b42c883df07ce19641c6839d05f5196636186ad2952486420342fb8d860ebc3528659015602cc05b83c90946501a12cc2fb26e1095e339825704b202f49ec48f78cea259c1aa88f70be20a4414c808700e22a641ef85f106aa16fc91b89f923fe1b0c26e48f792ce19d400085812146194c33e85bf1006138447b89ff14070f7c1f8458186aa1b0c88988351e1a0c6c191831f141616fc4fc858113ff52ac3259341098d160635183e70b0207da4b3c67512ce21f62f8835310fa0a424b3c65b0cee200c85b896721a927e62c686450d5927be58994ac9397486400648898b7e4b5243ec5bf1d2248dc4f7439b839251449ef4331871e0e6c19847ff83fe414232cc395240619cca048ee5004a08ac25c939d1a7106c69348a8c826f072436183550f2d000611b81b10cea04dc43d8543139604dc33a8001046e0d542a181b110f617c443e88891532525432c8b45025a200c830918d22fa1ffc083824320be0a4426782c51aca3e5c6f9487b8be250e443241b1826e150c43d81b1139742f45de8d78836304dc43d81b1095e150c33a8bbd221619f46bc9495100604b48c689cb1722142c5cb49cb9396142c5dc92e115d9272e5e492e115e121f659d865b0fbe2d0240ac50b169919665c88b97171e142c85844038a1636320d8cb3b15b22d0491d8b3c826f06c409b84030cc2194c33c88031616454c2704403880600048f3823706ae213c98b813714122fa46cb83df00564b540d886588def176c4fc4659895e19841ab884f0cf2200c2f886750ca616fc8a984e10cb2133c542922e8cb30d5c32c850b158a48345524403826e06c4201866121462c2c42b46c9944e142c2828b18880704dc0d890a30cc219e442b880320c2100c55a8107117a48c2201c6610cf2202436d8803231a52540969157155a2a949fb8aa88633365ca14413780020c64267823724da04da19bca8914da515454343198002198433b88010ec6100c2f886c9046e48640e488651b4e191400692d506b2456419086f7141e0bcc893808502960c34172831907220cdc0358471030a094c2ca81d88d93100c2f8800106ae52a411b44038362000420190a3046e0d540e486c3243e35e44e585071599100e00082370cc219dc40190610806000411b86c303920d5485185a7a43e25fa201d037095e5054263923f19ca02bca1741b18cc2000443e823706aa205452084030b4e17c433c88030d922ec44ff84d309ae06c460b49ff8cc219e44008fdb13fe2f7ca258c4c93ff19e440486db2312194c42b841f1ab650f461545a7a146198432986791006462483090af22f6289a201ca41102a000411b835510fa198433b88031012200436486db1fb62a2c2f884030362169c5018857241a356a2d3c6610d3a176c4ff85a71889100e000887d102a29045458661149617c411b83550cea0a448ea840295332fa4a38925e9517198433b91891532194c8518a270fbe2c642828856948321f43308a41099e2a169e2905e94830f24000941f23ce206c257869b102a08dc1aa887d0cc219d433b88031012200436486db148217c49de8be925aa0f7c2df802b0cb206c4542905714052a16330869d20ae27fa0d8c5e50926142c0d846598cc21964670829114970b145258bdf241a3132525c5e51aca32bc24885fb18652906330867710121b6c54c8a4116062bec9fb8afe9483198433b905710012056000823706aa19d436181c9106a0cfc1d6911306b20ad404293bd14421e848de8814944f2ca49278b1a941f4ba49db904a941317c42b8881b010e4922501cbe517be17ec6dc8bd693ff215c97889f98bca2f9243fcb1f083e2cb243ec661000208dc4bf85db0dee19e440486db10fa2dac2fd8db916b921f63308001046e1bdc4bf867910121b6c2ed8b0d1ae121ee00082370cea21e619f887791b6444c1ac87a1237a1f8a37bc97f0bb60d5436181c9243d18ce1ac91c71001180e9828ae08b4f0da492345438bb65232216c5db0bca2942201c33f120d01d62f2939280431bdc4bf4001804200045de8001099e150c01086530cc219e440180751762100c26b8a4109c1100e3308679100641843298a4b117a041c82f8c0880eb198433c880320c2000426785430042179403a887a836319d42d34075a056526a000c42d0be208dc1a986751d220f9c97a82b9079e008424f81b10cfa20242e2807500022ed45d384030bb62ee2000c0750cfa20242e2842d0be208dc1a986751d220f9c97a82b9079e008424f85430362180c0008877080712542018d65047a08ec78040018002176c60e40018cfa200c8308f651012171433a85f11d220f3c24f84950806000411e82391e820e6c79a460380ea19f44008fdb100642dc21685f1046e0d4c33a8e9107ce4bd41218021189a176ca1993c680eb19f440186c9085a17c411b835303620084319901f0c061794a56867d10121b6c40186c90cea123c93e80748c07) (q (ReplayFast.packedGroup 6 0x36320d8d0a903622a4a182cad11582142c80342fb96da42bc5db426583be2d144018265127a4d745468f7b13ed0bc696d8d8d140e143c5704265a882363212bc5eb294e17a4a3e8ae083bf4c6c78b409d86aa4b32000c675000201b4091809d0ada2fa49838d9707be480c339856d068202147c685d483330d5c427409d824601b4173856d000219d41a081df099e212c4db809d0c32191c32785910d4e06620efc123000219d40368341214615b433e88032312418419b8d7904ca0e942c886a30d4e095c0ef81990c9e0bc42638107060a4c14a2441998ce615b43f38335096608b44da8333024a06644e341df8ca625fc0ef922717ca141c5f94257901a1acc4019061231219d41a08653141a21fc12b864f05e2131c0838305072a0bea12bc2570ce615b43f38335096212cc1169009136a4cec2d1812523ea0e5c9e843a58246000403682e707be18641cec0b707d90e5e447835f11250cde03681230cfa2034359880320c20004339856d0d360f24257940d21060bc42ea84c7020e0c144bf833705f64c141cac8090db60deea1e8ade85c71a6c1e484af179a420c2ea42658ca635e45f78fb70d92482c58541df9816493c607412386f60e54036867503be4c1c54c83e707be048c267947923fd048e32d867910023f6c40486db03be0d5c2f8806d024643dc2bd85fb058a0a4412187ed185a129460182e31875048e33c88010f66202436d91890ca609942f2812310ad0e56036867503be0dec9838a9907ce479c40d8888824730bc13284a5083e048a1bdc65b00da19d433c8803216e16fc17383411e3e3dd4707823d21a90bee4bf8603066d087e896855e83bf077c10f865b099e0bec42b837b209d0bee32d867910121b6c40190b70ca60bec97f8857287a290a17dcd8d27f6143c26a8a58843f17942ed8c3d09aa30720efc3950002196c036867d100642dc4008fdb10121b6c2e4830b072e35e452f81df146e087c30592051071087e17d8a4e83bf302c47d8c5327f643446e78c9b0c02181424b848d1a7a166c6578cd303be0b6410f4397872a01b433e880d0d66200c8c69061271e176c6058a5124261bda1cac67d100642dc40486db0b8a17946bc850f07fe10e439f86230bf629aa18fce9521210bee40686b3100646348308be324262dba171cbe31fce310a132cc53188a19a461e4259817a41aa04bd3d7098d01c63259471098d01b603684cf00e2025c4db904b0ef24ba204bc071012e0b8c33a85f11d221f541a98265000104c62ed914680e301b40988259136e17c41aa829100e22a646d3831e84b301b40008675136e0e9c2c041318cea025c2f88353053221f469082fb1a3d027630c84c0812f01b48e28ba50bda2bdc5cd4095895e52c4a06406d812a0d5404b80010cea04c404e85f11d220f9c1ef826500da09dc12c8025072d0966504802b25aa09642df42658be20b8414b82650b7e07d204ec675012a04c404b800106aa33bc510809d1a8a0e5406c8ce50126006c1ce4395918e33bc1d2839520f2009400c8027072f13748ff4395918e2884677922306aa4aac0be81c5072e435c087810d17ce206c8fc839522150e961aa83a1112a4aaa04eca21282a02742578712872b280c12c85d48663506c1cd4131812e02543618355026217c4432884f243200341c880848263025404b8a210f421f8c198813107490cc60008095012e19d43d086c30392157c41a8355058a1a6c8f384af283e4b34644881b247e12fca5587e705e248fc083867d10064184182857b12fd07660e483552825025604b800103b215b404a82e317d21f54132c5f106a60a5c038856d17d219cc6cb83df24064754a06921901520cc204ac09721460b1433a8395000207642b680972446096404a82c519de428c6bc80850cfa17544018809100202d483086db0f66518c60d8a0d292e18a49058491148e467455e40958d8602541c883a119de28843d084650aba175405a8265074b1ddc29841d9812e19d40ec85f106a60b8c1708e910b7e1f5491b825b052d0e565298d7883b3025c51083f2813b14bc2048818812f000447b856d0ce6025c1aa809d0be20a446d3829917d2237404383df23aa480ca0690a5063e127c0ec8395010a0cd21cac3a5072600349de41d98ce650342ca81d9072a0cd20ecc253061a052c172830f068601ac078846903b10e56339839528b64b8c8559150863f21940e48f0d141e485c25f90bf22a1027604b800111ee0e9c1aa856d0cea0c7c32c8e910d461a9c12b83b304b2071404e839c8cb3000447b8097074e027430c431f812e000447b83a70cea0d542b6809d0c323a4435186a704ae096418f81c5073b1374a1d810f24f50c7e1aa86730ada0ebc18d8375063e0e7204ed0a3013918661f383df0ce615b4901940d214a101c2ea825704b10e9e1aa86730ada444c0e488351e1a0c6c1ba831f14161964351839d83ee1f9c91c934c812f23dc2b680970be20d4c14c8be905f71f541ef80b107d909963619430813b0f24a2c4097812e19d485189ef1af219f45328a5313fa20242fd865b05a61b6c2529422812f000447b856d0ce619d43618265012e3a4435186ab04ae0ecc12c809c816b318c55a409d8cea3a4435190a30739025e47b82650d86025c05a86a5013902d604b80010ada095c12c85d5079202d405b86192146) (ReplayFast.packedGroup 6 0x25c0ad833f026d025e319815b06aa19d45a2880310021f4c7ed86190cd220f41e78097067e231c09a466992fe4d745998b03164a45ac57a4619968a200c319865b020e0c7c3348577213a056c13483550bf61862319c67502b60d543198179221e48e493346338cb60c7c33b8803020e18cc33446c988be05c4263431f8cea3d9c18f89631cba4442334c97f26ba34ac58146598c06416a30cc8030fa620f41e788090db642dc8d086230c4a101424482c508ba1a9c1d746058c7a1ab2134c0e903f24bac07481f90bc6196c1344603805236aa198d17d22de450a094c1a3025107660ec833120f1056e0ad823683631d0c9d2415b968a056c301835310124fac0d8415b968a200c830857712fe18140ad861928fa178c6c6850d15a918665e491a50c1714346c6415b92fe18143018353036217cc5a2880320c21b0c2f18d8d0a12182c45e815b0efe3f8a305d2cd17891816515897f168a200c8308a048c07180c1c08577213a2d144008fdb1006196c6c685090a6218142b28cb1079e0924a258e6d15b109265a288030fa6348c2b288090db642dc56d85fb228e36dc8b381fd0492188a302cb03165a415c57a4531968a200c3e990a912fe1594691865b0bf614c2301cb4510061f4c2bb89f51a4625fc8548a128bfb2f0428685051449148633090bb03bd06c60d881df03f24baa0d8c5e303622cec33081df03f209a67f5856512fd06c62f481df03f206c428781df03f217a45a288030fa615fc1ea8d11142d077e0ef80010bfa09a40748c0716da29345a2852117c109a600082688bfb077c0008603152e143c2fe8b448c0703a400081df1eae28d22fec8011fb6200c8c68a1f14ae28c49168fe71a2a04b49b18a5c8a43200c4069061231a1acc90941df8a4203a40008d631b1a2d1440686b31006463483088010cb6077c28489a712e6484c5f2860517b9077e5288a1903be28b22d3c1332535148630585e90b4e17f48548d110a1e07f430c8603258e21a432d8e0106be0e2452c8d311ace1b640c4852105524e4230cd4970c0a28ca305c97f0bd23634a31860598c63fa2301c50f079e0f5460d8bcd156a133c083926f147917f62f48d8c8b4f03a42d385e925b6285428788570cbe2d4a2d3c0e913f617a42d38d79079e133c5448d4f1a4d169e32994670c5e33fa21dc803101242dc36d843a8b47130c962929d0981166ea4d8a488b030f847a545618a0a524a1dcc5e1077114c62f093a8894b179487e448d8cca4c3221cc5db243d107e1ab913a880701048d843ffa2c64aa21d3c18b21590e962ed85fc872f178c82c43958cca494a19bd2bf20bd0c16263804d28390bee7fb828902f605fc07a921c83bf15940ef8cb085e30b4c77f41df879e39b2074c1df01d209741c08001168a200c3e982f11ac60cdc182840305f50c165a2880320c21f4c8c48653060a0e548d3917d083e2b540838fe915910e565548db717f10cde6b18b4510023f6c40486db0cb60cdc2018c510bf643dc7e08856866f2d1440486db189231dca1e8c3085e30bc45a28803231a41843e981df01d20d4c00086750d8607246b18397066e0e9c10183a507290e9e90f8aac874b1f4c691857f07aa2f6a1cbc1c90d860d4c8be8107247e05e4096914306b23c341448dff1fed0cde90f8bfa860b2f7c8d38abe85e32d1440187d303be03a412e83810002358c182833705e20bee17d8395a34e080c6918be4866f31046c64305895e318c45f80b485f72d144008fdb10121b6c32d8ac5110a220c5fe914722fe17ec8bc42f1968a202436d8803216e196c96d8d8d1586159412b8cb084d3196c6b1885684cb02bc39783ae83bf077c0008b45100620243e990b70db609944bf8b89107a348c01f826916d645fc2fd85151b721e3c8d04269968a200c3e9883d216e159440486db04ad099607481df04ca072436183530bc6169a132cb4510121b6c40187d30002194c4bf8b890aca20f41e78265143249dc05a8b6884cb42dc12bc5fb0875077e0748001168a202436d8b6d03be095c5c193f712fd095e0008b6d06a61b0c0e4897f0bbe487a0efc00116da3d5c50f41b1a946215a074c0e9000206c48548f0903be29d48d38afa83bf42a449e90a9168a200c3e991a7040615fc1ea8af8836303a400081b112e624fc4ab8b4510061f4c32d820118fe09a46aa85610cea2d942e0867305a6496c8c98b8a81d306c4000865b168a200c830825703be3c244bd885701d20c149058bf681d32d144019061000219d44a7830b0b8203a20efc1df04af2c4458e8b4510121b6ca1e8b3481d307241aa8151070207fc86f83091da603a40838179119e37ac6408e9c83bf2d1440190610cb63c2442b8a012032482c5f041b184ca000432982f104ae077c5a28803036229ec53a944514dd095e000826505e20bec85489730cb60bc45a2880320c2095c85487df12f10bee000826505e22d14401906104ae0bec96d8ae085f7000413282f1168a200c83082570cb61f7c5338d1115cd0bc61828b451006418417882fb16390bc65a2880320c2196c17885ed0fbe299c5c18f65178d0bc6598850b066d099617880010cea0cfc43b826485e319d443c82f1000219d49198201067e4a8478f42f18cea0bc48e2833f11b6444c1ac88210a221e843f142f1968a200c830800112ca095c17843379e12)))) (q (q (ReplayFast.packedGroup 6 0x7e482843178cde271a10ac56d0b7619bc866821521150bc6935935680db01b45af42c383f203a211fc2d3043a08fc857425f86d23402036c06d161e0c5c613406d887e0bc40368c250c02097c600836f1846110c9dc82c319762f649b7832106d22ea2221c25f180210fc360836f18460bc40cc8c1f00da30943008c212702149c2218c170c2a309a221c6c1262a32ec6de443f80da110c61242f1947a01b4612860122720dbc6118657157610fc587917103fe22241788c290a1a142460b8c21183e0f849b3443f80da309412f8c01087e1b04221cc290b2e309a21fc25f18020d4c1b78c230be228f40368c250c024b3460f843f17262f6465d9074887f0dbc61185f104be40c4600425f97b201b489c836f18460bd41af8a331ba21ae40fc8825105a46343598a2d23e2201451e8243058a097c58785f108850dbe1b78bd880db2f645af806d18460dbe55d820305ea456c61341db8406283a036c06d1416076a18bcbd915760a9e16982a683b715b418b8b0f0be248dc2c581db11e604fc2ea43179576076c5af806d0bee0b4c0ff925b185244bc600878317b1076e03685f711e223bc5d481db161e179c55d82d316be195c0ff90af0ebe1d6435782750db63f6c13986670d721adc275862706de0654235843f0a6a032480641db9752076c2dd8c292182200c830831703f23d945af431783b616ec5038c2883b717c45d4856d00da4b542c5923703f22d7c6748c290cde076ca10421785b21d02036cabb148230046138b5f042e0b4c5878317175201b48af8c2280db2ea45218c2916be43b4949806c948717c42b6866f0b7628641d185b921161b3e05e91ce862f30042ed8b5f0cae17ec18b8c23225e17c46148b451a36200c40486db0c461384122853510ca308218bc2031b6e1f64357842117b1085e5208c01184e176c5af82170bf604c43128c290fe244bc3e98db71845085e61385db16be085c2fd81310c4a30a43f8866f0fa636dc611856d233d085e5d48b5f042e0bcc613831706d22f6218bc6670d9e0c5a520cc270bf60b642ed86250ff21acc4028bd8854f07fc13682a7241528ce2fd8c26936b26d45194a378962193c323864127fe0fb4241937b0dfd28ce55982d3160d28b635986af0d62484a515c209040e00aa08cc0e50231289e19e86710681249e28c8926944b19440f4810124e5287e0658060943316ec96a4a17a0be130c26484b323c128569bc84c690ef21dc5394a139c0e38342748dd289a7134c75f45678bba195431c8eed08f60f3c0fc85cf0acd283e16c8782941b1b0c16447a18bb6188c3d085d08a974c0c1f6428d92d6091c4d140438086336c965828d0a95282e2d08cba941346a40004a07a5260002502c46908561bf2501c6bd1421280601a805b24aa032c76b495b85a60b644ad49ffa016274218ac0bd06291c2e37f870a93fb3cb471082391eb1065e0bf819702f9074e0e980b923a527ee37f8dcc93f31ff41f84713821e1c4a2c9c3e10b25048e6a3812293ef4b944b543358c820cd2152c053054927d62938cbb186a4e047d949ef8cbe3b1a4e3c5bb0d2526d616c82d514f91e363c6882e92cf3bcc77c86211db5258e49e82d512850a960ee82a50d95244e91b802b0412208a045c5f100360824045924887cf17c410483e71d2115c62f88571040e164247fc64b1b2e3f5247bce4f119923766bb90c909a6187c25448db8d364f320cbc19703a522fe1f08a98912b2e7495e907f08b90d9e33883669127010c7ec488f895e223a1dcc67d100642dc8c68da10bf614441dc488f8d36404c85c48898bce33b48a748858a32220e29f8c7d193521fe9ac807090fb195c54a48798bde2d6a1b3c6bf06cd21de101820115bd21b61b990b490d315942fd852890bf36fc99a8dc0907325fc10188388f2b503c832820115c90cce3ca9087210a475c199484f9d7a127a41cc97f040a2a023bbc94d128a1ddc4a948218ce24cac197459b8b3624f410189568ffb393c9c147ed8e0e440a3f3ce4f23011f7e46590088fab1a9c35583b286eb0d541ba94108f4312242028218866b192c32783348f1f46cc8ff83e3021e13223bfc04326591de61ae937f08c51dde24a88668e7f23fc2604561a9361582397c4af1eb91c4e1f194568def24a4284894a8b3708148b2431f840a1bdc6b0831e8ac3166c2b09398863f195418f46f78bd6408236cc5fb12fd08ae11587948cef178c2fd94988cd3025c11b408981123672298c4bf02fd0c7e213885f1dd10c062fd8bfd0a82451441242699d4241e2124d0990759025e0ad86750aee09a404b85f30c322d144018249063e0f3c3e9883d02b609a404b85f3011a0d5432d830102fa04b43bf839f277607e46594301820e0c0218fc15b049209a404b9259063e345a124c26902b6025c5a288030fa624640838249079e20f4180d06112fe3474101917d155909260ad8269012e19d468b891924b23b2425d910a812f056c04b81c904920f3c5a288030fa620f44008fdb0cd109260ad8097039219d45a288011fb6200c1c08531098e51cc255865b0fa6195412486690aca348c3fe8301276245fa298c09702b6041c0e48b4510023f6c401838104910c7e23a8dcc849315dc84e831f0cd214c4124920d1bea2b62319c45508ae32dca1246199bfe509209bc3ed1ffa120c3f140978cea) (ReplayFast.packedGroup 6 0x6dc720809b09fe03640dc8f330a660e0c8198f3b09be04ac09d80eb1d3d02060a887511e7a112c1078ed50546190c32782d100223d0406080af1bda013c500877d227e390406c808101063ccc1ff88a11e623cfc23491088547061c0c28f3b052704ac74f426b82be0a8a107c26b1e7a02ac05880af198a3ccc05687dd1c8237b40088f41041e10a421892811e7d083e168820e84d702ac05880af198a3ccc05687dd1c8237b422586430c9e0b440088f410182354421e85551d721df4678815904ba09ac73a8efd01ee011c82d8293076a15dc1ec4555815a02bc05887dd1c8200447a0843d015633147998ded05a213e467844fb89be13ea27cc44b0c86193c057825d04c213e227dca111e7d13e61ff8f30894f37b41689297143e390406c9200893b1ba428e8a0505bd083e678825d04d6098477e8f310096083c2c38f4688e711a479f42a3854639d2232d3491d71115e75c92a71e7d112e0588d511e8e476c1f9440ba3de3a7a1e5c2d107950f7625f8f3c879744fc94b43478e2a233c75c430f809e37b216fc35d1e7d0b4605882d1239e3cf2168c0111e820af61fc8dec856f1884799401180223d2405880af1e8e168430b42a59e7a4a7c7a342a382a2055475c80f51aa506be6788d3f04ba098477e82bd1e6100460088f43054a3d148e88f3d01c23ccc1518ded009e036c720802f01be3b5405880ad07da102c1ae83b509be3cfc23884350e0a104c75c8113035e1bd468382d30f850a9606f8ed50312036c7208ded08e603040708f330546474479e804f054a3ff41ae8f3f0f72097458a4011a3a23cf40708f33054637b402780db1c8200bc03280df1daa03041fd93270dbe00447a2847303121842008c0c101c2036c72080df1daa474479e8ded005e0fec99380110dc2447479980af035e3ae40aa8ca100f63cc412e87fa835f1b8488e86df23a23cf40708f33054637b402780db1c8200bc03280df1daa03040d78c990c223cec0c28e9f01f60adc21a8f3f09f242aa15bc07d02a233220d7c0ad015e02ac2388f3f114213e424e903280231b9c36a86e1223a44fc79982a31bda013c4838efd1a9634fc008826b1cea10d40a8815505be3cfc75c81af01ea0d1c6b984731e890ac675c88cf1d3d0a960328ded005e241c874424d8aca023497d848910bd091633583630c02438a104c5fb0d3a0d2c68086b10c5e0822100c2d304021a7a104c82d17f906c634e85fb1f8243da097c17d048639c2085c1f927b903460ff82cf0d3a1fc43fc86c720c21acc13990df06122cdc17b8d0c815319bc34840539e520adc49040399ce6372c11c8e78801304fc34d80090072161c13d80d0807300248ea80a30d4a1a6c32486450c7a191c21485f104ba16441ee929b061a0c3c029810b05320b4405480390896378436e8343048a063ca57410b88ae09dc1a182530c421c6c12240098c8a3664352869b014617c400482971926093478a80a880131a6c2c3800901a340e43d840098b0e1a6c051842904ba4704068820910ea40040068325253600240a58349229a04bc1db8ca902160c3c3cf85cd036108262f8820881a3028c2f8825d01a2082634d858720721172068d1c110ea003494d800904a60b940a5914d03060344122812f0b9a11c4152830e83eb3d8439040a386ae02340fa820912324a3407a80a3262a066443c921d217e02e405d846504b61e32051c20912320d5c94680f500de07d404683cb01461a84104891906ae4a3407a806f011a0ac451583dd26d649644658dd519390ac6104891906ae4a3407a81f5277615bc9dd82b106ae082494680a30d4207d427d932481471a84104891906ae4a3407a806f0c82190c25385552776208c15888bf0e0247ec05183a8917f0d5c104928d123203d42aa93bb03ea15be55590788aab129c104891906ae4a3407a806f011a28ac1ee936b24b2375483c44a7841224641ab928d01ea01bc0fa808d07974f2c4178a2b15564dac83c439f892a3f42104c209073e00a4013801d07ba486c92c8553079613021cfc209011a0d5c2f89475093615548c19214841307d437f839f117e15bc104439fa3f6037c2534209a61e0e7c0fa86ff0412323245fc1f51b9a51dc6c2439f83ea28ac6c2420983ea1bfc0ab91d883eb07d41cf858724b2345c23a820903923732104c39f03ea161c92c820906ae246494680f5078a28aa25acdd520f50e7e10488be83eb08240fa88be841301cc05580b7106a129a0fac56f06ae244c0fa891901ea4a320fac5f103ea20bc09f839e83eb06fc0e2808d0ade244ca288209246e17c40fa80bd094e323425a81451eb9129e25391fa91df0d0419a48dd91ba041c8be875920c244c43c093cf0e9923760468357123205f40d68fe0918f06b4198488983fe3da2403c65709c11e2633285fb21891dd62ed91ca8e83032c3984265a532099425145918b221a8c32846cb8a32237235cc5191d6a3f2234bc3b7086a32a4403807c835311e40d4401b80361e22333c0690ee9189e26f85268c2b071405f45f7821e3f52156c8c71b5107760428cbf0d36077481c80a883bb17dc1878245055a014c014825321b600340a58379242e0e4c238800925a60b9489581dd0b9a2c54078825d0d9517de34d8029193e495a1b7c65306dd110e3378696887f179c8a7436f89d63f7c42b4321a352)) (q (ReplayFast.packedGroup 6 0x1c9c392913f223a3354062cd07018a0a6c16380bf05d23cca09dc1550d2d026e6f6809b00b9029616f80a51e8237b4234813a814b09740c7803b1bda00cc720802f0a66154c2a28ed51e8a06243d481551d720d747fe80f5078e0532019c011031e00ec6f68d51212e4d0c2f980a51dfa00cc0c18f410aa6151422785511daa3d1479f828704fe032c0c4846f00d63ccc798829d291d060e008803b2686425c24484bf26d902960c7801100764d0c84b85f31bda354414580a50aa23d147a0846b027701741ee40a58a8e1cea02ec03b031e14cc1129255023a1bf201dc18f0a66054401d8e4102e205b476a8eb90306017479e80a51e82034c0dc8729227e49546f640a580ba3cf401d8e4102e23b540b68eb9030605d40c781510a6600446a88ded006a032c0dc8729227e016c1fd8f4308ee128c22c855080bb47446f6803b1c8205c476a816d1d72060c0c7853302a23d0406981b90e5a1474394913f02ea00446a8805d143e4ae477e87191c8e01f4177878b240101f6214845308e6126202ec07d1e8100ee0c781510a6600ec79e8ded00ba3b540528f41027601f61fe807c8277030c94b82550dca3d1427f9270814b00ec8e88f3c80fb12fc7a1405d80763cf40a8818f02ce07040e48eb90816062c02e854d0aa63d147a193a30e12439495684df09d23ffc79f405d9bda030c02780651e8201f402e809b88d20b7a03ecf411bda030c3758cab05bd01760c586d1013618442118ca505360d9418583771e7500ee01d80c31bd900ee0c780a51e86017474f803b02a214cc0088ded0efa3d042a98ed526aa1c9c88e807d085232e202ec0a51e86063c0a8853301e647d47a28ded0efa3d042a98ed5031206e4394913f00ba4a5a052c13b1d3e02946f68eb9031e14cc1fd92970dca13fc97e91ef1da902960b38ed502763a7c01d8151031e14cc052842900fa1bc427f81b9030e1d4c79d40a582ce3b54037803b02a2063c2998011052601f437586f10d7a13fc0dc80a50312061c7a28f3b090622841cc87611e7e187498f4293887a0a8c7a0413b807605440c785330526132c7a2813b02ce3b549aa8727223a01f4214843511423cfa09dceb901d6062c241818f0076054429982cd00fa1bac378809b09fe04ec9aa84df03563b52166c43505bd0a4e01d815105261bc43a5807d057b3d0421482a388ee0044251429382a2063c299902d09fe4acc9aa8eb902ce3b5202fcded00be4a5c90089852382390212ac0d3005e4a5c37086e5223a13fc03e8cab25fa10a422b4225802210a421e93431c8107ce9648930831f063c7a081f31e86095411289b884d7132c1354225844a0ef40c78f4103e63d0c29b826b8e9e3d12130c1671abd08966f6818f1e8207cc7a18f3d179a089424e925484ab0ff46f642258a7a14dc76a90171e8907ce112842903e508960c78f41097e3cf415e8ded006a495437084fd07ae0edc16f420f87f200d492a842b076e329a0f9c18f079a3d020ded105139d06ee8d98ffc836f11dc6e6418f8022400a0a4c11101f21302060ccd904324d12041d0271e8d020667b865880ff11b42358f491e0a3d1203dc43d0a05017625f8f3d005e0fe41ae8f411ffa233c79f8e4f1d72054434b4011810639046f6804f01b23ccc0408f4500f63b540c480111e8214ec02e846b08960b4406080ad02923cc403f827b120e287c36f86e509fe32740de8eb9059a1c520a4c04f031214ec23592d1221213fc89f81bd05b2287a03fc44b015e01fa041c0811e8a01ec76a80111e8214ec23582d10182020c24c87ad223a052403e802f1bd905260a48e7500f63b5402e80ad02a20554232408380223d0421e80831e7905260088f4101023d1403d8ed50a7611ac16880c1006e057c0958f3d0106337403e408380ba00447a080b1085210c427b8f3e80f7112c05880ad015e1f7406e8e411e6601ec12e82611e6201fe0f9825480f701ec37780ad015e02c43ee8e411bda00bc02e80111e8203043d3831300fe3cf479f842909ed01ee05680af01621f7472083cb1bd9017604084df102e01740a8844b015a490a02ec0111e8202047a2846b08960b4406080831c82052476a80dd1bda3ccc0c780fd1d3e017495681b71d710176017804f00ca1c5c873913f0de2089402e82c700f506de06e8f331bda0b4427c86fa81fb03f48f5418f81023d14225818f0326065475c8e9f1e760cac6484149810639040088f4101023d1423582d1018214ec0958f3d0162473a095c43d19ba1d2a041c0111e8202047a2846b0896030406c80d71bda3ccc76a804f010604ac79d8383054206ec1a38724810700447a080811e8a035c76a853b01b23ccc6f682d1018202c474f93550e5244fc50084a70c423cf429585a11e91020622582d100223d04060820f1daa0a8c3a88f3d1bda280401a86df0dc21b9404d911d09fe052475c80810e9606dc0dc8e410a6603648198f3309be0e0c09d8f3b01d60a4a040c0831c82083c76a81491d72054c73a8041089603dc040811082931d4479e82d10022083c6f68a010dbe1af4040844b1e8202b408081491ae613ea041c7511e7a0b44008820f1bda280436f86bd01023b542258f41015a05541358eb91e7e04040a484df142102060408eb902a21d4479e844b041e3b5415182d100223d040608ded140200d43be86df0dca) (q (ReplayFast.packedGroup 6 0x16ec8218971216625cc4bc848f222e142c4ba86d90d71060e35f84db030625f4054c5bb0151060e4ba86651076060c8d98f39200a12cc2578a2b23e6255c2f390ee830725d433289730bca43bc28891f3118212bc78340e389d62d343598489071606b494140c58cea178c4bf80c50aca038c6c5835303f251742f980e8818b26044b7897f0bf60312071c9810cb6038c4ab415f82be25c20b9c0470291057e0b988090db6057a0b9c9ef12e9057e4b9943d12fd0536051895705a6179c2f78d6509120f84a0b413b8c82193c2598332825f4a544f9411d9c7e391411c8dc6823717846c64119a7aa01b2084c9cd252224ea053c59b014d04168d9940a81ff17ec2f9824c81fb468c557810481f74b5c1f088f900e1036e123820919c5032e0bd934d01b6032a07cc65f207e134c2448405208903ce2ed85fb1a85010602080f502da0442073d19b26f50396072897f06a6255c4b682470b3645a2072c97f12de039c072835f12d9039e332897481cb1aac2ee830081c725fc7f6893e818b03144b640d386ae023409793ca819f04cc8ab40c586be359a061c65703d502961af85fb0cca438a041c707024a03fc262407f85ce083404180a501860314854807f019b0b541698a88818b020c05285e30186031410682e706823c3c16c8d1115b903166888a6c8187166c05240a792ca25ec0ff894e814b26d417383410b823dd2041c2e7041a0f4c4fb807f86823c3a02fc80712fd01762ed85e71665013e3f8843e8077178412382f904bd00ce4908f7300633e2c711823d1e5d00be35586a70f561f52008c05d1daa00cc7a08011005e017a008c0331e8200ec0188f3d1bda017476a801107f61b8c7a1402f80663d0401d83ed003a00bc73a8ded00ba3b540088d51009e377c94b80cd1c823ccc065817304c63f62027c06d06ba3cfc237804f00623cf41db86df0d7a146c209404f857a00ce1ae8f3f00623cf46f6925500661b7c37085330d7a029450885151e8900ee0188f3d1bda0d7479f847709063d047a283f924aa00cc03686df0a26280a018c3bd00760fb4865907f00ba3b546a8803101fa094419a80828063120c7a291d11e823d242338e9f009e00c415b404f832637b40678f49009e0d7479f806b005e39d4798861d0cce0aa489f91dd1bbe34bc28d8491082d00c62418f451d3e064c6f680cf1e9202ec05e804f00ba3b541ae8f3f00d600bc73a80310dbe44fc368932902323cec1858cb48063120c7a28e9f032637b4067802f1cea00c4027805d1daa377c03f8f3b055e124451081e104ba029c720407f817a1da201dd1d11e8e4a7c1de835d1aa241fc1f6803b0b4a167425c80bd0ca2275c9c4861c80bb0c3c03f80c51e8214ec069835d1e7e11bc0c4806b005e39d402e873102a2054c75c80c31e7a0d7403f8511239e02ec3d2405d81ca3ccc071829b018a017472080c31e7a01140088d51055e0aa479d8f31199a09dc22d838f05d503960628f410c42038e7a482a50187031403f8f410a760d740618f3e8197116499c8b08818b474401792291ff901f602783fb0196427c03e407f80fe3d1202ec02f1cea057c02e40c3806637b2052cd2f0c4e284204dd4050a4d01fe24183ed078e00bc3a884c680c303ec8f5405f88223d1202ec02f1cea01747a080c9005e39d401b8ded06ba3cfc0848caa80bb039407382b080b7137c7ff403b877a0fb42418f45017641fc7a08ded1aa23d0c1fe806d09963d1c74f85a50b3a481a019d255023a2812017c18f005e016c0198e9f00762f348f78559034e41da01dc47707da016c01793868067016c79e802f1e8600ec6a88061004e03dc07c80f51d7201fc6f6803500ba3d04019805f0dbe1b4413592b280bb37b4030805b1e7a354402e846d0b563d2203fc0f901ee009c02d8f3d005e3d0c6a883f70135018602d8f3d005e3d0c03083fb1bd9018603f8eb900c237b476a805b1e7a00ec0c7853300fa1b9427f92fd03c63902030c05b1e7a00bc01d818f002235440528f450a9e06742a68f41044a37b4030805d1c8211b484b93431e921cec45a873f0805029603f8eb9005e3d0c0c785330996147c9d1407f80b600bc03f8bcd268d01fe03f8f45005e3d0c265805b1e7a063c2998ed51bda01f4372850109b101fe02d802f00760e14260407d806a4c9a02dcded00b647447a0405b80b6390405283bd00c210c480e8f3e80c300bc7a183fd252e1ba428e86e509fe1b8488e80c30076063c299849908d611b42348f451e923cfc6b98073035e3ae479992fd00fe3b5202dc02f1e8600ec008909726864b9c22984291e823cfc2348ded019e0ff403e87af0f5a44fc69792b900b6018477e8007238209ec20a9201253e37da052c3bd005e3d0c07180f301ea3a7c75c818b014a3904135811b0e2214746f6807d80764b9c7a08011268600bc7a1818f0a66033c1fe807c814b0ef40798e9f01ea3ae40c580f901ee038c0178f431aa209ac08d902d0dca37b494b83fd01373d047a3803388ee40a2017c3dd014a00440c78ded0066390401780c300ca013c2998d5101363d042a9854508ee3b547a2818906ba3cfc23783b7086a04ec75c806f029a0eac0c1879b022644fc37a80c506b5060e1c08f3f0076104c26f934903423cec1c190c71e650536061802f02763ae403784350312013c0088d510e52) (ReplayFast.packedGroup 6 0x18943f8906100a500ce0dc89a505b2176c08c82eb137a17e431287f10fe61f4c83090b70da635bc2cc8405130e19c40728db71cae26ec1ac800d006607e4029c421132900ce2f892d500a6192c673803285d7269408c81b905b20bac4dd82a303f203943c1899485d717ec0dc82e9918a080c07242df840606e208cc9c105be176c08c42df8d3a0b7c0a889c11092211c5a285fb026220244008d671a360b1415086db1fb60d640ca81b10c4626e406a846b1e1a1cc44d2838913290b7e4e08849108e063449842d1a00a00020c6c5db168a196c2fd81311b1a20249f48d671a360a8428786db031a188a166c2d902610b1e2f4850b26bd0af61b4913285631224288937a82872e7c26d8bcd095e0efc0a1889f0d7e22740b38b5b250603d478392c507921a6c9de83df103616242c184a323fe410c05786430cde19c411a8f808373060c4a789530aca17ec0dc89470a5225120dcc953056e0ac40c1894f057a136c16386f7095e06e45e692f907610b1e4a980e50306253c4a08e5d01fe24f215ec9530562060c4a7894d0a1a24a43bb80ff014d0ade4aa8183129e254c2b2865b168a32c44018801079e039473689408563060c4a782b1128e25141ea863912a50ac6157894301ca060c4a78655056225041af88dd125228b46c842b181ca060c4a7893d014e17ac9ad42af8306253c157893d014e17ac15880e4855f0adc4aa82af1252060c4a7865511b6252c4a985dd128245044a442b783064fb44a742af81ca060c4a789530bba0abc05382b18e6e2502157c183129e254c2b2856683d745f4072418381ca25240c18955128a27bc4008fdb10121b6c79b8833106207ac1c089530f1251b44a583b9128107ae0c189451286255479b895328a625020c1c18303d6251c2f784db07c246cc1d191de83d725240c185e50852199435f84db128a12440f590ef12a219bc2dd904283d7060c288851b0aae23044a584751031060e4a4894d0a3207ac0c1894501ca195c0c789510ada16ec96b82ae831f12543328519031d0abe252894683d725144a684d11291060e91e895501ca25340f581f9055e060c4a342af92aa039433e880320c21fdc1f0910685531f2c21042a58d3612d213bc50f04ed0a8e2b68a18853b23e4a43429b83423272149c3c508fa323c380428b8bba1092143c35705f5095e2ed825684ff1b5c889427b8c8e518213bc5ed262509862f38810848f176c2a042238ae2440210ac5dd28d108062dd8215162a17c492041b5836a0bc20fac4931029063606a846b03e9038e0048222814b0b6405240c785b2038a045c97f007608041a985db01162e0c2b285fb018e15242e786db24c220f42f9825716d5031e2fd808b170615940c680c716d50636100803b031a2e1c0458b830caa176c46d80ff20e211ea0c6c08b170600ec10083530cea091c2f9945c811706341008261225e2e1c045803a84c300ec2f8818d04022e142fc8261170e0cec65d8d8f1d3106360c68b87168217ec44c899c831b0804360803b031a2e0c2f8835304ee2dac00486ac84ef00ec0c68b830be208041a986c1259a2de45b18491081a09ec1e7827684f700ec0c68b830be22d041d18b850fb62a4a13bc03b0be208041a986c1259a2de45ba9067088106365a08b750cda06342ed803b0be626741b4830084d71f04452420192fe17ec2ed8b5704022d2c72b4201a3d22d5a06dc66b0c0209da027c66f0b7650842c7403b809e09ac5c3827b16ae1b645738a9312fe26741008b83225e2d04844803b06d218ac06d404f8db22b9c549897f170a26749a590b7009d09ee573897f04f62e14716899c84f725fc57386d91526463c5c1826b170e16ec1c082e705a64b645b5849f16c612447c2427786c64612135c97f15ce4c14549426386d2036a045ca93133a2d1440686b3271e022ca408b5681172d14401856d0ca622e41318a1d15ee49dc5b58b7901161a6c20e92f32811098e5a288090db6028c5b5897f287a2d8a130cb850b2e25fa123cb8716ea197c5b5897f0bf6091a0c6cb6b0bf60632123c5650bca19e421d93c0831b1594063c52916c500f610285650bc20bd412384211b4633d43af8759007a09d42e79131114609b42e985d70e9a031c0ac8435055e11c40c6910c84bf2f3484a8ab484ab154c4fd424d92b6258a112c5e304064ada104ce7f0d1e3a0a0f5c00109ba40120f1c67327b507861ea85e9040634d4a3e41c1895e0ec4228949483732e7c26d92b4810302047a641af8bf61ae20d5c65713c604bc2568fee8327195c0724189990e267a0c1c5e52899057e4f2899f1392142c39b414d86aa285a072c0e51302057c07289810cb619e44008fdb018a25ec1f085ef1d2235fc0a68183031225dc4ba91b912fd062625783ef156a404c74b418381ca260432d867910023f6c28890f712fd03960c180e512f212544b840e5831225ec0c1848912ea199426d86bf26f64eac9418971092225cc0c983cf01ca06ac5cf84af04c20ec420287e512fd03964bd851108fe25fc2fd80e522324cdc7f180a683272f3483b4189830612240c48971092a12444bc897309b64dec8d98764830725d433281af12f6060c0c48979250a064c4be41af92fe178c4ba86650bf615948e58dc10a2250048f94193a22e063e442869d21dd062e16c8ffa829b053449f41898cde))))) (q (q (q (ReplayFast.packedGroup 6 0x471200ac0430cb62784658867910061f4c32984cf10020a2c3e98d23007e0f3c2b290b70546039442889c51cda0bdc2198014808726dc0c681b50322196c33c88090db6200c36384cf05a2010c3239155027d010e4258ba5099e0b440fc804309824b141ef85890b0e47fca12923704024712021c84b174a133c16881f9096212cc51591c504024ba482581c9284a04e402192ce84031a744d58859198e3f4a0dac18d136e133c33a819111f20b440688f390f1e079435086c311dd06464dd84d518a906360da81910402197c26a867910023f6c0c689390f1228fa0c6c50913c2142432f8679100642dc26a8ad710a20632100c191023106d60c884cf036a080452a8a570a0e05cc52342018a1e142461b817318a906d60da8191099e1354100850927ce05cc4878911031908068e48934836b06444f08509127106462678191179a06d410084d518ba29641f0850f187908064dd8a4507c250d20dac4cf03222f341e7905f020e1a7432d8b4510061f4c2bc86371a7625fa0d9d4831375064626785fb23fa0cda0aad17d1339023e3f3808e829f0b644d740eda632259a03ec921037101e66948e0880bf08745da404f88422672007c50d0a321994299804f08521794249805f036a181c304814f094a41f440984e5091a414c1b691310bfe18340d987e10402127c0a8807d00f2055476687b71d5606448788743001e03b4127835080fb112403e8e18840310a466b93730402120c29742018852068c0d382011d26014498e90f102ca003c076807926ed08060a8815302aa0e9c73793431c49053e02784290bca124c0da86090c0e14cc1008cd7029e06cc24193310a5e36540d181a706d234641d38cfc829f14cc100804f0852335c2498151029e34ca100c04f0852124c299851926e906d628c86652081017e2fd887300be335c2438db280bf36ec3b98dae809f09cc02781b5056235ec100882521f231e402f8c7284e7013c0da850d0a32199413985db0bf643e443988250caa195c3de926316f509ce02781b50a1a146413985e318da04cc93193f322ea31843de91a506be187c3e48c151b6a14fa139c9e113d6017e32a9140809f013c28685190cca017c32a85e320fa21cc1af85fb13620abc912897e80bf06d415889ed036a013c28685191376125426881af0a7e0e543e4835f182a236c84e805e84030ac428687bd0e56498c63741b5809e143428c8033092a13440d7853f0f9241840a8897f28de45f20c7c1070539025624a8032809f02540da804e812b143404a8b5d128a48944dd40958a1a146424a84d10a7e1f243958b6d1ac6201a027c2bd0a1a05440278bff092a13440d78c0a809f063c2b6866f0b7614cc360912f040209cc2c6858f25aa013c34d86ab292a43ac90482ad01290af64e682b18a1a1b2a0c7c0330562143424a818f09a206bc62942b1949e063c51d42738a3214cc293856104e6288c1b49385104a10b452884e10bf636ec8ac8d9a84e709cc299856102664fcc63085fb177109ce28c85330ac22ecc5ee93851056184c60c8d9309a214fa0c7c4d1031d064e691897e8287198c24a90ef0d3a220a089c999002626743328519006612543ba89a080b31344019401381ca004c089800709b62f345cf83cf07c2041c4cf8d3700b1044e4d0801301ca001c089819309b6050c0b9c3e114ee05cc802419381ca004c08989a1000e1afc26d80d10287267c2ee831f00b1044e4cd89a1000e1afc284892d09b603444cf8059040a0a8c3e987f10bf6219c89b84892096264a068d1b30bde0f8479c84c91d66191c0ba82c880b3034400340138066265c0c980071342177c434899f0bf61244681850f0a0e24b40a1899a800f09cc4008fdb10121b6c2e28803216e26644d1865b108220fc01984d5134243dc5fe943d074a1e24079857b0a46125c1508611230e0d6c36f874302260ac450884130802001c00983bb00b2459c169876a8563210413988090db600cc4d083a510023f6c4d1865b17fa266426a857b054243dc291883f01e6125c8c387430bb617ec40190b70ba224ac2b5876b087e06e2151d2df037109ce5a289a280eb0b6403a414982921322068c0d10372080c2bb827304060a8c0ed919713410a8e4c9938d136109ce2f98e9911b60c3430181f324ae3e541f641f38676021208cc9cf0a1224ca068c1b912be03446db896881a315dc84e87d10fa63f6c3f8866501a217ec4b440d18c460ac435b405385be0392019c9bf00a6261c2fd81b90066257421f87f120c242bc07240538bf606e4019895d05a6176c08c843f0fe21f4c3639061216e4b7c4dd8053137a16ec89789a505ce35f43fa80e503fe437c06882730c6e10da029c03312ba06e421f87f1216e4d2c4ca4033823200cc360835300a617ec0f9833b225e32ec6c788fc83e717ec0f9898700a606e408c88270da616640b089bc83e7261c15e899482c30804151405381ca06e44dd8db704061f643578052806706e44d28033137617ec1744033806606e44d282d90bb604642dd89bd0bf218943f887f920c21acc07286571a1213840f98357132a058449841f3806604642dd89bd134a176c0dc82d90bf218943f890b71ade10140728e5706b2003417581f90ff21acc68485690ba6090c2f888fd1c8e0a5c345868903e63b844fa42eb8bf2176c4d281b905b2) (ReplayFast.packedGroup 6 0x1b04054802328064a1c39a81b500161a1482e806d06aa03f407082ff281a01ec7f98527006901ee943873505fe0f3c2ec86a300f6516c20f80a680f7039408991bf02bd002e82e81b90006038400586c10d2219bc24f8cbb03ca30d4065400b80a20d54360800b00f613042c485870c0a1a4203dc00b00a21b0432086470d2216147f9400b80a21b04106860319ee024426084c90c8e17dc3e78ff30e76079c1428003179a40249d7825d01c206e424f807b0a4e0fb4233800b03c637ec9da8dee80f703848b6400b80a2132482e81b506aa03f40dc812b026e002c70c8f5504763e0a005c15101de03243d3839302ce01ec37587cd00160edc3088f7f053e3d4209bce431b8a08ec72a412b9c263d3c11d8f7c81df0324095807b076e333a048c6030006012c1f4405180a2000c048804b01de161c3a340ef80a20244360869121d618f4261801b0df21bb42c48e98812323dc02886c102961be4264405181de0cdc0708003037201b4360805122da132472781370122052e05483f081230394101916d012212b44ee41379e563c8c6f4811787f600ca048c0e50cae078410189dd1fe227aa028d05d0d82000c028809101de0cdc07081b9093e45b41e68f271c3208e47aa40919ad646bc054873480a306d4077806d0d8241740488117006a014433785a90d21045e077833701c206e467d811723a245b40198de907fa3c9a08bc1b919f6038403686c100b2022c101907f01522792077c0e101de12bc29340efa72e000c26094950a4e0386070806d20ba50ac00186c101de29c401a81170b46190408cc64f27fd045e05492bc81df1b0407780a90ead03be00180e10b4612c43a740e180061b040e480e081973ca46b5803080a308d405e81ee8007039403686c120ba000c02880cb279a00d40ee874e8197032c00186c106ba03bc538855f09061d3c0e591cf21b903be06580030936010a065c003236604da028c2512512156a023c5ef112900d61a4834509960b5a001c003006a006c0288581008e4012028c003006a1be40dc806d0d82417401980cb0406029c4c7835300a20462065c1b5003641748d980ef019612cc25e8403020b0d747fe845e81970c3436084c1020a03dc0654115815e47da065d07f0cde409c34840358992130c32393cd07c20f3c036905f0006044c05384210ebe1d642a487bb006a24dc4f2926313b900d684e857e80071b041aa8003098613249f0845b1fe9000e03683550d82032c0dc8035000600cc028c4d113ca457c4f34003806a0bcc083905d036a1b04077878f03ae01b41aa80fd019606e408c820d0006029c84e82f30cda3a6c6f38e5f00a2045c08a875f0eb2044c2a487630436052c4b282a713d5052e89888b70f66015402b865707a20a2c183879d13ce18d428b84cc8007083408381b9137621dc0018224806b041c3608355019606e4036905d006a04645a183090ebe15244c78d23132100d688d8032800706d482e91a31d3605440dc83811bce00d49528ed107260e840b881671e4233ec7898e3d1d6e0ae40018f0a82330d147f140e1a096087c25186c120964ba41aa905d015e038499083ae81970b243238f3880db06e4072814b00da032c101905f09920f3c08c90228297052c360866f0d2216ec4e9406da0ba052c360866f0d2216ec072810700da0f3c4c481b313a501b6065814b0d8219bc34885bb0df2393c08380e500da417410e82011312274c179822507f60fe47fe8f24843b052c360866f0d2203942dd820313a508066f38de307ee3ff46f241e181ca080c4e441bd8b0a16f20a5c0e520ba26240a588bd0ebe17244ea859913ad052e08383f120fe2332065c14b0d82032c348866f13a9032e82e81bd019608042f985ef03c108063608355013a31ec293916d0691032e0da83550d8241740e4821f0196391c0ee827f07224852065c1bd0392412c31986c1043e4ba41aa80cb034634b20f0c0e51312257c4e9946513ad06f6036814b20ba27542dd80e51312270c0f089d28297165403681bd0402052c2de420186aa1b0482e86910c7a4c540f2849f0392087c13241e5a0fe38520a5c1bd0d82028c2f8814b1fe506f60f2905d131208fc4af414ba0ba1a6c0ee9009037a052a0f2d05d167a2d1c6ac41e383c60fec1fb8e1883c73ef41fe8e12836b37c483f81b4839b115424f41b58d8235d2061c5e7018506ce1798224831b4f3424f40dd9e3a08e470640d788124a2a048d05d2855010e3fe83ec807f0d4c35486ab0d4a3fdc9f283ed0d5600fc35486a51fee393c9158602807f1aa435586a51fee0d4c9f280430122063401f80dd039a02cc9f280d7096e064672783ec831b4f943bd828f04b6035e01483ec81a3289c82140c58caa21f2048c3530d521aac3528ff727ca473a021c6a90d561a947fb835327ca010c3f383ec8087035c048803f803a0fb200ad129002a176c6c64015936e0054267905f020e196c33c880320c203948be8012802b005401f84cf031a46cc02183cf24ca031485491c48087133c0c6803f00661354334884b0f1e46cc2bb869d0cea158c4ea940303c500fe26789b7031a00540d9867511f20b441f283e101a23ce493d81e50d421b0c4778236802b00542838ba4802b133c4db818d0cea0054a278236802b063400a80430cb619e440190b70fa61a744f094690546)) (q (ReplayFast.packedGroup 6 0x7e0098069136627cc072885b003e00f44b580e713da04ac09b40e780d226cc073801f06aa1b0c1648645235104de07280691366007c01e896b13e627dc1848113051a1d7c3ac82f504ea44c413693f5069500f636180a31bfe4c5200fc007007a24ec07389f301ca04dc4b5828d0272052c3af875904ea173c898801f25c227c40ae9293114627b20a5c03d03d504e64f985e10eba039209bc5f300d226cc1a9893b0d8604da01ec93b00d226cc36189f301ca216c0838a7713da044c01e896b06a617cc09bcfe3259a169c4f140e781ce001a088c08d247d039e07282f500d226cc361813906a6039c7f2814b020e27cc08889ed03f245da073c1f901ca04dc3ec86af01cd052e0a5800682ab10141e78218829703940fc89f3022227b42b285dd060d04de08889ed13e607e42be8137139904e6088820c826f0f544e0403d802600f2095c03d022504460fc8111026e1d7c3ac904904ea44c400389f30bb601a44d986c301ca195c09c8353031e17c4966812a8273039417a89f300d226cc4b5828d04da4b849108271058a0d640ac8f0d127504de0fc812f81ce0392088c1f901ca36c403489b302220d4c2f8812f00122832097c0e500d226cc36192cd13e6176c32b812ba35a109a088c00712d61d244f981f904da0b4c4aa40e78842044a04fc113054e255204ec10701a501ae6db895480d3001c4aa835f01ca01a44e68a0f190a076c0fc89f1252627b2034c5e506be0b648c587850db6492c019406793b227cc4e689e3025e3d4c1354065a77a2c52031c6ab08b614c200fc5e1223d004e009801f0cf2196c009401f803e018c00f897e80c7200c8c688b711c1007e009806b00d2360c5a240138026018c3f586b1013a019c034801f11d22a8c46c401f8026007c03187e90c1e0194296806700d61424279862d0bb6204a031c01300d601a4031892b00cb019c035891709ea2412031c7c50d6202740338069088e068a00fc01f00d601a40324013803e01ac034801300c60196435811100c9018e033806b00d2143403181630e3e1c742e7913112562a8c4704063813a019c03488d111da176c0da40138026018a032c01f013a019c03488611546218a009c06b00d224ac3f586b1002602740eb401380d601a449587eb0d62019c55180131339018e04e813700ce01a447088ed123e2a8c1af86b1120a20b433286bb0a22136c073401f803e238c00f81550255007e04e813900c6007c033806902262a8c1af918d0f020e1c41982cf106d018e00f889111a2019c03488ab1b4607fc440401f8296057c00f8e3100ca01ac0348e4b00c6398c39e839880c701ac00f806502be027c73581c700c5027e0af801f0296072c032806b00d2027c72541cb80ca01ac2d08e688297057c00f81c700ca01ac05e8e311d1a398c242806b00ca052a00fc01f03c202f405d848106fa072c0f141e1803e057c0f08e2b03ce40ec4178aab20f2009c07a91d31232103a0f3c0b904d1078e0af8e2b00ca01a4661801f03c646441bc829b105e19c43ef41e380ca057c0348e51038e393435a8e4883c3007c6f081e3103e072e0f081c702be019c03281cb1c65078e00f8dd4838f007c293414b9cd6018e35a8e66803f057c1ab8063003e17cc97b84af038e20740a2802b00f60b140cb81070226052c04588ab124e22ca0e3c17b102e0674397401f803e071a0ebc8d1116e22aa0dac80f1155057e033806b00d206d4046801f803e057a0e3c06700d601a40dac8eb123e24ac3f586b11546267200fc06700d6019403484450f4644c400f81a391c22a8c476415f80ce01ac03488e511f624ac3f586b11546235209cc09d00ce01ac03486bf036a0d5c0af93151c8e04e414081e31d82136c0eb41398d7e057c98a81391dde4eba09cc4db02be1afc98a81390aae4aec65c413980ca01ac0f18e3106ae057c723827d1c7209e4729825d0a6605440d181391cc6079c1258e37038e153445a8e650c4239aa0f3c06b00ca08f46e1413982720aec64586711e99078e0af86bf262a3bba0f0cdd51d1e41e20afc06b00ca01a434d8d6d03c2330c0af8cca83c335b485f869b011a16d490b825b001a02f46a241b5813a06d20ebc6bf02d24a0c10f8fba839738bc35a8e34836b019c0328069036a22ac44588a704c21d148988aa2836b01940348845106e210445b876f04ea098204ec09d026e06ce26d800282bf3a3c15241558ede173c034806b12562492095c8b71185027604e812b02aa246c033806b09e21454492806b0f810556033885302aa21348cc87c50d6222dc42041558006133c03588b3073e22b20a5ca39116d04ae04e890b1202019c035808b133a22dc3b8860f09e9027609b809d133a235c46986650a3212543ba88e0813b1b04095809d00ce01ac03488b71b461db43b790490b8e173c8be87e1020e24ac0fc88fb11b6351c41c8922825701ac034808b0256247a04ec26f11660274007885c826f01ac03488c3124a238c095c8b702232f543b7401f80d601940348445112e24aa00bc017003d03f61a781f481df03948be811281c3055404540cb877a40f2064d1cb0bf618bc6e04091a74e0a4203dd1ed053101b692887d480a3403c1084035a4023e844a2402380563b9c088400ba3860eca001c00b179a0384001849f0a4e00cc7b6916d03c5002e028907f0006) (q (ReplayFast.packedGroup 6 0x26ac10d808f003e068c32b81b909b6031a0d1c1a313ba086c047801f126a143c26d81731389068e06189ab01ca06e40ed8112811f023c0b2cb45100619d40728239056d023e07289350cb62774047816511f20f8414e92f311fe041c79c84cf0cfa200c4048d3b216e1b6c4f086370bf61e820b2c1df03f22714287816481df1caca2f8c6c818703bc061822301de030c10e8067168a200c83081a3165650645f841a381de030c10e80670f2a4baa0c7cb2d215231b2077c97f043a019c0618ae5260a2a42061c0c3043a019c5a2918926fa063c00480ef143629fc5b440ef843a019c061800903be07e432d80ee831f063c10e8067168a200c52e938b0345063e061821d00ce2d1440486db10061f4c39582010be619dc432897f14c22fcc5c993ef0eb5030e061825d043e08740338b4510121b6c401906123124df41c0808b14b6242453f8c3f044a065435a899d01c20dac083829d18ca08e4593818f25d908965a288011fb6196c5fe8c688187030c10e80671a362d14401822512fe18046388021159a31b411cc2030605089610e917f00cd088e10e8067011f196c07781f9011e077a10fc21d00ce2d14401937d043e4bbc15885db18ad087e10e8067168a20047ed8a5521f2298210ec1b30437276c08989cf001e24d210cc1f32799056e1538ace81f32cbc5678b8117ea0a9c63940c3818603e40334143a87a00ca07cc0f902b6050c32d821b11f20a741f0800925e623fc08384c1099e33ac2ed8219272a2f1210dc1df03f2215c2f28b6919d22eca07cc15b0286086ca3180f92859086e14e8009020e41c49ca85fc8433286c04582b116e5056e019815b167e2bbc5dd8b9505ea418c54e415b828603e4072414382b62772061c00309b6273c07289db0a3200cc49a898b0a1a06e40a189df018648944b0816113b9050e00184cf028508060ef93d321e507d61fb803283df0d7c1e141eb897e24620f3d1230115078e1c481ad03c30d7c19841d780121b0c0cc93bd1e1a0bbc0a54185a7662512091c1b9079a41b47b74037806e06143b3408f8bde4a4c504812307c2023a0e5d4630cf650b20e3c355038a493482340e9850603a20d5cd6901d1013e533804e8347194c93b89dc82cb17941b74163a71e19ec87a41478cea4fe2034c4af162a1f5c03481471541013e027808a81a3034434c40fd81fa328a07cc2f30cc233a40fc80012786351a071ccb10aca095a066c1950199035606a846b02c903360d1837080d70d64198400980124c42010c021168a200c830856d141207e42108675000d00862b68a090ce62d1440087b310121b6c010806b01c60f840668ae315be071c26a919c81c723e42b68d97040e028c004829d1c9e5022066c5ef0bce03343148489282d01ae010806b02c62d4c5a78b5109aa12448a48a8880d725fc03580210ada28243398b4510023f6c40486db100642dc87b81310a220b14071820703561a6c1e484af28660fbc2ea822304860104958829480d700845a288011fb6202436d85f1002a25fc777806b01c70dec570406ba1ee15ec28882d5103246da010c0f90d8600842f883532622038c00a897f29521b0c6cf843906b20724035800c8043072c00a8020839715b45048b15039603e45a288011fb600544bf80f321ee075c24485110bde1f8ca3141d792fe1b0c07990f7091214443f1855d28c6224c1f08eb2839719cc44740f98ada28243398b451016184c045911101f2448c0e5888f222a3edc29f41cb811603e489191110ada28245a2880b0c2619d410381cb115e14fc4588fb711fe1a6c2ea910a8397022c33a911509ba0b8a07cc56d141219cc07c80a3053a00248f190c281f34444045856d141219cc5a288030ca6223c07c85e709c21414548947b16c103e657180f9038f223c57241aba36e06d428d81ab151d06d654881ab859a25fa0d1c13d02c9004e0098740831f004c93a41658026461a0b1c2d5026225fa0afc3e31fa9057612c800c82b3473c05d812482ab179432b850b0926340a0a5c5f10012272a09cc2c90b7904de18b86a7232904267b2948481df19e44019061061251bc33c880320c210845178bf326022f72073d2db1599035e42c913d1609027e00083e522422822034cb150fae035a033c01f13d2039432b89f300ce27342ef850b09d61abc03484dd20be041c077406993e6007c4f48067139a142c2ef80e503562762033c01f13e6039432b949d0bb6019c4f68069293e3c446818639111a25ac244815480d3019c4f6949d13e603fc4fb828d22d1019e4f980e500ce028c04f896a80cf27cc2ed801f13d2039432b893b293e29dc97784eb020e1fc4357803306123a2c0fc929313e1007e00f806900cd01ae8048029004e007425888ba80d31a6c00f89cd019224ec28780e513e6177c03489b30d86195c21386cd01ce0d4c47e806b13d9039e4f985fb003e2734064893b0a1e03942ef865701ce04b44ec866526c621ca073c0c9003e04244b589cd1276143c072865713e6177c275863b171a171c0b28107095e131c1e78033092209da064c9f3003e27342ef806913661b0c0738137033212bc09c83b107de101428880330922032209cc0e512d627cc0968113051a4b843b782751112255209bc01f00cd04ae0e486c3255604a41cd40e793da27cc2b2801f139a527401ec5290065) (ReplayFast.packedGroup 6 0x7240bc812d22ae001a063c6c3012e194c57984e117860d540e484391795027e33a8097000e027c1b4898e813f033c40180970066520c0728675018e04b404f40cf812e00cca41867c818f46348a18006813f12bc4ac401f803e01d604b86751d62170426e8146803f007c01e81c90d860d4c03a810702fe44940748f0d06b23e5469885110946157203ac01f168a200c830803d01ca025c6fa8b990586397a01ec1c90d860d4c2f98111262a02349f894a925ba42fc1088360803f0d4c072801f007a17cca54801300ea2d14401918d019e044a03ac0e5003e0d4c01e85f32952004c28491a51b1900f604b81df03f233a45e5944329160dba00fc097145229a41798b45100620047ed8521231a196c1a986530be652a4518801311324e141b492c30b96050200ec6710d25004e01e89ab0026000c00e801f13b6142c21484cf013d007e0d98012803b004c00184db138a004c00f801d018e000c03a93cd010a1a3c09f4075803a27743ca80d30212195403a8b3e81a700743af87590a923f6c6918bc517e610bc9c240c78d82000c1aa82c9014617bc07d83e10c8e1a3c263879703ba05c4759401d8026007c06383550d8201dc19d837503e603542ca80d30592035c24f8ff3277a160c2c283f1173a0fcc014801d017a02c451082310126241c72c8abc81af0d5436082c922260e6c9dc80d681ab007c00980c703e601dc19d86c106ea000c267835501a60b242dd8c4316fa179432b80fd18ce444c9b7839b277221b2069c9dd003e004c06381f306761b041aa80d3043203541d682870765035600980c70bc6195400184cf0066007c0d681c9022603544e283d519460e5c56440d58026031c00184cf06761b0400f8355011603f45b440d3841a1e5406980c700260cec00f86c106ea0354889839b01af03640ec40d58026031c19d8033093e4c2c78c40d38f2a004c063833b1a82007c360837506aa071c63d802f0392149c8b68f1c818f00f44d540a587e241fc9c3409f93b6273c4e28493035e278201ec03d01c901d6572897f16920be4131406b84720b6442a403d807a25844f0806b040a389c089403d93c2007c01e89c5014603fc4ee403d80d627842fd8565007901ae03589610026027c03a86bf003e4ee432384db098202a4839409f98aa31b456580a517e101d6035807512c200cc00f80a3013e30fc2f2835715920b64110924b035a1fc4830918d03c2267204fc01f014600cc6c989c50bca142c32b870d139d01d66328075013e176c636409f8cae204c7ed8c6d21f2315203acc650d3a315463685fb21f200cc41486db1b7101ae4ee818303fe283c0894013818e01ac00f8151168a202440687390db61acc04f80d3014600040fc865b01aa303c48a8c45159a179416c8d0900ea2dfc8c590d30482061c1558607002503562ed809f01a601ac00f80a3000207e40638237168a20047ed88090db6200c830830b0cb604c487b8bfd1ae2035c21080f9054206544738371027a035206bc06b018e06d45aa40d3818e01ac0698c0d18da0b3456540d380d6196c0698b4510121b6c40190b701ae039c0718b6881cf034c4bf40d780d6196c069809f168a200c85b87d3003e08544bf40d380d62d14401865301de01ac34e80d301ce31b2069c0c700d6034c5e7869d02620b3416e8acb013e007c0358131058a196c5a288011fb62ff440486db1ae2122487b851129220654235825d100642dc68881fd01c64d3c47a87ee81a701ac32d80c7003e027c1ab8b4510121b6c40190b7231a4184210917d03c607e40838c0d181e034c0718c04813f031c03f809f00d62d144019061023610845f98131018e035a04fc06b013e007a08dc06b018e2d544bf8ae505aa04c207cc06b003e028c0da806b000207e45a2880320c2108400340c780d6031c07c811b14f242a4548411b80d6031c00f814b159903e603580c7003e046c07c814b968a200c3e98d2301fe0b0a07cc0f912fd046e5a288030fa615dc3ca8d23031e064a07cd1a717e5031e063814b00d62d14401906101f2007c1aa811b0d86072421c8acd165a482c4bf411b80d6007c08d9051013f07e404f411b92fe01ac5a288011fb6202436d80f90bf605545648a790362046a0aac06b168a202436d80f9087e2b920a5c0c701f201ac5f98aa7260a2bf207cc06b003e028c00081f90296414407c414b80d62d144008fdb10121b6c32d801f12fe2da49fb813117fa4fd404540f980d617c400f80f906aa1b0c0e494250872424a07cc06b168a202436d801f014603e461f8c450bb6364c6b840f980d62d1440486db01f2050c63440f980d62d1440486db0a16124c9fb842f002a12a2063c06b003e0d5406386c3039210e463640c797e22dec565806b018e1ffc59540c780d6007c5a28df520a2200c08381f9231a034c834933d100d030e13392c280d7030c623806b18de00cc1ea84911b7e31ca035c0c3188e17945fa80f9003e030c623891d159e31cc0358c4f18b200cc33280a50922091c608835903ae04aa035cbf518e62b3c5c0937d01f217c400f83570186311c40984270e6e44c482481f9031630442fd815518d621940e4806b0295030e5fa801f018631bc0518b2f18e6056c5c040c3803e030c5fa8b2f17020bd48ae8c72818703fc639408f892200ca00fc01f0bb6278200fc0c301ca)))) (q (q (ReplayFast.packedGroup 6 0x12ec8f180d9204e02d472793a10e9e025a05ac3531a1e043c0bd81a1017e035c24183eb204a02d47ca404d8056000c36081b30d1e01b42d480af06a60134088c0d902fd013636080030d1e19bc01581b300da16a42ce80af06a64f24263804318f6036432780b7050a09e402681f6815f0d740178ff308ba010c055ca210245025e03a811a80db16ec01580030d1e1b0405580af015a02c404b84bf06ba010c1aa8ff3022201b406c845f0be903ae11785b68143029c78c409781624c8a03ac0ff00af01d40048a128057025c04286470d1e13041ae815d239d00961ed83e3279a17cc33786ad19f21a2402b84c3004a00ac07b9026804b009466f81e91aba4f2c46440578be61ab4344868b279a33e4723866f0c9e12cc0af813d00ae08ac1bc81b913062a0a02bc5f319f2057c25e85bb03f2001c31384b30c9e19bc1158127083e0de40898983037203940e880a11dba380c73e8ea31f223e4c075815300ae1cca09eccf9078207b4114809882630d7422e807180e2127a076c1d101d904ae3268643090a16e208dc11b01a904a67678fcf09d23f1a092c3db240635741498406816b033c04e90831739002e2828515016a0d34318800a82373d7c009407380e60352069c0070102035426080d321f504460df8614812721fc47f809281ff03fc7d140f581ea4a8a06cc08507661ab406c8289005d04267108e171bad03fe7d484e91d8903f604d809c81f3016435c40f3800e130a078c1b301a103be23a93be80ab001c04e403380aa00ca02bc057006503a61fe803281cf137c6a240e389be402206bc4df20f1004e1f7801281ab0ec400940d38a4a004a067c69b00250336324943e816b13bc3e2860f0d6220ac7c740938632130203fc08b133a299c39b406783ca00ca02ec1e900a1008604587551339007e3868032802b0514009400b904a1aea004c3f9006500060008066800f12bc00940018016000401080088003196c005800103f20054003400b801606e40b28965260a27aa005c16513d62d144008fdb10121b6c32d81b902ca00cc00f830b0016237c87b813117fa0b341d282db05960332005c1b9001601740198b4510121b6c0b28675059a50f403f8a4d146a37fc113407f8bb6194c00581b900ba2d14019807f100649dc009869b01261b0ca548227035610e41fa81c10169024e34d8131058a0b342ed8b4510121b6c6b888011fb6200c85b816501ae3de482885f328661ab40fc8243288d01fe5a288011fb6202436d86a921ee176c6b88511091200fc2ae405d968a20047ed800b02ca01742ed90f90c16295a02ec00b02ca06e406a85db14c60d4c00f8b4510023f6c09881650b2e31d41628803216e194c339927715ee004c624869b0be650cc25782430121002e067807f02ca002c4bf805d17f5002e06781b900fe002c5a288011fb6059433a80d300ba024c4ce40d3968a20047ed81650cea022c049d0f9012501765a28803231a4184828805d0585033e0dc807f00162d144008fdb10121b6c4019061213a034c02780cf01c5002e5a2880320c20d540e4800b0d86034c21c80e382ca25fc9058b3481a705945fd9305160101fe33a807f0372034c06bc16512fe0b345ac40d38372035c5a28803231a418402e80d281af06e406b8b45101a1acc16c880501a5035e5a288090db6059460a8143180d03560b28c77059a304a069c16517f60b345e940cf83623632010c5ef00422252064cab50025031e50a8650818733dc983409f8c8e0cd204ec3a90025020640b8012807b28847ca933e80171b0c0e4883500164c4405181990256075c17280f101020a0c889825304fe07541b9803c8103002c988864525aa020404bc00301131a3c04240818016028c00080c8807b4b0443887e2801706cc1aa803d01020724361833f0112002c6ff873b0b8201f2044c03d05121862040d113010a0a24432403d86aa00f441a81c90d8605ec0948081003e06cc06440818d8607241aa8b5b28a205ec83d923f106a226c91c841b00da4944786832306e6020203dc07b053202246b4921a8127176c62f8653002a17ec07981fb0cfa14d48d540759f3e3e642748ec280d312142a5405d884245f40fc809c80770ce438381250966131a003c67501ca221c003401b80663e8400bc47700850026004803b00ea005c85181f900d2005432d81cb19d5005e33a833f010a08dc004803b00ea007c1f3820710f6006c2c385bf002e017432784dd098901762d2838d204d005e1038017083223fc813401b893e00cc7078fab07fa0172004c03b00ea007c33a823714ee05cc00d86ed00121372038c77908ee43fa02ec07503f2079c33d865b203e150c42b403b807601d400f8675006608dc02e887b002a127c19f84dd197a161c7d7405d81ca00ec03a823703f219d46d68107029a13741aa81c9284e1b0c91f809305de0dfa01dc01f0bde01d40fc8675006608dc01d9439284900ee47c83e100e2028c02e803b0642267202ec05d07c2135c33e8d791012200428286db1fb6004c12f81b112fd01760b184d700b901d600f8001252638442c9401f846e025c019948300ea027c0098097003e039433e880320c246340638f65019e030c28d818881872c8c0618bea819f027c04b867d1006004c3299277126e039400f809f00ea19f440180c71a4a041c8c6867506aa) (q (ReplayFast.packedGroup 6 0x3ae337800081bb000c1be40d980060bb2069c003134d034600189ac819b16ec00040c380060b9a05fc003156102d63478000813b1a4c00040998d2a000204bc6890001024e3468000810f000c19e407980f241fc00080031d0e01e46e480250d161a3c2d48e7701e6473c3a883151d0a155c73d823b0a361454563407980023a1c1048e81022e372203ac003030101be00189a8809b000c05a404b800624bc00789ac804b3824012804d1f4e045c83f8f9a804b00040268fa71b0e19bc80a84430d2a06e403786a91c12045c7cd83bd0b52004403c804b004a0fa2026c0751f560004001804d097219bc26d8087099e03946c385bb037201bc02e8e0901863c6403c823d040600447b789af13ca2aac0e9831505661e1c05f9125126d013600084db010e0324057804c810f3eac00081b90d06361c25d80750b7616a49578f6280eb00041ae84db0eae4a3c7d4406f800609349cd40398ea202aa009c001000e130401c8357021a01bc03a86a70cfe021c049858719c2004a043c007098200e41ab80cf00de01740098cdf0f1e032a009c00301320a5c0228041002501d601c80cf277a4c5400384c1209a018e02a8483013500e6001800106ae033c00386bf09b613049dc80d11c8e4c54069816d02ce4a0c94c879926ca40f433786031e9900de26d8000805f000c9f2819d0f25005631381b9015e0372002d2cf08b2127a001c001000600bc347813f0002000c017833b00ea025c0b0806306a61b047f19287024e1a1c25c805d1d321a3c043825d097e06cc1c0809d000a005403e8289006d00560008015036601b201bc1b9079a377408e8039006e3ab204ec001000600bc19d8075012e058403183530d0e12e402e868f002a06cc17081cf013a01f2043c001012e018c001802f0d1e06cc04340978002018c001802f0d1e1a1c19d81b3037201de25c835d239e1d4402a80b7017a02bc1a48077000a27f2043c13f039a3a6203bc7d703d2084a03ad07f00c500be000806300ea00bc83f4075800203ac031c00100ee0324031802f00061a3c00a81b30c4e021c1ae83f307e202ec01392a300e9021e00081b3002a320c000800300c61a3c03b802f010e025c09d84c6812f000400180630d1e02140d98077005e1b0406640878002000c031868f010a025c017807703661b0404380cd8b7a127c92e82c8812f00040d9818c810f0004031802f000606f4347801503661dfc6fe8135211a213a03bc00100c600bc00a80699c9e0fc2031c0010006005403186870035018e000801500ee005c03480bb06ba120c02a87a5011100c60448054802b0004001806300ee00c43438015017601a609f854a802b000404b8087121a000c018868700c601dc00a8068818f02bc7e7409d80021b040f88f0280d30d7409f806926d2152c3a783f1017a015404480cd2472031a04bc063027e00043608ff30366127c00081b30b62021c1aa844d08b20154955884301ad021e00081b3010e189c018839300061a1c0318077002a0d74006809701124da47fe4097802a059c91c84c68113042476580090251021e00080150366025c06440318002018c03b801506aa1b0434984e30c82021c018808904922e7436440898002018c27180bb07e500c6000801500c61b043498641098e043c1aa8605006206fc1d683b3034232240bd40318002018c360835500ee09240008087002a018c36086930c82131c00181b3012e189c01840878002018c27192bc80c700041aa800303661b04347802f010a018c09c849e80c7000400183550d821a3c042802f002a0d741f9875707e201549c18031076628849de85bc80630d740b380570139005600083550006005463d808900020d5400a813f18f500560008003097e12e41aa86c10d46036403b80ff0d0e41fc00a85f10ada0b24a108c950ca207c408182fe802b000483f806300060d5407f868701b21a8c25f88a9097206cc02e81cd010e116c389817d0222005408081b9124216b40188627015e3e22088d181265e15cca1b40878002000c25c86a301fe1a1c02e806301b201dc2fa91e5010e1b3c7a64063800203fc00184bf06aa0e8403140ff80020364075c4e320fd0366000802f26c9018e0bf806327c50306000866f0b760c5ca10865c815f146c05740b582ce0742057c51513a101ce154853e80df01bc03940ab86ba015201fc03f1fc5028633286bb0a22146c0404097800e059c0e2808101aa0114660404d8c4e3ea2022c0b920a900f61af84eb03de1abc35888c6805f000c34781b3005e00ac24f93cd1bfa06dc3ea8070805f16ec01580030d1e06cc360802f008a16a401e90e1012e0d7403683551fe60274454804d02460a2413c82850609027625d816701fe027204bc1b3079a00f6001868f005601141ae85a9005e4f3422e845f0182131c13d809f0079011601781b3008a01b68178042808b000c25c84bf005e16ec01586c106aa3fcc0df804502fa1d441ae9027013a040406b404d841a0282022c45b008a0ef41f4402f80061a3c360804d097e00bc1aa8110805f000c026806d0d1e06cc01786ab06a6355c2d491cf0ef202aa017c003009a12e4036802b0d1e06cc360866f075a0ecc63d80eb005e0a140088fe303720f3403c404d80da00ac001868f03661b0433785a90b3a0d7405783531fc64f241d682b5009a) (ReplayFast.packedGroup 6 0x600e80cd00020094065800f003a02d400d4025801e007405a81790981008e1a2834303ea0c92000c00f004a007405a91b3002200ac00d8cd9005a00bc0b3810d021e0414007800102221ab4066820d018602d48d980eb08a212f484180d5024a409401180b30f260502017c00f003a0004088802d0d5a02d401280eb00da050401780ed272e001c22880d4805b003c00e80b50056006c66c86ab0ef100ae007801d0002044401f4025801e007405a81bb01be32e200ec01d02fa0092014c13f2629009601480f1026a055c8e783c7078a131c0128054805303c409a83ec804b0134044401d802203fc08d8109026a055c0db801b009a012a00dc17909850056387807e8023021c007c04502c2003c01480cd0069003e00d801d008a00441968113002a014c49b89e5001e274a00ac01b119e039400e806d08421d647ed80491dba02840ae401180be011400881b90036021407f88cf00ba0054483808102ca058c297401b803a01b40148045061600b400d832f1a26050c9d092790049006e01485a9003a01b40228085005203fc01580351dc6006c0a284b900a6017478f4035a5b201e2016c0bb003a010a012cea7015e020200ec035008a0214014802d004a4e7c02380510b3e00743548154804b011401280690242067c0d3808106ba056402b4069810a011c2d78051808a03fc9034047808a03fc028402d806a00a4042802b005a025c0668047262a01e2016c045065e08b400e86a706ba01c403c846123f64114016808280a318fc9034035806a0114042802900a20074354927900d201dc03d8d1324fe04ac0c1804a80f706940aa4077865216ca034c045010a03fc3278065830e4d4a028c0510051017e04f804480a300ac0668097010a011c98a8064808f030c0414035822a4e7c06e4029808e15dc95e907f0b7a0fcc1f880bd02ca00a41188034808f0144023807880a3274c4f285190eae38341ae907f257a3e947cf820f0049012e1ae91cf006101160dc804500a2022c025805f026e07e406882171319017e02f804500d200ac03b80c302da01940f58d1680ef017c012804500d2020c1e683570be6023403d405f808a012c0758069093e056c9cf8115036e021402f808327764fc491c805c80bf033409b908b240101460258069008a06e40158095004a021424f815b022a014404b80cd262a020a028ce0f24023dd411e908b1e3d012e0228051093e00940258011057e35ac160805e80a30114034805100ee022c54f8ad3017e180406d82451c52042c53d4051812a014203bc06900ee08d411980bd091501de042802b00ee4c5404680a30be6025c4c286030f2101de0619201120e16f40638b150b0e477a02fc025012a052c7b5404b811e012c04a805f189501a603b804500d201e48c083f080ef011403b80910056021406080eb00f20264106805d0be612e409840998372241c06c82b5027a2a0a048c0b1032201e48c083ec80ef06e42d4807681070834053817b1e1d01de075809d0d4e011403c8083010a04c4075809d0d521a9c15c8045005612e403b8f770121020e2b680cd25ad01e624f8065879a0092022c037005700ac0224051a57a0092015c0eb0132042402880eb013204240158045a57a0194012402b81d60264353811d008a16840388025005603a472d404b830a127c0124045808a03ac04c86a70096014455b8071004901460b2815b004a473c028404b808a168408e40459b12012c7d69373008a01e406c8fb1236a4dcc02280d9261216c40d487c7034e3b7c0a982351d4a04a2025c08302ca056c0258024810732ec04189d501ea144407b81c3210e483a07bc4e701eb14645694083997618047d84079808a186a032d07f00a301440fa80e91c0901467ce80091c15012e0258e0b001214ac7ce404b83ea03a42958e0480930d7c025806e805700940748df8804f009403c8343004e021c0b981170056014408d8065097a420c02480a9019646cc2ce91cf016e5022032c02502e6046c2d484c104f602f405d8087010603746a64051804a021c013811702e601e41a180b5097e12ec0c5835d01ea04ac07e8025010e01e41a18173004e02d425f84bb01ea045c01590830c9a03dc0c590cd0256010c028835d0136022406b80b9015a03640c6405180ca01420c6c0250686021c0c5807c81eb0d7464b93530ca21d3c05b80bb00aa4de407a808883170c742d94027814a009405a875707e22e7401383bd07e6015405d80d70111045e01b80a5068603ac0a0875101db130424193d8818f17bc2de402b804a04440498e1b1f9a045c7df8751018e00e2000c02b0001000e00180ec803b007400040f181e2000209bc13700010626001870a830f000c12c418380061c8a0c0c0031b49008e001802282ff000c0cb40a9815200020a7c003029d05f6001825482f7000c12641798002000c51b41738006289a0b8c003033505b600181d2805b000c016416580060c520b1c003155505861b3800082bb000c4ff415b80064eb20aac0030fd9054e4108000829b000c840414b80062e820a3c0031d5105160018eba8287000c8b04141a6f6000209ec003130504ee00193188273410c000413580061bfa094c0031745049e875800082470e8c000411da02a000208dc69100010446345800082131afc00041018d02000207fc6710001))) (q (ReplayFast.packedGroup 5 0x9400e8627000a145477b80950a0a14cc0ae80e5095a195c07c801f09da170c0a34005803a14140058025006e14cc0068005002a009c23a80e6804f03ec9f8820d014e189c018401580b6009c00a84c6804f04b42028003095612c427980ef00561efc7fc80a7209204ba002c00d0022002c0a88533003a189c0128037061600144678015037202bc7108eaf1dee3a240198703023d00560868014800b000c2998037001a007400586270de600141ab86ab004a009c0bb86c5098e192c2c5820d014e00c60578f2c804f000c2998037001a007400586270de6001425f8175004d001600286ac804f00dc299800d259e118c24f4015a73e035a006c011001614cc00e8627004a00dc1ae800d020e12fc25d810d004e04fc0188493119e035c02080b9015a02ec0d0845f07e6036401a800f062100361ae8011001614cc00e86270a0a00942678037029a4e0c1f883ed219615d405d8187001a00fc8a88089248a082c25c85d5001e427448180c50a2a025400a403f919e035c08182fd25c500ae01280fb01c5007605580070a66120c1ae809a802701545bb80c8801714cc001801d0912056c00583450026001c07984c1258a00ac0e680810d5a05bc74b40138a66189c282811301ca06e40578e1d1f0e08f4039400b803a004400180ff023614cc02c9117022606e403782f506be2f444af8013001604cc49988dd093d004e009806e803b004400180ff023600dc299803f00b2445c08981b900de0bd41af8bd112be0074009c0f3020e004c0ae8fdc803b14cc089805900de0d7c07f8627015e14e41a4801d00c900fe008800301fe046c01b8345007e02f405880bb030e06e405280a901b216a42ce8cfb240e353402e403f8a6600fc31385151c3a3f2c8e7800919a100fe00380398072130201bc533000200be09a83f2805b00940368001030203fc003808100aa00bc030816702d605a419c80c902fe1934512807c805711e42d884a10135006e00180370abd000e00880470036000c02284c08007011c084803f0d4e33cc00d91b3005a2fb4350802b07c612f4901805d0ca241fc9bc86a1005a042435391cf219601c42d981651242000a023c109007e1a9c679801b23661324261815f0c9641fc016802b219d0116084803f0d4e12f4098403f807e06e40728109008a034416380d2808b00fc0dc80e50bc604241e6806a807f011401686a72482432c01f4045821203940dc89c913ca053c32b9360807f1a8401681090d4e006c920849f00ce15d4091839d0ba900d628a9172801f062c007402f864e003a016c111001d00ae080800e804b02d4007401d8636003a00dc093001d) (q (ReplayFast.packedGroup 4 0x133c0038001002e467400540098002009400491d109810026008800101fe191c08c4007800e00340088001000a03fc09c800901a2020409680ff027226741af8021020e004a004c01101fe04e480880018002002400d800706ba018a006c02500710026000800d019e004407f80030272046c0b880750059000600880ff001200040078139005d003e004800d80020094052400b800a267400a808a8013006c057801b003200343138ef1001e002c775802503ea00246ec400f8036006400686271de2003c6ed802501d23bd200cc01b0c4e0014008808b133a03fc00a851b0032002c01284c10046193c05293530b5202ec0c3803a8033006c0088005133a022c00a851b0c4e03fc0078025069202942ce91cf077a16a405b80bb030e00fc9038d4d248a3b9200ac65700de2b1c1af9211164223741ab8c3918b6141c2ef803c801f0044002801b01fe000c08d8127015e022c32b899d05ea189c1a491cf001e061c037835f1f71003600880050116195c4ce82f50c4e03fc001815d0276146c0068349002a046c093800f899e12b433280ff239e41fc007919d090a16e48dd87b4802b0f3c001802513f202a41cb8144801b004407f800b004a052426089f90086006432785a90176061c437400b9f9e3f140048e20800b14cc01b800b099e) (ReplayFast.packedGroup 2 0x2200140008009001600343ac87b3000603fc08d84cf0272001c8ce89d0801b03fc09c80e1009e041c6a4849e8017004407f800902720004005800d002e246424f400d802203fc00481390002000c03680290311002e002801101fe002409c810701c21d643d980030236)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37303 : (runProg 6 (evenMask 217) (s37303,get4 s37303 0) p37303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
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
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h63 h64 h68 h76 h84 h90 h93 h99 h100 h106 h107 h110 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37303 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z877,(R Z4915 u84 84),Z877,Z877⟩,⟨(R (R Z1842 u35 35) u52 52),(R (R Z5589 u100 100) u107 107),(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z6837 u52 52) u68 68),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z287,(R Z4139 u84 84),Z287,Z287⟩,⟨Z1112,(R (R Z5069 u84 84) u117 117),Z1112,Z1112⟩,⟨(R u71 Z2019 71),Z5890,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3104,Z7147,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z430 65),(R Z4595 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1296,(R Z5229 u93 93),Z1296,Z1296⟩,⟨(R Z2345 u110 110),Z6224,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3390,Z7496,Z3390,Z3390⟩⟩,⟨⟨Z705,(R (R (R Z4797 u12 12) u76 76) u90 90),Z705,Z705⟩,⟨Z1606,(R Z5395 u90 90),Z1606,Z1606⟩,⟨Z2592,Z6532,Z2592,Z2592⟩,⟨Z3615,Z7723,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,Z4953,Z940,Z940⟩,⟨Z1919,(R (R Z5673 u100 100) u107 107),Z1919,Z1919⟩,⟨(R u56 Z2888 56),(R (R Z6881 u52 52) u68 68),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z311 7),Z4248,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1137 7),(R (R Z5098 u84 84) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2078 u100 100),(R Z5984 u68 68),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 Z3195 126),(R Z7228 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z531,(R Z4660 u117 117),Z531,Z531⟩,⟨Z1373,(R Z5278 u107 107),Z1373,Z1373⟩,⟨(R u63 Z2418 63),Z6292,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3456,Z7535,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1649,Z5436,Z1649,Z1649⟩,⟨(R u99 Z2645 99),Z6600,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3670,(R (R Z7746 u28 28) u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z3995 u12 12) u76 76) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4995 u100 100),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1945,Z5726,Z1945,Z1945⟩,⟨(R u121 Z2956 121),(R Z6961 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,(R (R Z4300 u90 90) u117 117),Z334,Z334⟩,⟨(R u71 Z1174 71),(R Z5142 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6052,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u126 Z3303 126),Z7337,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z626,(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),Z626,Z626⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5320 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2478 u64 64),(R Z6364 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3522,(R Z7592 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z788,(R (R (R Z4847 u12 12) u76 76) u100 100),Z788,Z788⟩,⟨(R u65 Z1694 65),Z5481,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6715 u68 68),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3738,Z7812,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4067 u93 93),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1079,(R Z5032 u117 117),Z1079,Z1079⟩,⟨(R Z1974 u110 110),(R (R Z5807 u107 107) u117 117),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3022 57),(R Z7000 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4407 u93 93) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1210,(R Z5197 u90 90),Z1210,Z1210⟩,⟨Z2297,Z6136,Z2297,Z2297⟩,⟨Z3352,(R Z7450 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z665,(R (R Z4776 u12 12) u76 76),Z665,Z665⟩,⟨Z1558,(R (R Z5355 u90 90) u100 100),Z1558,Z1558⟩,⟨Z2507,Z6452,Z2507,Z2507⟩,⟨Z3570,(R Z7641 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u106 Z1755 106),(R Z5536 u93 93),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u62 Z2781 62),(R Z6797 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3862,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z909,Z4926,Z909,Z909⟩,⟨Z1874,Z5603,Z1874,Z1874⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z6843 u28 28) u68 68),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z291,(R Z4164 u84 84),Z291,Z291⟩,⟨Z1118,(R (R Z5075 u84 84) u90 90),Z1118,Z1118⟩,⟨Z2030,Z5910,Z2030,Z2030⟩,⟨Z3114,(R Z7170 u52 52),Z3114,Z3114⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4621,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5243 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2358 62),Z6240,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3424,Z7506,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5404 u90 90) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2605,(R Z6556 u28 28),Z2605,Z2605⟩,⟨Z3619,(R Z7730 u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z956,Z4960,Z956,Z956⟩,⟨Z1924,(R (R Z5678 u100 100) u107 107),Z1924,Z1924⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z6919,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4260 u90 90) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R (R Z5108 u84 84) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6000 u68 68),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u126 Z3203 126),Z7262,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z4733 u12 12) u76 76) u84 84),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1378,Z5285,Z1378,Z1378⟩,⟨(R Z2449 u107 107),Z6308,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3471,(R Z7559 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1653,(R (R Z5445 u100 100) u107 107),Z1653,Z1653⟩,⟨(R u99 Z2649 99),Z6664,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3677,(R Z7760 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4003 u12 12) u76 76) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,Z5004,Z1038,Z1038⟩,⟨Z1950,Z5732,Z1950,Z1950⟩,⟨(R u121 Z2960 121),Z6973,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4336 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1187,(R Z5165 u84 84),Z1187,Z1187⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6068,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3319,Z7367,Z3319,Z3319⟩⟩,⟨⟨Z647,(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),Z647,Z647⟩,⟨Z1464,(R (R Z5332 u90 90) u93 93),Z1464,Z1464⟩,⟨Z2487,Z6392,Z2487,Z2487⟩,⟨Z3530,(R Z7596 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z800,(R (R Z4853 u12 12) u76 76),Z800,Z800⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5490 u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2731,(R Z6743 u68 68),Z2731,Z2731⟩,⟨Z3759,Z7837,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4105 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1086,(R Z5043 u117 117),Z1086,Z1086⟩,⟨(R u7 Z1981 7),(R Z5819 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),(R Z7025 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4439,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5204 u90 90) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2310,Z6168,Z2310,Z2310⟩,⟨Z3359,Z7464,Z3359,Z3359⟩⟩,⟨⟨Z680,(R (R (R Z4780 u12 12) u76 76) u117 117),Z680,Z680⟩,⟨(R u63 Z1566 63),(R Z5365 u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2518 57),Z6476,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,(R Z7651 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4887 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1761 u100 100),(R (R Z5552 u93 93) u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u62 Z2789 62),(R Z6803 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4931,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1888,Z5630,Z1888,Z1888⟩,⟨(R u63 Z2842 63),(R (R Z6847 u28 28) u68 68),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z295,Z4203,Z295,Z295⟩,⟨Z1124,(R (R Z5080 u84 84) u90 90),Z1124,Z1124⟩,⟨(R u56 Z2042 56),Z5950,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3118 u122 122),Z7179,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4627,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1358,(R Z5252 u100 100),Z1358,Z1358⟩,⟨Z2401,Z6252,Z2401,Z2401⟩,⟨Z3430,Z7513,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,(R Z5420 u93 93),Z1637,Z1637⟩,⟨(R Z2611 u122 122),Z6572,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3641,(R Z7737 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z3977 u12 12) u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4973 u93 93),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1928,(R Z5687 u100 100),Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z6926,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4272 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R Z5120 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6020 u68 68),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u63 Z3229 63),Z7294,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z606,(R (R (R Z4739 u12 12) u76 76) u100 100),Z606,Z606⟩,⟨Z1389,Z5292,Z1389,Z1389⟩,⟨(R (R Z2453 u107 107) u127 127),Z6328,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3500,(R Z7568 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z762,(R (R (R Z4834 u12 12) u76 76) u117 117),Z762,Z762⟩,⟨Z1657,(R Z5455 u107 107),Z1657,Z1657⟩,⟨(R u99 Z2656 99),Z6680,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3696,(R Z7765 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4017 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R Z5008 u117 117),Z1047,Z1047⟩,⟨Z1956,(R Z5739 u117 117),Z1956,Z1956⟩,⟨(R (R u121 Z2964 121) u122 122),Z6981,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4371 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1194,(R Z5172 u84 84),Z1194,Z1194⟩,⟨Z2247,Z6100,Z2247,Z2247⟩,⟨Z3324,Z7407,Z3324,Z3324⟩⟩,⟨⟨Z652,(R (R (R Z4763 u12 12) u76 76) u84 84),Z652,Z652⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5341 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2497,(R Z6412 u28 28),Z2497,Z2497⟩,⟨Z3546,Z7620,Z3546,Z3546⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4869 u12 12) u76 76) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1715,(R Z5514 u93 93),Z1715,Z1715⟩,⟨(R Z2740 u61 61),(R Z6766 u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4121 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z5059 u84 84) u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1993 7),(R Z5828 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),Z7055,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4479 u100 100) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1235,Z5215,Z1235,Z1235⟩,⟨(R Z2319 u61 61),Z6184,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3376,Z7480,Z3376,Z3376⟩⟩,⟨⟨Z689,(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),Z689,Z689⟩,⟨Z1574,(R (R Z5369 u90 90) u117 117),Z1574,Z1574⟩,⟨(R u121 Z2542 121),(R Z6496 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3595,(R Z7693 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4896 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107),(R Z5560 u93 93),(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107)⟩,⟨(R u126 Z2816 126),(R Z6813 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z919,(R Z4941 u90 90),Z919,Z919⟩,⟨Z1897,(R Z5655 u100 100),Z1897,Z1897⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6875 u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4224,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1128,(R (R Z5090 u84 84) u100 100),Z1128,Z1128⟩,⟨Z2052,(R Z5968 u68 68),Z2052,Z2052⟩,⟨(R Z3123 u122 122),Z7203,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4636 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1364 u28 28),Z5260,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 Z2407 63),Z6273,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3446,(R Z7526 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4817 u12 12) u76 76) u93 93) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1641,(R Z5425 u93 93),Z1641,Z1641⟩,⟨(R Z2635 u52 52),Z6588,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3663,(R Z7742 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3984 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,(R Z4987 u117 117),Z973,Z973⟩,⟨Z1935,(R Z5718 u107 107),Z1935,Z1935⟩,⟨(R u57 Z2947 57),Z6953,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4288 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R (R Z5127 u84 84) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u106 Z2164 106),Z6036,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7322 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z620,(R (R (R Z4747 u12 12) u76 76) u117 117),Z620,Z620⟩,⟨Z1393,(R (R Z5315 u90 90) u100 100),Z1393,Z1393⟩,⟨Z2461,Z6348,Z2461,Z2461⟩,⟨Z3512,(R Z7586 u52 52),Z3512,Z3512⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4842 u12 12) u76 76) u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1677 1),(R Z5460 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2661,(R Z6704 u52 52),Z2661,Z2661⟩,⟨Z3732,(R Z7794 u52 52),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4035 u12 12) u76 76) u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5025 u107 107) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1966,(R Z5794 u107 107),Z1966,Z1966⟩,⟨Z3018,(R Z6993 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),(R Z4391 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 Z1200 56),(R Z5193 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6116,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3333,(R Z7421 u52 52),Z3333,Z3333⟩⟩,⟨⟨Z657,(R (R (R Z4770 u12 12) u76 76) u93 93),Z657,Z657⟩,⟨Z1553,(R Z5346 u90 90),Z1553,Z1553⟩,⟨(R Z2502 u110 110),Z6436,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3563,(R Z7630 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,(R (R (R Z5523 u93 93) u100 100) u107 107),Z1735,Z1735⟩,⟨Z2772,(R Z6789 u68 68),Z2772,Z2772⟩,Z3783⟩⟩,⟨⟨⟨Z267,(R (R Z4127 u84 84) u90 90),Z267,Z267⟩,⟨Z1106,(R Z5065 u84 84),Z1106,Z1106⟩,⟨(R u71 Z2012 71),(R Z5858 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7105 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4528,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R (R Z5223 u93 93) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,Z6200,Z2336,Z2336⟩,⟨Z3384,(R Z7488 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z4792 u12 12) u76 76) u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5390 u90 90),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2581 u52 52),Z6516,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3610,Z7707,Z3610,Z3610⟩⟩,⟨⟨Z864,(R Z4906 u84 84),Z864,Z864⟩,⟨Z1831,(R (R Z5568 u93 93) u117 117),Z1831,Z1831⟩,⟨(R u56 Z2826 56),(R (R Z6829 u28 28) u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z879,(R Z4916 u84 84),Z879,Z879⟩,⟨(R Z1844 u52 52),(R Z5599 u107 107),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u56 Z2831 56),(R (R Z6839 u28 28) u68 68),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z288,(R Z4145 u84 84),Z288,Z288⟩,⟨Z1114,(R Z5071 u84 84),Z1114,Z1114⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5894,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z3105,Z7163,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z431 65),(R Z4596 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5231 u93 93) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2346 u110 110),(R Z6228 u52 52),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3412,Z7497,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,(R Z5397 u90 90),Z1614,Z1614⟩,⟨Z2598,(R Z6536 u28 28),Z2598,Z2598⟩,⟨Z3616,Z7724,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,Z4955,Z941,Z941⟩,⟨(R Z1920 u117 117),(R (R Z5674 u100 100) u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R Z6883 u52 52) u68 68),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4255 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R (R Z5102 u84 84) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5988 u68 68),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 Z3197 126),(R Z7248 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4679 u117 117),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1374,(R Z5279 u107 107),Z1374,Z1374⟩,⟨(R u63 Z2420 63),Z6296,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3458,Z7543,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1650,Z5438,Z1650,Z1650⟩,⟨Z2646,Z6620,Z2646,Z2646⟩,⟨Z3671,(R Z7754 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z3996 u12 12) u76 76) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z4997 u100 100),Z1023,Z1023⟩,⟨Z1947,Z5727,Z1947,Z1947⟩,⟨(R u121 Z2957 121),Z6968,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4307 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R Z5143 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6056,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u126 Z3306 126),(R Z7354 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z629,(R (R (R Z4755 u12 12) u76 76) u84 84),Z629,Z629⟩,⟨Z1458,(R Z5321 u90 90),Z1458,Z1458⟩,⟨(R Z2480 u64 64),Z6368,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3524,(R Z7593 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z794,(R (R (R Z4850 u12 12) u76 76) u107 107),Z794,Z794⟩,⟨(R u65 Z1695 65),Z5482,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2722,(R Z6725 u68 68),Z2722,Z2722⟩,⟨Z3739,(R Z7813 u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z194,Z4071,Z194,Z194⟩,⟨Z1080,Z5036,Z1080,Z1080⟩,⟨(R Z1975 u110 110),(R (R Z5812 u107 107) u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7003,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z387,(R Z4415 u93 93),Z387,Z387⟩,⟨Z1222,(R (R Z5199 u90 90) u107 107),Z1222,Z1222⟩,⟨Z2304,Z6148,Z2304,Z2304⟩,⟨Z3353,(R (R Z7451 u28 28) u52 52),Z3353,Z3353⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4777 u12 12) u76 76),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u63 Z1560 63),(R (R Z5356 u90 90) u100 100),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2509 57),(R Z6456 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,(R Z7643 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4881 u12 12) u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u106 Z1756 106),(R Z5537 u93 93),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6798 u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3863,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4928 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1876,(R Z5604 u117 117),Z1876,Z1876⟩,⟨(R u63 Z2836 63),(R (R Z6844 u28 28) u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z292,(R Z4191 u90 90),Z292,Z292⟩,⟨Z1119,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1119,Z1119⟩,⟨Z2035,Z5918,Z2035,Z2035⟩,⟨Z3115,Z7174,Z3115,Z3115⟩⟩,⟨⟨(R Z465 u42 42),Z4623,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1341,Z5245,Z1341,Z1341⟩,⟨(R u62 Z2362 62),Z6244,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3425,Z7508,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4805 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5413 u90 90) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u122 122),(R Z6560 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3620,(R Z7732 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3885,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z958,(R Z4962 u117 117),Z958,Z958⟩,⟨Z1925,(R Z5680 u100 100),Z1925,Z1925⟩,⟨(R u57 Z2935 57),Z6920,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4263 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R (R Z5110 u84 84) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z6008 u68 68),Z2083,Z2083⟩,⟨(R u126 Z3208 126),Z7284,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z4734 u12 12) u76 76),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1379,Z5286,Z1379,Z1379⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6312 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3472,Z7561,Z3472,Z3472⟩⟩,⟨⟨Z754,(R (R Z4830 u12 12) u76 76),Z754,Z754⟩,⟨Z1654,(R Z5446 u100 100),Z1654,Z1654⟩,⟨(R u99 Z2651 99),(R Z6668 u52 52),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3689,(R (R Z7761 u28 28) u52 52),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4004 u12 12) u76 76) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1041,Z5005,Z1041,Z1041⟩,⟨Z1951,Z5733,Z1951,Z1951⟩,⟨(R u121 Z2961 121),Z6976,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4340,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 Z1189 56),(R Z5166 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2196,Z6080,Z2196,Z2196⟩,⟨Z3320,(R Z7375 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z4760 u12 12) u76 76) u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5333 u90 90) u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2488,Z6400,Z2488,Z2488⟩,⟨Z3531,Z7607,Z3531,Z3531⟩⟩,⟨⟨Z804,(R (R (R Z4855 u12 12) u76 76) u117 117),Z804,Z804⟩,⟨(R u65 Z1703 65),(R Z5495 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2732,(R (R Z6746 u52 52) u68 68),Z2732,Z2732⟩,⟨Z3760,Z7843,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4107 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5047 u117 117),Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z5821,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),Z7026,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4443,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u120 120),(R Z5210 u100 100),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2313,Z6172,Z2313,Z2313⟩,⟨Z3372,Z7465,Z3372,Z3372⟩⟩,⟨⟨Z681,(R (R Z4782 u12 12) u76 76),Z681,Z681⟩,⟨(R u63 Z1568 63),(R Z5366 u90 90),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u57 Z2525 57),Z6484,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3591,(R Z7688 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1803 99),(R (R Z5553 u93 93) u107 107),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u62 Z2790 62),(R (R Z6804 u52 52) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z915 u90 90),(R Z4933 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1893,Z5632,Z1893,Z1893⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6860 u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z296,Z4204,Z296,Z296⟩,⟨Z1125,(R (R Z5081 u84 84) u90 90),Z1125,Z1125⟩,⟨(R u56 Z2044 56),(R Z5956 u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3119 u122 122),Z7183,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z493,Z4628,Z493,Z493⟩,⟨Z1360,(R (R Z5254 u100 100) u117 117),Z1360,Z1360⟩,⟨Z2402,(R Z6256 u28 28),Z2402,Z2402⟩,⟨Z3441,Z7518,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,(R (R Z5422 u93 93) u107 107),Z1638,Z1638⟩,⟨(R Z2612 u122 122),Z6580,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3656,(R Z7738 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z4975 u93 93) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1929,(R (R Z5689 u100 100) u117 117),Z1929,Z1929⟩,⟨(R u57 Z2941 57),Z6929,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4279 u90 90) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R Z5121 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6024 u52 52) u68 68),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u63 Z3230 63),Z7308,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z609,(R (R (R Z4742 u12 12) u76 76) u107 107),Z609,Z609⟩,⟨Z1390,(R Z5294 u117 117),Z1390,Z1390⟩,⟨Z2454,Z6329,Z2454,Z2454⟩,⟨Z3501,(R Z7578 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z773,(R (R Z4836 u12 12) u76 76),Z773,Z773⟩,⟨Z1658,Z5456,Z1658,Z1658⟩,⟨Z2657,Z6685,Z2657,Z2657⟩,⟨Z3716,(R Z7767 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4019 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,Z5010,Z1049,Z1049⟩,⟨Z1957,(R Z5743 u117 117),Z1957,Z1957⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6986,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4375 u93 93) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 Z1195 56),(R Z5173 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2248,Z6104,Z2248,Z2248⟩,⟨Z3325,(R Z7409 u52 52),Z3325,Z3325⟩⟩,⟨⟨Z653,(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),Z653,Z653⟩,⟨(R u126 Z1541 126),(R (R Z5343 u90 90) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2498,Z6416,Z2498,Z2498⟩,⟨Z3547,Z7623,Z3547,Z3547⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4870 u12 12) u76 76) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1718,(R Z5515 u93 93),Z1718,Z1718⟩,⟨(R Z2741 u61 61),(R (R Z6769 u28 28) u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4123 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z5061 u84 84) u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1997 7),(R Z5833 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),(R Z7093 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4480 u100 100) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z5216,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2320 u61 61),Z6188,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3378,(R Z7481 u52 52),Z3378,Z3378⟩⟩,⟨⟨Z692,(R (R (R Z4788 u12 12) u76 76) u90 90),Z692,Z692⟩,⟨Z1584,(R (R Z5382 u90 90) u107 107),Z1584,Z1584⟩,⟨(R u121 Z2547 121),Z6500,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,(R Z7694 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107),(R (R Z5562 u93 93) u117 117),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107)⟩,⟨(R u126 Z2818 126),(R Z6814 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R Z4944 u90 90),Z922,Z922⟩,⟨Z1899,(R Z5656 u100 100),Z1899,Z1899⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6876 u52 52) u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4228,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,(R Z5091 u84 84),Z1129,Z1129⟩,⟨Z2058,(R Z5972 u68 68),Z2058,Z2058⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7211,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4643,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1368,Z5261,Z1368,Z1368⟩,⟨(R u63 Z2413 63),Z6276,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3447,(R Z7527 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4818 u12 12) u76 76) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1643,(R (R Z5427 u93 93) u117 117),Z1643,Z1643⟩,⟨(R (R Z2638 u35 35) u52 52),Z6589,(R (R Z2638 u35 35) u52 52),(R (R Z2638 u35 35) u52 52)⟩,⟨Z3665,(R Z7743 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z976,(R Z4991 u100 100),Z976,Z976⟩,⟨Z1936,(R Z5720 u107 107),Z1936,Z1936⟩,⟨(R (R u57 Z2948 57) u61 61),Z6954,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4291 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u106 Z2166 106),Z6040,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7328,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z621,(R (R Z4749 u12 12) u76 76),Z621,Z621⟩,⟨Z1427,(R Z5316 u90 90),Z1427,Z1427⟩,⟨Z2463,Z6352,Z2463,Z2463⟩,⟨Z3517,(R Z7588 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z782,(R (R (R Z4843 u12 12) u76 76) u100 100),Z782,Z782⟩,⟨(R u1 Z1678 1),(R Z5473 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2694,Z6705,Z2694,Z2694⟩,⟨Z3733,(R Z7806 u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4041 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5029,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1969,(R (R Z5798 u107 107) u117 117),Z1969,Z1969⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6995 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4392 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 Z1201 56),(R (R Z5194 u90 90) u93 93),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u106 Z2280 106),Z6120,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3335,(R Z7442 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z659,(R (R Z4771 u12 12) u76 76),Z659,Z659⟩,⟨Z1554,(R (R Z5348 u90 90) u117 117),Z1554,Z1554⟩,⟨(R Z2503 u110 110),Z6440,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3564,(R Z7632 u52 52),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4876 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 Z1743 106),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6790 u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3786⟩⟩,⟨⟨⟨Z268,(R (R Z4128 u84 84) u90 90),Z268,Z268⟩,⟨Z1108,(R Z5066 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2013 71),(R Z5874 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7123,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4539 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R Z5224 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2339,Z6212,Z2339,Z2339⟩,⟨Z3385,Z7489,Z3385,Z3385⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4793 u12 12) u76 76) u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5391 u90 90),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2582 u52 52),Z6524,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3611,Z7708,Z3611,Z3611⟩⟩,⟨⟨Z866,(R Z4908 u84 84),Z866,Z866⟩,⟨Z1833,(R (R Z5573 u93 93) u117 117),Z1833,Z1833⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6831 u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R (R Z4917 u84 84) u117 117),Z882,Z882⟩,⟨Z1871,Z5600,Z1871,Z1871⟩,⟨(R u56 Z2832 56),(R (R Z6840 u28 28) u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z289,(R Z4147 u84 84),Z289,Z289⟩,⟨Z1115,(R (R Z5073 u84 84) u90 90),Z1115,Z1115⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5902,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z3106,Z7164,Z3106,Z3106⟩⟩,⟨⟨Z436,(R (R Z4607 u107 107) u117 117),Z436,Z436⟩,⟨(R (R Z1311 u28 28) u30 30),Z5239,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2351 62),Z6232,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3415,(R Z7499 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4800 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5398 u90 90),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2599,(R Z6548 u28 28),Z2599,Z2599⟩,⟨Z3617,(R Z7725 u52 52),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z4958,Z942,Z942⟩,⟨(R Z1921 u117 117),(R (R Z5675 u100 100) u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z6912,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4256 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R (R Z5104 u84 84) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2080 u120 120),(R (R Z5992 u28 28) u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3199 126),(R Z7253 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z4715 u117 117),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1375,(R (R Z5281 u107 107) u117 117),Z1375,Z1375⟩,⟨Z2429,Z6300,Z2429,Z2429⟩,⟨Z3469,Z7557,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1651,(R Z5439 u117 117),Z1651,Z1651⟩,⟨(R u99 Z2647 99),Z6628,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3672,(R Z7756 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3999 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1027,(R (R Z4998 u100 100) u117 117),Z1027,Z1027⟩,⟨Z1948,(R Z5728 u117 117),Z1948,Z1948⟩,⟨(R u121 Z2958 121),(R Z6969 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4316 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R (R Z5144 u84 84) u117 117),Z1182,Z1182⟩,⟨(R (R u106 Z2186 106) u122 122),Z6060,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3317,(R Z7357 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z632,(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),Z632,Z632⟩,⟨Z1459,(R (R Z5323 u90 90) u117 117),Z1459,Z1459⟩,⟨Z2485,Z6380,Z2485,Z2485⟩,⟨Z3527,(R Z7594 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z798,(R (R Z4851 u12 12) u76 76),Z798,Z798⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5484 u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2723,(R Z6728 u68 68),Z2723,Z2723⟩,⟨Z3741,(R Z7815 u52 52),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4088 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z5038 u117 117),Z1082,Z1082⟩,⟨(R Z1976 u110 110),Z5817,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7022,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4427,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u84 84),(R Z5200 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2306,Z6152,Z2306,Z2306⟩,⟨Z3355,Z7456,Z3355,Z3355⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4778 u12 12) u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1564,(R (R Z5358 u90 90) u100 100),Z1564,Z1564⟩,⟨(R u57 Z2512 57),Z6460,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,(R Z7646 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4883 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,(R (R Z5538 u93 93) u117 117),Z1757,Z1757⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6801 u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3864,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4929,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1879,Z5626,Z1879,Z1879⟩,⟨Z2837,(R (R Z6845 u28 28) u68 68),Z2837,Z2837⟩⟩,⟨⟨Z293,(R Z4192 u90 90),Z293,Z293⟩,⟨Z1121,(R (R Z5077 u84 84) u90 90),Z1121,Z1121⟩,⟨(R u56 Z2036 56),Z5930,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3116,Z7175,Z3116,Z3116⟩⟩,⟨⟨(R u106 Z473 106),Z4624,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1353,(R Z5247 u100 100),Z1353,Z1353⟩,⟨(R u62 Z2364 62),Z6245,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3427,(R Z7510 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4806 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1633,(R Z5418 u93 93),Z1633,Z1633⟩,⟨(R Z2608 u122 122),(R (R Z6564 u28 28) u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3633,(R Z7735 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨Z961,(R Z4968 u93 93),Z961,Z961⟩,⟨Z1926,(R Z5682 u100 100),Z1926,Z1926⟩,⟨(R u57 Z2936 57),(R Z6922 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4267 u90 90) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),(R Z6012 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z7285 u52 52),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z599,(R (R (R Z4737 u12 12) u76 76) u93 93),Z599,Z599⟩,⟨Z1384,(R Z5288 u117 117),Z1384,Z1384⟩,⟨(R Z2451 u127 127),Z6316,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3475,(R Z7564 u52 52),Z3475,Z3475⟩⟩,⟨⟨Z758,(R (R Z4831 u12 12) u76 76),Z758,Z758⟩,⟨Z1655,(R Z5447 u100 100),Z1655,Z1655⟩,⟨Z2652,Z6672,Z2652,Z2652⟩,⟨Z3690,(R Z7763 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R Z4015 u12 12) u76 76) u107 107),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1044,Z5006,Z1044,Z1044⟩,⟨Z1953,(R Z5734 u117 117),Z1953,Z1953⟩,⟨(R u121 Z2962 121),Z6979,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4344,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1191 56),(R (R Z5168 u84 84) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2210 u35 35),Z6084,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3321,Z7389,Z3321,Z3321⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4761 u12 12) u76 76) u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2489,Z6404,Z2489,Z2489⟩,⟨Z3534,Z7608,Z3534,Z3534⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4857 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1704 65),(R (R Z5512 u93 93) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R Z6748 u68 68),Z2735,Z2735⟩,⟨Z3762,(R Z7844 u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4108 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5057 u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1987 7),(R Z5824 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),Z7037,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4455 u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5211,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2316 u61 61),Z6176,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3373,Z7475,Z3373,Z3373⟩⟩,⟨⟨Z683,(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),Z683,Z683⟩,⟨(R u63 Z1569 63),(R Z5367 u90 90),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2535 121),(R Z6488 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,(R Z7691 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4892 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107),(R (R (R Z5555 u93 93) u107 107) u117 117),(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107)⟩,⟨(R u62 Z2792 62),(R (R Z6808 u28 28) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4939 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1894,(R Z5639 u117 117),Z1894,Z1894⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6861 u52 52) u68 68),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z297,(R Z4220 u107 107),Z297,Z297⟩,⟨Z1126,(R (R Z5082 u84 84) u90 90),Z1126,Z1126⟩,⟨(R u56 Z2047 56),(R Z5960 u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3120 u122 122),Z7185,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z509,(R Z4633 u117 117),Z509,Z509⟩,⟨Z1361,(R Z5256 u100 100),Z1361,Z1361⟩,⟨(R u63 Z2404 63),Z6260,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3443,(R Z7520 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z4814 u12 12) u76 76) u93 93) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1639,(R Z5423 u93 93),Z1639,Z1639⟩,⟨Z2613,Z6581,Z2613,Z2613⟩,⟨Z3658,(R (R Z7739 u28 28) u52 52),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z968 u67 67) u84 84),Z4985,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1931,(R (R Z5698 u100 100) u117 117),Z1931,Z1931⟩,⟨(R u57 Z2945 57),Z6931,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4283 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R (R Z5123 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R Z6028 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 Z3231 63),Z7309,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z615,(R (R Z4743 u12 12) u76 76),Z615,Z615⟩,⟨Z1391,(R Z5299 u117 117),Z1391,Z1391⟩,⟨Z2456,Z6332,Z2456,Z2456⟩,⟨Z3503,Z7583,Z3503,Z3503⟩⟩,⟨⟨Z774,(R (R (R Z4838 u12 12) u76 76) u100 100),Z774,Z774⟩,⟨Z1659,Z5457,Z1659,Z1659⟩,⟨(R u99 Z2658 99),Z6688,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3718,(R (R Z7768 u28 28) u52 52),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4020 u12 12) u76 76),Z157,Z157⟩,⟨(R Z1072 u117 117),(R Z5021 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1962,(R Z5790 u107 107),Z1962,Z1962⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6989,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4379 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 Z1197 56),(R (R Z5174 u84 84) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2250,Z6108,Z2250,Z2250⟩,⟨Z3326,(R Z7413 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z654,(R (R (R Z4766 u12 12) u76 76) u84 84),Z654,Z654⟩,⟨(R u126 Z1542 126),(R Z5344 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2500,Z6428,Z2500,Z2500⟩,⟨Z3548,Z7624,Z3548,Z3548⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4871 u12 12) u76 76) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1724,(R (R Z5517 u93 93) u117 117),Z1724,Z1724⟩,⟨(R Z2743 u61 61),(R Z6770 u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3778⟩⟩,⟨⟨⟨Z247,(R Z4124 u84 84),Z247,Z247⟩,⟨Z1103,(R Z5062 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2007 71),Z5838,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,(R Z7097 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),Z4521,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R Z5218 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2321 u61 61),Z6192,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3380,Z7483,Z3380,Z3380⟩⟩,⟨⟨Z695,(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),Z695,Z695⟩,⟨Z1585,(R (R Z5383 u90 90) u107 107),Z1585,Z1585⟩,⟨(R u121 Z2548 121),Z6504,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3608,(R (R Z7695 u28 28) u52 52),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z856 65),(R Z4904 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R Z5564 u93 93),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6816 u52 52) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R Z4945 u90 90),Z926,Z926⟩,⟨Z1902,(R (R Z5659 u100 100) u117 117),Z1902,Z1902⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6878 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z308 7),Z4236,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),(R Z5094 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,(R Z5976 u68 68),Z2071,Z2071⟩,⟨(R u62 Z3191 62),(R Z7213 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z518 u12 12),Z4644,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1369,Z5262,Z1369,Z1369⟩,⟨(R u63 Z2415 63),Z6284,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3451,(R Z7528 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1644,Z5432,Z1644,Z1644⟩,⟨(R u99 Z2642 99),Z6592,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3666,(R Z7744 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3992 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z982,(R (R Z4993 u100 100) u107 107),Z982,Z982⟩,⟨Z1937,(R (R Z5721 u107 107) u117 117),Z1937,Z1937⟩,⟨(R u121 Z2954 121),Z6955,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4292 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R Z5140 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u106 Z2171 106),Z6044,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7329,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z623,(R (R (R Z4751 u12 12) u76 76) u84 84),Z623,Z623⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5318 u90 90) u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2472,Z6356,Z2472,Z2472⟩,⟨Z3519,(R Z7589 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4844 u12 12) u76 76) u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5474 u107 107),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6708,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3735,Z7809,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z164,(R Z4059 u90 90),Z164,Z164⟩,⟨Z1076,Z5030,Z1076,Z1076⟩,⟨(R Z1971 u110 110),(R (R Z5803 u107 107) u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3020 57),(R Z6996 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4396 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1202 56),(R Z5195 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6124,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3341,(R Z7444 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z661,(R (R (R Z4772 u12 12) u76 76) u100 100),Z661,Z661⟩,⟨Z1555,(R (R Z5352 u90 90) u100 100),Z1555,Z1555⟩,⟨(R Z2504 u110 110),(R Z6444 u52 52),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3566,(R Z7633 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4877 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,(R Z5534 u93 93),Z1744,Z1744⟩,⟨(R u62 Z2777 62),(R (R Z6791 u52 52) u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3787⟩⟩,⟨⟨⟨Z269,(R Z4129 u84 84),Z269,Z269⟩,⟨Z1109,(R Z5067 u84 84),Z1109,Z1109⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5878,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7128 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4540 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R Z5227 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2342 u110 110),Z6213,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3386,(R Z7491 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4794 u12 12) u76 76) u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5392 u90 90),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2585,(R Z6525 u52 52),Z2585,Z2585⟩,⟨Z3613,Z7709,Z3613,Z3613⟩⟩,⟨⟨Z873,(R Z4910 u84 84),Z873,Z873⟩,⟨Z1836,(R (R Z5577 u93 93) u117 117),Z1836,Z1836⟩,⟨(R u56 Z2828 56),(R Z6834 u68 68),(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R Z4921 u90 90),Z897,Z897⟩,⟨Z1873,Z5602,Z1873,Z1873⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z6842 u28 28) u68 68),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z290,(R Z4160 u84 84),Z290,Z290⟩,⟨Z1116,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1116,Z1116⟩,⟨(R u71 Z2023 71),Z5906,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3107,(R Z7165 u52 52),Z3107,Z3107⟩⟩,⟨⟨Z440,(R (R Z4608 u107 107) u117 117),Z440,Z440⟩,⟨(R Z1312 u28 28),Z5241,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2356 62),Z6236,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3422,Z7503,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5401 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2602,(R Z6552 u28 28),Z2602,Z2602⟩,⟨Z3618,Z7727,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,Z4959,Z943,Z943⟩,⟨(R Z1923 u117 117),(R (R (R Z5676 u100 100) u107 107) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6918,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4259 u90 90) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R (R Z5107 u84 84) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5996 u68 68),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 Z3201 126),(R Z7254 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z4716 u117 117),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1376,(R Z5283 u107 107),Z1376,Z1376⟩,⟨(R (R Z2448 u107 107) u127 127),Z6304,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3470,Z7558,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4827 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1652,(R Z5443 u100 100),Z1652,Z1652⟩,⟨Z2648,Z6656,Z2648,Z2648⟩,⟨Z3675,(R Z7759 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4001 u12 12) u76 76) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,(R Z5003 u107 107),Z1032,Z1032⟩,⟨Z1949,Z5730,Z1949,Z1949⟩,⟨(R u121 Z2959 121),(R Z6972 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4319,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1183,(R (R Z5158 u84 84) u107 107),Z1183,Z1183⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6064 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3318,(R Z7359 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1461,(R (R (R Z5331 u90 90) u93 93) u107 107),Z1461,Z1461⟩,⟨Z2486,Z6384,Z2486,Z2486⟩,⟨Z3528,(R (R Z7595 u28 28) u52 52),Z3528,Z3528⟩⟩,⟨⟨Z799,(R (R Z4852 u12 12) u76 76),Z799,Z799⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5488,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2729,(R (R Z6729 u52 52) u68 68),Z2729,Z2729⟩,⟨Z3756,(R Z7835 u52 52),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4092,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1083,Z5040,Z1083,Z1083⟩,⟨Z1977,Z5818,Z1977,Z1977⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7024,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4437,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5201 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2308,Z6160,Z2308,Z2308⟩,⟨Z3357,Z7458,Z3357,Z3357⟩⟩,⟨⟨Z679,(R (R Z4779 u12 12) u76 76),Z679,Z679⟩,⟨Z1565,(R (R Z5364 u90 90) u107 107),Z1565,Z1565⟩,⟨(R u57 Z2515 57),Z6472,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3575,(R Z7649 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1758 106),(R (R Z5551 u93 93) u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6802 u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),Z4930,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1885,(R Z5628 u117 117),Z1885,Z1885⟩,⟨(R u63 Z2839 63),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z294,(R Z4200 u93 93),Z294,Z294⟩,⟨Z1123,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1123,Z1123⟩,⟨Z2041,Z5942,Z2041,Z2041⟩,⟨Z3117,(R Z7178 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u106 Z484 106),Z4625,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1355,(R (R Z5249 u100 100) u107 107),Z1355,Z1355⟩,⟨(R u62 Z2368 62),Z6248,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3428,(R Z7512 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4807 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1634,(R (R Z5419 u93 93) u100 100),Z1634,Z1634⟩,⟨(R Z2610 u122 122),(R Z6568 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3635,(R Z7736 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3976 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4971 u93 93),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1927,(R (R Z5683 u100 100) u117 117),Z1927,Z1927⟩,⟨(R u57 Z2939 57),Z6923,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4271 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R Z5119 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6016 u68 68),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u63 Z3228 63),(R Z7290 u52 52),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z605,(R (R Z4738 u12 12) u76 76),Z605,Z605⟩,⟨Z1388,Z5290,Z1388,Z1388⟩,⟨(R (R Z2452 u107 107) u127 127),Z6320,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3498,(R Z7566 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z761,(R (R Z4832 u12 12) u76 76),Z761,Z761⟩,⟨Z1656,(R (R Z5450 u100 100) u117 117),Z1656,Z1656⟩,⟨(R u99 Z2655 99),Z6677,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3691,(R (R Z7764 u28 28) u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4016 u12 12) u76 76) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,Z5007,Z1046,Z1046⟩,⟨Z1954,Z5736,Z1954,Z1954⟩,⟨(R u121 Z2963 121),(R Z6980 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4356 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1193,(R Z5170 u84 84),Z1193,Z1193⟩,⟨Z2242,Z6092,Z2242,Z2242⟩,⟨Z3322,(R Z7390 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5340 u90 90) u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2490,Z6408,Z2490,Z2490⟩,⟨Z3545,Z7609,Z3545,Z3545⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4868 u12 12) u76 76) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1712,(R Z5513 u93 93),Z1712,Z1712⟩,⟨Z2738,(R Z6764 u68 68),Z2738,Z2738⟩,⟨Z3763,(R Z7846 u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4116,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1100 u30 30),(R Z5058 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1992 7),Z5826,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),Z7048,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4477 u100 100) u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5214,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2318 u61 61),Z6180,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3375,Z7476,Z3375,Z3375⟩⟩,⟨⟨Z684,(R (R (R Z4786 u12 12) u76 76) u90 90),Z684,Z684⟩,⟨(R u63 Z1571 63),(R Z5368 u90 90),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u121 Z2541 121),Z6492,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,(R Z7692 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R Z5559 u93 93),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R u126 Z2815 126),(R Z6810 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R (R Z4940 u90 90) u100 100),Z917,Z917⟩,⟨Z1895,(R (R Z5654 u100 100) u107 107),Z1895,Z1895⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z6872 u52 52) u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z298,Z4221,Z298,Z298⟩,⟨Z1127,(R (R Z5088 u84 84) u93 93),Z1127,Z1127⟩,⟨(R u56 Z2049 56),(R Z5964 u68 68),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z3121 u122 122),(R Z7186 u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z512,(R Z4635 u117 117),Z512,Z512⟩,⟨(R Z1363 u28 28),(R Z5259 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2406,Z6272,Z2406,Z2406⟩,⟨Z3445,(R Z7522 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,(R Z5424 u93 93),Z1640,Z1640⟩,⟨(R (R Z2634 u35 35) u52 52),Z6584,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,⟨Z3661,(R Z7740 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3983 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,Z4986,Z971,Z971⟩,⟨Z1933,(R Z5717 u107 107),Z1933,Z1933⟩,⟨(R u57 Z2946 57),Z6940,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4287 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R Z5125 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z6032,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7316,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z618,(R (R Z4745 u12 12) u76 76),Z618,Z618⟩,⟨Z1392,(R Z5308 u117 117),Z1392,Z1392⟩,⟨Z2459,Z6340,Z2459,Z2459⟩,⟨Z3505,Z7584,Z3505,Z3505⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1666 1),Z5458,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u99 Z2659 99),Z6700,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3729,Z7788,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4032 u12 12) u76 76),Z160,Z160⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5023 u107 107),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1963,(R (R Z5792 u107 107) u117 117),Z1963,Z1963⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6990 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4387 u93 93) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1199,(R (R Z5183 u84 84) u117 117),Z1199,Z1199⟩,⟨Z2259,Z6112,Z2259,Z2259⟩,⟨Z3331,Z7418,Z3331,Z3331⟩⟩,⟨⟨Z656,(R (R (R Z4768 u12 12) u76 76) u90 90),Z656,Z656⟩,⟨(R u126 Z1546 126),(R Z5345 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2501 u110 110),Z6432,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3550,(R Z7625 u52 52),Z3550,Z3550⟩⟩,⟨⟨Z811,(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),Z811,Z811⟩,⟨(R Z1734 u42 42),(R (R Z5521 u93 93) u100 100),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2744 u61 61),(R (R Z6777 u52 52) u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3780⟩⟩,⟨⟨⟨Z261,(R (R Z4125 u84 84) u90 90),Z261,Z261⟩,⟨Z1105,(R (R Z5064 u84 84) u107 107),Z1105,Z1105⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5839 u117 117),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7102,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4524,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),(R Z5222 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2334,(R Z6196 u28 28),Z2334,Z2334⟩,⟨Z3382,(R Z7486 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z4791 u12 12) u76 76) u90 90),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1600 u93 93),(R (R (R Z5386 u90 90) u107 107) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2560,Z6512,Z2560,Z2560⟩,⟨Z3609,(R Z7696 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z859,(R (R Z4905 u84 84) u90 90),Z859,Z859⟩,⟨Z1829,(R Z5566 u93 93),Z1829,Z1829⟩,⟨Z2825,(R (R Z6819 u28 28) u68 68),Z2825,Z2825⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z938,(R Z4946 u90 90),Z938,Z938⟩,⟨Z1908,(R (R Z5672 u100 100) u107 107),Z1908,Z1908⟩,⟨(R u56 Z2881 56),(R (R Z6879 u52 52) u68 68),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4240 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),(R Z5095 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5980 u68 68),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z7217 u28 28),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z519,(R Z4659 u117 117),Z519,Z519⟩,⟨Z1372,(R Z5264 u117 117),Z1372,Z1372⟩,⟨(R u63 Z2417 63),(R Z6288 u52 52),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3455,(R (R Z7529 u28 28) u52 52),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1646,Z5435,Z1646,Z1646⟩,⟨Z2643,(R Z6596 u52 52),Z2643,Z2643⟩,⟨Z3668,(R Z7745 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z3993 u12 12) u76 76) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4994 u100 100),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1939,Z5725,Z1939,Z1939⟩,⟨(R u121 Z2955 121),(R Z6957 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4299 u90 90) u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1172 71),(R Z5141 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 Z2177 106),Z6048,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u126 Z3302 126),(R Z7333 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z625,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),Z625,Z625⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5319 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2475 u64 64),Z6360,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3521,(R Z7591 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z787,(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),Z787,Z787⟩,⟨(R u65 Z1692 65),(R (R Z5477 u107 107) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6712 u52 52),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3737,(R Z7810 u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4064,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1077,Z5031,Z1077,Z1077⟩,⟨(R Z1972 u110 110),(R Z5805 u107 107),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3021 57),(R Z6998 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4397 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1203,(R (R Z5196 u90 90) u100 100),Z1203,Z1203⟩,⟨Z2295,Z6128,Z2295,Z2295⟩,⟨Z3351,(R Z7449 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z663,(R (R (R Z4775 u12 12) u76 76) u107 107),Z663,Z663⟩,⟨(R u63 Z1557 63),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2506 u110 110),Z6448,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3568,Z7638,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4878 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u106 Z1746 106),(R Z5535 u93 93),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u62 Z2780 62),(R (R Z6796 u28 28) u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3789⟩⟩,⟨⟨⟨Z270,(R Z4131 u84 84),Z270,Z270⟩,⟨Z1110,(R Z5068 u84 84),Z1110,Z1110⟩,⟨(R u71 Z2018 71),Z5886,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3102,(R Z7132 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z428 65),(R Z4592 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5228 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2344 u110 110),Z6216,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3388,Z7492,Z3388,Z3388⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5393 u90 90) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2586 u52 52),(R Z6528 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3614,Z7720,Z3614,Z3614⟩⟩,⟨⟨Z875,(R Z4914 u84 84),Z875,Z875⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z5587 u100 100),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u56 Z2829 56),(R Z6835 u68 68),(R u56 Z2829 56),(R u56 Z2829 56)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37303 ok37303)
