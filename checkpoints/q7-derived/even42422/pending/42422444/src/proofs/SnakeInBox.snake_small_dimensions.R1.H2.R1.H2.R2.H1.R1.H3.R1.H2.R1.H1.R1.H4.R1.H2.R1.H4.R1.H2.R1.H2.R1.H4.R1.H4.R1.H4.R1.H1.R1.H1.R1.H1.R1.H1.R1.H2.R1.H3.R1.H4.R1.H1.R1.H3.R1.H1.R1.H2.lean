import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s32965 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277151) (lf 90117) (lf 90117)) (node (lf 4362346513) (lf 981870486713860124) (lf 4362346513) (lf 4362346513)) (node (lf 1581121) (lf 9150611993433217990732) (lf 1581121) (lf 1581121)) (node (lf 9076843046387410583718) (lf 7969786161343779700768) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 614411) (lf 819740903148535836) (lf 614411) (lf 614411)) (node (lf 26940786647049) (lf 100061329932328) (lf 26940786647049) (lf 26940786647049)) (node (lf 927851487757353094) (lf 936836692550352904) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023651) (lf 936857585284857894) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 102258474123275) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 1035922479141011500) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 7305631306099873546252) (lf 6375989319) (lf 6375989319)) (node (lf 3260675) (lf 1071975472529522776) (lf 3260675) (lf 3260675))) (node (node (lf 50031738707987) (lf 981890277923356683) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015642742935) (lf 1035927976699150390) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489244826) (lf 1044926383081701398) (lf 122060489244826) (lf 122060489244826)) (lf 3375405))) (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 7379517370382741323804) (lf 11476967587) (lf 11476967587)) (node (lf 106115288670369) (lf 9150639028225121796196) (lf 106115288670369) (lf 106115288670369)) (node (lf 1630363545428901930) (lf 7305658340891777351716) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112710479126669) (lf 94560953106443) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082649251) (lf 109956934729768) (lf 102816082649251) (lf 102816082649251)) (node (lf 14564335817) (lf 7305703361494888349704) (lf 14564335817) (lf 14564335817)) (node (lf 7986667575) (lf 936857585553293354) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 126450682724363) (lf 1220629) (lf 1220629)) (node (lf 4362477615) (lf 1116992771199516724) (lf 4362477615) (lf 4362477615)) (node (lf 114912791199944) (lf 936845488911941644) (lf 114912791199944) (lf 114912791199944)) (lf 3293453)) (node (node (lf 8043618172539877081226) (lf 1053952273028038728) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576050203) (lf 8412616119798322495546) (lf 34638576050203) (lf 34638576050203)) (node (lf 23623041056) (lf 1044957169407737878) (lf 23623041056) (lf 23623041056)) (lf 3359035))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 1035913683047989276) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 101166881873968) (lf 15235342531) (lf 15235342531)) (node (lf 15906726061) (lf 909828290805055524) (lf 15906726061) (lf 15906726061))) (node (node (lf 81605370723245044590002182) (lf 125353386082344) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510458380) (lf 1117019159478976552) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 120410416455883) (lf 127557308579848) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835801273) (lf 1071971072335527984) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 84023517546408279781031942) (lf 981884783653765174) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691421747) (lf 112155958018100) (lf 3691421747) (lf 3691421747)) (node (lf 1728661) (lf 1044953870201716748) (lf 1728661) (lf 1728661)) (lf 3293463)) (node (node (lf 720662262378037388) (lf 136347495612423) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953559227) (lf 8486403099391829803072) (lf 12953559227) (lf 12953559227)) (node (lf 1876069) (lf 6494019610548032061466) (lf 1876069) (lf 1876069)) (lf 3522881))) (node (node (node (lf 1237127) (lf 3375485) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 1026915279751708712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1876101) (lf 936830095480487944) (lf 1876101) (lf 1876101)) (node (lf 1076488969238724782) (lf 7305703377987562766374) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187857) (lf 864785690750451723) (lf 1187857) (lf 1187857)) (node (lf 103915460010125) (lf 9150422824656682041388) (lf 103915460010125) (lf 103915460010125)) (node (lf 22280773644) (lf 1044916486805815308) (lf 22280773644) (lf 22280773644)) (node (lf 16577847487) (lf 7969885257028256448574) (lf 16577847487) (lf 16577847487))) (node (node (lf 12416458901) (lf 102260353220619) (lf 12416458901) (lf 12416458901)) (node (lf 34638307680295) (lf 1117018059967332404) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885001) (lf 6051225692985136201750) (lf 16711885001) (lf 16711885001)) (lf 3195173)) (node (node (lf 86441664369572614550798358) (lf 1117018059967332363) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11732417495893935505438) (lf 9150639008433912496192) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 131407277777123) (lf 1044953871141240858) (lf 131407277777123) (lf 131407277777123)) (lf 3457357)))) (node (node (node (node (lf 155659) (lf 3408225) (lf 155659) (lf 155659)) (node (lf 12953329823) (lf 8043555121041219354652) (lf 12953329823) (lf 12953329823)) (node (lf 175926222913568) (lf 1035947767908483158) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608659657) (lf 127555698163744) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1663115) (lf 900805696709787676) (lf 1663115) (lf 1663115)) (node (lf 32438613270563) (lf 1116992771199516712) (lf 32438613270563) (lf 32438613270563)) (node (lf 1035941177349128326) (lf 7305649318299359805448) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859763) (lf 936859784308146214) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 105562444922932) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 8486484153190006341676) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 936838891842076684) (lf 14027448519) (lf 14027448519)) (lf 3547567)) (node (node (lf 87421711769747) (lf 1035933476472012864) (lf 87421711769747) (lf 87421711769747)) (node (lf 7010591510958326464662) (lf 8486484158687564480566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 855785094336987158) (lf 1826911) (lf 1826911)) (lf 3522861))) (node (node (node (lf 1335435) (lf 3441003) (lf 1335435) (lf 1335435)) (node (lf 12013854883) (lf 9150404801462079504412) (lf 12013854883) (lf 12013854883)) (node (lf 9445602264933595545776) (lf 792710508083281932) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307900137643) (lf 6494019616045590200356) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 6346382602072256233604) (lf 100064618266664) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6862972516324592599178) (lf 1053952271081603112) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128107668971721) (lf 1044931879700398088) (lf 128107668971721) (lf 128107668971721)) (node (lf 2023655) (lf 114361558761520) (lf 2023655) (lf 2023655))) (node (node (lf 10537312403) (lf 136347495333899) (lf 10537312403) (lf 10537312403)) (node (lf 4362477609) (lf 105558888153140) (lf 4362477609) (lf 4362477609)) (node (lf 114912791167120) (lf 999900281742016524) (lf 114912791167120) (lf 114912791167120)) (lf 3260687)) (node (node (lf 15944730714125) (lf 1026932871938015243) (lf 15944730714125) (lf 15944730714125)) (node (lf 11584834533905444192282) (lf 1026922976333447226) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6778806339) (lf 7453205266386399789082) (lf 6778806339) (lf 6778806339)) (lf 3506491))) (node (node (node (lf 10000375941) (lf 3424627) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 8634058096983858167836) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369576643) (lf 999907976779907142) (lf 15369576643) (lf 15369576643)) (node (lf 1067481769849749676) (lf 1071957877390688292) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1433745) (lf 126450682626059) (lf 1433745) (lf 1433745)) (node (lf 103915728511147) (lf 900814488306352172) (lf 103915728511147) (lf 103915728511147)) (node (lf 129207314784459) (lf 5903624713299868942348) (lf 129207314784459) (lf 129207314784459)) (node (lf 1121531562716496056) (lf 114361961480254) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 819742003734659206) (lf 1035927976698888203) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550856883) (lf 1117004865827602484) (lf 12550856883) (lf 12550856883)) (node (lf 52232775720983) (lf 936836693355659284) (lf 52232775720983) (lf 52232775720983)) (lf 3244315)) (node (node (lf 846764701413179532) (lf 1035947770123173978) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953559197) (lf 8043699256020504772672) (lf 12953559197) (lf 12953559197)) (node (lf 15906676963) (lf 7453250302382673575962) (lf 15906676963) (lf 15906676963)) (lf 3227975))) (node (node (node (lf 40134926016521) (lf 3473789) (lf 40134926016521) (lf 40134926016521)) (node (lf 100617059360931) (lf 105557411659816) (lf 100617059360931) (lf 100617059360931)) (node (lf 56629748359235) (lf 5903633718300100444168) (lf 56629748359235) (lf 56629748359235)) (node (lf 24696963120) (lf 8191147093527231856678) (lf 24696963120) (lf 24696963120))) (node (node (lf 2214731785) (lf 94563771711499) (lf 2214731785) (lf 2214731785)) (node (lf 8707655931444491223180) (lf 8412580083304722071596) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906480331) (lf 6272568601973985820684) (lf 15906480331) (lf 15906480331)) (node (lf 140753999085758) (lf 999913479236993086) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 14563942537) (lf 1026922976333217803) (lf 14563942537) (lf 14563942537)) (node (lf 11437512784544503578646) (lf 8412553067204515938358) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 7305631311597431685142) (lf 1794139) (lf 1794139)) (lf 3227943)) (node (node (lf 14966595743) (lf 1117019160485757030) (lf 14966595743) (lf 14966595743)) (node (lf 106115691405487) (lf 1026930672914841672) (lf 106115691405487) (lf 106115691405487)) (node (lf 131407277777095) (lf 7969732118148251156512) (lf 131407277777095) (lf 131407277777095)) (lf 3424599)))) (node (node (node (node (lf 548883) (lf 3539297) (lf 548883) (lf 548883)) (node (lf 12953329809) (lf 837755296490618908) (lf 12953329809) (lf 12953329809)) (node (lf 106115691389105) (lf 1117018059967332438) (lf 106115691389105) (lf 106115691389105)) (node (lf 136355080093924) (lf 1044943975939096608) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 42334217674757) (lf 1026906486276390940) (lf 42334217674757) (lf 42334217674757)) (node (lf 90068884478223274941366282) (lf 1053944574500093992) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399367) (lf 828753600028393480) (lf 14027399367) (lf 14027399367)) (node (lf 958565) (lf 1071971071664439334) (lf 958565) (lf 958565))) (node (node (lf 12013707411) (lf 9060401204) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 9150620983040286703660) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 7453232280287582666764) (lf 14966972619) (lf 14966972619)) (lf 3227913)) (node (node (lf 120407060603027) (lf 1116998268757737483) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651826838) (lf 9150611981338590085174) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967070927) (lf 936853186164539414) (lf 14967070927) (lf 14967070927)) (lf 3375413))) (node (node (node (lf 1597603) (lf 3162479) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 8043645193033766928412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9445602263833815416992) (lf 999883787524096026) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 129207851638955) (lf 828759099465662500) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7527046286980775231620) (lf 102263909990440) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913991695749628042) (lf 125351037157416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663051) (lf 936853185225015304) (lf 1663051) (lf 1663051)) (node (lf 1693419988264583256) (lf 936857585955946544) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1286293) (lf 864791193073483830) (lf 1286293) (lf 1286293)) (node (lf 106114751766673) (lf 1053947873035026484) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151171) (lf 936857583540027404) (lf 5839151171) (lf 5839151171)) (lf 3195157)) (node (node (lf 1279038238836817932) (lf 1117004867103031372) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911276699) (lf 8634103149472806371386) (lf 105015911276699) (lf 105015911276699)) (node (lf 15369789635) (lf 828752501724708890) (lf 15369789635) (lf 15369789635)) (lf 3277119))) (node (node (node (lf 1220741) (lf 3408249) (lf 1220741) (lf 1220741)) (node (lf 125355399856260) (lf 9150638988642703196188) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679561) (lf 5534653800828964536328) (lf 1679561) (lf 1679561)) (node (lf 61030076833839) (lf 972891879727890468) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695883) (lf 136348502523944) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 1053936877918650412) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634004080183119200394) (lf 6493920523659648335884) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2105533) (lf 114362766786634) (lf 2105533) (lf 2105533))) (node (node (lf 14563860629) (lf 1116992771199516683) (lf 14563860629) (lf 14563860629)) (node (lf 12550824083) (lf 128649974693940) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 936845489448812564) (lf 52232641372183) (lf 52232641372183)) (lf 3440925)) (node (node (lf 4228128799) (lf 1117012562409111563) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244535) (lf 1053947873035206720) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906676901) (lf 7453277323980437848090) (lf 15906676901) (lf 15906676901)) (lf 3424585))) (node (node (node (lf 9740205152082650513412) (lf 109960223064075) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 819750800901554310) (lf 125351036878888) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 56630687883331) (lf 6493929528659879837704) (lf 56630687883331) (lf 56630687883331)) (node (lf 958563) (lf 891813892429758502) (lf 958563) (lf 958563))) (node (node (lf 10805715085) (lf 1035922479140667403) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 8043681230626878980140) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 6051225687487578062860) (lf 14027432077) (lf 14027432077)) (node (lf 2105593) (lf 999913479773864006) (lf 2105593) (lf 2105593))) (node (node (lf 972865490509791368) (lf 1053944576715079738) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 101717107957911) (lf 9150449851752004452406) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275482) (lf 6493992586751244533782) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408169)) (node (node (lf 12819095703) (lf 1117021358502264843) (lf 12819095703) (lf 12819095703)) (node (lf 12953575599) (lf 8412697192288196706376) (lf 12953575599) (lf 12953575599)) (node (lf 128108608413863) (lf 936839992695898144) (lf 128108608413863) (lf 128108608413863)) (lf 3277145)))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 981870486713958428) (lf 2885984291) (lf 2885984291)) (node (lf 141300197744801) (lf 9150612001129799385178) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925227) (lf 127557308776480) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 1116978478555529244) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 981890277923356712) (lf 102816082665643) (lf 102816082665643)) (node (lf 119311039013063) (lf 1044926382142177288) (lf 119311039013063) (lf 119311039013063)) (node (lf 8121147479) (lf 1044931881982099498) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 119856096297012) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 100061329932340) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 1044928581433901068) (lf 16040845519) (lf 16040845519)) (lf 3178765)) (node (node (lf 6862900449933387776138) (lf 981894678989979720) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622839) (lf 7379562422871689527354) (lf 16711622839) (lf 16711622839)) (node (lf 23623090264) (lf 936859783234404374) (lf 23623090264) (lf 23623090264)) (lf 3506485))) (node (node (node (lf 1409359877) (lf 3375473) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275619) (lf 9150485866255372320796) (lf 55528894275619) (lf 55528894275619)) (node (lf 1728707) (lf 101166210785318) (lf 1728707) (lf 1728707)) (node (lf 1062978719843958954) (lf 7969786163542802956324) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 253963) (lf 112155286634507) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 1026940568519524392) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 1044943974328483848) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 141303956299961) (lf 7969903263730184568880) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10256632915856606773254) (lf 100061329932299) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864788446912544912) (lf 1026930672914726964) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728659) (lf 972891878117277708) (lf 1728659) (lf 1728659)) (lf 3162391)) (node (node (lf 103914386186389) (lf 125353654517846) (lf 103914386186389) (lf 103914386186389)) (node (lf 855787295844221082) (lf 7527172407557188288576) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504007331) (lf 6272640667264605274138) (lf 15504007331) (lf 15504007331)) (lf 3408193))) (node (node (node (lf 188423) (lf 3506553) (lf 188423) (lf 188423)) (node (lf 30239321546787) (lf 864785690750451752) (lf 30239321546787) (lf 30239321546787)) (node (lf 15369576581) (lf 8190984947447971807240) (lf 15369576581) (lf 15369576581)) (node (lf 16040943823) (lf 6494019617145101828134) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433759) (lf 819749693805658123) (lf 1433759) (lf 1433759)) (node (lf 103915728511141) (lf 8043600165833586163756) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 7453151215494289850380) (lf 1679437) (lf 1679437)) (node (lf 17249001663) (lf 15570960568) (lf 17249001663) (lf 17249001663))) (node (node (lf 12416376969) (lf 900822189115768890) (lf 12416376969) (lf 12416376969)) (node (lf 1387172460461703188) (lf 1053962166686400564) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5973401673) (lf 972891878654148628) (lf 5973401673) (lf 5973401673)) (lf 3490079)) (node (node (lf 6375596059) (lf 1035953267949748324) (lf 6375596059) (lf 6375596059)) (node (lf 35738356211743) (lf 8634058116775067467840) (lf 35738356211743) (lf 35738356211743)) (node (lf 65428391780423) (lf 936857584479551514) (lf 65428391780423) (lf 65428391780423)) (lf 3260747))) (node (node (node (lf 1138699) (lf 774704907143184412) (lf 1138699) (lf 1138699)) (node (lf 8486322024707295297670) (lf 837769590141796392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768226848774) (lf 8191029983444245594120) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811091) (lf 999900283486847014) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 100064618266676) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 918828887755554860) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 7010456379322219577356) (lf 1695823) (lf 1695823)) (node (lf 3187075) (lf 127557309120586) (lf 3187075) (lf 3187075))) (node (node (lf 972878685320413320) (lf 918839882200645643) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 135802102669479) (lf 8412634131997808754742) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 6494001593950499291158) (lf 122610245066907) (lf 122610245066907)) (lf 3195179)) (node (node (lf 35736342749213) (lf 819740897712603164) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325103) (lf 9150639012831959007304) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 936842191719186464) (lf 131407143297191) (lf 131407143297191)) (lf 3440987))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 10625612834976808796176) (lf 1026906483658653724) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356162593) (lf 9150621000632472748108) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266164902) (lf 8191147090228696973344) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155211) (lf 819740903416971292) (lf 1155211) (lf 1155211)) (node (lf 1333091880732508196) (lf 981884780365135912) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8486430125394151096454) (lf 8191075019440519381000) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023635) (lf 7969885243834116915238) (lf 2023635) (lf 2023635))) (node (node (lf 7674638256168252833928) (lf 102263909990452) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 1053936877918928940) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 936836692818788364) (lf 7449731143) (lf 7449731143)) (node (lf 3318163) (lf 127558248693854) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 981890281211904064) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505322663) (lf 1053942375477067830) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489179290) (lf 828755799991205910) (lf 122060489179290) (lf 122060489179290)) (lf 3391789))) (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 819740899860201500) (lf 12013838499) (lf 12013838499)) (node (lf 141300197695665) (lf 9150639029324633423974) (lf 141300197695665) (lf 141300197695665)) (node (lf 1630361895557480490) (lf 936839992964333604) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112711552868493) (lf 9060122664) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204361715875) (lf 981894675969933352) (lf 129204361715875) (lf 129204361715875)) (node (lf 15638077641) (lf 936845488643506184) (lf 15638077641) (lf 15638077641)) (node (lf 2040055) (lf 1044953872214982698) (lf 2040055) (lf 2040055))) (node (node (lf 29139004465171) (lf 126453166161972) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416605737) (lf 900822184887795764) (lf 35737416605737) (lf 35737416605737)) (node (lf 941365585509941392) (lf 1044931879968833548) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162383)) (node (node (lf 1286173) (lf 1117002667811340360) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629418) (lf 9150485882748046737466) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1859683) (lf 6051252716781923729434) (lf 1859683) (lf 1859683)) (lf 3391803))) (node (node (node (lf 9463472261) (lf 3539313) (lf 9463472261) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 1116978477548617756) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 114361021407280) (lf 14161633475) (lf 14161633475)) (node (lf 15906676941) (lf 114361558663204) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187979) (lf 125351036780555) (lf 1187979) (lf 1187979)) (node (lf 1351104630041640972) (lf 1117021358502264872) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129206509478091) (lf 8191327221019652587528) (lf 129206509478091) (lf 129206509478091)) (node (lf 1153058410315186392) (lf 8191327243009885143088) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12282159251) (lf 1026920779659116598) (lf 12282159251) (lf 12282159251)) (node (lf 3959857203) (lf 981896874993221684) (lf 3959857203) (lf 3959857203)) (node (lf 1777813) (lf 936831195797438484) (lf 1777813) (lf 1777813)) (lf 3326231)) (node (node (lf 846764701413228692) (lf 136348502523990) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12685107373) (lf 8633977051981774651456) (lf 12685107373) (lf 12685107373)) (node (lf 195720855199842) (lf 828755800259641370) (lf 195720855199842) (lf 195720855199842)) (lf 3547567))) (node (node (node (lf 1368199) (lf 3391869) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 1053936877918584872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026932878649868420) (lf 8191020976244990836744) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 3014766) (lf 7453277330577507614758) (lf 3014766) (lf 3014766))) (node (node (lf 1140957193) (lf 900814492534374444) (lf 1140957193) (lf 1140957193)) (node (lf 130303739076749) (lf 7379562415175108132908) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432139) (lf 8781316788803793485836) (lf 14027432139) (lf 14027432139)) (node (lf 16577716415) (lf 8191246185913173721150) (lf 16577716415) (lf 16577716415))) (node (node (lf 12416360585) (lf 102263910219834) (lf 12416360585) (lf 12416360585)) (node (lf 34638307581975) (lf 1117019159478976564) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777865) (lf 828747003898052630) (lf 1777865) (lf 1777865)) (lf 3309861)) (node (node (lf 10805829787) (lf 1117018061242564708) (lf 10805829787) (lf 10805829787)) (node (lf 11732417495893667069982) (lf 918844280918343752) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 128108608643271) (lf 7305649331493499338784) (lf 128108608643271) (lf 128108608643271)) (lf 3490125)))) (node (node (node (node (lf 286731) (lf 3440993) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 8412490002516081475612) (lf 10805813393) (lf 10805813393)) (node (lf 106115691421881) (lf 1117012562409111638) (lf 106115691421881) (lf 106115691421881)) (node (lf 136904835915977) (lf 7305766425083811184672) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155085) (lf 85767678558219) (lf 1155085) (lf 1155085)) (node (lf 58826892337187) (lf 900822184887795752) (lf 58826892337187) (lf 58826892337187)) (node (lf 1646665) (lf 936838891573641224) (lf 1646665) (lf 1646665)) (node (lf 1728691) (lf 972891879862108198) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 109960223064116) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 8634058105779951190060) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 1044925282898968588) (lf 14966989007) (lf 14966989007)) (lf 3383707)) (node (node (lf 102815008792731) (lf 1035933474257109003) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651925158) (lf 8634058111277509328950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376087639) (lf 891813891356016662) (lf 6376087639) (lf 6376087639)) (lf 3178801))) (node (node (node (lf 1597579) (lf 3457387) (lf 1597579) (lf 1597579)) (node (lf 15235080355) (lf 7379535384781250838556) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933595545760) (lf 114358605488140) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407411962059) (lf 828755800930730020) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7526974222789667537028) (lf 100059182333963) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633859947400709554314) (lf 1117002666804314152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013001) (lf 114361558433800) (lf 119311039013001) (lf 119311039013001)) (node (lf 2023607) (lf 972878686393663536) (lf 2023607) (lf 2023607))) (node (node (lf 1220755) (lf 136348770959412) (lf 1220755) (lf 1220755)) (node (lf 4362477585) (lf 981890277923356724) (lf 4362477585) (lf 4362477585)) (node (lf 114912656949392) (lf 127555697999884) (lf 114912656949392) (lf 114912656949392)) (lf 3293455)) (node (node (lf 18143888187405) (lf 1035940071326973963) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559979) (lf 1116994970223034426) (lf 105016045559979) (lf 105016045559979)) (node (lf 7181492323) (lf 6125057707475405668378) (lf 7181492323) (lf 7181492323)) (lf 3522875))) (node (node (node (lf 11074117765) (lf 3539315) (lf 11074117765) (lf 11074117765)) (node (lf 94569074278532) (lf 9150566931048665137180) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679555) (lf 118761215402072) (lf 1679555) (lf 1679555)) (node (lf 1957999) (lf 7305766427282834440228) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 126453166161960) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 94563771777068) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314800843) (lf 6051198665889813790732) (lf 129207314800843) (lf 129207314800843)) (node (lf 1153058409375531192) (lf 127556101013566) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10805764245) (lf 1035927979182309430) (lf 10805764245) (lf 10805764245)) (node (lf 12282388643) (lf 119852807929908) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 936838892378947604) (lf 48934106488855) (lf 48934106488855)) (lf 3277083)) (node (node (lf 1302559) (lf 1035947767908483083) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 9150503900445091135552) (lf 12684992669) (lf 12684992669)) (node (lf 15369789605) (lf 936842191316533274) (lf 15369789605) (lf 15369789605)) (lf 3260743))) (node (node (node (lf 9740061023700435124228) (lf 3506557) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005338427555) (lf 109955995041832) (lf 127005338427555) (lf 127005338427555)) (node (lf 47834058006599) (lf 6051207670890045292552) (lf 47834058006599) (lf 47834058006599)) (node (lf 24696963120) (lf 1044931881713664038) (lf 24696963120) (lf 24696963120))) (node (node (lf 3288473609) (lf 94567328825388) (lf 3288473609) (lf 3288473609)) (node (lf 8707709976289488486540) (lf 8633941012189639344172) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980237) (lf 7305586270103599759372) (lf 13758980237) (lf 13758980237)) (node (lf 140753998954686) (lf 1044953873557159998) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 14564139169) (lf 1026922978950807610) (lf 14564139169) (lf 14564139169)) (node (lf 11437512780695877238806) (lf 9150422830154240180278) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 936836693489877014) (lf 52232909840411) (lf 52232909840411)) (lf 3260711)) (node (node (lf 10671579287) (lf 1117019159478976523) (lf 10671579287) (lf 10671579287)) (node (lf 12953575611) (lf 1035937872303800392) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777063) (lf 8191093047033168429088) (lf 131407277777063) (lf 131407277777063)) (lf 3178841)))) (node (node (node (node (lf 548899) (lf 3375461) (lf 548899) (lf 548899)) (node (lf 864779649745649808) (lf 864776894657495068) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691389089) (lf 1117019159478976598) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108541542600) (lf 936859783905493024) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42334217805837) (lf 1035913683047514123) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267570048622602) (lf 1116994970222805032) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14564270279) (lf 7305658325498614562824) (lf 14564270279) (lf 14564270279)) (node (lf 958517) (lf 828759099868315690) (lf 958517) (lf 958517))) (node (node (lf 14161191059) (lf 5771788299) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 9150638997438796218412) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 936839991353720844) (lf 16040714443) (lf 16040714443)) (lf 3260681)) (node (node (lf 120409073885339) (lf 918844284206678088) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653868811560468630) (lf 8634112154473037873206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967070879) (lf 936857584211116054) (lf 14967070879) (lf 14967070879)) (lf 3391797))) (node (node (node (lf 7158066364012550996100) (lf 3260783) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 9150449837458353291292) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 792721503199559712) (lf 5033746499) (lf 5033746499)) (node (lf 1071986469458690250) (lf 7305703376888051138596) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 253969) (lf 105562176487464) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 126450683002920) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 936857583271591944) (lf 50033081294923) (lf 50033081294923)) (node (lf 206716307161204) (lf 8191246178216592326704) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1220741) (lf 864791188308672523) (lf 1220741) (lf 1220741)) (node (lf 864788446912544912) (lf 1116998268757737524) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839151123) (lf 8191246158425383026700) (lf 5839151123) (lf 5839151123)) (lf 3227925)) (node (node (lf 1279039888305586188) (lf 119856096297046) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911211163) (lf 9150611983537613340730) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789603) (lf 7305649328194964455450) (lf 15369789603) (lf 15369789603)) (lf 3309887))) (node (node (node (lf 1351813) (lf 3424633) (lf 1351813) (lf 1351813)) (node (lf 1026915284114751620) (lf 94561490010152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369609417) (lf 6124949611188743929864) (lf 15369609417) (lf 15369609417)) (node (lf 13503516619794991923246) (lf 999913477492162596) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302663) (lf 136347495235595) (lf 1302663) (lf 1302663)) (node (lf 130303739125925) (lf 1116987273641361452) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634058124478226456714) (lf 828743704692031500) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1941693) (lf 127556906319946) (lf 1941693) (lf 1941693))) (node (node (lf 10805764233) (lf 1116992772475125814) (lf 10805764233) (lf 10805764233)) (node (lf 837769598262853778) (lf 136347495612468) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215151174) (lf 114361558532116) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3473693)) (node (node (lf 6375612447) (lf 1117012563684425818) (lf 6375612447) (lf 6375612447)) (node (lf 35738356244527) (lf 1116998268757917760) (lf 35738356244527) (lf 35738356244527)) (node (lf 1062977070778040484) (lf 909828290133966874) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3162443))) (node (node (node (lf 9740205152083120300038) (lf 9060401163) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1035923583015338118) (lf 126450682724392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630687948871) (lf 7453160220494521352200) (lf 56630687948871) (lf 56630687948871)) (node (lf 958547) (lf 909828290939273254) (lf 958547) (lf 958547))) (node (node (lf 11879456909) (lf 1053936877918584843) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 8412616112101741101100) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323533) (lf 6125012663782550487052) (lf 130306155323533) (lf 130306155323533)) (node (lf 2105537) (lf 127557309087814) (lf 2105537) (lf 2105537))) (node (node (lf 972878685320429716) (lf 1116994970222805003) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015777091751) (lf 900819986804178998) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224209946) (lf 828752501456273430) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3424553)) (node (node (lf 14966579351) (lf 1117021359777448042) (lf 14966579351) (lf 14966579351)) (node (lf 12953575583) (lf 9150566955237920948296) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526599) (lf 7969741125347505913888) (lf 131407143526599) (lf 131407143526599)) (lf 3342681)))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (node (lf 3422855203) (lf 1026906483658752028) (lf 3422855203) (lf 3422855203)) (node (lf 106115557171377) (lf 9150621008329054142554) (lf 106115557171377) (lf 106115557171377)) (node (lf 61030076604459) (lf 8191327234213792120864) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017453136196747268) (lf 1116978477548142603) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102815948431523) (lf 1026926274868150312) (lf 102815948431523) (lf 102815948431523)) (node (lf 128107132035271) (lf 8191120055436793167880) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121147447) (lf 909828291207708714) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 125353386082356) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 981884780365135924) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 828759097855049740) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3195149)) (node (node (lf 8043492070650799079562) (lf 1026930675263766600) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 8043645209526441345082) (lf 16711688377) (lf 16711688377)) (node (lf 193520355442720) (lf 972891878788366358) (lf 193520355442720) (lf 193520355442720)) (lf 3522869))) (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (node (lf 29140078370853) (lf 9150503880653881835548) (lf 29140078370853) (lf 29140078370853)) (node (lf 1859779) (lf 114360350318630) (lf 1859779) (lf 1859779)) (node (lf 1071985919098699946) (lf 8191147092427720228900) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385055) (lf 9060401192) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 1035947767908483112) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 936859782294880264) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905775456441) (lf 972891880533196848) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10256777031044682629126) (lf 100064886964278) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105564995960976) (lf 1035937872303685684) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569923) (lf 999913475881549836) (lf 14698569923) (lf 14698569923)) (lf 3211543)) (node (node (lf 103914386186381) (lf 126452897726550) (lf 103914386186381) (lf 103914386186381)) (node (lf 855787295844155546) (lf 900825484362317888) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15772442819) (lf 828753601236353050) (lf 15772442819) (lf 15772442819)) (lf 3440961))) (node (node (node (lf 319495) (lf 3539321) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 900814488306286632) (lf 30239724216359) (lf 30239724216359)) (node (lf 1876173) (lf 8781280757807751200776) (lf 1876173) (lf 1876173)) (node (lf 16040943791) (lf 828755801064947750) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695903) (lf 819749699509993516) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 8412535047308448284716) (lf 97318390243469) (lf 97318390243469)) (node (lf 22280773706) (lf 936830095748923404) (lf 22280773706) (lf 22280773706)) (node (lf 17248936127) (lf 127558248497246) (lf 17248936127) (lf 17248936127))) (node (node (lf 14563860617) (lf 900822189384204346) (lf 14563860617) (lf 14563860617)) (node (lf 11363716796102272647188) (lf 1117012562409111604) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8120901719) (lf 999913476418420756) (lf 8120901719) (lf 8120901719)) (lf 3178785)) (node (node (lf 4228112407) (lf 1053967666190827620) (lf 4228112407) (lf 4228112407)) (node (lf 34638576148527) (lf 9150566950839874437184) (lf 34638576148527) (lf 34638576148527)) (node (lf 61029808136231) (lf 7969903251635556663322) (lf 61029808136231) (lf 61029808136231)) (lf 3342667))) (node (node (node (lf 106507) (lf 85770967089180) (lf 106507) (lf 106507)) (node (lf 26940786663461) (lf 864791188308672552) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217821735768159698950) (lf 1044917586049024008) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811059) (lf 127555698212902) (lf 811059) (lf 811059))) (node (node (lf 14026940553) (lf 100059182432267) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 9150503889449974857772) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 7305604284502109274124) (lf 5302214727) (lf 5302214727)) (node (lf 3195139) (lf 1071971074080358474) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 105562176667712) (lf 1269787) (lf 1269787)) (node (lf 135802102669463) (lf 9150503894947532996662) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245001371) (lf 828753600967917590) (lf 122610245001371) (lf 122610245001371)) (lf 3244331)) (node (node (lf 4362346527) (lf 837755296490520604) (lf 4362346527) (lf 4362346527)) (node (lf 12819325087) (lf 1026932871938097228) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394310) (lf 828759099197227040) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473755))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 286725) (lf 286725)) (node (lf 10805829789) (lf 1116978477548240924) (lf 10805829789) (lf 10805829789)) (node (lf 175926223028272) (lf 9150639015030982262860) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870067985174806694) (lf 891813892027105312) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1269899) (lf 837755296490422283) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 1026920777309929512) (lf 1400875) (lf 1400875)) (node (lf 1035937878814244998) (lf 6493992579054663139336) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023603) (lf 8191246172719034187814) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 105562176487476) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 1116987273641639980) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 6493992581253686394892) (lf 7449862223) (lf 7449862223)) (node (lf 3449251) (lf 130857454665838) (lf 3449251) (lf 3449251))) (node (node (lf 85232590831888008332066826) (lf 1026926277217255488) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322647) (lf 1116992771199778870) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410617757850) (lf 7305703369191469744150) (lf 120410617757850) (lf 120410617757850)) (lf 3440941))) (node (node (node (lf 1597575) (lf 3359083) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 8043600157037493141532) (lf 15235063971) (lf 15235063971)) (node (lf 141300197630113) (lf 114358337052680) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407546245323) (lf 7969741127546529169444) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 95118293049477) (lf 3489988619) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167055019) (lf 1026930672914726952) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027399305) (lf 7969786148149640167432) (lf 14027399305) (lf 14027399305)) (node (lf 16712130791) (lf 891813893100847152) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836931262867980292) (lf 128649974415371) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3288703017) (lf 1116994970222805044) (lf 3288703017) (lf 3288703017)) (node (lf 941365585509941392) (lf 909828289194442764) (lf 941365585509941392) (lf 941365585509941392)) (lf 3211535)) (node (node (lf 18143888236565) (lf 1117002668079775816) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629402) (lf 8412634134196832010298) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913040483) (lf 6272613645666841002010) (lf 6913040483) (lf 6913040483)) (lf 3440955))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 8412697168098940895260) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15235375299) (lf 13960151157) (lf 15235375299) (lf 15235375299)) (node (lf 15906676909) (lf 999900283352629284) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187975) (lf 125353654517800) (lf 1187975) (lf 1187975)) (node (lf 1351106279510409228) (lf 819749693805723692) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120410282221763) (lf 5534689831825006821388) (lf 120410282221763) (lf 120410282221763)) (node (lf 1153058410315186360) (lf 1044953872617635888) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12282224791) (lf 1026920777309929483) (lf 12282224791) (lf 12282224791)) (node (lf 3557187603) (lf 1026932871938015284) (lf 3557187603) (lf 3557187603)) (node (lf 14497235092) (lf 6051225691885624573972) (lf 14497235092) (lf 14497235092)) (lf 3162395)) (node (node (lf 846764701413228684) (lf 136347495612427) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685107357) (lf 9150485886046581620800) (lf 12685107357) (lf 12685107357)) (node (lf 1603345245797105700) (lf 7010528444612839030810) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3162439))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 1116987273641295912) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1630279) (lf 8781316786604770230280) (lf 1630279) (lf 1630279)) (node (lf 24696963120) (lf 936845490656772134) (lf 24696963120) (lf 24696963120))) (node (node (lf 2214731789) (lf 900814492802809900) (lf 2214731789) (lf 2214731789)) (node (lf 6936768500368374268044) (lf 864785692227010604) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323595) (lf 5682272791614206427148) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040845503) (lf 1044943977952362558) (lf 16040845503) (lf 16040845503))) (node (node (lf 14564139157) (lf 981886982408585274) (lf 14564139157) (lf 14564139157)) (node (lf 65425170161703) (lf 1117021358502264884) (lf 65425170161703) (lf 65425170161703)) (node (lf 2040025) (lf 936833394954944534) (lf 2040025) (lf 2040025)) (lf 3162407)) (node (node (lf 10805829783) (lf 1053968763756265483) (lf 10805829783) (lf 10805829783)) (node (lf 11732412989545260630046) (lf 9150503904843137646664) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108608643239) (lf 7453223284083444187168) (lf 128108608643239) (lf 128108608643239)) (lf 3539277)))) (node (node (node (node (lf 548875) (lf 3490145) (lf 548875) (lf 548875)) (node (lf 12953329821) (lf 9150359765465805717532) (lf 12953329821) (lf 12953329821)) (node (lf 106115691421873) (lf 1035953265466703958) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835899593) (lf 936853186835628064) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 24740957921293) (lf 981870486713761803) (lf 24740957921293) (lf 24740957921293)) (node (lf 58827831877675) (lf 102260353220648) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166964745) (lf 7969732104954111623176) (lf 48933166964745) (lf 48933166964745)) (node (lf 135255098540210) (lf 999913477626380326) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10134659219) (lf 109960491499572) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 9150566939844758159404) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 828753600296828940) (lf 16040730831) (lf 16040730831)) (lf 3178761)) (node (node (lf 120407194837147) (lf 1053947874981527616) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925142) (lf 9150566945342316298294) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376087631) (lf 114361558548502) (lf 6376087631) (lf 6376087631)) (lf 3244337))) (node (node (node (lf 1335443) (lf 3506539) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 8043618171436002656284) (lf 12013887651) (lf 12013887651)) (node (lf 9445602264933595480224) (lf 114359276576790) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407411962027) (lf 7305676355290286866468) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7527046280383705464964) (lf 102263641554984) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913991695816810634) (lf 1117004865827602472) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 128107132035209) (lf 972878683709308936) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781943) (lf 127555698294832) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 837769590141796363) (lf 10537312403) (lf 10537312403)) (node (lf 91880723694654925561987088) (lf 1026926274868150324) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728595) (lf 936853185493450764) (lf 1728595) (lf 1728595)) (lf 3326223)) (node (node (lf 1279039888305635348) (lf 1053954470104891403) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 103916399648923) (lf 8412697184591615311930) (lf 103916399648923) (lf 103916399648923)) (node (lf 15504023779) (lf 6272631660065350516762) (lf 15504023779) (lf 15504023779)) (lf 3162431))) (node (node (node (lf 1155205) (lf 3252619) (lf 1155205) (lf 1155205)) (node (lf 125355869642914) (lf 9150611967044938924060) (lf 125355869642914) (lf 125355869642914)) (node (lf 15369609411) (lf 1071978764957499486) (lf 15369609411) (lf 15369609411)) (node (lf 7449960551) (lf 936853187104063524) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302667) (lf 128651921014824) (lf 1302667) (lf 1302667)) (node (lf 130304007577771) (lf 981879282806980652) (lf 130304007577771) (lf 130304007577771)) (node (lf 129207314768067) (lf 6124985642184786214924) (lf 129207314768067) (lf 129207314768067)) (node (lf 3113076) (lf 114362498351174) (lf 3113076) (lf 3113076))) (node (node (lf 10134659209) (lf 1053942377691824182) (lf 10134659209) (lf 10134659209)) (node (lf 12282388627) (lf 125351037157428) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470487) (lf 828753600833699860) (lf 52232641470487) (lf 52232641470487)) (lf 3293467)) (node (node (lf 2214846491) (lf 1053962168901124186) (lf 2214846491) (lf 2214846491)) (node (lf 864795044787617948) (lf 1026926274868330560) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15906709733) (lf 8781415875692177211418) (lf 15906709733) (lf 15906709733)) (lf 3293511))) (node (node (node (lf 9740205138888510980100) (lf 3539325) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127005875298467) (lf 5771788328) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630151028807) (lf 6124994647185017716744) (lf 56630151028807) (lf 56630151028807)) (node (lf 3014704) (lf 8781442903887011250214) (lf 3014704) (lf 3014704))) (node (node (lf 3288604689) (lf 981879286095626284) (lf 3288604689) (lf 3288604689)) (node (lf 8707709974640019669132) (lf 9150449846254446313516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871693) (lf 7453160222693544607756) (lf 130305886871693) (lf 130305886871693)) (node (lf 140753462083774) (lf 936859786455629894) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 14564139145) (lf 1035930175722176523) (lf 14564139145) (lf 14564139145)) (node (lf 105015777091763) (lf 7379562420672666271798) (lf 105015777091763) (lf 105015777091763)) (node (lf 50033349713947) (lf 7969714098252183502870) (lf 50033349713947) (lf 50033349713947)) (lf 3309863)) (node (node (lf 12819095707) (lf 1117019160754192486) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372703) (lf 1053952271081717832) (lf 106115691372703) (lf 106115691372703)) (node (lf 135805324288199) (lf 828753601639006240) (lf 135805324288199) (lf 135805324288199)) (lf 3211609)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 900805692213329948) (lf 1335331) (lf 1335331)) (node (lf 106115691323553) (lf 1117021358502264918) (lf 106115691323553) (lf 106115691323553)) (node (lf 136355080093896) (lf 7969903254934091546656) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 80999653353768227677749252) (lf 1053928084040663068) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 900825483422728232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15638012103) (lf 936839991085285384) (lf 15638012103) (lf 15638012103)) (node (lf 2023543) (lf 7305703380186586021930) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 119855827861556) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 864791188308672564) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 828755799320117260) (lf 14966972615) (lf 14966972615)) (lf 3293449)) (node (node (lf 120409073901723) (lf 109960223178824) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526455) (lf 9150620988537844842550) (lf 12953526455) (lf 12953526455)) (node (lf 122610177917086) (lf 7969885235038023893014) (lf 122610177917086) (lf 122610177917086)) (lf 3424565))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 29139809902627) (lf 900805693153017884) (lf 29139809902627) (lf 29139809902627)) (node (lf 1630403) (lf 792723702222815268) (lf 1630403) (lf 1630403)) (node (lf 1071986469458690218) (lf 7453277329477995986980) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 385041) (lf 105557411561483) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 128649974693928) (lf 26941055131685) (lf 26941055131685)) (node (lf 50032947060803) (lf 7969885227341442498568) (lf 50032947060803) (lf 50032947060803)) (node (lf 1693419988264583256) (lf 1044943977012838448) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10537312389) (lf 900819990092513334) (lf 10537312389) (lf 10537312389)) (node (lf 105564995961004) (lf 109956934729780) (lf 105564995961004) (lf 105564995961004)) (node (lf 1794259) (lf 1044943974596919308) (lf 1794259) (lf 1794259)) (lf 3277077)) (node (node (lf 88521223397517) (lf 125353386082390) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816351084699) (lf 9150620990736868098106) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772475619) (lf 7453223280784909303834) (lf 15772475619) (lf 15772475619)) (lf 3350935))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 125355869642884) (lf 819749693805658152) (lf 125355869642884) (lf 125355869642884)) (node (lf 1876169) (lf 7305541231908302716936) (lf 1876169) (lf 1876169)) (node (lf 16040943847) (lf 127557308809252) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433735) (lf 136348770959400) (lf 1433735) (lf 1433735)) (node (lf 103915460059277) (lf 7379517379178834346028) (lf 103915460059277) (lf 103915460059277)) (node (lf 8634058123378647646346) (lf 7010429357724455305228) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 17181802684) (lf 118761215950936) (lf 17181802684) (lf 17181802684))) (node (node (lf 12416458903) (lf 864793392096739386) (lf 12416458903) (lf 12416458903)) (node (lf 1387137825643986964) (lf 1026940568519524404) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151126) (lf 936857584076898324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490077)) (node (node (lf 2080595991) (lf 1035953267681312868) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244511) (lf 8412697187890150195264) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892455) (lf 114361558581274) (lf 1892455) (lf 1892455)) (lf 3195211))) (node (node (node (lf 13490069641) (lf 136348770959367) (lf 13490069641) (lf 13490069641)) (node (lf 1035927981061849222) (lf 128649974415400) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98530627489893313900199942) (lf 936831194992132104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974947) (lf 114361558679590) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 1116987273641295883) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 8633977040986658373676) (lf 3288719399) (lf 3288719399)) (node (lf 15906480269) (lf 6272586616372495335436) (lf 15906480269) (lf 15906480269)) (node (lf 17249018049) (lf 1044953874094030918) (lf 17249018049) (lf 17249018049))) (node (node (lf 972878684649324680) (lf 1116994971498381370) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015777091735) (lf 8412616117599299239990) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558295504352788506) (lf 7305649325995941199894) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3457321)) (node (node (lf 14966841503) (lf 774704900767809564) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309487) (lf 9150611991234194735176) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407143526567) (lf 8191102054232423186464) (lf 131407143526567) (lf 131407143526567)) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 1053928081825628188) (lf 2886000675) (lf 2886000675)) (node (lf 106115557171361) (lf 9150639022727563657306) (lf 106115557171361) (lf 106115557171361)) (node (lf 1630363545429098570) (lf 6494001601647080685604) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 86321394720901) (lf 1116978478823964700) (lf 86321394720901) (lf 86321394720901)) (node (lf 129204227498147) (lf 1116998268757737512) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912455614601) (lf 8781415865796572561416) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798679) (lf 114361558712362) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 125351036878859) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622125) (lf 1026920777309929524) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912858317001) (lf 7305703363693911605260) (lf 114912858317001) (lf 114912858317001)) (lf 3244301)) (node (node (lf 8043618172539944263818) (lf 1026930675532202056) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 136352328261814) (lf 9150449853951027707962) (lf 136352328261814) (lf 136352328261814)) (node (lf 23623090208) (lf 999913476552638486) (lf 23623090208) (lf 23623090208)) (lf 3359031))) (node (node (node (lf 1409392645) (lf 3441009) (lf 1409392645) (lf 1409392645)) (node (lf 55528357437477) (lf 981870486714236956) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624729795) (lf 999890384593862694) (lf 13624729795) (lf 13624729795)) (node (lf 15906726117) (lf 1044931881579446308) (lf 15906726117) (lf 15906726117))) (node (node (lf 647199) (lf 5771689995) (lf 647199) (lf 647199)) (node (lf 1351106279510458404) (lf 1117012562409111592) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99740291233317385855918090) (lf 972891877848842248) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 141303956185305) (lf 999913478297468976) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10256777044238822162438) (lf 981884783385329718) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105564995944592) (lf 1053952271081603124) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569875) (lf 127557308612620) (lf 14698569875) (lf 14698569875)) (lf 3227927)) (node (node (lf 88521223348365) (lf 126450683002891) (lf 88521223348365) (lf 88521223348365)) (node (lf 846779546229620890) (lf 8043681241621995257920) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15772442787) (lf 7453232287984164061210) (lf 15772442787) (lf 15772442787)) (lf 3473729))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 94563771711528) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679493) (lf 6124985639985762959368) (lf 1679493) (lf 1679493)) (node (lf 16040911055) (lf 936842192121839654) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695919) (lf 837764092583575563) (lf 1695919) (lf 1695919)) (node (lf 130304007577765) (lf 8633895976193365557292) (lf 130304007577765) (lf 130304007577765)) (node (lf 182524098199564) (lf 7969660049559096819724) (lf 182524098199564) (lf 182524098199564)) (node (lf 17248805055) (lf 130857454469230) (lf 17248805055) (lf 17248805055))) (node (node (lf 14564139159) (lf 918836583665713163) (lf 14564139159) (lf 14564139159)) (node (lf 1387172460461588500) (lf 1035953265466703924) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8120901705) (lf 127557308678164) (lf 8120901705) (lf 8120901705)) (lf 3244321)) (node (node (lf 6375596055) (lf 1053967664244621323) (lf 6375596055) (lf 6375596055)) (node (lf 34638576148511) (lf 9150611986836148224064) (lf 34638576148511) (lf 34638576148511)) (node (lf 13208400242012121219142) (lf 8191264180520473935898) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375437))) (node (node (node (lf 221195) (lf 85765396856843) (lf 221195) (lf 221195)) (node (lf 22542605918217) (lf 900819985864507432) (lf 22542605918217) (lf 22542605918217)) (node (lf 127007083520195) (lf 936833394015420424) (lf 127007083520195) (lf 127007083520195)) (node (lf 679987) (lf 1071957877524906022) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 100064886702132) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 981879282807259180) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 7453178237092054122508) (lf 6375989323) (lf 6375989323)) (node (lf 3227907) (lf 999917878491463768) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 105558888153099) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841239) (lf 981884780365398070) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410684874907) (lf 7305658333195195957270) (lf 120410684874907) (lf 120410684874907)) (lf 3260715)) (node (node (lf 2214830097) (lf 900805692213231644) (lf 2214830097) (lf 2214830097)) (node (lf 12819292335) (lf 1117004865827684428) (lf 12819292335) (lf 12819292335)) (node (lf 9076870068535266394278) (lf 7305703374689027883040) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490139))))) (node (node (node (node (node (lf 548869) (lf 3375457) (lf 548869) (lf 548869)) (node (lf 106113677910173) (lf 774704901304713244) (lf 106113677910173) (lf 106113677910173)) (node (lf 175926223028256) (lf 1026940568519524438) (lf 175926223028256) (lf 175926223028256)) (node (lf 136904835916005) (lf 114361558630432) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1400971) (lf 864776894657298443) (lf 1400971) (lf 1400971)) (node (lf 32438747504683) (lf 1035927976698888232) (lf 32438747504683) (lf 32438747504683)) (node (lf 1035941177416278150) (lf 828752500516749320) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1859795) (lf 1044943976341749798) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 105557411659787) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 8412697176895033917484) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 828752500785184780) (lf 14027448523) (lf 14027448523)) (lf 3482023)) (node (node (lf 85232590957989897410068490) (lf 1026926274868150283) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135801968320663) (lf 8412697182392592056374) (lf 135801968320663) (lf 135801968320663)) (node (lf 999919527894007962) (lf 936845489583030294) (lf 999919527894007962) (lf 999919527894007962)) (lf 3457325))) (node (node (node (lf 1204363) (lf 3391851) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 8412535038512355262492) (lf 11476983971) (lf 11476983971)) (node (lf 7121298999747529801888) (lf 666609718516678668) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407546245291) (lf 1044926384021225508) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 112711552966797) (lf 9328558120) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167022243) (lf 1035937872303685672) (lf 129205167022243) (lf 129205167022243)) (node (lf 15638012041) (lf 8191147077034557440008) (lf 15638012041) (lf 15638012041)) (node (lf 16712130743) (lf 909828291610361904) (lf 16712130743) (lf 16712130743))) (node (node (lf 1243008891726479364) (lf 136348502523956) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4362477613) (lf 900825483422728244) (lf 4362477613) (lf 4362477613)) (node (lf 114912791199888) (lf 114361558466572) (lf 114912791199888) (lf 114912791199888)) (lf 3244303)) (node (node (lf 18143888236557) (lf 112159514869836) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414162721943142426) (lf 9150503897146556252218) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181475939) (lf 7305631313796454940698) (lf 7181475939) (lf 7181475939)) (lf 3473723))) (node (node (node (lf 1122437) (lf 3391859) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 8486484144393913319452) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646787) (lf 114362497802310) (lf 1646787) (lf 1646787)) (node (lf 15906480301) (lf 127555698196516) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302673) (lf 126452897726504) (lf 1302673) (lf 1302673)) (node (lf 97318390292645) (lf 864785690750517292) (lf 97318390292645) (lf 97318390292645)) (node (lf 129206375243971) (lf 5682263784414951669772) (lf 129206375243971) (lf 129206375243971)) (node (lf 1153058410315055288) (lf 891817192172601406) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 100615985488019) (lf 1026920779927552054) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959873587) (lf 1053954470104891444) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 6051252713483388846100) (lf 52232775721031) (lf 52232775721031)) (lf 3195163)) (node (node (lf 846763051944411276) (lf 1026940570868416602) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 918839882871832640) (lf 12953559213) (lf 12953559213)) (node (lf 195720855199780) (lf 7305676349792728727578) (lf 195720855199780) (lf 195720855199780)) (lf 3211591))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 100059182432296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47833655337027) (lf 5682272789415183171592) (lf 47833655337027) (lf 47833655337027)) (node (lf 24696963120) (lf 7969786164642314584102) (lf 24696963120) (lf 24696963120))) (node (node (lf 3288473613) (lf 918828887084204043) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488486564) (lf 8043645201829859950636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 6124994649384040972300) (lf 114912724082829) (lf 114912724082829)) (node (lf 140753999085790) (lf 972891881472720958) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 12416458889) (lf 981886979388424203) (lf 12416458889) (lf 12416458889)) (node (lf 11437512784544503578662) (lf 8043618185729653817398) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885001) (lf 6051252714582900473878) (lf 16711885001) (lf 16711885001)) (lf 3211559)) (node (node (lf 12819112095) (lf 1053968765970890854) (lf 12819112095) (lf 12819112095)) (node (lf 106115691405495) (lf 981894675970048072) (lf 106115691405495) (lf 106115691405495)) (node (lf 135805726957799) (lf 936838893184253984) (lf 135805726957799) (lf 135805726957799)) (lf 3359063)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 106113677893777) (lf 819740897712701468) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691421857) (lf 1053967664244621398) (lf 106115691421857) (lf 106115691421857)) (node (lf 1117020816129425608) (lf 7969885240535582031904) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 42334217707533) (lf 981870490002604060) (lf 42334217707533) (lf 42334217707533)) (node (lf 90067113590792198824411146) (lf 1035930175722176552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 180325813133382) (lf 1044925282630533128) (lf 180325813133382) (lf 180325813133382)) (node (lf 991349) (lf 127557308825638) (lf 991349) (lf 991349))) (node (node (lf 10403094675) (lf 112155286732811) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 9150611975841031946284) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 7305658327697637818380) (lf 13893198023) (lf 13893198023)) (lf 3211529)) (node (node (lf 102814874558611) (lf 1116998269764829248) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076626847213796245654) (lf 8486529194683838267446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913148743045081579550) (lf 127555698081814) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3309873))) (node (node (node (lf 1597587) (lf 3539307) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 9150422815860589019164) (lf 15235113123) (lf 15235113123)) (node (lf 9445602264933327044768) (lf 765696606900404250) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407411765419) (lf 1044928583044513828) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7527046286980976582794) (lf 102258474024971) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8633913990596238000266) (lf 119852807929896) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769480) (lf 127555697967112) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 2039929) (lf 7305766433879904206896) (lf 2039929) (lf 2039929))) (node (node (lf 10537312389) (lf 837769595577647158) (lf 10537312389) (lf 10537312389)) (node (lf 106114751783085) (lf 1035933474257109044) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107619411) (lf 7453376395475658784780) (lf 6107619411) (lf 6107619411)) (lf 3178773)) (node (node (lf 1279039888305635340) (lf 1117004865827602443) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 103916399583387) (lf 9150566947541339553850) (lf 103916399583387) (lf 103916399583387)) (node (lf 15772459235) (lf 6493992588950267789338) (lf 15772459235) (lf 15772459235)) (lf 3244351))) (node (node (node (lf 11074183301) (lf 3375481) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284114751620) (lf 9150620974244193681436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1876163) (lf 5460866824533992112136) (lf 1876163) (lf 1876163)) (node (lf 7449960527) (lf 936857585150640164) (lf 7449960527) (lf 7449960527))) (node (node (lf 1433739) (lf 128652189450280) (lf 1433739) (lf 1433739)) (node (lf 103915460059301) (lf 1026915279751774252) (lf 103915460059301) (lf 103915460059301)) (node (lf 8043708269824413548682) (lf 6272559594774731063308) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2105581) (lf 127556637884486) (lf 2105581) (lf 2105581))) (node (node (lf 12416376981) (lf 1116992772206690358) (lf 12416376981) (lf 12416376981)) (node (lf 12550824099) (lf 126450683002932) (lf 12550824099) (lf 12550824099)) (node (lf 47834326425623) (lf 936839991890591764) (lf 47834326425623) (lf 47834326425623)) (lf 3375389)) (node (node (lf 2214846487) (lf 1117012563415990362) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 1035933474257289280) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 7305703371390492999706) (lf 15638241445) (lf 15638241445)) (lf 3342663))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875364007) (lf 119852807651368) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687899719) (lf 6272568599774962565128) (lf 56630687899719) (lf 56630687899719)) (node (lf 974965) (lf 855785095410728998) (lf 974965) (lf 974965))) (node (node (lf 9731940489) (lf 1026915279751708683) (lf 9731940489) (lf 9731940489)) (node (lf 8707709976289488437388) (lf 900814489246040108) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906513101) (lf 936831195260567564) (lf 15906513101) (lf 15906513101)) (node (lf 135255903944894) (lf 972891882009591878) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 828750302433935496) (lf 1035930178205564986) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 101717107957927) (lf 8043645207327418089526) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275530) (lf 6125057705276382412822) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326247)) (node (node (lf 14966579355) (lf 1117021359509012586) (lf 14966579355) (lf 14966579355)) (node (lf 12953575607) (lf 1117002666804428872) (lf 12953575607) (lf 12953575607)) (node (lf 135805324288167) (lf 7305658338692754096160) (lf 135805324288167) (lf 135805324288167)) (lf 3227993)))) (node (node (node (node (lf 1106053) (lf 3424613) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 85767678754844) (lf 2617548835) (lf 2617548835)) (node (lf 141300197744817) (lf 8486529214475047567450) (lf 141300197744817) (lf 141300197744817)) (node (lf 136355080077512) (lf 972891879459455008) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 81000833945388945089052676) (lf 1116978477548142599) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96218878664867) (lf 105558888153128) (lf 96218878664867) (lf 96218878664867)) (node (lf 13490512009) (lf 7969741112153366380552) (lf 13490512009) (lf 13490512009)) (node (lf 8121147495) (lf 7453277332776530870314) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 119852807651339) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 900819985864507444) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 7453250294686092181516) (lf 16040714439) (lf 16040714439)) (lf 3326217)) (node (node (lf 120409073868947) (lf 109960491614280) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184567) (lf 9150639002936354357302) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376071201) (lf 1044943975268007958) (lf 6376071201) (lf 6376071201)) (lf 3473717))) (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (node (lf 29140078338083) (lf 8412616103305648078876) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663171) (lf 792724801734443046) (lf 1663171) (lf 1663171)) (node (lf 1071986469458493610) (lf 936845490522554404) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 647185) (lf 109960223064104) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 136347495612456) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979623499) (lf 8191246156226359771144) (lf 58829979623499) (lf 58829979623499)) (node (lf 206716307144792) (lf 936859784979234864) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 47832447049751) (lf 100064618528822) (lf 47832447049751) (lf 47832447049751)) (node (lf 97318457409680) (lf 981894675969933364) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728707) (lf 8191264172823892541452) (lf 1728707) (lf 1728707)) (lf 3293461)) (node (node (lf 103914654638235) (lf 125351037157387) (lf 103914654638235) (lf 103914654638235)) (node (lf 855787295844221098) (lf 9150639005135377612858) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15504007363) (lf 7969732114849716273178) (lf 15504007363) (lf 15504007363)) (lf 3375425))) (node (node (node (lf 73735) (lf 3473785) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 837764092583575592) (lf 1368103) (lf 1368103)) (node (lf 1646725) (lf 936825697433911304) (lf 1646725) (lf 1646725)) (node (lf 131407411994831) (lf 8191327236412815376420) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695879) (lf 94561490010123) (lf 1695879) (lf 1695879)) (node (lf 130303739125901) (lf 819749695953223724) (lf 130303739125901) (lf 130303739125901)) (node (lf 8634058124478159274122) (lf 7305577262904345001996) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17249001695) (lf 122059750834270) (lf 17249001695) (lf 17249001695))) (node (node (lf 14563942551) (lf 864793387331960843) (lf 14563942551) (lf 14563942551)) (node (lf 1387172460461703204) (lf 1035947767908483124) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1777753) (lf 936859783100186644) (lf 1777753) (lf 1777753)) (lf 3522845)) (node (node (lf 4228112411) (lf 1035953265466703883) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211759) (lf 8486484164185122619456) (lf 35738356211759) (lf 35738356211759)) (node (lf 56631493189671) (lf 7453340374375221149722) (lf 56631493189671) (lf 56631493189671)) (lf 3244363))) (node (node (node (lf 900799099506311300) (lf 774704900767711243) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035927981531652230) (lf 136347495333928) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98531217785703672605851654) (lf 7969669054559328321544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974899) (lf 972878685722574886) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 1116987274916986924) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 9150485875051465343020) (lf 4228259887) (lf 4228259887)) (node (lf 1062963875027697804) (lf 6493947545257412608012) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3162371) (lf 972891882278027338) (lf 3162371) (lf 3162371))) (node (node (lf 972878685320429704) (lf 900825487650652224) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 101717107859607) (lf 9150485880549023481910) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 936838892513165334) (lf 122610245066955) (lf 122610245066955)) (lf 3162411)) (node (node (lf 1318945) (lf 85765396955164) (lf 1318945) (lf 1318945)) (node (lf 12819325111) (lf 9150620998433449492552) (lf 12819325111) (lf 12819325111)) (node (lf 135805726941383) (lf 7305676353091263610912) (lf 135805726941383) (lf 135805726941383)) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 1116978477548339228) (lf 11208532131) (lf 11208532131)) (node (lf 106115557105825) (lf 9150621013826612281444) (lf 106115557105825) (lf 106115557105825)) (node (lf 1630363545429098538) (lf 828753601907441700) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 95118293082253) (lf 94567060045864) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167038635) (lf 918844280247222312) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595147913) (lf 828759097586614280) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798647) (lf 127555698245674) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 126452897726516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622121) (lf 1053942375476805684) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912724066449) (lf 7453277316283856453644) (lf 114912724066449) (lf 114912724066449)) (lf 3260685)) (node (node (lf 8043618171440365453450) (lf 1035937874518523976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1531963) (lf 900822185827434554) (lf 1531963) (lf 1531963)) (node (lf 193520355442720) (lf 127557308694550) (lf 193520355442720) (lf 193520355442720)) (lf 3522871))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 55528894308389) (lf 1026906483659030556) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161600707) (lf 114360618754090) (lf 14161600707) (lf 14161600707)) (node (lf 15906726093) (lf 891813892295540772) (lf 15906726093) (lf 15906726093))) (node (node (lf 647215) (lf 9328836648) (lf 647215) (lf 647215)) (node (lf 11068262641749675245580) (lf 1117018059967332392) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 99740291233317385788735498) (lf 999913475613114376) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 141303956185273) (lf 127557308907568) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10256777044239291965446) (lf 981884780365135883) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1466419) (lf 1117002666804314164) (lf 1466419) (lf 1466419)) (node (lf 1777875) (lf 1071971069919608844) (lf 1777875) (lf 1777875)) (lf 3277079)) (node (node (lf 103914654638221) (lf 128652189450326) (lf 103914654638221) (lf 103914654638221)) (node (lf 855786745484361882) (lf 8412616123096857378880) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8634112179769926238370) (lf 936839992293244954) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506497))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (node (lf 30239724199971) (lf 981879282806915112) (lf 30239724199971) (lf 30239724199971)) (node (lf 15369609349) (lf 7305577260705321746440) (lf 15369609349) (lf 15369609349)) (node (lf 16040911023) (lf 828759099599880230) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842271574581133446) (lf 837764098019508268) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130304007577741) (lf 9150404810258172526636) (lf 130304007577741) (lf 130304007577741)) (node (lf 182524098199564) (lf 8191020978444014092300) (lf 182524098199564) (lf 182524098199564)) (node (lf 16577847519) (lf 936857586895470654) (lf 16577847519) (lf 16577847519))) (node (node (lf 10805747849) (lf 102263641784378) (lf 10805747849) (lf 10805747849)) (node (lf 1499191) (lf 1053967664244621364) (lf 1499191) (lf 1499191)) (node (lf 1549304248486510664) (lf 1044953870738587668) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3277089)) (node (node (lf 6375858207) (lf 1117018060974129252) (lf 6375858207) (lf 6375858207)) (node (lf 96111964126363120197550110) (lf 9150620994035402981440) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13208400242012121219110) (lf 1044946174559731738) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391821))) (node (node (node (lf 352267) (lf 85771235524636) (lf 352267) (lf 352267)) (node (lf 26940786663433) (lf 918834384642424872) (lf 26940786663433) (lf 26940786663433)) (node (lf 127007486189767) (lf 6125039683181291503624) (lf 127007486189767) (lf 127007486189767)) (node (lf 13651122103079349665842) (lf 936853187238281254) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14027071633) (lf 102263641554996) (lf 14027071633) (lf 14027071633)) (node (lf 7449468971) (lf 1026915279752052780) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 6051252709085342334988) (lf 7449731147) (lf 7449731147)) (node (lf 3252619) (lf 127557846040664) (lf 3252619) (lf 3252619))) (node (node (lf 50031738740763) (lf 981890280943468608) (lf 50031738740763) (lf 50031738740763)) (node (lf 100617327796375) (lf 1026920777310191670) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489244874) (lf 936839992024809494) (lf 122060489244874) (lf 122060489244874)) (lf 3309867)) (node (node (lf 4362346525) (lf 85767678656540) (lf 4362346525) (lf 4362346525)) (node (lf 7084410014100092207262) (lf 9150566957436944203852) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 8781695141208057757862) (lf 936845490254118944) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p32965 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ee3e2870ca0f3210c3e187c1081141de3a387c6a0eb018c24d85f1090d414e21990529fdf3fbc0604fcd85f63f32839c10120dd41c63e387d590be1f52837c087060e037a269c08909a51c8e02b80c10e462174386806f000a3f3a7f8c0c11fe204ea26bc08909ad41b6031830901bd41ae06580dd066d41a61b1876ca0cf0d8c80750658d423cb2831c03701314186065833aa0bf1c443bd505ba0b6030282ec7030129416e393871100dd1cb639680c0a0b30acc19b505780ae04ea82ac0c701b20cda829c61b097d41461af82708dff015c37f504f8e4603027e7cfcf04c5211e43288470cfd413602b827d007601aa3c6c7110f19412e074827f05ea1db27edc1cb018e03641f1840106751db602b8ff910061db4130800f000a3f6a7fcc0570e2a1d047fc4fef9fde09923d8c8350f61412615983329fbb00540608fdd0df51dfe401877ea08f088417547cf8f6a1f3a381c70301814116110824a8e4b1c94060504381e60cca808d01104053f8e10f8fe2a083015c071809500da40fe388871ca07b042c09c428f87420a3a81dc52f0b1615c281cc0d9206140de03f828ea06b0c8c20447a390ca1e8a39cc73910ba1cbc093503380ae03a40e7820302723fcc3ae5031818e0cea817c0fd067512060328509086a1202816c77f10061c82815c3090675401604180f305b64012814c8530f75409e1848270a04b1acc811c6cd10a2219443150218f2e1dd64208774a03f14ac2cd47f790ca1fda3dbc6070ba51e863d0886f0f6e407619484049f573eac3d0485390aa214a395c72b0181406e349834306b11c2e38587a0a0330d0c1ab50178d1e0d0c1d287a110de213c35950158a1a037a806c693068640323bcc0c11fba1de23bbc85d0eed404e10e85db04cd1da64268768a0231d74388c84d0e21401e02d827f200d403e02c80c11fe20502806c3571f3a0e92805c86f0f41402634983571f6a1aca803c03900d51c6e42f871a9e5b19fc3668f2d1089401602580a89ffb01fc02d821d1ffa0a443b3900390be1de27f7cfef0ed13fae02d8ffc8ecb07340d380c1012e1c0e391885d0e311be63b2876d0df21c0c38687cd1fd51f2639380c08dff030439187270df21bfc38687c91fd73fac0375001909a1f227ffc76d10061f327fec21d04c53fee219855108f53fe6035800302713d4e0228f529fef022428380de9feb3fc40604fed9fda03027f9c84d0e793fc639e8fef909a1c9a7f6c7291eda04e23c7c7030f1d3fae00384769fd3217439c4fe780b200ec0748fe580d63f2e0608fcb0e193f8e18a806306e609c23a5c8350e953f5e7eb87649fc3075409c4fdf90ba1d923a3c85f0e8d1f1642e87c49fbb217c392419d810a067239fc73f106a1daa7edc13900d63f6639c8fd790ba1c327eac85f0e61095604382549ebf02247af4fd38e061db2413c865104d3f4607983369f9f1db406087030e55095618882ac849b093400e8254834302140d04fcd843a09820d0c11503411e2e19680c10f163f2e42e87229f93018c18a821f04e120fe33287078e0e20fa7e3c065086a12127e2c01f0062092a79fc0471e7d218643086cc9f8703e419b4fc1810a06823cfc55d1f0d1c26384879e9f3b3e743d04fbf845208ac3464fbd8ac23eee30586c286ab048411983549f7305f40d64fb7824205c27dac8510f2721943c9470590a61c143dd84049f671a7423785529f6314d42a24fa58d9a16747d288629f5f1a9c37a83970d8d3eb67b180328e171c2c3db4fab8e161edc2034369880e0da47d4c7b70f3b21bc3ce4fa786523cea7d2c86510113e8e0ff84069f3f082c7cf4fa183ee3e7e09881c29f3b21bc3c84f6586b21e563668f650f293e6e1a0825d06cd2126424867e8feb1fd4437874e9f331a8c3744f9790de1fd23f3c86f0fcd3e561dc83bb069e0aaa7c7cf8f0d193e4e3a88f9190aa1e527c7c02d005e16fa7c6c22f06260aaa7c5c31105513e2618782aa9f0f1ac47c2c5990a57214c42a880a8a431484065852a9f071bc43624223844608841de4f8184420b3c1544f7f87d60ee27a1c43d1e853df6044850f087a135a7bdc3c307793de60638f77819616523d6c85d0f593dd63798f73878e1b527b8c06509013dbe3e58f6d906a1cfa2f6c5e30bda1a327b5c0d101ae00ca7b4c6910b8e3d9e36688171ecb21544334f63844608943464f6180ca143c2404f5f8a22135a7aec0650d861a942444f5b8a32037a7acc50b1eaf07a42ca4f55818a034c1094f5380be12b403b4f518d461b1a7a7c50b0a513d3619d80d904253d2e30b86130d4a1a327a4c05f01f201da7a3c05f094e01da19cc41f01fa0ce27a2c0fd08420cea7a1c0890a1e133a79ec089086e3cf27a0c50900ca124421a84829e7f017c07d84a500ed3cf62718507099d1276284849d09013cee366840510c621943dc4f398c8e3cde1e586d49e6b0f2436a4f33896e3cc62b78f2f8d9a1fd4796c86f10c13cae3138f2986260ab2793c22705513c9634786b30b8a3c8e428881590ca2052790c2bd1e3f1b343c3884110d13c7632386d49e3712dc2ba4f19823a066a35ac68f0d361ad278bc5370a7200ca78ac3270cd93c4e113830f04f13c462c5852f0add3c3e2ad855d17753c362ad855d16e53c2e5e9855917893c2619382bc9e0f097414146b18d1e1ac2247c46f091d) (ReplayFast.packedGroup 6 0x44d617b84030e5610bc1ef513383d604540cc51318af23c62897c0f91e8f011c7a3512d88060744808512b83b60d8c09c50e98c7a43a2894c199033a04742bf512782020cda84fc5bd213d44962b485948baf175c42345f38be617dc34651238a6a1612220c2df083d10fe220843f0d191de603f82fd07421de2890c30b0822445a88fd11f083f109420f86d4a23f0cec19e80dd014e149a20bc5090905103620684170da913ce16f84f2a23b0f2c176511b842e41347eb8260a233426415e511782020cea87dc0fd21f5445624a8482a227069c101511188361b52887c63f0c7144367d48404a2171964373510983e20c2c208837507fd441e1868332a20b0c3419b510387420f82880c4d9012d43fe17f87c8a1fb15a40c350fb882a0cea87cc1f507fd43de1d081d7030543d618581f521013d6e0fa8f5aa1e7190417650f1821a0522852c1f100c24292877c38506fa1a32876c51509113d6e18c8f5aa1d7145424350e98b5e18e2873c43521cb14547b85017806e038c80b50e386860e8a870c35f07fd437e01b806aa1bb06a409350db8a123dc286cc35721af1e4c3dc8404a1ab3d8c12850d382761cfc133401582763db400a50d18a12148a867c0f10a510b8617182e10da943368058860a1971b042ea8614a19310d47b850c78062118a862d00d0249430e2a88140a1831ccc3e450bf83ea1652847d08f07fd42f621a8488a177008c12550b9856602b285bc39f07fd42d67b18252a167145c24350b18346049a857d007215b00e4398508f86321b9a841c0dd07fd13ce27980aca0c7190417342e98f821b32172c2e90da60b9282bc63f0da9414e7b385c4a02700f48094fe79fce1c72827c0f509e202b2825c73100d5410632082eaa02f02548168290a02702547ffc71d0e671ccc0934ffd8d9a1f04203443b887610e43464ffb80960b8c27a80ac9fdf01ac7ec8fe09ea31bc47a84fe78e2201aa7e7c863101a16621c8c7e310c50e261c4868507213d367ff84768e4f018c393470380f61c0a787c05b1f9d3c2e02d8fee90df1a6c80b476581ca1d9237cc05d0df121b60e78fe6851f01fc147486b8102414a434c5050b1d219e02e901290cb13f47fd485f80f6410242ec0fd1e9921567878f0a909b073c847484b80ca420a424c1cf20ad21060e7904a906f01ec831483585f63ff2037c05700dd01ae02b806a80e3015c038406d80ae01b2039c05700e5060e03e818284c3016c130409980f6026204dc07b01350a4603f8290830b01f40c2418780fa061a23bc05d08ed025603d80948977020425d447580ba11d223dc05d08f511e602e847884cf016c133426380b6098a132c05b04c9050602c81408277016409d413d80b204f209fc059027d04e602c81388973020425c44bd810212f204bc07b012d0d6e349835a86b31a4c1ac435d8d260d721abc69306ad0a5603f8294897f020425f46b38d1e1aca35bc68f0d6d0a4e03f82928b8f1a442e345c38d22170a2e2c6910b8920c642a88489047215441147e990aa1fa23e8c8550fa11dce42a8772902f215440b482b90ca212a3efc8650fbd1e0e43287828dfb213437e47ef909a1fba399c84d0e65203e42e904e8def217437b47d390ba20c23e1c85d0fa51f063e187c08f571f0c3d5479b8f861e6a3c4c7c30f111d5e3e1875683c3203c0f0480d901e20323fec80f0ff91f8e40787e28eab203c3aa4825908220aa3f0c8410fc1206642088188e0321bc380481f90de2092402c86f103d1ed63da88048fe71ed43f94803900620da3b1c8030ec5200641a88008fe320d43f8475f906a1d7a37dc85f0df51d8642f87608d9b21b4366486390d61b32425c8630d99211643486cc8eb3219c366467f909619fa380c8450cfd07863ac81e0802b1c0400a46fd8dfa005237dc6fb00291bde37b8014a02303a402b9010a1570e840eb82fd07bd3f3602d8fcc9fc3042c02c8fe0a0eb142483a502780c6409a80cc69320313ef63528fbc9f1b021c7c64f89810e3e227c5c0871f153e060438f80a153014c7a3449d80ca1272853c0ff1e9d133e04484ce8163020c05840ad810602b2138c06304e1134604484d089ab022426a427980c609e213ac06304e909ce031827284ef018c13b42b1810e0ac2154c08705510aae04382aa855b021c1564f27810e3c9a157c087055d3cae0438f2a89070194241414980c20522055c083015502a604180a8815f020c057407780be01da78cc0851e31066e042819a833302140cc419f810a067a242c0650909121e03284869ec310f47b04f49808a3d227a9c0fb1ea53c4e0318f12a14b0c6480a47318e1e217c3988126a147190c36a5011a02201aa850c2b30495427e2dd8032a13b13c4292509b858642663cb878790821e1a803c0eb200d425e17b80ed08060cb281ec1d700b60d8c81e50958b9e118a244c0650911424e7f987ae8f670f0c1dd442f90061eca213c42f0da2109a3edc7b50fb51d1642e8744a12301ec07382bb007e0252847c10702714236176908b81e60cea844c08503de4202843c23f1e491de63bc82949e53021c794508580be011403b456d8ada3cb2394c5150c09030639480c0a107040428480dea1030404828c50b01bd1c0e38180988e7b0c3419d4735906a1cd2393c0570182015c393884d0e7a414409c507f8806080a83ec07f201d)) (q (ReplayFast.packedGroup 6 0x492e347902510561a5441d86650c961ba2924c3c72319491e1e392458106021c17582e50c8a486a921c8190f2d490691d892ea47f0d041ac522b810602140e34cf78736358467b922b125d48f60418085246704c40e3522b91621a6c481823b20130d0480452178d1e23f4919921299f3351c0d38cca99e712cc25a8fdc99cb3394679836319f1463e8c786cc8f4b1e941d2494b8d361a5c4a54dab8f2a406267bc39b1ac236ac67b921702fa48bc91d8940a42f48ec4414daf8c7e1bcc36a4dad8f26406267bc2b3003200a46d6921719ee092c6d74dad819e0acc0618083010e021467a922b1b5a0aec19b8dc099ef020c04282b9056a33da91dc69b204b1a3c81252178566483a3d2c7a510a61aca44ad217112948e61068131038148de25b861ca46b12dc2b7523381060214918c121038d35864ba92291ac236ac44e817d13a648be0448085224540360418085038936be0418087010a33c46d682b71b5d36ae1e48083010a08340e24d619ac236ac46a892b047640326b0cdab12a6033c0148085245e09c446a8d61047624aa917c2b324570064014824a9b57254c0678019005223dc1e3922b04e223544958dab04a248b63228f749b57020c043808505da19144f1823f1ac336ac1b18d60a4570f1c041808711aa24ac8068233047e0bb432289e2a45303340138148a44f1bcc37545e18bc21a32912c6931255488e42292218e0e198a617c087010a0e9c61790cca43f211440c85c2a43b0bac06780c30675486e00c802904a14866478861ea42b4854359483f907e211290bc17d1399482e3cd920aa42b1c2442d521386863d924c1c3d10de6260a908c31b0cd1483e06780c3066d48363838844a417216c3595209861e089c1394fd99fb204e2903c30923f5481602680aca4070a34430900b07454806116822f0d1947fe346822f077947f603f82f30e5547ee10f8272a0e313ec219847b20e212fa8fcc1010a4d47de02d82170ded445621a9114a3eb13fc21985db08f547ce0858ff0a3e3020427e880ea3df09f410b8242a3db03cc16580aca3d707b48f4c3b30331479e07e81e701bd479607e91e383d2037a8f0c307066d477e18382c723bb088415451db83ce470a8ecc1e7061610541ff51d79e461aca8eac5a70b89474e8e080df010a0ef28e8c68f239f408c35a51cd864e3cea8e5c66523931c1c42b51c78c7618fc26747f38fe61c5a8e2c0ff01e2336a816c2b7012a40b481b51c386160ffa8a0c80d10c5440607180372282148c0d19100a383021c18880dea37f0c5413851bd820e042c66351bb8df61c3a7f8c0591fe1417e82f9036a3730adc8dbc21d206d46d602985cf04a146ce0298032a36316dc8d7c6ad0d1946b61798219056a0a428d5c1eb235304540a451918a1e46427fac1cf1fea04fa8d3c1ed07660c441ff51a587663e2a8d1c2df067b03cc0564335867a032419a51a19f221eea8cfc3e706920eda8cec0a70391466e2d285c4a3331bd436a5197821e06628cac0f50a4d464e37a839b0d8d464621e8482a31f1d5c0d8518d8c8a1b528c5c693108946261939187908a4616383866ca30703d4056518186821e6c1ab517f8cf6170a8bec07b00fe45828bdc0a722f3064c0e3517790c2207c3105175908a209431149eb8f4a3e4480d49e5853e3dea4e5c5af0c6526f6264857e93571d54431496d901216623f2c1930b011d4e3a987e520161bc44f5868f10c116c62d985b100651f963a9896d10b2203437889eb0fca26f42ad85890b3125b63a986f113d626f44a4c6991127156c35847e59126272c3a986f113d6252442887e50ab626f24a4c07d0fee40ec4de47e59126272c4d587530de227ac34786d10d6a252435587e50d1a45d44b683f70dde0edc325862d13ca23c48b4517580fa01fc1d386770d611f9603e807f067e0d243f249ab8ea61bc44f5868f00fa02042968f2f0ae9224e44989e50a6a1d4c37889eb0d1e020403d857f099226ac8b9c39109b9262e29a857e91271d4c37889eb0d1e1bcc4c5807d010201fc43188610eaa207c8aa8623112619ec1d3896d22e3064c8b7c5350b0145b6341857ea2d3020403f8620a05340a42035165826215128b0c3270581454e323892187861b52478c8251089232614f86348fcb0e9c4b647538fca45944c5916112da1b5403d807f22a60f0c3a988f112421e1c161823b119145868b0807d00fe45a28b2c07d00fe45944b6892122d71a4c8b351699242459e430834320160e9a8b2c7e522c70f0436a51618d2624828afc29f076d456e1c8915aa2bb1f843fd49d786860e9a416c22105551f9641687e522b626ac31f864313ca455c4eb515b810201ec26e47e5810201fc3f087e513ae18f44f286230ce221123f2c7e50f1201ec03f915713ca19048ad88f0a2af020403f914c905b020403d882d104a1f8c8ab864313ae1a44422515b858608f44645159a0461ac28abc4dd1355455603e807b22a1454e03e807b078a224c8a8c1ff035d453e81d87f910a61ac28a6c5a70c451f3602d87cd20023f4c8a5c7c90016098a8a4c08109fe203a8a3c01b0495124e21a84931ee1451602680aa87cb0e841f25143809e09428a0c0ff0425348607180eb1a4144fe23b907b00dd44f60f480ff20a13dbe02c855110ca3dbc0a0513b8356025289cc2f708060f7a89bc5b50c65) (ReplayFast.packedGroup 6 0x31e42a58cb69c77494403186a30de21bac71d8e8d224239a445d839b065225ea71dc8bb24a2494c1cd80d5018a09fc13e833b0d46159437886c3002e008c75e8e3b1cb2183412852538d46159437886c30dd6494402f8cbf1cb244843058ca7117626ec194825d12f60e5c49b52518aca3d42926c06100ca035c06285291dfa3674778848d0a962652923c9bb126e097445d52418c7a1342654c27b195148e600b80230c86191c129519d87964672914c19303850f5e8fb83d7101d489e06a80c5067548961f583c10859485e2ca86eaa33f018c03083f706920e4a8bfc06300be3304747827d1ca938c613f827d1c6144e649a825d133d0f5e1eb8366a05b01940318fb38b5a180274dc01700460942736cfb30b321f9c4034e638c0e231a72cc0d7018a14a2720c06300c20fbc1c44db183a244e26d5c2f51e1d1be637c826286d307540eb83689b071a1c34582309ac70f0c1dc4d61842e341e181826299e73dac2414ce58a2e120a618c5b50c7530be2f891fa93cf195c2da85fa93b313ac4e6c437099d26fe35586e893730be407387c8936715e47e049b19f7e09c238fc3a1056e1c7c0c18003001e25c238fc74d0e961dfc38f828f000a02524d3c3c50da9260e2b5818692e30bcc816496f83aa042c0a0496b888a1a324b1c2fb04cd256e08c814892a703bc03b494d838a07240878fc092972114412861c8ff720943fd494782f60e924a0c3c1233d24be49788c10476246a497c241047a228a491c851120720542e147f58ae206be3fa81ae91fb1aa437348f78b4e170a46fc6ab07de489a46ac1e72381232e42284e18fc21382462cf91102e45fc1ac43918722136a453c64d0b56187222cc3cb0c8e029c1754449889211640194875809a02c2144ccf70512229c37a86a310e9229e04686f5249122763498daa90eb199c36387a58ac2184a144c0cf051202341e38cf701a2022404180870f4a184487486450cc20bac176831b046621d2441ce5b1ce6186c73e4875819e00a4138887513da254c46a89f304ba193473e487592961acc42888570f261dd480c88fd12463c1c45347a5811a0f1c67b80890106021c44187a510ea43a43208639118a0bac17686370b460c6c119864b0cca224c2e248759196034406788cf0cc2193476e47a5929602341e38cf701a2033c04480870f4a3a7c76986b310a2205443a866113ce186c76e48758112020c04390e90c8218e44ec82ed0b4608cc2e247a5819e00a4138808d078e33dc06888750f4a227433047a5819e00a413888750f4a3b7244ec7a50112020c04390e90c82251c17582ed063608cc332919b1127205c41e47a58112021c325864d0f4a2532441c0cf005209c467b89ed12a6235443ac25d1cf51e9632086368ccf1bd43624289811a0f1c67b80890106021c481828905ca0bb418d86410c8a22c44b8896b0b4e08fc2e28e411c56205430d83dd9076199a144c92f051248ec4ba428999ee0a244b580d1018600ac37a896307ba1834303895b0a523dc44b7846f1d990f7635186c48513006401485c104a1023e3ac8f9106ad0236046808f248225d2143c68f204502462c4859c811f02344978cf70dea220c35186c5011e25bc46f80d1019e030c044808711620cdc048832504ba398c8748e5912e2198430d8e6c812325ac46f80cf0186006401488b1066e093c192823d04ba3872047c8df01a2033c06180190052182c30388b1066e14a44b5824f064a08f471b408d8f4a0d1c0468cf70112021c44988f7245e274c44e89b1011e0f744f9408f811a224c67b87a5068e22744d8922f13a623dc43a8089010601e400c80870052021487489e31256094c1208db11a0e3904715817f030202440478287051233ca44ec0d101860224041889d13e618fc928489d91ee4894146922f13a621149018c2f0f0e0f3c379817d113a0f2436a84290c860c6c49589e304820af249dc69f0b563cb2476c2bb1a29224637a889091b716943488f2c912b0224042858291271a8c37a8cf7112315943634883819e21fe01482708f4b493404180850f4a48e44414879a282166a3d2c17d0ad2034406680850b2a24ec81d858b0ffa30c443143dd851a12dc74d408d8106021491c87a5011a0f7434786cd0f3621e4448887f0482406243cc68f1056214443c4889896e3c4243cc69b0d62157422a888887bb220c1e49216811b1a3c0468861245e3e5c4a0817d207624ea046c68f1056214436687ab068e48bc04683a502fa1ad42ad89b2811b48bc347882b10a21a6c046817d07b90236917868f1056214434d808d07bb224c4d9408d879e48bc9148cf70f4a023434788611f2e034406780cd0112020c0438029010a40ec2ca86f30dd61a04354863904f218fc6728093134d0236347808d10c23e5c0d1922f07ba273444a903b137d0f76430881f068e0344066828d0b4e480c617861f079e05f4325898307b71654376408d8d361a3c044808300f2021c04288631056203442886b10ab602344df90e9137102361a3828d2406370c6c18d151d360f741ed808d034e47cc27e859c8f4b33dc06780830052021491788ed04e221e446d83470d3648a4042817d1ac636ec1b187a490f348e443c4cf78736358467b92472476236a928c4f708a214a2927c35924971e6c42d86b0a48f491c18d84230822492a926d22f1281))) (q (q (ReplayFast.packedGroup 6 0x11b615d80988837106c24580d7018a11b42a188730a463572439c41b0916009400b846d0a86118c9498ef501ae031402f85cf0a46318403180611a86353c6a5855110e5317662e85db18c911b620d85432526122c77a806108da154472c8d4288db3bd494985011daa122c20d806300c249bc9318e591a86353c0ee846d19b613ac27a8d57222235440408055252111b62458e590d8213642368d511f0b3e14888d2270847108c888446d81c600dc0318d4f00aa005c011827f05ea11b43818d4b05664a5e2e7824ea4c7035c0629262a4df017c06b80c524dd4a4e03292712526355294ac21704c14a4e2a1841aa51b034c0108fc125070f140cd435d8f360d7276ad2710836150c6a94e178d321ac2439c27d1175106e77a841b24e23b54439928d1c2e017c0b09282a51f019402f8cb2a51b0194030928f24e64a4c6c98eb10a924a32949c0651ddd4a3e0318061091a3a2c6cd928f1d753ed63598fb506b14a46075827f05ea203c7f8870d000601aa947c551251b09fc45d441b883649c4439c06510e635542468d5890e7017c630441b90e649c420d8ed4a507165c640441b8836489a439c48b01ae031443985291dab01949418ecd091a3b52945c05f24be3302439cef510e6108c91348738daa05844399226a4bf123477f48738916396402f8411251a21cc70b839b1f0a4a2a70bc05f197921ce280806300c201542468e171d16366c77380e90aa221cc92f528d891639640328ef307363e12945c48d19814a2610e8f0ea50f490c2e34fe785f63faa710c27d2235343e94280eb00ca018c7108d0f00760aec7f38836a50b0c6c13f8d94a507017c655528187860662236c2f5042e0aec381809908da1c743b48262a4ff09ec6d5520ba41648fa93ec0d5018a0cda93dc19306920ee28cfc6ab233d492e925901aa4f3192c33152778cee0d6293ac3631dbd49ce03280631d0149c62458e58a4bb035c06285249deb122c06b80c500be3bd492e926f8a523182936c7cb20023db43e480090275499612e88d0a4bb227c92e8ef50916035c062805f24ca14a4655526582ca3bd4930c05f01ae0314245852919793ffe2d685d2995332a464c4899913207fc4c74f8581aa031430b8645066d3bd69308ef502ca3ffa77ad265091a3e1477a526b8faa1d9a934c5a50b85499e18090689deb49942468ef524c2122c44f80d7018a018c01185291d16499c728827d11a1499e2e79142a4cb227c92e848b01ae031403292669deb49847ff92651de9499e2948eee9deb227c92e806502ca3bd2932c48d24c2122c06b80c50a8614a477f52618916035c062926124c714a46ae46038f260d722ffc6030d0217fa930c48b01ae031403292610a523552930c48b091a3964930889f0c2d49860318d4f113e173c6a5827d11a23e167c286b69fff122c06b80c51ffe14a46a94fff8a86122c06b80c51ffe227c92e4fff8a523b5274dc5cf1d35369e0d58ffe99f733ec6d381a91a0133ee0d581a519f5497e1b183011fe949762ae85591385496e21984b8a3e707548f9525990a2495e3c98356a4ab08fc80c4fff9ffe025a929c8731fe144fe0098005227d3e0e3518f82a4530f1491443978d4e0e5c333524da31a094289cc6a30d8543661cd8f509e031a9c1cc86f10d8d3b8e1a090d89dc30ca42044d6f8a9635ba731c905047e26126cac06500c6017c6498c799c420a04730489f8aca494463c86a31cd21bc43618399113e36544ea801700461a8c37886c31cc6094477080d701aa031419d85291d093b8600b802304a2035c06a80c506763a14759c4510a4d3a16031805f192a388c1408e649cc70354062806500c6017c6d0860d192a3a0419d848d1cca0ca44bb4d958d461bc436188a911460d0465b88b70c1a182c46088c70b4a035c06985951f6204841ac92430b8532de2ac88ba93ab32dc6ca860713a936562ac9246996f36544eac0170046094406a80c500ca018419d89d504fa09fc7198d711c6e152c65b92469b2b181c306913893ab031406a833b00be005c011825113aa32146458cb71b2a097419489889b2b0ca449849d580be09ec6518cb71b2a08fc4a1825d13a9365647c825d123d227e928839918f21a8c2b286f10d8639a406a80c500be005c0118e630c1a182c19d82511dc6227c7428ca584f609f4652489f81ae031445488a3118e23041a08eb30a4e227c497d19b1207490c1ab489f9152230406a80d300ca0184497889f0c8e240c6ca83631dc224841ff49038b4a176c331890310753b8e03184a31d153a1602f8c8d1ca209fc7424eb380ca01846cd8eef06c6176c77386e51e01398e35186f10d86035c06a80d3018a0194031806100be009400b833b0a5232f46cd8e8b1dde3aec13f88b311520d8c1938ee7113e1b941ff8f010786176c7318f1d08c53a1606a80170046445c6d082511c7138ee1e783929b43035c062860d0a5132de06b80c50c1614a263cc565196e3bf463c86a30de2128c3614c798aca38ec9268c78996f159471d8c7900c232dc6ce924d00c2128c6d04e698736494265bd2510736018c0328e3b0a963a14778856518f2494406a80d3073232dc45483631dc60ffc35186f10dce489c75988b301ae03540628559116e3ef42938661064e18fc490889e996f018c0328e8501aa09fc88b8eb298f30194030805f1986) (ReplayFast.packedGroup 6 0x18c6898d0904fa41343868fe91fbe1dec424912b1a7611bc6968d610dca34fa698c6c101d2122c01c8107035634c48258f851d0934c636080e9091600e40838055017634748038d279f0a38da68ec1ab1dbd02ee03d80ba9a07122c01c810700c601546f88e191a3a340c03d80e31d36379c05dc2170176413423391ba9a3b347474d8de69a3b018c6f8803900aa09f410b873709ea13ac8888e131bfe020421991bb200d02ee10b827d00f6038c826870d1fd23f7c8fb813b08d202ec1314d1b922211bc48f49d5883627541ef8039020e110409080d3018a018402f8d1b1a3a15443bd873b138605c47ea839b2162084a68ec3df1a36122c4ea848d0836041c220812100c6018402f889f02e207dc2cf88110f8249c49458e8b1a3a263c7c28ebb200e1c347f4912b080d34760318e8b08423aec13f88d09a37106c4ea83df091a0484030805f0d6e05c442c81f7196f20342d049d587be018c02f92610a9649c49458c950aba11044e1839b0732275465b4cfb8812168440687be8883110402f927119551d8e01e807b020e073c76a80e50e3a1c647f986fd101e097c09c472181ae031484e44418e4203a407580e3091611047548d1b1ad237ea220c48b01ae0314294872101c6349c07484411c0d1cde0628025002e118c0568d0f0b820acc39b87630489110606a80c50676110419b472180c61c849388e751db2413474d8e4299d7138c292472187be106c01c848b01ae0354062806300c20154011870d0e1e1f0c38d87211cf6363c76c81070a46136427184f11da634ac27d84330976026486e861905660aac74f47218e1a3fa4387841b00c6018494992711b1a39d4083912b1d9233ac20d80611b1a041c2458fd50e3600e406980250042005c67d84631a1e173469381271aae068c3904cfb81a6008426c84e909d6349c04b81a303521c867aa8dd508321c82675c41b07be01846c6810700c639d43878fd50e1a00e42458055004a005c7688081086647dc86e8e431d3a173c23181270346498c91c84f698cb01840ba477b83ba154409d4721a2c606621efc3df00ca122c72c8ecc87bf0f7c632841b0916035c06280650ef61c847588eb50a4601946b48d1d01c6018c73084d919d61c3c8268e9b1c6533ae071806500c236140318e610072008438d809701323a6c0d181a91b2a38cc6e782b925323a5488d91eb06c63aba390c48b07be106c632803900ca33ac0838cfb0e4235a4939827f05ea401c386870f1fbe3f5474d8e4f042e098c2ea8d0f08b6184a687c0c5002e42c4055472180ca122c06b80c50e42148c7794cfb99d6041c24580d701a60314032806319f63bcc69a8e87200e1c343878fe90e3644ac7728413220133ee67580eb0ef600e424580651a1e49cc13f90070e1a1c3c7f4871b0ec23a6c7278d31042e009400b8cfb0576136412285c108c5343e06b80c50a4a343c74d8d949a1f138c26c80eb007201ac386870f1fd21c6c74d8d0f05ea33ec8538d3299f701940118097013206a423682b3056e33ec6d991a51c5934ce03280551a6634bc0ee91f099d703ac01c80650916018c0308017004635f413f8d9300d6365c387871b1ad233ac92e84d901320acc15d92971ae935a606b90ce9a030aec04a4cfb80ca01846ba8e4b020e44aa41bc32708111dee21092268e63076c933472189e23bca0dfc1bf0da90f7e632841b00ca3a847028feb1bfa0f7c93e82df22210f7e03280611ad2041c0318def0072340407183df0e421c7404a82b32176378c398904c8e430f7c03280611ad2041c01c873287bf019468080e300c235a408380631bde035406980c50042068c67d8199073e1dec70581db06020d8c89590690e8209f42178de307be100419982b3058e1c846fb477b8042034c0cc839f01aa0314032841123d637dc824872180c601946f7821d05f6038c2458025002e40dc3bd877f0e221c8482688371bc6136484a8e109fd7106c03280611d4235a408380631bde31940698021200e0bd438687771fd244ac705900503463fac6808cfb23d606646fb839f23713fae20d8c651d4201947029005034601846b481070242018c6f790070e1a3fa48958e0b0e2a1e3c38787611fbe0bd413f80eb0072122c0628017015202ac1598647065a1004708806300ca37bc02f8061215a378c1688df702e2432c7f550ad85660354069821722360914131835f0b8217541ff860f0786417e37886d4a00b01940308d69020e018c8578dee9d4349c4750900518ca106c032806300c23a046c98eb11dbe401a802cea124e2319420d806500c601847668e811b26041c9138401082249d48194edf820e42b2750d27118ca106c07480d3018a019403180610042005c0d181ab034a3a046c98d311bb2073c054819905660e7c76f90050596393c750904d042e0bec82f4edf8042034c0cc839f00c201946c980631d023ac494c900704fe41a43868edf0eee47ac8db8ea0a533019401082f506020bec75791eb1d294a4e20d8121250b018402f816ea503034c0628021002e06ec94080a8a07f40fc8034d95a50a01946ca928f84fa38ca85dc017217549be06a80c508460cca76ac1ab1da9498e062801705a202a286ec07f043a1bea77ac03d1dab039404b4da78aae3ec26abc03d21b9353e0728da698cb122c06b80c50a524a3a439c3631081)) (q (ReplayFast.packedGroup 6 0x199431088d7107624943c1863d1af9364e3678d749b23190431e88d71afb247411e82be9ad720a44298d7d0d661a6c47d4d699ad624946b4882910a61acc34c89129ad3020403d807f22ae188c48e86750c8a1acc6c888d68f03020403d807f1ad224a416087850f02214c40f86b30cea188a6c8c8511b1b1e0c1604d8587d61ba26bec6cf104e20ec332864b1aeb0fbc4df4d698d9e020403d807f0736241c1608d690f021e1c40f87bd114e10143a983cf0d4a1ba26b5c8a5010201fc320863d066a235c48e824d047a38a43148e349ad3020403d807f0c960f7446b82c10f02207c31089250c4e189419a8e9687bb1914320891d124a455c41383dc9acb08f48cd4d57861209da6a7c02d0036094269fc36f04e934f610f82749a7716bc31e85d29a6b471c31a4d338cda472435b4d31807244b2696d0f102f1344e15a90969a23144c189862f0cc11be689f86f892c708744b14d078d5a16b42fd4d0181f20cea677ccc124be3bca4d9c11d136531fe02184ad12a531e610b830104c131ce110824e98d307bc8cb4c678d1a10ec50dc5b90065282e2f48ce493eb089c7c442cf8b9e014c1278617059e0b4c35e86d493ab04742be8fc0924707b41ba91a8909b31e413f928e8b7718fc2dd84c70c651d963b2884d140e08fc505484d847608f450d476593ea280c12089f68e430a7c17344b9841a0f24379842a88d30c2413944418ec21d9a054c04d01510f7e34b85a507bd106e1a08f2c87bf248c35941838bb6341a05dc18301760f7c030841b091a122c72c8d9a8837018402f8468830702ec22081830916035c062852900c205ac6b541838306018405d844107be106c2458063097200e439084d90eca39646bf8d9f19de1b047c28ed5207e361a3b2c7210916035c062852901d2018403180551afe13d427591110daa36646c3808109f60bd4803870d101e07440e98d910dba3672390c48b01d200e403080d7018a018c01280170a4635fc6cf84630d8217042e78f851aee361c13e8217209a1c3c38d87610ec6091485c8cee8973017c05d806108d349c463a43afa0461ada0c1c44102d6018402f80bb07be106c24580d701aa03140318055004611a46368c69075e31d4291872109b2138c6288c73007a06ac27d84331daa1c643a287c3097212ec2b48619251a319c08481cd0eca060c17d839f056231ba234c16b0da60184031803924e2367c6bf8e9b1aee09f46b580e9209a1c34387871b08d244446c344699fbe01840318d7f042e0bd413184690ec633bc9408d6500fa04248fb47638356340239bc70d00d50ebe06a806100be008c03f807b00fa31bc6288c6705aa0ebc15446f78b02135a235c21724fd119e06b8025002e13a4920846284bf1c1435b40bb88360f7c22089d501761d8c245816b00be009400b825f08c6136423386f724e232ec6408c5709ea11ac076873688d7041c02f846b0e6f4444651446b839e10cc27d808101ae034c02f805505ea342423585510faa344c65f46f780c6017c64a872118a5119e00b848b004a118c26c810700c6017c01e84671a9e31fa233c0170916009423184d901ae031402f805508ce14a4640425f82d6041c031805f00aa344403d803d1a5a32ec64a8c8109f610cc0e781ab01ca049c39b872f1fd21bdc12f884c9a5b122c22d925c9a4f45042d04467807a01ec08381cf01ca119c76a4d11a4e23442689d125097134460b5805f1902315c6888ca3002e116c8d191109a23073c02f8cbb09f602040318c95020e015407682f51a123fb42a88363197e32c406b80d3018a005c2ca86dd0a7e116c2c280ad250246323b1c0bb13aa11040b5841b020e0f7c090848b01ae0314031805f004a005c6888763099e325464081cf1a4e328c68982f501da315c05680ab0796070c2bd8cbf0a0215449294d27802e122c012876308c6035c268863d1a4d344e01e8569020e32040e781ab024e1cbc7f487450ef6061465f857b18f91d8e22084e92222344a233c71d0e363fcc235813b017e119c3b14d27a2221102689c4eb0916344405d805f1a2601ec62b4d138916275468880bb088205ac02f8c8109d613642458d110176017c6898c569a3b15ec0cd4d13839e02ec20d810707be018c02f80550356039477a871b08d6325417a8ca29a23138c92e4d0f87563e02684c1cf01da3fc2235c73b08d61c92681d0370efe47f2424c35f234d1cde08390c088d711ac09d40bba4e202ea12dc07b0102344205dc3df083600e44ea844102d6122c0318d0301d202ec12d8e8f0d821cdc0358f851d363a1239bc0630072041c06b80d30e1a1c3c7f487c31faa1dec4248d0f1d1a119c23584d909d6165474485690971096e074848b00aa096c68487370d82344c8268d269a27015412d8039020e1c343878fe91faa2124687846709ea13ac8888eb71c6e02048fb473781d200e4083848b00aa45fc72a806b042e1c3438787371fd213ac4248ef908ce020437d4d0980aa096c0628e9b1ff63afc16d926e84b7073c0748107200e09fc17a870d0e223fa47ef884908de11ac8a540bb8176096c74d8d3c84b7018c12d8e9b1d1d096e0d5807b01d200e402a801700463474035825b0e761c6c850809484b7073c0748039020e2134424825b04b2119c2358fdc817703a401c810700c601546848d311d1e02ec72a4d0981d2) (q (ReplayFast.packedGroup 6 0x4b4e25b92b4a5a31a4c84a8f3b0d320c9c56b52cf8d260eba966c30705554a9e0f792a69f2b1bcc1f58f9507764b2e18986e8a5930d241fb86ab24b20e4a963c6cf0dd14b161a48f2707ee1aac961c3b71b261a32960c6f307d61baa95fc8611f2e3c6a95ec6931f9d4aee22d8d6aa5730d3c2d9868ca56f12dc1c852b58b1625b47884be38ab615745f152b3841e10b2958c13122f54abe0bd83b8a55b1a0c29f86c2a3730f9c8dc52ab84760d5a954c6010bfa145c7b852a781b207d47ca52a58242493a951cf6304951eee1e287850f76101420483cf03ee0edc0e4828501160b02918c6930eb221147c8878706b60b0c0459230a54305ec94fc34907ee0ee294ec28525370d241fb83b6a53308ec88052978d364252949c82b251f1ee4204528d8c9619925c9c6970d362e4a633c6a918cd4a2e21b84d4a27f144c896c6f1225934461e08d110de644fa940c6992129495e79288510cf6495a481c677120549fe1e78704a4ef1a4c4d55275a486466a939c55b0aba2fb2938c24120a549be12090cea4c71ab4930c5b90d19497e120823f14c949767888c10a4b327d41db52278d0e1a0c9135253877a0ee418882aaa48339d413f8caaa473090452f522784da1812909c68f22b1480e34483b6a3df205c2e251e79f6210dc8ebc05108c50fd61a483f5076d471e2b18544a19f1a4c86751bb9f2244028dcc3950f011c1638286b2a36f0d241df51a9a3ae23da898c31b226146061918ee2a2ff08fc7714a59848208fc52c4f679ece23da8bdc20d0391455e3cd867706ad452e66b855119bd4506349808ea27f0fac487470186821a7c380457d8afa1a32803d0070d6944ee120834124b21ac289cc9f50f0144c60fb8408a25b1a8c373512b8d2e1aca058c04b0161446e120910186820d5a4b5c44312d50d761ae86cca1bb024c26f50cfa3021b32865c3c106920f9c1dc50c18d06160285dc04b015542e60ff8ffca16308cc1ab50af8a7a065c2c050ad8d0a3662850c50709a1425e1fb86ab0dd542563499158921f243c3754f2d868214bc796504b9ef60edc0f6819aa0930e740b7503f8b4e414a803c34124b1252e2d3894a8a57166c29586b0a00b00bc26b4ffb878e46627fac829102e23da7f5c68f0d222d827cec1ff0b413e663788e109f1b02ec4d14977817625da4d0c0bb13413e263478693124d37f634c8dfc92db1fdc4b64f8582f6275a7c0c51f01bd3dfe10280de9e4f0fdc7934f6f8de61b9a793c6ab0ddd3be635485ad0c0934c634992128c4734c433886730c461fec2ba4d3190c245d47cb8d309deb1aa43024ee5845e08842e94edf83d604540cd4ed5a4b21ada688c3eb1a213b4e42886b69d9320ac3ac88511f2249dc3594eaf8c0e16b47574ebf8b4a487a75ac5a707b93abe35285fa9d4348fc74ed1a10811201e7cb88069d37007c1284e9783c610b2688c6f31a213a562d0852b0d6d3a264eb8f9d2031177623785dc9d0f40a435a4e8583c6037a72cc0591fe9392e05d890a9c5b0ca48c34e29860e0cea703c6911c0d06b60ff81ac9c27089c18782b09a231bb437586a91a21384635186ea9c17078c1094e078b4e45d26fec55b22b137ee0ff8d268e3f0bdc38f4df783e605223bcc1d70ef11d8e076876292e3039c4b849b980f626e26f7c1dd1edd0f9617e83e48e431904390446d807e11b24c1c1d91305378e01d91ee9b9f0c2c8f34db3807a44ea6cfc3c522f50a3e17e828e90d713ec435486983be21a2433c2ff10cd219602e886490bf00dc42f4d3f845234fa68ec1ef1a39367601e8ed49b370c347a2489187362242279c0f509e536661e08f7e9aeb1bcc6ba49cb8c7a272a4d9c1ef1365343e1888d0e9b2f1bc489c49538086254a6cac1ef2261364e3168f8c9b231bc47cc4d7d861e3c9a6b5c43709a135a62ed86f89a6319e42ba49ad8326160a4d4c5810d160ef24c3c07d00fe275a4bcc5190626037a4aec2811a610ea6366875722a90afe1d482be924b1f848c5490f8d0a0eda478c2410585239e47388ef0c7a23ca473c6450c8227721d4c3a90d26456a45cc6070d8617ec249c51509251f7610f82708c431a4c47843a98d261b3c040807b00fe1f7431e86450c8626b447388f10c42229c311864b0ea619ec35486e9075220be78f82c087530f3c193897924060ea23eec7dd0d261b3c03d807f1352191c31f88ef13ba3c7c1608327130e23c403e808100fe188445386230c961d4c33d88610d52402c37483a707d625a23eec82f0fba190432389ad22ae169c414881707ba22e2417c07f00f6090416187890d261b323eec8e70c7e23cc8ab85a71052205c1ee88a08f030d241c543dd847e17121d4c3eb12b90afe15f83dd121e191c1d443dd87ba247415f808100f613743ee881f22ae249432083a887bb0afc32283a991ae0c9445242bf914a0afc49286410c7a35f446b891d0f0a08f440b85c6857f0f74417878907520afc3a943a987ba209c41d864d0cc90afe1ee8829102e0afc46b864511ee247215fc3a91252229403d807f0f020afc7c1823d0c0e24721eec3a91252020445391570ea6247430386451f061e0446b43a9914a1b3c03e808100fe35a46b583dd0c96364c47d869b0d6621443c187a31afa249432686230ea619ec35486e9079e0fac1d489009afb01ec03f8d9087bb020403d807f07ba) (ReplayFast.packedGroup 6 0x4c84991c82b230e202441d83290cc6192c89685890b32156452e53218d262bd42d38759102e0f7452d5303864e2bae3499186959f4c7c5758ae311ee4c0c572481b90362cb459c8acf25de15945a684ef0ab2312a40dc81b26422b4456488f726062b2a990c69125dd206e5938b3111ee206c2ac8b28a487440492191d4a63f1a4c120931d8eb23e4440b931b86ae19ec2e25079a0f219b2981c5591035224e449866c9037206c40a880d10764c0a98cc82b079e20ec9468d90a62f16ac34f864d262b09742ef53139e5e40ea988c6f11b221464708530f88a24c227c0c5110b29147628e8f80a61b1fec30e408f8482023a985c17b2075448e0c99122a6130a841e29308a0cb0d042979064a6131bc432486d4a60f10fc24453058d2240fa981c66325f61662980c31713614bfe2b3860d1b2d4bf634c914e917316b445c52fb8c96162489652f98d1e462297bc0dd06260f6a97ac3291a654bce0c592f18a3216521edc6f307b54bbe19392e31e764bb632583cf1b214bae1948ae2a393472433652e9864e0c9454c52e7864a19b2972c3250cc94b8e193883ea5bb3e5c2b852db8b12227a96cc3cf1f314b5e1948a5ea5a301340e350b1867e42c2962c3270cc93a1e7ca81931d0d20e640288389f2b0fac7ca52bd8a22134295dc64b0dcd4ae618b8270a55b0d047b252a784424b328d7c4b709b545de0e181c701e202b289fc94113ea1aac8dc4ed38aba3b4a89cc5ad235d426e84d83569fa30c9415e4f9f86821a6c1b34e01864610126f4c6ab0739264e70d83b685430f1415086f10daa1734384c5651b2d0a8622d84550e120a8477283c51dce05ec4c98e0116ca37a45ad4e018d1e380409883c5069213547bbc1c91dd3022c4654ee782622d0e7cf9205038d264e5a18b410a5e264a772cee50aba15645a94ee5967e3b0e2ad8b349d732d6c2ad8b4a93272d244c9868f1e5d3a1e35183eb2582364428c8595019a4a9a4b6d03b0b1625b270ac511227d380658c92129bd34b4c5a94b478b56193430f4b198d361a6458c4993968e264c5a14c8383ce070a5f1c3b7085a0c1c7e84993a0763c6c5a0493b8d1e0eba150c2a10e1314d48b881930b224aec2c242a188c2113c22d83c505421bc435186d50b9a17246cb92ad0d1a150c95c835124561c247b5893b1eae264c8964b9387720eec0438e1a9343021404383ba9327035481686608cfb0fac37985450d064b04374867d12bb14647ab42a18542116c22a86930262257442a92cf17b62f8495b8bca92bb0f1437983eb041a072421680f324090a86230844f08b60f1415086f10d461b542e68f831b2e4ab42a192b902d61c2249dc3c51c3600cc0c7925285430f1422d84550d2604c415085890cfa07dc1059205038e05ec49d85570a8a14b44ae86cd10c21f047cb8409064e37d24aecbe324e6156c2ae8f3317cd24ee09882a108b619f40fb85890d2621e233ec3c50392070c902818b1eed13561fb86ab25920edc0aa913885430f14098922b089e116c22a852108c21a4c4ae867d1c364b840bd818b031e46ac01984d50a8a380c2968683240a07240fb899313420f3c1db86ef050a0a8432580df0cba24ec36688610f823e5c96c840892771a4c9398f0d0ab61574972893b17d526863498ffc93270f14915869313260f3c1db86ef050a0a8432580df0cba26846f492d710c20d0449d8f971c29268635b8851104e268430f8675212926865c98c8293271a4c9718e8725a119f634989a10176266495b899289ab19f429f85570d26116c1e284550a4204c4915844f09aa1184011802d069e4ae463383b9076e1a54242817b03160a141508c831c02082c06f851b0c9642544308f97103e187c33c85ab1c2b4b6c60d4e018d260f140e4808b212a1b3443087891f2e45846facb0d20762c12641d0951bd119f62ab869308b61154290895d0262118422783cf19060d3c33e83b325c1320e1e2922b0d261c241059205038e063c0198f8d239e4b42384c3c5245607240e19205031e0314019467d87f60fe41e7853f0aae1a4c22d83c508aa14844ae81312456113c26a8461004600b41a785b32572319c97086950db21b84242817b0daa146c2e891d30462082c12b81c90116320c36688610f821c247cb92dd0cfa0d9c4658b7a9bd33ae495e4c83879e37d4968495d878a04c49158401089e116c26a846108aa068c1af919f06920fdc35592c91e4e425c96283b70c961b3c29f8f17050a27d477282210f0205540ac83350c2a07242ea808b240a03844ae8de91c02385464184031d7938562cb81df22ee379c6f88dff010213f42354e01a4e6232c6024de99dd2165c706495d9ab23b9c6f48e1512ba077c27e8e0108063aea700d2e71c013ae660e858b1829386e1a783510065380e10581c901de05c26fac341079e0f143588e8710a2213c0fb87930f3a07240e1910106ce020c0c783b1076608cc12b80330b6608c2641ce031bd637d475c8c8292bb395c6618e1b12ba3b0a973c08108d637c275cc2f71c41385675c84031c294b9633d92189bd337a42018e389f2b0eec1dc80870d0a3e52971c6cd10c21f047cb92dca15b42b49604f658d263d92970c131078a071c9298f9f25bf007405652dd880a4b6696c92db064e2c3296dcf1b20762ff296cc32716254b5e5c68b8516f62e5c96ac58b1e65))))) (q (q (q (ReplayFast.packedGroup 6 0xe2a3bcc21d0ef12f8e62191869717027c0e249a98a7a1602263c3cb0b5e190414f8635098e064c4d486e50775131e2d78641053e18d431c8513098e27325c1c329107d2df6599832914ed131e58f85af0c820a7c31c80890c6a0f2c053845f08b2131c176830d048e0cec06280fd0066063c0e24b1f8c823dd2585c515095d2c0e34c899495fb4a1c1ab4af98d321c1250dc6992425177632685dc92074b74430481b83ee4a4a3fdc3c507f6062c1dc44d587f24b2c1db42a189aa206c15087fb1842240c2ad8c0e92070a8426a87fb181e0a8440d84d50ff6308434c909516bd1fee57e89030d0a1fea481cafd227e0a8457e935314361a3c26a8b030ab615746038b7f169a2fa42288af912052c0e5818b0b269a2dfa581cb87252e2d5257ec2a114361354347882b15ae20ec5e68f1515fd240e1a08903252d2be69708eb917f52b5e3478dfc94370a8426a881b16c21a4c1e28a1b1f2a05ec0c9934b1831286e15084d51036304456b868b0542135440d8b6114360cfc7b281210a8a155c34988611f2e30642c5903b10f205ec0fb934695af135440d82a1161e286c60c8b61078a2b5a56ec12125592b5e34988611f2e4d145f38c1094370a8426a881b16c20f1429a819326a61f942c2833f14351fe634d86b289ab135434587f914bf155c8b247f989aa1fe452f8ad706920cfc34886cd0f360d5c1208adc95af297c3fc881b263e2c4a52fc7f909aa206c5b28349163e1a448e749038aae240c2a247fba66a1fea418c55b16f91fee3798e868ff32c0c3fc85a709aa0d2434887fb23022e0c56b85570ab6157457c47fb96061fe426a834910362f8c57e8a5e811f1a44047461d8c3a1fec2b947f98b4e13541a4833f0d22206c1e28b8b266a359456f8b05161a1a8429788310ff24c9c6fa4d65878a206c34884d5067e0d242d38b8b266a49c46b24e87878a0fac7ca92c125e61ba26b2cb2116a61a845ad852f10621fe4993903a9717206c74385a709aa0d243488b8b15be2c143508d651e5a2c326b2c33f0d160f148b881930b0a286e2c8890314352e2e6b28e8697071a449384b0389aa1a2c1e29171032616142c881311437071c2758d6a920704847b2481f9206171233ec5b7143519e60c983b889ab19f433c8b8b0ab6207c581926f09aa2e0a33ec679171615742ad8557103e19f43488d6515f30f14577813108a23b9c2a28af91d7305ec29692be9acb1a44120903e97cf4abc81d4adda52e2b725c5d33b0cf12b5e940929715ad2d06991903a96171a646cc817b229d207e33c881f0ab62d4433c881f0cfa206c57ec55b0d223b94228886316821f8c8d7481f8cfa19e434883c5103e218c3fe91cf163e41945a8481f8cfa2bf42d38691078a4a7c1fb929b25921aac0bd925902620a140ae85450a5a207a57ec67914bf2c648ac467da6a62bf433c8a5f0aae156c2ae8be70262114433e4a5f903619e457e93531aca44fc9a78a5f161644ec5c54a5f8b4e421c99e8a5e9acb3ae45ac8acd078a1bcc1f5913f076e2c6c14286b510a2205441392430c961ba43548d6516ad2bf68dd867926a6426c5858afd0b4e1a648438a5ea13746ec88c84d584820f1494d813109aa0a140e4808b11e2426c3c2867b23dd46ee33c9353159a4be45955119a23219e49a99181a69e460457e855b2129460699d855b24de2df288cc67910364d4c5f1ceb926751eee2c492ba8cf319e41e286f307d604c41068be3039119e63dd8679230205ec40d83c5223215a4348875910c2205c7cb903b1bea305412091d4a2331a445a988630ffa4196950903a8cf31eec40d8e870cf205ec83246798ad21a4433c911904822c14297933e8cf319e42d39313182944662b486910eb246ec99c506590361eec7438691078a0ef414291190b4e4c141208adf20ca2c1288ccb1324622e5a743c81b0d222b4c8c48b328f771eec40d9353161a0f1474382411b321bcc1f5913f076e2e341a0820d22311eee09887ba9d0f206c9a98b5a8f773a1c40d87bb23030f1494f4e8790363a1c3ddc193161a30745ed8abd26a2169c19191ef0f753a1e40d83c507723a1c1e78b5b161a2f6c55e8b8d26a246029a9c1931d0d4d4691c8b5a9d0f0f141dc853522e21b8c74352fd8ab64bf29a7c6990d362df288cc285076610b418d911906ad4d3694b8b4ca6973cbc9a4d03b18214d1e1e281c2a68b2f741e78f3b06462afa40fc86310c21ff440f85712686187a7facff524854d0e2c4864b0ddd340e1798d02a6830a14325861ea6271a4499f85a72626307299fc75910c64ca43fe903b17194cf61208f22a6771a441d74f238d623c8c8ea51598d22456299ccb8526262e32959d2b301bd45768ae84daa66f142c2ca5335878a064c7ca53338a6a494a92cc34924b21e02998c81d102a1f0441d840525db4bb4332532f8de238449888594a65b1454896532b902e466a91cc23f247148c6120834124614ca61a086a110614c9e106932582624c8e0bd81c2a643224434192529acb3594537530f86521992981d30310854c263dc8836a6071f0441b5253826215942a2509b8482426a921c5a70c3d47fe11f92429d0f47fc9294acf87321b1a417c327105d206e1e28e8705424c2437889a7261e206c3498acf26064c849918af2a6431a4c97753038d262ba48c3832515352b3e56793030d26) (ReplayFast.packedGroup 6 0x9d23f3c5f122291cd601c8109034a03a40c292dd00d91cbe69f8489260e00c41bc82748d6b07742a491f28baf03ec02f81f520a1167e043830f01bd155627d843308e9153e24890e68a6704240e68184845f0ab4154822f0c6514c620c840f0da912ae0ee90c288e712ac07d8cb888e316bc31a43d9872a39021ebc58b1f490f4e03280611ada1544707436b8d32492a1b4c23f125d07861e98404826f16d446440558d460dac02a855700c2017c09b8f551bd205da09bc0550d06297a02ac36b0d2a1a0c02a8137113e3e2449383690d521aac4f48f8d129e0d040f0889f00c601842b1916511323d546b6859b1be6153c2eb880883c3015409b889f06d63e3434181e086d3015409b889f138504de02a81370d46270a09bc6a300aa1aac1b586a913d21a0c1ce813683c301942b1916511323d547074137929e162c4e7858901aa034c032806300c207846c58e7106c604dc1ff87e511323d5470241e180c601842a892651af501561b581e1120a015434a83690d5624c44b2897686d325fc2c5897a83c3078434a836b06d207fc1eb8341249e04841af81f70d5e018402f904887af1a0c34a80bb07ae1aac7db43d78d5624d21b4c6950d6232dc42c41e180aa162434186ab11f21ad4428885910b61e8c40687c11222162c48a81e107a223fc3f28f9d10f507860f087e511fe16041a3894683c33e8c43d413780ca01846c485511d8d015635586a90d2a1ac442c880d1e9a4c7c4dd884f0fce1e744288793017648547258935133e21c41a09101249e0f5c09b805510b22034100859e826f07ec09b83d906d207821ebc1070a66155202ac04101760194031805f00aa049c39787350e2601b41eb8553192614c48fb43d788e611c41eb52158d2a1ac442c880d1e9a4c7c3419215238e21ea90ac6951e9a1a0c1b586b110b2203498f8fb780c2017c2b191651eaa22040b8834125493d361b586950d06018402f8905126225dc1a0856322ca3d547db924e9393064c1e283b8938f140c10b8f4c933302ec4ca49658ac60d049528fb092bf18bc2684847885a07dc2cd44678482466a1b5d35d08ce0dac423490b82fa40ea423c6951f0d153606b80d50c821982233c6a90ab625921b5c90b26ba0dac4dd86a90b161bcc2c4854d13924854233454d8d2a156c35888510a9a162c37985890d1e491c42384678d06034c030805f004215fc2c0935b0332083409881710ac6119a423c0bb0d2a257c4cc8343108e169422a89c6a48f02ec34180d3004242b490a819b1332471e09891c6a42b1a0c688857e93771aa44b2c9bb0176265422a83df1369257e4af858b12c9346e1a183a486d7242c9ae86950d521aac68d89370682491c90a836a9a372b5c9ae491f81ae0354312866092174d74488855b00ca018c9af890b1d06158c725490b8d52346c485935d0d52247c22a9358a6bf1aac47c86a9123e0974451535d8d4602ec4d188d126ba4d7c4e180d7018a0194031856308a2149c740854b1d154d7e468935f0d56253a9afc25d0d5227a29aec0d7018a018c030805f002e008c228852718ea35fc22a827d04a235da9adc0d30042458c36a83c903314d661ef891aa6af39c49aac5511cf14d4e1a383d106cd4b2e032806300c21ab496586890725457e1e1915e9beb16b403280631be94d46464829f2405232632088c8a69f17e484a4763807a1d8a1f2c1d707c91c861e1872088db039c2364db381ca36ca708c6f11c214aee32292ba9fd71a4c7f542cf89460b3a20dc69308353f6e1828fdaa69b1a4443c4fed80b23fb21b4c1cd06d144d60e89134a23f03d488f526d80b249b245cc6a511713d362ed8f4d03054d2e0e791f29d3b3a7480d53478d2220aa9a2c331065e037a708c6a30dce0c64708533f8d52197c37451c9a3921aca7dcc0ff20293e4e7dc8f9320354cf6374831309aa0eec08d819aa67340a435944c1898215fa99ac30d23c94c9e1f983f101bd4c7e0ff859aa62718d46be8604a5f3496419b411f8d061a1408f52f381de02b2970d2310b091c7e073871ea5bb1d1c38752cb8d5a18028a7ce1b229d4b2629a85391f81453e78b914f00654aee2d982470ba5044e08981c6a55f0d347e052a183ce070294bc033031e2e4a71dce3b0e094a464d98544a2cf0a348b342bd851a0af2700c23b1c014a0614290e29d27021404383bc9c571b440e448ed9d2623b47155231811248c24d4c191135149c618382aca4b30c1c1868634a48707b47e05147805a451a918c437006547ce083813aa3df0c4415851d58c360a42755c443099d32b66568eab04fe39da8e7c38b02ba0e4a8ddc31504e506260c481c303ca047a8d0c55123e5380670091a120313dae29e81911ed6460695e85849ed715fc2c084d103223daa8acc18d0b01453e796812d078a44fe0c7811f02ae070a718c6ad20ca1a3264fc03900d9321e64f8c871c62387a141c23b050544ee11d9018a2330464346506586964462827c04d209d327e8328c9ea2330d340194cb98a16148a63dcc7b0aa232e284dc0bb116d425618b8272a10f016c9485065850209ec648503f995e3ab47bfc27f1cf53cb678b8033025a1512772c1c9038e08147e04eb98d160e2a64fce5f1c62327a743c3530875044608881130d1937f62b386c29beb181c35286009acb15140b581c89887082c7bf4be78732)) (q (ReplayFast.packedGroup 6 0x37cc66b541f8aa2500aa0ed3f91e26506e2f58ce0a833503466d54178c320ac2a0acce100ee12b466d541386be0e047f08cc4a8230e7ca07c1a3033141ce0e882f7101d3f5e03f82fd0f9105160a2815d1fae0554669415d82ba334a0a2c15b0289127617a82fb19a241cc667414582a6336c0a28cd506fa0e1424e8cd70a06175c18c8ce2893b10fc24e4fd782f20dd466a8cdb028b332466e8145020203ec6688c4f02f2100c1bb83950732333413f8a9d0ab62a5a0a2c14500c20d7c66e93e9189e05e41bb837b06e233347eb8cd7087e436ca06c49b19c13f5e05b80bf09f2123427d850319b2338c04480df06260c346678cd1043a09fc1308fd700e5502e13e93eb99a60ddc66651b3887646ca01ac06320a201ac6658035043e4faaa04ccd3280f0ddc66254058dca338a87dc381199921fe15a8cce84d709ac1148227043e0b941e183b721f6089c10f83c305da190432382291ef60b94667826b04da1754018802d0052018c0e4819b0ad2336c0809081214221fc66f8cd90a1a05246718cc50c36154483854038292331224fd403003a127c03b54038196500424fc49f19c150060188f708baf14042eb8cdea7ff059c66953fd86ee334a9fdce0527f30dcc66952899c260ecc7f08cc69e1701fc944473780a6072c0e981d1039e073466f8cd5198a331c2858061010a04542ca91ab0dc615e41be8f6327d509961328f0b1fbe000439b53f79ea633829fac27b04fe33846658c4f1ea6336a009c5db0a0640043b484770026060a7a6c4e31e99175e27d8cd919b602242eb53f383be075c66f857b198d41a68348cc4a7e3334c9f7c15902ba313c2468cdca7db055466481cd2356331a9f5c43b00654fa60ac8cd28bcf0eac1e58f8a8bc3179c2f04a0b892a282a9f3c3cb013e07229f2c54522ca465a9f1c0e904054d3e28b934f0bf200c424453e1839e152c09f53cd80fe4f329efcaab047e2cfa9eec51709114f6e0088474a7b3391c73d827d195d4f5e5348a59153503e607c93d5808e01da9e9c089010e02141df868b0b094f46041808523ed4c362c58fce8adf12dc986856ea79f020c04386cf0da20bb29e6c2fd1fd9351e2b08d969a8b0f04749494b8d22252a618c089010e30c22fdc6850d1217ea67cccf91a8933fe67f8da30352351a2b8c52f0ae14a4e0ff9292a7970d2474953c9810e02141a48f7a811b033c066808d07fd4f1e043808507ee46da9e2c087010a4f0a3d9c087010a1eca9e1c3c1077541de432907713054dfe35485b526fd4f0619d82e4a77f00c40178352a71b16b49c652618d5249829dec02f0a764eee2c28ec70afd028e05183c30c8e0bb414d845d00654ee61e182cb06160ef40f680dea5670f2c95953b7826246729dac3c327660a6c4c953b38066065c5c953b18b5e00bc14f8351119243a47bd8513032e133a9d7c087011243a2390c29f07861c849d6c2ed01e602aa9d5c3b50d194ea6289857e827b041c09e50098d3640229d3c67b06ad4ace9a292b2a0f741ec2aa53a585ea098a9d1c4f122894e860ed91f2a6731a6c99c539f8d5a0e4a30ec4b70c394e761a1939b851a0e9a9ccc6410b6a18d298ac69f26293b2e73d8d8f06c63b2a810d02105054e5e0f481e321594e561da8d9525854e4e3268662a72316d49c7c6550c694e367028604a7170c544d85389888615dc26b538787d610a29c2c58518d215fa9c1c241103d4e0614d8f7aa6ff19542fd537d9916123472750c7803a431a9bdc23f103d4de632a8d74a6ef1bc47de53758c8a174a45cc6f1117244b299ac51926694dce32a912c9cd7224c2e34e278a32144489b4ca98d5219542fe4c8f9c4e32a46474e279c4e09fc13e8e3c9c4f389c1408e6a993309ec64c4dff81d237fa9b8c6d303894dbe0188029004600741e28992a6db087c8a1478da0a20a043c652f3a25a43d46c84f878d32162c7c3404380864bca9b5c2cd066948d629792348afb15f41de53698c820a7c1dd83b70d12046c68e86388b530aec00980070ece1d8412285a9243d3ae63418eb89ad3140c6b4536788421cf29b2c6610a321baa9b1c31305614d4e34f825d26a54d8628484869d5b391c756827b1cf54d7e37993270dd54d7655f8a77048229929adc23b047a2d829acd359163a08ec56d5359847e08f4562487f90fe037a828c03b20a14b6601d806ca54b0b74126526584ee09cc1bc8fbea4af00ac231524b806e0252923c10b027548567b19142a3ef0f240e25195a4020aa288ac5690335430e9008f8a8f1b1e34196505b8bca1a32828c28100d5412624884809f6f10cc27d84769f4700dc0364f8983e6256a7a6c5071ad53a1e00d8e869df700bc00d863f0c7a118a1d2c34707493b1e0f7819884a7014c019844f04a533d603f807d19e9172e2e582529d0f00bc2314e0f806200bc74347b78b5a1eda702c227061e09c26f9c50f087a12226f4c7cd08ee362e00680131e1d36262c285811adb10dc95e44718c7a11c265bc5050ca527a62648584939f0c5c13b481f939e19d440f49cfa4ae1aca2cdc58b0b35094e0298252888b1a1c2c08585088a4af21f6c20907da109a4e1c4cd0afd26ee1a3915107a21d3c80583a492ff139c8ca49658b124b64203494789fa141477d49158bb63b3a152c2a505320a8247fc1e303312266323833490f7015c82d48719f7e) (q (ReplayFast.packedGroup 6 0x331c0eb83cf13f6333402d807d0232045c24e8105005e00b434685b52342333c10e83a10efa0a5430d8cd90a3a03043a581870ad23d7c377451d805e0084013806909f2140c2688cdb19ae147486d477d80fa1274082877d20061d2c39281870a0613fc2b48cd71efa33628d0c2b11ac60aaa4fdd3fd13f543f625f839f282d43ee89b864126d60f9c15449fb805a09c224ec49d05e200b4138849d21f6338c18289faa1f71274178802d283543ce6b189f5077d41662f08ce0893b33340108cdb0606338c034850d0939414624d90daa09b1844670503d8696489c931496f860615442ed896ea02b016402d90fb19890f8e28184ff19b6335c66c808910950dce18680df0676146446f40679992073c1af80e10186334418b806900ce040c669837319aa50d420183e319c21ebc2f58711202347eca204fef839e041400191bd281e40427edc1551991127e183849e9f9b0c3480a4d1381d201b2232c4650c9604042ff8cd31e8a0374251852898f3186c329472f999e0854256c2ff23a912667e9896280d301a466d400780da001c23b406980d23382240d3e9189d01a60348c4f095a036c063852880d3338425180690902335a034c49919aa07b4663807d03ce332407481f519be07c466291bd00d233340e580d90a0215443bd908723423db466882fb0e26333c826849f1995126624c8cc503ca33240f98cdf19c2036c06385970a5212a466e449980d233341b181cb01b6031c397903d027e331c0f78cdf0a92154466e8cd7093214a2397c069199a0d8c18081cb01b21d042178fd30e5e09fc6689117151b10041f1472f80d233341b181cb01b2499c63c8fcd01d6332c6678cd1093f0b1c893437fa4020ac2114c70d00e506ce15884d7073e43f20a3c0ed01d633249ff8c4e821703ac8284069821601a462793fd093d01a60a3810b03ca332407481eb198e07c466a8069018e0364035870d0e2a1ddc3c781b304e2381410a821f199e332c689828f20b233420d9d3fd0215051e08580d901a6033401d8ccb043e09cc13886ad06fe051c8d9410b80d233140d98ce308f2313c114872f021527ee9fc8cd48453331403481cb01b2313c08580e91fde3374546813f1eda1c4c039806b091a00ec6708cd7185e332a0d9d44908f206cc66281f71fde05c20d9c21f044e333c1148069018e33240f181e7198e0efc66a8cd307424d9c6678ccb19a20b9415a8a56821733240f38cd503d2337c0f18cc701b206cc138944906be338c7f08505060a1d04085842f01d63f6a0d9ccc903ce33540f18cc700d2036c06c80d3019a309c1148227199e0efc1d08c4313f626ac0d94fef989e01a40748fef19c6512410f82271996333c01d806b0e1a1c547f4878f269e335468990f2a69f072c0f6943b237a04ea7f7cc4f282a3fbc01d944519953fbe034872f01d2072c7f7806b00123f627f7c05700d2072c074872f1fde3f94663830503da3352546cc4f00d2036466e85490a96337c66b81ef03d24d3c6638cc919c2338c0748c2f0e5e3fbc01d8cca893f01a406c82711c0a08a424f8ccf19ae4fec6628cd302da33742a5940b03ea07bc66a8cc7077e0e84546540b99a605b466e93ff1992165c66f53fb999e07c40f581f302b6335466383bf19be33741d08547151901a603484799e7e336a034c0d9189e01a48fd827719960a04a058cd1198a11e4115d11719b501a66708c4f00ae072c06380d90bd617c42f78ce319ae140c0348cc503e207ac0f28cd5198e3324182807d01d21c94801822b04e2381410a8ccf051e0acc192833719a108ae06980cd04da502c1bf81472366332a034cce10bd6338c2f88cd70a06313c9fd806919be07d40f4822aa7f7313c06380d904e2087c665828119a20cec23ccc4f19a60a046688421082208ae1158cc880d3335c2a88ce30baa072c1af813f0e861f3c23c847b00d200340088fed060a0bfc9fd8cd4a8930364a0dd41b04e543ce67090f319a1200640087caa82b140c27f8cd719b6336496cc4991ec13f6e7ed8cd088f3154423c486d895214a2397c35f1c0a333c17f807f01b209c410f8ccb003a09dc0639415189e21b467085030be2335a115cce1189e03a466a81cb01b2015c397835f0fba09c47028277199608ac1148ccf0be217bc2f5868d19ae338c2818fd70e224b64936c48d0a7e3372397cce1189e03a466a80db288a332c1408cd119a643cc671926d19ae17c439750f381b6031c06c85eb220a0cec3309209078e43ca936c1cb060a140c936855119be07bc66391bd00fa3fb2936d26d1cb201fca23c00d199e11ec2ea9208a88b3384a21c21f236951068288ccaa87f381403f8cce8217042c03e81cb01b21c9aa1ec35f04e14e262bb8d35271150eea0d803127ba509c66b5439a8463342a1bc1f102914fee9fd8ccea86b0bdc1828cd119c60404286906ca8673c5c3465431862e145c33051fd8baa336c1878ccf0612334418b8ce300b20bc406e80c923fa3f5c40190010ca6186c6708cd90be2335c23c848b19d550be1d0818684cf076c02c836321a61f248078769001e099a869c0090016434a4b7c2670e7e25baa16c403101e1d6c395842f06be0ddc6d890ab198a0e7c6638fed27c60414a07542b839e0744a14ccc507023352a13c551284b1b9466f51198702052408b9118a847040466d542199b2) (ReplayFast.packedGroup 6 0xbc016835f02b233440a382711c0a1c9439580dd199e1d1c40183a1030e15a469a84d718f23362240c84b19b511ae185831119a2333c0a3827f1e1511963728cd48667001c6628021004e01a487a810119aa41b41b18ccc86470c8c2848cda864700bc66d940d1ee1076639f896282b30c24016943c82330d7c13a40138e9a10bc3bf87490ed208741b1828f04c20c8c8554007805e004c67181190fb2001c0098ce3061a334418b8ccd06660454663831919aa0c4c66783a1028e076424e8cd302b2313c9f7815500e6332438684030f5a0f82199c27f090104660098ce30232045c82c401383b2001c08a8cc700fa046408b849d00263344184833308d64fa46278ce108ca17b466b4465999a016c281872501d2336c2328cc888d70ccc003801319a20c24666805b022a331c0ec807d093a436c39293e919a6313c0748fda866704546638007002633441858cd5060e333c1d08309199a08740ec80dd093a041401790030e8e0a540c386190c3615a426b8cd88027004c666802d022e04646708cd306ee09d42f7905a80274fd400941fd828e176c2358ccb27ee336a009c02f0026140c8ea4013828e004c23c8c4e8027076402d8115198e01f424e87c9000e037401781fd19ae4fc400941fd89123dc42ea848b0e45076600380dd019204546638119022e12740178021004e02cc0ec81cd03ae337c6648cd51eb64ffc6e7831519c6313c6688ccd04fe178c66b8d69091614a466d4007804e008403481fd01be001c0d9d1c51991001e1998cd70be633640038ce313f600bc0d990db0a3a336c2da9051195106ce08a8cc7039a18b42f98cd9000e338c2c38027004201a40fe80df01c227ec666805b00fa1274082802f005a0304395874b10063c2c3298ccf0c3206ca316c33319ae17cc66c85d51be50cce0038ce30b0e009c010806903fa037c07089fb199a0454663849d0bb6140c19945f3800e338c2c38027004201a40fe80df01c227ec6668115198e127427f85f319ae176c199d1c51992073419945f383fa046408b802f0bc71224354868d0bc63382199d3f11bd1001e2c38027004201a40fe80df01c2001c66a89fb199a016c08a8cc700fa046408b849d020a00bc01686e10dca1a3466f81d90666336427e856b01821cb43a587db13060e7c2f982b1199e3c2c2ea86608be718642da8cb68b0f009c010806903fa037c4fd8ccd07cb4fd4a1c43338c561bda0fec00719aa27ec6668115022e032c1f281fd0b0e4fd46688cd3221210447bd83328b0f336c1f281fd199e13e4065800719aa27ec6668115198e12740138509214a142c66b8ce319be176c0ec8f0a87cb001c66a89fb199a045466381190efa336c67185090a16141c66b8cdf0b0e33642ed856b07ca17cc62780eb01d23344664815719ba151c2328c088be7331c66d850719b2142c66f856b0a12338c9ff8cc901da33442f9912f0bfd17ce6668cdb0a12335c2ed8aba87cb4fd46688361a242334a0fec00719aa07f4669837527d907f60fe850719b507f608a8cc700fa127427c89fb199a016c060874b0e5a1f6c0fe8ce30f924004082802d19b20d84158839f1306337c28a8cd70bb610cc9f8847686c3336427c807d093a016c39687db0c32272c1b0856b19be0d962858cda86c313e4017801b097e12f421984d919ae506423141fd89f2041401685170a32144c66b8cdf19b215ac4c1843321f9001e4fd8ccd00b60454663807d022e1274082802d079e075c003877d0be61d2c1b084f90a2e1464289872d19ae337c66c87db0ad6260c21983a103fa12fa1b0c0070232045c82c85f30e96001c3be8115198e075c1e789fb199a046408b8105005e00b43b5886906c2336441991a11ebe333c2b4942e86c300bc00388690efa045466381d713f6333408b81190ed617cc3d8874b079e04140168c270c5a468466786df07420f94346818706ca0d842d1856c8c5b016c30c86df0d1a18b43bc4869800e1df408a8cc700fa12740eb89fb199a016c017811702321dac39687db0be61d2c1e78105005a337c4348cd90ad6260c1d08ccf2342186465bc4bf08661f62434ccc70dee20ce02d86190c5e1de63bc8cce8ed71dac66f85010fb34f7466b476ba7ba335c41984fb19b117ce01781170232001c08a8cc703ae01f424e89fb199a016c3be80c1004e008403484f901be1f6466f876b079e00b466d908101f63344627827f0be6335c27d8cd9106617547f38ccf0c5e4682419c661100318ac36f868c8fb3140466b85f38be65064672477d8042009c03480e101be06162868cda800f045466381d7079e27ec6668117093a04140108027005a01a4671800701c2037c66d85090a16141c66b8cdf19b2176c2b5877d0a8e33740c288330fb232dc43581fd8c324684667418599b6142c66f850719b215ac3a5818503fa055c664477da3ea2004434400799c63df408a8cc700fa12740eb89fb199a016c86d872b100600bc0038cdf0efa176c8eaccd719c2414466d477d893a32dc30c877c800f436c01790ed19ae334c4fd8ccd0bb6016c08a8cc700fa12740eb87c90e2240040ac93ef000e313a86dc50309fe50827bec6a91ef91df608a8cc703ae0f3c4fd8ccd00b6045c24e802d2342333c10e83a10efa0a3c14a8cd30566186c0ac8cd9189e1474785827d228e332a7becce3022a)))) (q (q (ReplayFast.packedGroup 6 0x338a0c1c007198a0564666836519a60d7c0ec8cd50646335c2a58cdd001a337c0098cc700b21274034872520060e0c20582590306334420891a707fe333c1cf903705660cd20c1c27f0305102e0ac8ccd0026331c0038cc500b212740168f0b1e1e333c10b83b3234a469c66591df056610043c58cd08707176ca02436583b233540068cdf06ca50120ecc007198a0564666849d020a0d8c0ec836519c6061c7f64365800e331424e81051fda07f61918cd702b233342ed864b001a337c0098cc7005e01fc0408753199e3364288857b09ae18c477a41d982b233340068cdf0026331c1918cd7005e03740ec807f0102333c66c83130af6135c67186310bb63bd43a941d9800e161c6624159801a337c0ac830f199e0c5c671807f093a0c246688147000e331402c831519aa076c39687db030a03740348594830b004c663832319ae15a42bd886b19b105660068cdf023e004c6638007198a12740828021004e00b40348cdb227a142c66480df039e03ec62785950af633640408726823f0084013806901c20d9406f400d805a06146668159062a50f40c28ccd02b20c540038cc503ba0c8c66b85510026331c08e811b093a041401684ab0e861f3c08f900f00fe02040068ccf19b211ec1d985d51c2609e431883830d19047e016811e82b30614666802d19aa05640ec814719a20c2408fc11f0baa09ca0ecccd503b20c8c66b8105000e33140ac84ab0e861f3c7f98185199a07742a88013198e046c02c849d005a403c7eb800d199e11ec18785d504f21aac1c641d98646335c0828007198a056425587430f9e3fcc0c28ccd03ba154402c849d03b2403c7eb944683b3004c663811d028e334418492650baa047a0acc185199a0564668814706be001c66281dd0646335c2a8802d04ea47f41384185800e33140c28363081633520c2c18519a20c8c66b81fd19c6176c0ec8007198a07742a8849d020a047c869900e8817102c664818519a20c8c66b81fd19c6176c0ec8013198e001c662849d020a0d7c6698411234e333c03f846901d23404627446983ba15447f8440b830a33441918cd703fa338c2ed840b03b30c8c66b8007198a0414183830b199e33541b181d90955102e0038cc50816047c66d836306c30d8466a440b8646335c0fe8ce30bb606146688007198a154424e826719aa334c208902e83fb06146688007198a07741918cd70aa21274082830d0efa3fc40c3c013198e00bc016807f0102333c0c38cd8830b001c66281dd0646335c2a8849d020a051c0c28c4f27fe33242058ce31fe200b403f8081199e33640fe862f26c5102e0a38007198a07741918cd70aa21274115c5db27ea04620fec013198e0c8c66b8007198a04141cf83b319aa0d8c25590931b6106160a38007198a07741918cd70aa2004c663849d005e00b413f81190bb6338c0c2807f0102333c66c8313030f144c31782b1032e135a0c2c007198a12740ee832319ae15440828ff082331f346c5847a80270464009418382da313a08cc18319c600840138069061a0464a1180de8233060c0c28ce28027060c671818519a2051c0038cc503aa127403e805903fa1cb43da872520060464666818719a60d8c66a835f0026060c67186e519be08ac6678119199a08741918cd7000e33142a8818319c6075424e802f00d21b6c2c785690ad6336426b86190c4a0a541cf83ff08161b52115c32319ae001c662818319c633440c38119199a0d8c66a86e519be15440a381d5093a01f402c81fd0e5a1ed4017858f0ad215ac66c862f09ad07f60038cc5023233340c3836319aa060c671832319ae1404a12418799a2004c08c8ccd0646335c0038cc50042009c034818719aa07f427c85d701be47146278841199107f6668818719aa051c0c18ce3000e33140ea807d0646335c24e8105284e403a0c3c013028e046466685e3000e3314010802700d213e406f8cdb01f6471462788731991004e0a3818319c604646668007198a07541918cd7093a041401780dd06320c4c66a8ccf06c60e8400985e3030e13ec2b48cd90cb6135a0c1c119199a001c66281d500fa0c8c66b849d0bb6140c0c1822b19a2051c0fe85ed189e0d8c2358cd48457060c06e832319ae04646668007198a07540828069060e0c2c6678cd5043a0e841b1896f10ce337c3b38747224a061a0c1c32319ae046466685db000e33140828021004e01a4234818301c2051c08f80df19b633441b1850b0a0e33546698cdf19b2104485b907683070c8c66b8503023233340038cc503aa01f402c849d0e563f4c1158cd127ea07f40c18c4f0a3b00147f2422b800e331408c8ccd0bda334c1b18cd5082208aa234c32319ae140c08c8ccd0bb6001c66281d500fa1274082835f1fda047e1918cd7000e33140828021004e01a407080df19b6142c2838cdf1bde336208cc02d023e04640a3846919a1046608f851d005a04642f1451d8646335c0038cc50042009c016806909f2140c2808ce319be336c18b8fb9210209e406f80fb00ce313a08fc02d023e0c549fc8270823f001c0bd811f005a338428e814719b633448138309225e445c1a6838d189e10840748cc88a3b175466a8ce10bd6338c2f2851d0bdb0c8c66b85030bc7001c662807d03aa161e082849d1fd914761918cd719c6140c0038cc503aa01f402c849d020a) (ReplayFast.packedGroup 6 0x47ec7f187dd06ee0dbc1bc82f90baa179466a8cc50d1a076c3e4900124da11da015ccdb00c601a428480df005633842f8849b082d046666d8063006a11e462780690232337c285859f01be333c0c28ce30c363d3c245806f199647ec61888ce823300d423c8c4f023212340c28cdd19c6047c0e981dd1992055c662411f85f210cc27d8081028e11e46278057000e01a43e49001023e2194133847a823f0be40a38479189e015c8a4870d0baa404208cc4fb010200d40a38479189e33840c28ce305f2046437f887b0baa00ec8fd8cca823311e462781df19aa0464114403599b6334467080350a12126c294403599c200d466d811f09461494277813e823f047c6708cdb006a096466c826b894633aa12cccd719b606146718503006a0d9421981fd08ee1f1c801833b066a0c1c1598ccf043a12b20fec48b0a51047e8158ccc806b335c06e811f066e13e406e8479189e015c0038069056607f4369833b059a0b746678ccb00fe086413e8ccd19a63d142088cc90392335407481d1006a0bf43958d57204e1dfc135828f04b107f606e81fc823f335c08f8cda83fb0cec09fc42319a5047e1b284f901ba035c0688ce108f2313c0348185222e42042838ce3066e337c66c83c7023e00ec66584a30b9e0b748cc8616823f0acc88b811f199a04fc665849f199e186c41a413f9ac211041c1411f88660d8423d87c70f96400c7b687b107020d7c0fe811f027e33121c0d0271c0a1cba08fc1fd023e0e041828cd486c3001c0348360870710cc1598d61042e271c3b382450916400c2e08617095a3fec1668cce86cb0d9466685d507061cf467185db19ae3d0466d438386ca33342ea8ce10706441419b8ce30616176c66b94191b2218521c1c365199a0cbc66d85d519c201a40c28ce30bb6335c284884b093600ac24143658baa338418492072412355c66d9117066e0f1c17686450c2641342548fae86c3334c2a89407283d0cce28a86ee86473efc1394267a812507a0ecc1d9033109660cc8cc683fb07740ef9428806b334c01a8cd106120bf403f942b01d20d7c031806906ee331466d81fd1cb24f348de80852112212c8a541fd82020c2403484f907c641b40338ce2806b0bf4142807f285603a40318057000e01a418d80350502334c6708ccb285a087c27c805324621f9c66c84fb19ad07661cf8db0806b50ac1af8cd1028e001c03493f919aa100c0fe81d919a60ddc1bc836f198a00d47f78fd883fb33546678085198e46dc1d088b083b350ac1af8147000e0e7c1a48db10f5e10bc3888ff9006a0e1c6624187998a076c834406f80760be40a38d6900de333438680630eee01a417c91ad1ad2333c2cf8ccc830b192c0c1cc272445056607f850d10d9050621a8a0a823f0d7c1c09117151a335208ec16b19a504663bb8069062a0474667861b0232335c2f88c2f199646b466882730052120208ec3151fd213fc32584b1044e04746688e0524120d7c1c090fb2512331208ec227010e0c5404080070636051c08e91fb1e260e0480a8cc5101e075466391eb076646942f382b10c820bba08ec31500c61f1404080690baa17c42f285ef19ae01744079119198a21940e7818519bd046618a87d30eee13fc30d8119235a332c08e91fa823313fc3e1861b10d615a43e98cd1023204762ea86528233186c18a8fe90eee001c0348d5704e6085414a839f1f82504c66341059f82331a05fc1d323e1004e0808fcc801b3324627800d002633441b080b7017e018c6668cd301aa03141b18e2119960cdc16e9110801b019c034800d061a4202033c00700520064015808919b2338427d8cd70bd2126c679401380c6004c666400d9992313c668800d09f201a406f8013199a1b940338cd50806313c00680b7017e1f746708ccb0bd61e34789887e802721cc232400d862e0c64666887319a9001e017832319ae004c663811b023a001c27c85030a0213ec6718cdf19b215ec40084d6800f004c6638007198a12740828021004e01a40068cdf0306050408c8ce3030e146406f8cdb238a42246648d0919a104660068cdf0282004c6638021023233448448cda82330c8c66b8159199a176c0068cdf0282047c0c18007198a1274010802727ea04640e7818583fa33220a0c18302b233341918cd7000e331424e81850282076467185db04ce3354185831119a2333c9fa8fe719b61dbc3e791f51e7a33620a0c0dd03060564666800d19be0c8c66b8007198a0414059814719b63344199830d060e05046718ccf0e82176c24c41d9830605646668007198a127408283190626335466781db06c641f20c2c18302b233340068cdf0026331c0038cc5093a04142bd8cd9010206140ec8ce3063233540ed906683b306140098cc7001a337c2bd8cd90ad2060c0ac8ccd0646335c0038cc5093a176c133907119aa186c1888cce830b03740c1800d19be001c66281050166051c66d8cd106660c34183814119c6333c39d87d50309060e0ac8ccd001a337c1918cd700d2060c0a3811f19b6334406e8333061a0c1c2ca8ce3199e176c4b1926b0309060e0038cc5001a337c0098cc70042009c0c181cf03b6332466a81d903fb44f466d41d9819203747ab83f10322382a0c1c159199a0c8c66b81d919aa060c1858311063233446678ce300fe08742ed93f51b55060e0c1818703fa)) (q (ReplayFast.packedGroup 6 0x3dba24fc0931e3e0b1224ec655226e18ec3208d7c89330e649284483862a09e21b7c36f0dd5120631f89a688f30fac1b792c088ef08cc783446b83fe41e2234c23f082d119637983c1270d024632580910ddd110641e88232629105e349931c8817090440a879326350f9611f8a5c87c7156c7914387839207041e292c8870712a429043818b4a1a7433f437b86862bf21bcc55926190dc62f589ce86df1bcc2158429266a1ba20cfc199033e07bc2bf436581160adc4764361887e3dc21adc31521f10c3e07880ae852b1aa4375426ba11e1baa05bc7c70e1e11d405b806c8093071402481c284cf030c066821284cb0f0c14f93b1098e412a055c0f1009202aa131c63905da144c4ec4259876626ca115c02d0036093a114c641053e0f0c17642278d263cea0efc3cb0385076694183b68367022428891e2801b00346918d0b056a34620c3c6cf0da610a20c2c1ef1f01060e1a492ae82bb425431a41478d26459a0a2c3c90782066209fc4b722ba48d205ec063017904e61a18241273a0a3447881a906b5047e3258470823334ec6c441058f2a4a6205cc641053e18e2037c4c9221d01a6225803280cf18fc32382a0806b1a24340838a80570f24216400d801a3a6415c8e3c801b0aec15b8e2e801707b4950400989ce460c00f90a0800f03cc16591e08007130c31f9136800300040378002800b0e7436081708007334417b8cd505e6333c17c8ce305ea5074666400180564714000847900de00ac081800319b2001408c400380ce331423c84ff09fa000a002c067198a00ac23c85030a02336c8e2800399c6003466f400180160014666800127f200ac23c8c4f1f92332c14094388003019c6628001006a4714015400180160014666800100ce331401580e108f2313c02b8fe5000600ec7f68ccb06be047a000c067198a00ac07080c908f2313c003806900fe01f405c80010012333c663806b044e0ecc8f5870d234a384c7f4864102724f9c29890e0800b002c0338cc50056038423c8c4f00ae309c09f8401000a1c3438981470ebe33240e793e3101e01f48c74005820a00ac0708479189e01ac0a280010009051e2098cd2827f0414005813f000a05160158067198a073c0d9400580de33440828067198a00ac07080cb08f2313c02b880f0f923f94843870d0ed200140398263091611bc2ea848719ad04fe0338cc50056038423c8c4f00fe01f405c8ccf198e21243b6410587ca00aa005c02b2872041423c8c4f00160a0413f813f1996087c666400b8056038423c8c4f00ce331466a81db0016499c666400b820a11e4627800b0076332c08fc21f0056047606482708017019c6628cd503b611e46278057005603847f2810519aa019c662802b019201fc000800b199e04746658221027e047c3868fdf028a1f74666414586c6098209fc02b019211e4627827f04e2333208fc02b01c211e40358c4e823b04140338cc519aa11e46278281023a33341b188aa823b50fc082ccd5005650e4082807d198e00241af8067198a076c0158479189e001c03491c51992100c09c90330e82068c21781d8820b0d7c0338cc503b600ac0708479189e015c40787c90eb63fcc0338cc503b600ac0708479189e015c003806919b647140808cc919a23f842019135198e50449f140bd843e46ca033c00700d205249f5806719ae047c0378cd105ea11e4627827f00ce335c00380690292051401580e127e21be2037d4230055019e0ae800700d205240a2835f005603840658479189e336c8e28101199205e4668837706ea0dec1b88ccd19aa4c1c13f82f503a21754132402b99b6061409f80bd19ae051c0154035839e3322015c11d19b2338c05e8cd70a1201a4032813f00de060c8e08ccf0c3600ac666821d00ce00d417a8479189e09fc0038fe70ece400c3ea8295073e149426c84bd0ad205fc082406f823a3364040806f017a335c09f81478baa4d82037c067006a00ac66682f508f2313c13f814700ae01ba0c1ccd503be074466f90a7199104fe05e940d19ad047605e81198232335a033ccdb017a335c0338ce309fe336408cd40d1ec1019e08e8cdf006a00ac66682f5028e11e4627827f0232061c66a80bd19ae01940338f5a823b00d40158ccd05ea051c23c8c4f04fe04640c38cd5017a335c03280690a0a13f466d8ce319b20c647fb4119800e01a409f40bd800e01a408e80bd023204fe0a28148823b001c034818306be500c09f8479189e00d40158ccd04fe0bd408f81470df2123466e81cf023a33220fec50704d5060e0158ccd19b6047c23c8c4f006a09fc17a813f028e1be42468cdd0916388466587371992055c66281dd214e337a09fc02b199a047c01a82f508f2313c13f8147000e01a408c814906be099208fc5db030504660c18479189e00d40158ccd198a336c17a827f028e35a4281822b091615447a78cde80df1474787402b99b600ac2518ce080573384015907519ad00ae015830f199e01fc18a8cd5062e338c1788035028e11e462780570a0601bc66c8f4d086e138c79e861908e2118c9f980530e56332c3bf91ac80df00ac1878ccf062e338c30d80dd006a11e462781192886332c0fe806e823311e462782812886332a015c063006a051c23c8c4f00ae01a466d8ff719b202040158cd7023213ec219828119c206146658cd319c6) (q (ReplayFast.packedGroup 6 0x228a47cd2ad123522ce7aa88b300c2017c2b1813102e207dc47c91850f7923e620483e2916705d41ce845526ee22cc1f1869106523afc46348b387c60ca446048818796029c32382ee816702cc03647d384ba35e4730854b1ccd15263e9817487a7158c49b88b307c6018402f8171026222040ff8549129e156c1e985e68a93017c030817111f2008c44f845511520f4c4a191430a9208fc6b348b3926e034c062821302ea05840b581f71166253c44f80550b12162c3788d97225a24f413589a70c16247c4d648b39292156c42c880d0b363ec449e417582ea034c062806100be158c59881770262084a0bac3e324a23e3405d806300c205d41c483cf116607dc4ca9029129122ce030805f250a150c0bb4175916602ec49a806100be05d409092511f1a1a6c9058e4a916702ec9288f8d126a1a6c2ab86b110b2203445981f70b4122ce9288f8d017624d434d85570d6221443c99285024248fc72545ff8bfe38fa409c69b0a612016031805f190d17fe2ed8e4887c717fc1f1898f12f61a643598859101a156c2cc45ff913e0f8e4bb88b307c611544c243e38bfe26242d285c10b120f8c4c7912d0c96241473183dd10262074402879b262a4064498919f12a917fe4bb83e326ee263a1f1c97718f226242ff8609130a22cc64b898d12f6398c1f14c9780ca018c63dc5b50caa3bd22ffcc7913121aa4032806300c2017c2ff8fb30c02192c4c285a312f61a6463d8f250a620a044594c798d2e4092634c6b32442215a632c281192d2e2e1078b8a989f0a9c1de4c2f80a24b42613c641053e27941dd86890daa1b6c4644c098d223afa5b2c5351e312d7e89991b9235511e61e083eb134211e25acc6990d3624da5a8c59122dd2cf6993836e950f1a5c34d8a868bf71a24342868b0c024c042fd4b3180be319257ec6330c720c4c8ca4781a4121e024fdc65511711be635386f88e4f4c5c41c8664822304442a0872680ef01dc67c49c782fa45aa08ec0851d0901de67f81ab034a33c2022c045138e01dc06590c900be011410f89c7023a01dc06180c923f61ab44fd85f504a250cc227906495a3165437749fb808a271c03b80c923f6087c08e944313f52b3e0e781db1c192a3603d808119f907662bb85111d55060e0c181d91f8129d61e183b687c71a641f14a1d8d1a282e29e853b006527ee10f8d0704a1276653283271539271e022821f08aa09424d5c04504a1260e36986cf07ee4a6c9a086e892ff02e428988c892f3012c128496f87da4b7403549638c8216f414e863492bf0f0c14f904083b307641df495b8a26257a475c08305ca23aa497c08712f124561f588ed87820eda02dc8ed1c31016602c805b1b01047608e807691db165c77f48db9dba245473d406b807203a403548cf80fe0bcc3e448b18de60fac01548ab853e11c243fc9ab035921ee4d98c690a8921ce59f8ba317ee2aac11f927524a921b611f837a90d70a7411847d986c21812247c48f0fb20f2c50f8a4d08d228123ecc3c7079628cc50f8a430da2115451c85590fa2202441d85990b1223f43ec928c8fa31a4c415448f87960f0c50f8a43149e1a7451783430d2621a4090848f149614bc2c588db149a115451c85591cd9123e5278fb10aae158c51c848f0fa21d62434cd31145d219e0738ff090cb0f44886935290971a447b3484983de0672420c3d11f561eea41ac3d1065245fa419c68f1d91200e2c4931e9003195489b40198032495a3f3c6091ffd1f76172808b22a11f6e28984ce8fb30ca450247d38d5e0e720ebc1a903ad1f3607190de8f770f441d247b583fe21e23d8c34d08911ebe24a85d286030c0417e8e5a822f045ca1b413f8b1604fa37fc12b026600ca24ec5b50939120624086fe8e6b073439a47ad898a4ef23c6c3c326d11d361408c988e6f00b43a6471f81b21cda0ebc1d70e3d1e2e27d925a8bf317e4a18477f8202441a3bec5b51951172e11285ca8ef303ac6ff476f81c63e8a299c50712fd0fb60d28532837b0e541f640ab837a02aa3b6c07b19e906860f581a08ed703d49d142cf84420b3a3b4c3f926791d9e1e292968e9b006c7b5473f8262359239ec69326511cde1f892f68e5f0f047ca472d8696498a395c68f0d262d6a2bdc49121a106162bd81848e4f013c7d6472383aa491a33fc2b72495194e026843709d6118a2f6c3130c5e20b22ebc31504ed13fe0ff8cfa86f32d441bc8ad716c90de627f86530a422cf45a8867f0bda2cc42b28c4b06f237ec2eb8b5889ff13fc22d8b5f0d2219fc2f68b311056202441d85a11e2a07dc9db8ad08dff1bdc15044ff943a17b459881ff09fd1be62b28ace8cff19fc5a846f78c8e269a33fc559167a194e2f68b3125fe2d7c53a86318d2238b2316c17b22dd17ce415880924461eec2cc45ed8bda39a45b245ef8d161a0c96085791b3117b656b8b5086df1bcc1b745e7a03e385a2f2c6a51d5e3ecc7ff83170fb9178e85e84ae8baf4ccc50e45a98a6a471a2cfc26d0461163e4ad90f10a89161e0be89028a63472c359451d82424c8a27fca75065241e2273c53500a642d21a2c68b06920d2c0cc92e084870904497412384f6085c02d82bb007e01ec3b385a90e361d8437d909104860d140918f648987164c2c1857f03da1a0c37744bd8b0615fc89486830d0e4b0479386ef234e18ea255c5910cb2) (ReplayFast.packedGroup 6 0x5c50e4a0b802e282a23cc01708f11bfe00b86fe8f63005c3d84345802e0d121b7c01706dd06ce00b81b28cfb005c33e49ef802e46ca009c01700250dce00b837280d3005c03449df802e4ee24edc0172565270e00b93b4936b005c71849ad802e4eca2d8c0170b61028e00b80a29347005c9af499f802e4bca129c01704a5264e00b89929337005c9a24999802e4c9a4cac0171f71263e00b93348ecf005c3b3498d802e310a4c4c017229d261600b923092f7005c7964977802e41924acc0171c35255600b8b92929f005c6334449802e112246ac01711a9252600b906e9287005c8f2493d802e470249bc01723a524d600b8f5a9263005c87a40df802e037a019c0170065249e00b8f16923f05ec43f491b904e2082488cfa525f6488a482c1ff1dc123e6194866c90371d647c89101247e08cc0908881233a0c6c40d48d18482446c4688f0891c7035c46445e78b16179a468d29d16ed233697a8aa4918f2b5c5f648bb9ec21812456c6471ee921be325858911f91c161e8869b06863ed4437870526720484454c17b064e07dc0ef8af291472bcc1e88e011549227e158936306221ba2409c5b52625201606c80c7066e06f23bec63f271d1bd61e88f3a8ccf0f448e645e18c7e20022eec3d1217115365fc865517ed14f62348aaa8973191c05382ec88cb0ca45554439a6fe1df47a1849c884b1a0c75581d92215107e32c912c87b316d432a863a86d71aa432a92c7100109461e18c2684970a7c90180b882eb49648214137802e282c4e18032823f0f148bc41138d1a035e00b909e81ab195409b40d38c822482062c3f90cb61ba205dc285023d019632a88fc80c7132431f89bd0b063cd429e819880c30fbc25c405f8c821b5202ac29b014e10e400b83c50ece00cc1d98112804b16d432a86350d9e23f2011c0fd1c51005e0ba80170dea009401180550ace1b1a012c023004a005c44f824b00ca018405d8e4b2136266c11f8d731c7e15444ca402580aa005c12580251b42008c06a909a804b005c0ba86670047005c1cd8174804316ac2ee4017802e234401080230636005c0ba806100be228c012817700aa105421283d90dd222a43258812804b005c010802302ea018402f8395084222a40b8869b068204847da4023802e234401185632135008e0ba83d900aa2d640118025114622a445d81210682156c927402382ea2cc423288a311760484456855b06d500862b1909b002f005c7c680171332005c0ba80bb00420f6449a4021802e252442887930176156c725929911c605d41e386f30176005c803823f231a266a00bc17501ae034c031806100be005c0118021018a0154128880527b20c6c2b186f31c8205dc5988415083e49f409086eb0dd21654325854d0a6a178206ac05f118e32aa062c02101aa48b40ba402582ea1bcc06b80d300c2017c012402180aa03140ba80d701a6018402f85630de611542288611004200960b88fb10826485a010c02501ae325c26881750de60e5402a80d3004204840b081310a8223342ca93bb07820fac21686e90636192c2f0c5e1067e3d944938b190a6123360ba802100464b047b783530bc103162b180d7018a019402f8eb3095d231e0318e4304fa39d2125c24b0de605d245bcc95191609ec651424b802e008c45b824a9183190431a48b782ea0f1c00b80232499035606a80c500c6017c00b8023066e092c64347758c7a1b523a6c27d1af115261e2927a87c715a426743d38c8a3cda1b3c6411e6d05d60ba836707320f8c1e9854911a223041ef88c68a93008c00b817506ce0f4c12883e307320354062806300be0cec3088c8e87a711541e943e387a60d9c35683e30c1240b21f1c17506ce15241cc83e30e9a277c46083290e0a1a644da474d87c61d34194874d02ea0d9c2a4839907c61dd4493823f080a1ee43e9c8150f264e9c1ee477587c61d342a4937b15f224423a6c17506ce0e644688c97119a46a434c88ba8a930d9c3568175073201940318061079e4e7c34486050c96152446888bb0d3231a22a4c3e30652018c1b386ad00ca01841e7939f0d121814325817507321d34493854912211d3603183670d5a019403083cf273e1a24302864b02ea0f4c96586090732325c3a689ef26f6276a3a6c6651076205475a89df136a152634c853087a705d41b3839901760f8c03280631f1a22dc72583d3047e266c2a486ad0b5a1814194864b160614c22a4c17506ce0e647c680bb116e392c1e98615017608fc4cd823b11c6191411983e300c6018402f874d26ea3ffc3448681133e0e4c34b927e87a705d41b38e4b07323e3405d88b707a615244cf912b10a21e4c80c919f12b1152605d86ad205a4dec4cd43d387c605d41b38e4b07323e3405d88b70c2a0ca435683d306ae1e6c42d8b030d650f4e0318061067e19dc71d436787a602ec2a489a3116e24d406a80c500c6017c3ba83670676323a1b3c0bb126a392c1a088b7002e008c1198251220237d43c8899f0f3a1a7c12e8367079e4b6c7cc47759c9602ec45b83e3002e008c4ca87d3046609448808df50f2e267c3ba83291e0d1f4e0ba86c1017622dc1f180d5018a0194031806106760ca447c823f133637d43e9899e91f3018c0308d711dc60d8c70e48b38ab6179a1e9c4551166017c030856302e204841e988f90d220f8c8c38329255a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ec45f848a98d222184805883507a21eec7d3817d154520d658b846914f914f65158a37142a288441a89fc88cb2e843188a8a875f249c2a2409180160ce4348809108ca28e2048c33900160ebc348902510561a5440481ff21720f3c0489222875f28d42ad8691075e28e2034c5650aae01a449d853c88cb119494945bb8caa16ea451c45d006516ee2dd8f7126fd216e36886e8903b22c41f593c5103a47dc006c18b1335002e005800d0de6120442d486d8d56260a42dc00b001a0f2437986d510b61924958820d160622c242dc00d00160f2437986d5103a216c09881c890b70834005481d87d60b7c16b88b1036a4f0a295cfb10a8a14e4772405593660152006c00b001a0d4e098835280ab015437544f587de02344cc435387921bcc36a83c909ea45ea006c00b001a0f2437986d50c9204c41e486f30daa08340e483530d02431c0268653240a468c064802b05521b8431d4353879208340e186f306a614d429c852a86a70f2410681c924561bcc36a90c71df6013406b91a30d1a00ac1f78352801b04c4006452ba48626cc37541118dd62574374400d80160f2437986d5001a08340ef81c9014a0b7c3298463085a00bc37180559316490a006c00b07921bcc36a820d0392029416f8463085a0fbc707400b801a1bc40058481134e0f1408886490aca494c6cb8055084a431c773861307b246941b541118016003437884810d460f142b28d9700aa1be492981310d1614e429b90c7236a1fec26a814908c620749978e03009a0ecc9e04055a3ce448a006c00b10b601541e282a10e0a04c40068bc5177621545de86990b161ac4295885103ee1fdc5a0400d80aa002c1e2885b05421c140888691001a2bdc3ac86cd1f221e244688b3e801b003449d411197ea2fa45ac855b02f64744088485b80aa002c1e2813110b6155c8b28fb10a6e3b9c231817b009a2d647f581c903ee00345f783d717e5216e005813100d21a4449d8bef1a4e3f3c0fb858b24522fca034cbf514362fa202ac00b078a04c402a8855178a2eec34c86b110a21fdc03480a71b3e071c9858bbc80d3228c7c38bbc80ab002c1e28131245621b403380a71b3e46740e3820b02f6063c5ac885b0aae459422e806900aa4dbc17583f90675216e8ce81f710b62fcc5f7858b2699216e35b885b0f8222a440f8233195122a659a92fd166d21b600583c5026248ac451886d0aae4594341868b0a7214dc8638463103a27bc026817b1fd608a45ac88a917ca2fcc5f7813f17f122a67b388c690db21b434888a917e64c345f748a9a67621b2451c19322462d441288d6a90db23345fa47058992448a333d101247e08cc1bdc1211951002e00586f10df2494c09885370e0a199c5cc8bbf164e29641bd46678cce228c43684691515228e5d088a316e9199e5918b39162e2b2434886668e0b1bc41e58f390e0a26cc40e48738c9626fa436c37b10da090452d47058d461bc47cc8b9304d5002e00589a5133a48f448683cb27062392005cfeb0016162419c87050a5a14d44d9887317e63cc43ac84b1102e49a42e38f6717ee309c5fc8641100121ce29a81310a7214dc49d800d0796217c40ecc2f08c51c162c485e1a2ca0f7e2ab8fce870f13242f04339954e2fd2005c3df0d5620744548705026245947d885390016217c439800d9d864e0c2ad8aee801714dc29c868b0262431c23189ef009a3b9436883cb0dce1bac7c5800b06320e1c4c683390cba1964307800d15e91c161ef86ab1152207409891651f6214e429b8c43026222a47f584630e0a013477286d107961b9c032893b15ea192c9718bc491532fd4454855b17d122a609888a8954f2b5c5f4481d87be1aac2ab813111522a9c40e85350a72310e42f893b196e2cfa40ec3df0d56155c09888a9154e117422589770d1a168c62181310896155c8ce8cab03ee055c1c683cf0b86207440c87c110ae101c35b8bc4954f155c29f8aa6996f309c20b4aa7954e3fac65b857f096224ec1c88be4996f04c43828cb712763d9c5fc4cb787961aac32085b510021a34329834d1dc922a65d08bf5177e2ce435b885110ae216c3d187070f8222a41e792790ddd32a68ce913111011c1649d8c0917ed0f7e09883df0d0614d429c8ca90a6e013423184f10c2e1c12654cc991dca081465449498caa3ca242fc3cb014e3b92382c39d1db10f7e1ef91650aae1c1442f8cb70d5204c48ce820b040a331444084b923b6252432e86ee998b08cc7b4485f8e0a0f7c66281310d52383c86384630036185c42f4cc58d52383c8b28557195632de3828aa7927621ce5d18b3f184e0dea1efc70510e60f7c59d937b154d309e6138b3e995745940b581310796467439f804d08c512e61e584b890bf383c0d18353006601340238d2b195e310c159885e99531b44135470597422fd45df8b750e0a2ce264cce2b04d6002c3754c97a11a0b9a641c55b17d52d665ac8bf498cf4efc1b04af58d223d9c57a47d98d0e1a2c3ec4c438a8a1a342ab85a30b86207440c879b10ae1adc5d18b3f2032309e1208af6972707b464148a99a36101c454840496b32fa497e8bf08a7b14f459f4b3d87d61bcc96092f10dd12cc66ca819b06a24b0a581c6f3000e03cc48a83370d0a031257cc0f3015d044694f8b74802f005c088492f802e24ba08ec01702392bce00b8b3c943b) (ReplayFast.packedGroup 6 0x2c6658c90249c330de49c98a729c2f1a3c8c34e0d8aae24ea705c55d1d8537fe10482111bfd098e1e1829f04c5358e14e896321d2195c26747218e4201341144ce599ca34ea691c59301bd33f669d86af1b9d276625889d890d733f44354d19a41209a464b49d98c96272a3bec29b1a450d5e1ab8d62887334644ec40258b6a1df401242a99c161a32012c5b5004a1a32151c0870106030c06793c0845f1a1c32a8439004a185c6be82a908fe3bd415186cf1e8608ba705c231124d009601281d907b1380632a84709bff4ebc6f74df78a1a142c3764ca1940a2ab40498a6499272134649827b194115d62da85749a330ca468c4df59802306425b8c209bdf196c32c80de868f0d1c9cd433d80960cf223fc6a90caa0194374847f217d227e900889e9bd31bcc1f8933e9a330c945764a818d322a0241fc68f107d11fe32a85b508fd342e6528616952308f468c447f88fe144424e8ef488fb11f4685491b914e246c98b4a8f95224e4c547446b865211aa420c1ff10813786582809317f9373e22a86149b6329340ff8bdc90073ec48b785571005295e1938a569b570c942984da181b606626c5c58b1e61362638f91dc9a6b3b9469a8b429b03193490c4b0ba6561d622f1cb0b0bc5359e70886609a834e1426892bd01b6465c2c04623896e188a568cd411841095679482550dd10aa61548f8b01b2037432d8ad08c4f189c6b344c38b26456225ec4c3097935ce34c8697181935a633a8d189acf430c3744d35809a34d26b2cbf917ca12dc5f94d61876e07b41de4d5fa32242cc319427981ba09e2277c4ef0c9107960f2858e9a832ecc1468b0e9a6b3b9405680c71f8114ee0c9853b099a1612691d3ad05cd346634890529a1711fc2da8d3486ff0b94177864106fd341e18489b099ff024c16241d79d8a37847518eeb1abe075c6a04cfd9c0a0dc42384ca59ec217a44e5463781fa4be2189c3130551035e31a86370112035a646d027237e10b2632cc65194a323413f8e3898cb399c6328e248573387c68682b91cb533ee16392a699f300e401b800099eb43ac859912c99e70c3433044418882198a02ac53900a933c629a8d8899d746c433e89b499571a5c34c8bce975b310c81245c3a476170c22a8f0d12752ea604380832439213e2ab8f9c8417082c9f347898f12213a50ec5ad14392e965d28ba9175a32ac91a4ce58d5e1852671d43719c337dc3754cdf8a6a46048b74cdd847e4402572c32515c9336e12e8b2e94b329649eb823d158d336604f80de99a3249c14d8d828cf34f4c33c44f587d613d2475c08711d52e2e1e38b8a8cff038c33f4a8d8a223342125c3c304951cde017873686fb01f4546411786fa045a66bc3b32729098e131863499ab015c7f240a38186028a1a2c34d0689277e04189de8ed303643b445e58c0e17921c0c69107010d9618d836499a703b48394cd188864e22667d2c927c926b69e989ac8e43190439047018d261c024e1c7b31385264e4d0899280431a740104a2b8d061f6250dca1b09a2036c8cb8a2a999b19745794ccb8a821a3249bc3fb07f224da2e1c68f0eb2409440b86750d321a6c2e18b7e99930fac0484cc78262077a50ec6a9143917f635485fc867b0b6c19e4a818d362a022fec65f0bf9331634c869b16fd04360bc810d02ed23462b188d10a8907c60f981f10dd52e3e34d8697171d32de80c910116d132ae5d6858b1751310e34b8c428cf30f144ac867898871a6434d8b80984f0f2c89f4a8b95160b9a5fbc0f105d52fd625b84dc97e3286c7d84b3183de2cc25dfc23b200d2e8695d8aa697334f7487686e696eb11c48748659099d2bd69048af496b31aac1ca838a809f012c02781c8967326340e44b038b5a3ecc21a92a8954f113c5534a0b941615fa57ac27306120b9a553c5ad08c22672552c2a10425125e22d852082bb48240ae4045892e01147d94a8ba1760baa53ec4610b61093e223897a803f00c400f824e946f0f249584a2ba2de144450d4a21845e18da50dc5352709279e1e481c893b748e453749bf809a07224d2c5350d190dd60b8837502f1267649389b4871f05ac0ab838e930725e42a2844b0dfd25e622e89268b6f16e434385b70dfe15124aec2e712f20baa4a7c0510a8924360fa80de91cb237c28c8d7480c30e5403048d1888e1bfa2a4c3f70a91233628c89da918f197c32e80de88cb0fbc23248bb828600ca458c9770d1920d61e193508f3b0c6c8e447898f3a3e7a2f3c0a70389143e32b89e70a1e44da2bac8bb226d153690082ae86af3b7c1c943398d22487a0d7c55b0bcd01a60d78574801701a4734806906721a4442288190d9a1e6c3c488612016002c41a8a390a9a2ddc59f834127be0d5a2a6cb3f134a1aac1f78d75072a11e42328ba3078e2bdc61381392336153241ac3390a7b1a444228819204a19d42e144658d560e541b74091a6ca1ba2034c53d00d202446cb86130de21be423288b10d2220d436688450f361c1c4638a6b2236296c06a8f671551231e19492ed1f4d22c659c8aa50d260ca498c8fa691530ca4550446588ca14f65df8a9508d22c9a232c00b00d202446cb86130de21be4351853d08ca22c434888a90a6a48bc7d8812b02664854707894f27761bfc231822d09d2194c36a83cd05ca0c6c94948b196722dd455281ff06522104750817d0242)) (q (ReplayFast.packedGroup 6 0x66a1fecad7006a14f402c84f5147e0ff40ff8ee1156116a66b9902489eb2b5c5e644258d0e1092208c25d16b90ff634782e8804b1aa401243458b720d1218bc68715190c0e9158b38808b129c022427587de2d6209bc895026d08be1a587b0811b03cc4ef405987fa0184379803507fa0f24046827507d608bc8ec86af00b213d420883310dca1b841f983c9112a004c66686111db108be13a8059011a0ff41e49245045e197418b8998845f00d435780590c22273c117827500b200d41fe808d07d616a41f983028b531b941f88b1f0cc20e2e289898a80b30ff41e4808d04ea0fac02c838b23b21bcc27acf3705be05b40e2438b806a0ff4046827507d601641f983c90de60c0c1c5422f9d5a08ba181c413146e331c0529243199e00bc2b1846282db0724087924280b309d41f583f3011a00d41fe83c90de61abc58f8737029205b419891d900b223f42c8900d133101668ec84110566068c30885d7051201647048e471cf63b746c7899b1e6a0c0c0e784f9059a0b7c74f8d2b00fe00fc072905c82db0ff413a83eb07e202341e486f3248a05b435488fd0b2226645c5809f13660dfa0b6c03507fa0f2404686af248a09d41f58b1f079e18442eb8c430a6a0c5c4cc8b5102f605b4359885110ae1e8c3838a8f1a3638620b6cead191e05b48b24317813e28da13ac3fd011a1bcc0de8f3705be28da0c3c2cd1c3504be3208e1a811b00d41fe8317006a0ff4046864b0d5e195432d8275025e2a1c634412f8c22061c208812e84eb196c37981bd066e03cc51b408d806a0ff40468316845f2a1c812408d8d5e00d41fe808d09ea16a437183eb07e61bcc2ca8511175a08bc13a45a99ede1a54812412f8bae18440978fc31d5913d637981bd0dda41548358594811b00d41fe808d062f192470d42759002189c1ec412f8c2209d2046c03507fa16a41f583c9041a02343718316811b0fac04683f107921bcc0328f6f1352175c34186850d0215fc79a8629099608c427a8137013a04bc59c45a987fa1bcc0de86f30dd21a04376820d02620f244f381c3000e061431d43178b520c5a1fec8bf1aea192c1fe83c7107e0c6c9228464917f22fc5409024917f22fc9bd88bf12f6212c1bc497b963e0ff245fc035198a4092319c29f0f1a243a1fec3fd0c6635d22a6c6630e0e462a1fec54d07fa4dec9c1923b14a90ff61fe897b047a22fa4c2c55b159525ee91d8a6691d72b5c52e48bf8d1e2b14439d0230ff11f661a0834314f11536347854d1aea19de32592228c67192c34792228b63237c6ba86ab0782250466b90ca8a9b00d434790250d362de45428a2715b64d64192849e8a3705ac7d84421817225fc267400d853e092c9e188350a2600321fecd6920490cce33b883b0f264aaa162c32505890c5e707859f08c509d62eb93d8830f08340c38ead191e010c0b189e6837b083401541879c0a09d44e785d7003a00b401586cf01ad01569df896a806b170c02a85ad062e00d41518aa7068a0a142278461136a19143f383fd030e24ec13686ad0d1e382c9399025108a1b3433a8699104a1eac30f851b0c96438c81e87d9079e0cca0c3c5ad089e11840c381bc87fb16b4230844f07fa358c55343178b8601542d684550a9a24ec2108317068a00d419a868f154e1d648128f910d32382c28d88eb227622fa210c5c3278e0fdc02a85ad069210842a684550d5a1a3c553834504da0a141c992730542409476f88450cea4a7c412861f0da221ca2a6c4551a764ebc32a8aa7194a40f2210d22f0a6a1cb455343fda45e14d44da438f878a4a6a0c4c32914ad04b64c28a0a80ab11542a680350b861abc672852100aa0f2c91e8461089e25dc355899d07a60f2c32286150c664dd495d86870b6225ec09681890d56473c1c783fd0dba1b6c9f3842101bd0156672854d0542170c35586af0c2a24ec2ab899d2516118409891650d0e174c36786d300aa45da4cec44f08c248bc4bb87370b6226923c0cf79125d18ce68c8af48b3f04bc4df454d806a1a3c36690250f821a6434b8cab14822414559451b8aba2e7a213c6ab07860fdc3c0929a83b318cc0ec86ee884b10943194423909a324c644403588aa00d2210cfc72516146a206cbf11f6210dc50d40358b86018401a43e7803604d477241838792104421091f7039204b40c141bd868a2a9a01ac0351a16170c1f381bd0662451432283c705da021c2d686ad08c2113c0c389771c2610320dec3e70b5a00d468585c3037a49c41a2920f154d0f9e01a8d0b0b861bcc1f786ab1aea0c349b2438b841a10c21c4cf710c09061e14d899c806b170c01a83ef1aea108c21381871ffe17ac1c48eb902ae052c2a243458696167a18bc6ad13ea0ab4794854d01ba1f620dec6ad06920f9c4a090cb13ea2d7c9cf40359a16170c35781bd07920c5c32282e71c420e5430a8e1326ea4aec8f78034862f06f41e48d0b0b860a8437983ef0d5635d404886d504aa033c18b844f08c225dc23085c9055106f62118d0b0b8606f437983ef0d5635d446f88e50122109c18b8f57071611841a24423872a170a206c40d08460e2a685ccfd0b8634ec35784550b5e113c9d784611a16267432a903c9c4b0fbc355836e9c4319141e48f37279e113c2308c2705360b9c2068992984f25644bd89270066150c6134e1d832633c270dc6f31e69) (q (ReplayFast.packedGroup 6 0xa7c131806f0e41097e37883d281a32cd412f8bbb01a22dcc355861f173e0e5423c461f84be2eec0688b73072a2a8412f8bbb01a22dcc6ba864b132e286c577813fa27629043cb40d1827e0344577413f84be2eec379813f24922fa2300c4c70c6503460688beb0bc22a822f5c233214600d22f0c32504ba408494c425f9542097c5f680d117d615d632686931705097e09f8be901a22fac12f857517de1a5c359885110ae1e4c38392c515de185469d8233201240645b989e7173d15d64548aa104be1a4c2ba821f15dd15d60688beb0de215d45cf88650df22dca2bac13f17d218f4490425f827e2fa431e80d117d6192c238828504be2bbc1938c7917de1bc46c883cf080a1ee436a87a30756438c5cf425f827e2fa44558b9f027e2fa4238828501a22fac550825f079e36445f78615225634ec42882331b59097e3d090e2827f170400540d180160344325813f166a097c550860717de0ccc57785e1107620f441388530d6619d432a8bed0c3e0a142ba8b9f07864a6a2bac25f0c0e2fbc068864b15422cd41998aef0c8a15d442690188bc30344325866501a2192c59a825f1542181c5f7833315de0ca49168bba8aeb1e5c383866506523dd45dd43339b560ccc972425f966a04fc35685ad01a2197432a825f0aea0d241fb8361227218044fa90f325360e3c3688d95212d15d657780d10caa2fb45cf8aa107bb0c9415e425f827e265c5d0413f827e2bbc5508b73166a04163498104827f2dcc09f860717de1fe4428879304be08cc8808b3484bf04fc3038a5917dd04fe5b985ad01a24dd495d8233166a40245f786a525722c0a068c0d117de2cd412f8aef027e4e0c5f4413f966a097c577813f0c7a11c414283dd0d5a15d4550825704760c947e882830ee61e121eecb3504be2bbc5b983dd10a21e4c94c8aa087bb03445f787f916e5097e09f83dd0d52097a1eec13f0016258c4cb8aa6863308fc7e887851f22205c955867b07b9097e32093991c0a15d209fcaa1027e2eec6ba813f1776097c00586a90de63be47b786e90a2a0fac633425f96e604fc5dd8b3504ae002c35486f311721ba45f783cf0f121fe209fc329001622e45f785c3027e2bbc12f8bef132e116c54382470069097e59a86a9001622e45f7869306321bbc1e7929304be297c51a4319966a1a4c2c492930bc228d218ac68d05362a1a09fc00b0b5a1aa45f68b3505660af45cf83491e4e04fc34689f50e5228aa15ec23b057a426489d413fa5360fdc42d40d19172002a012c0250a6e14d434386830de2079c9978fbd0df20ffc18a8318804b159478087b701a20092091ca61153500962b281f70baa14d434586870de2079c6cb9251265e3ef40b383cf07f2002c5fb902f004a192c32e85eb132a19544c68b6515d2454c7bd8c6b050a2a94091813f0ab2312c7fa8379047e2ad2625cffd179904fe348869316aa0de45a2813f1699048e5528ebb1a723a2c625812295d3002c1268aa512f6101c91087bc954b4df4728402583ce4cbc77a912d1c0a3f247bc82e5004a2a9254dca9b064a2ba23dbc0d10aca02f629b86830d0e4bfc30392a90a721a2c36186cf017a1eda133c6070e11034606880cd0a6a1a0c37882671eae48f41e286f904d503de07b8f469927092412380328f93017404084fb0f91323e17a827b2529048e10b812304f64e924bdc97b27ae2cb411d8ae886b70dc41ad4c899f62151429c8d34933b4f2c4ce4c8385420ab2636c24d068930ce60d8b8d04ba2af2006c3c30de60fac0068632937f1a4c4df83d6861f30cc1878c2898cf319c7b8435d8d260d72635d0c723692e6606480c707fd2d662f490b2909b08cc52c45019fd21f142a8850127b61dea3a6c74d109a2d6413d8c930a9631b25accc890a9631aa426c84d050209fc6b741e783ce07a47cc443f887e2e623a6cb590a9635c43a68c7098d3470c185903098870b7419a4bf78d4a17a49968360975b152c63a4a5d95ca29741938a9695cb0ca4572435b9b220d6c8964b7981ba41825afce051aae0b92267c96b099d2d761858d9096b3324c7194b398bae273c6c846e7a1d642cc3734af5869a3e3a394c5190e512b6e73885011cf11b1630386c494c30ca41938a60959b0a6c1a24ac585da008c1774a8f9ace44b2546c5891f9d2a2e550858b15451bfe22786fe950f11844934a8197ee2a2a2b7c58b0add15de2bb8594899313249dd4a798b56486252cc45b0069295e34c8b4c94831c1c972421fa41a4b920aec21f02b928fe3498a70944f0f0c94f4807900e166a50dc3c71c49276e4ed9239047a2b32505c8e50b2a237a26ac34913ce0f0c26a83f7012100869c988390041279e1a483f722bd277e47b8378937f069481d427586961aac7df8274936b192c971472d8a6a1cb422e899d869233aa4bdc5c114b122ee14e813685d7021c04182ea871b1ab44bb91cf071a09b445d48fd8aba320a451c29b26dd0f9e05283e687130214043808326e20bb2105c13104150c6606e831907111cb629a87ad0e5a228a094c01b032204a48bb48cd8f261e8c28e48bf831e0ef209bc9a9026d13062c884c0907f40147e04113924e044a3d8c6f307920fac3fd84d52582233437447378a2a145c376400d801a257a357c0311d3519266f788348a3b406c28e8d1a8c4f093402c45b98d22090479044f5805e) (ReplayFast.packedGroup 6 0x37b41c281011cbe03d468680fb19221c3c38d8365087a0544388805701fe37b4070810d0922396c467867f15b6068c0d38d1d1b75124608b8e7d0c5e3d3221ec1511ec210f4387871b0e1a1ddc08b8e7d01f6324407f8ded01ea34340808e5f018e147c7a6895b0c32396c179867f056e068c0d382931b760e7c086819886cb39cc1b28e71092239cc1b284931ce10d960a88e770e1a1f1408b8e7d01f6324402b80f51a1a01ec07f8ded0202397c27d855519a6151c1b2449382a2045c73e80fb1922040472f849302823dfa249ce77022e39f48598b5901a217dc364855b1555054608b8e7d01f6324407f8ded01ea34340808e5f01c2155c1c2831d1a9a05442bc8e730a06124c73c457981c2040472f80f51a1a03fc6f680fb1922045c73e8557070a0c746a692d902a1140e07f8ded022e39f41c280e10202397c07a8d0d01f632442ab831d1a9a1c4c3af870d00ae031c05f82f705e639bc72d85030406068c0d38dbb021e47a2281c1010642397a18ec7130ebe1c3c38d870d00ae30e40d587631b66080c33f8e1f05660c7472d85ed1f9e02fc739438583a607441b2ce7903f31b9473741519ce21c4c3af81171cfa03ec648805701fe37b407a8d0d0202397c070815109f62b6c73986e5030a39bc6dd840322250546386807b19a639bc3728e790a0205446bd41798766396a08bc1011cbe0be407d8c9100ae03d4686803700f603fc6f680e1209239c428183651cee1234689870d0e1e1c54669880f0e361e3c73781cd039e36ec6bd81171c3e424415d81f9190e0cb208bc0fb01fe05e408a80fb01fe031c0618d2d022e0e144f7843b044a005a1b2d0491ce2140c0808e5f05f2192c07d8c9100ae03d4686803700f603fc6f680e109420d94392871b0af2335400fc0531efe173c420801f056636cc2a18d4c8af301ec6488037190e33521b2c0ff1bda03d468681011cbe03ec06380c903a607440e681cf1cf239bc6dd8d7b266e06148d58579070a43bc0a883f7226607249f386d3232a172c51083651106321c531484188c6150c26c8d9d1a99200e34888608f1b1bc4351912d21f21ba2382c6f10901179e0e382851f090e9e80d879120160d0c1e584b911020a1418d83a71d3a05ec0fb85e68d4f1c1415046678d4e2f9a30dc64107960bbc83180a51175113635286c286f716ac6c041ad8b862f845cb83d1176d06a642d8bdf06f6293c0ff81a918362d8c34983d7182506a65b1844d10b62f7c1bd8a4f03522ed430d86670aae3ec40909277035a05ec1288cf08ccf2d8c349837b149e216c6fd8bde8c37216c5ef844d03522ed45b1869306f6293c85c83cf0c36155c6fd461b8a6a112c4a789c2889b2b04588837b149e216c5ef844d03fe40d2226cb630d260ba2206c691230d0dee5b1837b132d0e86258839086f70e8460181a9176a0dec4fa8c23256e387460d43a183522ed41bd82a113ea216c5ef89ed16c620ac366844d0f721e6c3338b9486f72d8c349885b17be06a45da84c723122c420d4c85b17be2d8c454837b03522e541e883cb0d2621847fe86cd201607dc3c6437b90b62f7c0d48b9507a22d8c52781ff1082101c0bd817d0f721efc60d8793101a406c090880283532d8c1bd81a90742216c5ef8a4f0d260e7c0ff89bf1a4e306c2ab840c87432d8c22d899686f722a45b183430d26216c5ef83a1113a1b347b282330f820dea1d0c85b17be22a41e58b630d261b343cd87ab074226347fe43a18352308c6018b6310b62f7c349882b10761b343e086ab0fba0e8430d47dd879e1bac37485890c963e9420186688c372d8c1a18f650242462c3f088a90d9e38ac0ef808b02f613748b5861b050a29021d0c1f71dc22b020d4c3a103520f3c5b18693113a1b3411987ab2502297a1d0ca4f03520f3c5b1869310b642e45ef41a996c61a4c42d8bdf13ae293c0d4828521720e843ee49d793ae1aac377858911522d8c1a18693073e3d940908fcf1f4a155c0fb929103bd275e325854d16c506a65b18343149e29844eb817b02fa306c8c58f650fc206a429a858513d212c426f8c0294c32d8c34990cc94bf22a41e5864116c61a4c42d8bdf05ce0c6c79d4a4191520f2c5b18693113a20ac119883b24220b9a3eec85b17be22a45b18693149e2274431929304661d5418d87dc937f216c5ef81ff16c61a4c7c988611f2e26fc60948a9962222a45b144c98a6a13224c6c1f70a391e363cd851c8497092c3c68d1090b71bcc42d924910b62c7c4c6473d8a5e1cf24c6cc1f16c6308c8c58819131928d62ab8cce93eb1a4c5b142c5a53208ec3cb87870589216e5888b630d26216c5ca87591f224a64560498d9d6a2b02486c6451c3521e62c5886310f21ff40fb8b409153243444e485b96c61a4c3ca898d162222a45da8b630686216a4cbcc1f08d22b024cac23b1fa126364f683951435243611d8ac091531aac454467b8d26486433d8f649153250490491b890b74aac560485389c6148240bce8b1d7609fc65e474d8e9a31923fcc50b121915be297856e8f6f01fc87f47a1849a01641e08dae8f0b1e149ae478987820d246a284648f0b19949ad925f15a51b1682a8e968ccb2afc9ad8b0e8c3f1a3c30f445f8d320342226c3c507ee4a6c22f844d054e0a6c150444d889a1d9a30fc6cd22ae4092131c6a50d8901be32285af098e)))) (q (q (ReplayFast.packedGroup 6 0x39c40d38e73007e35346488039013200540598554802b026401f8d4d192200e40088d7b020e069c7398e71086613ec02e806b1bda02042458e75091a39dc73d81591cfa0ae473c81dd0ef6005439d8743042a1f543e784bb08f6186444186511fe203ac0718e5f1a1a0b2c9664099992200446bd8e7100d637b42a88e790132122c8538e74813339d4738806b1bda069c7398f59016a15a4278878b1a1a02643eb40b5803e04aa059c7cb0f9e3db438b80b323e500466bd8e7509b239c400f80111a1a02d464884a5197239e40ee806b1bda02d464881691cee152c252803f1a9a069c73984fb00ba007c8f98ff31cf644bc72f85251372143473e40b5834e39cc05f810d1ced00466bd8e7509b2069c7398e7109f601ac6f6803f1a9a1dac0da8dbb03aa02d472f8f3f192200e407580111cee02fe2508520802312342a5806d00221c3205ac76b009a13cc88f406b9cea03940e9803f1a9a03fc0608d7b01ea4d2c7f98f6d0eba1c4c05f82f1016a080c2008f3f1922053403540bf81ca03046bd80f5007e353408380bf0916069c73984fd03a602047f88d0901d2397c07c8c9081eb154407a40c1817e122c0d38e7301ca13f40e98f3f192203a40608dbb03d639ec0a08e7720920454738856908663b7c0d081510f92162c800847b0baa185435e84810a410546042801f05e2037c2868e7d060a0bfc0bc8e6e822b41247388f3f018236ec0fb8115034e39cc05f8f3f192203a402b848b01ca13f40e980810e4a1f543c584d90a41045608a81eb010a00fc00f82f101be143473e82f9060a0bfc72f8e6f1cb6445c8f583c9000e0722060cc9101d200fc6a6805701fe069c73980e509fa074c040856b12de0fb43a5874501821d6c17882030802053618f91171cbd02fe0a08e77029a36ec042815103d602fc0ad8c90817f069c73980e509fa00fc6a6801f00ae00e4074806d0e1a1f143e180bf05e2037c28685091cfa39c421985551f6e162c32884be82a3039401f8d4d1af60544648803901d201b4386850101e905460a08e77094207dc0a88d0d09e2057c068414d828239dc07281a71ce600fc6a681090ad61cd41f68c910e923fcc0ad8d7b0ef603d20a0c59701c903fe01f8d4d034606ac076c76b1a1903960d38e731cf2039427d8e710a9e39d2072ce7502ee39f415b8e7701ca050407f40e582ee39f40e68e6f03a2069c7398081007e35340728c91007203a468982cf0e1e1c4c17b83010e361d7c72f814d1a1a0b2c8278e7481cb05dc73e81cd1cde0adc73c81f7007e007c07280ed05260c040b9892e81db39e473a805d0a9e39c2072ce79056e07dc01f80e501da39d46868e5f0106004c0b9c1f302e50a4e0bb8e7d039a39bc0e881a71ce60204392871b101e1d6c0a68d0d1cea31fc73d414d83a200fc6a681ab1cea36cc0a682030566397c200877e82ef073473781d1034e39cc040803f1a9a0c141498d0d007a039473a817701fe0b3e02b82f282ef0adc73b8e79091605dc648848d059d05de1498d0d1cea00fc6a680e5039a39bc18281d11cf2069c73980810a9e39c402e87251cf61c6c7a981771b650a4e73c801f0526122c73a850b21390a4e0e68e6f060a07440d38e73010200fc6a682931922015c01c80e905e73f2c68942939cf2007c73a850b09e2129429141cd9cea03fc73a82b71cee073424680f4839b03a401f8d4d007239e40fa801f1cea142c49e8e5b1a261c3c38d81cd1a1a06ac04a867f0566397c1859126839b1c3c7ea870d0eee1c44074803f1a9a00e402b81f5003e142c49e8e5b079e069c7398083209e1dac49a87f912620acc0d18e7d11060bc472f84ad0f6e0a4c8d6800f039a4312167d0e71ce10ae600f8f4e856f39e400f8e750a1614a473a84a91cf5096e2b484d6834f069c73a41fd9bde238a0d3c01f03fa39ea0bbc2b31c3e0aec72f808b05720c1c00f833682a300fc6a681ab007a35ec083873302a1057e6bd803f209205cc738847326a905460a8803f1a9a007c38e8d9d09b212942bd8cb926ad054601f8d4d020e06ac01e873926950536076907e8297126c73d40ff9e7e3242055c51901bd00463e28fe908ea004409d403f9cea00fc00f80ab0a0e149a055c0ff094a324401f801f0af639c42a18e771ce602ac73c812b8a16149a055c5470b2e045c6f680ab1a1903fe290803f807e39c422590511cf500fe2a18e7708a2116c01f814d01fd045e2468100807f138c73984fb09e2096c686811700ba150c73b84d91af6152c73d8ded1af6073c072801f025604c40bb90a9225e387c72f803f08da0aec38e87190e063fcc66982f30e4639bc0a88e5a822f150c73b84f109c63434739815f029632446bd810d891a152c080d07b0edd03fe648848d001503d68248e7081c315a44e640998e221dba00fce7501c2040407a80ff01f6397c6868ded192201ec01b8057022e39f404c810b00da1f3470f848b070a05047bf8cad021a39c400f82cf0e36396c42982f31ce613ec392410d822e39f40808e5f01f6324407a8d0d01321f347bf803701c201b42458b588133045c73e80fb192203fc6f680f51a1a040472f80e10e1e1c6c086838502820c7404c8d4c82a347ac6dd40999922050473b803700a239ec1c184d908da026470f82b3056e173c6398e5a8283123473d81411ce1043608b8e7d01fe) (ReplayFast.packedGroup 6 0xe1611f838487cb3f1c67743e1934233da013c0271d0d09e62428487006209e21d6c4d127750e2e1928cfe8713175c6ab8428870731dc661855119690dfe3488a3e86cb156c1b2837f056e2c621bfc3650a7a48ec5bf436586ca04841bf883306f10dfe425837f06ca0484812883314ad0dfe22a8365024220cc70543658aba156c06884550ab61574068836504660dfa1b2c45106ca155c1fe82a12792115c1278acd0a7a16a21b2c3650aba156c068845107fa08cc22a837f8c3e0de49828b4c86cb0dfc1c18ad70a7a0d945a68ab1070b08ec57f438386fe155c8b285391f621a3c42f83cb0a56022c4228ad70a7a1f846078c0717ea2fea1bfca5908aa08cc30f8e0a86cb187c1afca5720490d5e35583c3253e0fdc94d909703de1e04374431f9f4a07dc7bb431d8bd24394896430b818e4f52182c30d16b90c0649b8a748027267c81c801285f3076c19292ea81cf34840738c56804f00b4013898285ef1a947dd42f38ab217ca16bce1509a10b3e32685ab0bbe20ac41042b9a45a002a15bc84d0c3d0a2e53d81ff13f109461e2853522461f940c9828b086e4af41288b4285271b3c5628e2a8517367c35342498466187a11ec1f31e8e05c2001c0030b7502fe9d780be808b01143f342379a7a2d7a11ac3cb07cd086e1e583888007195c0014203966221220fcc5b310d5076634181d8825b225409641eb9396016a0edca6b0d2607440e68565026245949908fb10a5a2a545518a8b0016116c54f8f33155218f4378825f084a26d452d41d1839a1a8c0ed81d12325076e0e68a6b0d2627f454a81ff03ab1bc4351882b1ffa20ec3ee41d18aca073655581cb95ae03420dac34f12b906ce6a7819a835715947d841a78b5648da0d0c6f10d4613520bcd317104620f497240b58caa1aa401f80b482ef1a4c40d41738d26218a0b4c1b3093a1ca20afcd95275502fe05f806e82b7354c3608d5882b308fc9438cdc82a73784521410d96b604345a941518b220e2a0a6c469157904360868b4882970f1c02f41418a5e362a09ece0f23ad04ae3799224824b181c226411590724c5a086d23506f1042602985d282030d241ab40ff807a25c207cd35914ce29541208a8481eb0eb436a40ed83fe25ea072c7851c8d02d637986551bd2019435480b48183114c01a40bf8b5e02e412382492762133401940bb87820a641f483ba816f097400840b58b5a18f470088131c4e35f48ca91dd0f5e28aa04cc3cb014e179c25c40978d2608ec10f80bb1e41017632683290e4d016e04b809900b601749c1809b239219d444985c4816720ec336409b864e0c945344099812e017402d8099013634cc9bd898481370ca440f8ac68133207c529409792f6025c194832711d6016a04bc09700ba016c035938307c9025e02d8699239101ae536823d159501760918feb230d016e7f5884500b61c1c58792e7157d016e3c28feb108a105c02d87071e2a2b4a02dca9d166611a45ee404b84ee1aa44d8403f8de6361201cc05b1e05007e7478f050bb63bca00ad31717b1004600a8011029639d200ace75002a007c29440158022142473a401180d637b4008815300d637b40088e711922005424681571ced005601f8d4d007239d404b81a3002a069c7398e71086601740358ded010204042aa80b71a1a1f3c7ea81b50e2e36ec0388c9f021203ac37d81251cbe08d488f8e1f009613ca04bce75002a01ac6f68011034e39cc73881531922055c73b811701d900560358ded1ce200fc00a8e770a8e39e473a8fb11eb100560358ded02ae0046738806b1bda35ec00a80110a9605a473b4011802a004401f8d4d1af6041c0d38e731ce210cc27d805d00d637b404080990e761f5438d878b097615a430c80b31cf215ac6dd80b5034606d4686803d012e039c04d86fb1cbe0acc10a828b259a396a05ac06b1bda078c0ee803f1a9a041c0d38e7309f602040ce8e751cf644bc3b581511cbe219c68640b39ce2069c7398d7b0022026439d87d50f1615a43a0842f0e361d1c0358ded003e07a4059892f1cb602d405f86e51cde03046dd819b1092006c01783c11325030617e840103aa440a05ac1a3018202d46dd40c1834601ac6f6803f1a9a02140da898f1a1a397c01e80e7012d02d60358ded03d2007c4978e5b007e353408390f703f102ce73881a71ce610cc27d8d7b002202cc23d80990e761f5425d85ab0f161d0421785550916005401f8d4d020e0174040801f187239f444186510bb2421470f80410df6086c05a856d1b7502fe0358ded03d2007c10940b580ba069c7398081007e3534083843300821bec10a806b1bda07a427d87d5097618643c58569003e02d473781db017e084c01f8d4d00823f5438d806b1bda068c0da81251a1a08dc04d40bf88020f841cf820d033902d61d991ee8133069c7398e711af600440598555091610cc27d8015007e3534083805d00d637b4040801f23e604f43bd87232742072c1af8e791b7639bc8428e1f0082026425d87d70dfa085410c8e5b04b2469c46a83110766469420a840f08321644371819d06fe0b5c0df4099803e021449a806b1bda069c30c8098816700fc6a68107034e39cc21984fb00d637b400f87c70f961f547b684bb027a1dec39193a10c320d7c73c8dbb1cde021449a8099910609648d383b308321b8c44f40159af6)) (q (ReplayFast.packedGroup 6 0x1acc34b87530b6a1a5403c8e0110020a740df8609045e114c084850f143a133a0dfc00903562144359845f001206ac76941bb801206ac428823c835706ac11681bf03761e8c00486b30d32244c4c38960835706ec3c18009035608f6359869911d106ee1438008817f116c05f8264835745f403440ad86924a6c1c783bf0da2365414a40818b5a1aac06e865f04de17f477a860906c101a6004808100d21a6c34c893880d3002403486b28103002403480ad01024de435986970ea501ee11f8e8880d302b400480690a7a01ec0d586f30566239c7b941ab8c3208b203dc0090a7a214441387a300fa01fc0d58b4722d21d4c325807b128a23bc1a386f30d5236144b4407b801221343c9878300f606ec46c407b80f601fc16141ab801214f4428878300f601fc0d589dd11e6213416141ab801214f40d588ef11b229644288793046606ee88088d68357002429e88510f0601ec03f82c105860c9411988c3016a33f2034c0ad10a24d1c42881ab0f0601ec03f81bb114a48b403488d6837721440d587a3130e215c38387891aea192c45792e5245a23720d5c7a3123a261c3c48968815b241c0dd88e100f601fc0d588510f0602b416141bb845a06fc0dd422d801207b61b2893a837f279c0ba41bb835621443d1849a836f2a1c89c41ab80121acc34c897c82eb170c004408186ca1ada034c325058100260048433116a00242198907010224cc03488e100f60b12040c49902e900260348081114200248aa87550f7e2412040c00903fe0c9c947807b00fe3632004c00910fa1a4c2198009110e01a40db887680d305d4004808103561bc4034888d10fa222c78882bf0ffe1eac4c38921110901a60ba86f1035610cc03481bb130245540ff87510e9e1d547c8900b0f7e261c4b38357127e48fc2038121079e15947cc9311265e365c7bc8f57047906ee21981750de2020415f81bb12fa3c443ff87ab1242126a0ddc17500fa02048aa81ff0e9e1d547cb87bf12ca15ca034c07d010201ec48b8907122607fc297806883731bc41ab41ab837606ac0ba86f1037224020ddc1ab02ea10cc37881bb0372255a0ddc1bb02ea06fc8aa81ff0ea21d5c3aa8f9110221efc91f840702420f3c7cc85891b4e4c7a0dfc1750de206ac15f89210df224b20ddc1ab02ea002444286f103730f0c21041ab801206e443e8485024206ac0ba41b9837201f403d915513761d3c805898702ea1bc437c88fa837305d4004843300fa01ec4438907130e1ea43aa81b1024206aa0bac4331322002444d83a90d2624a2004c009125205d44e886931e5e01f481d89c482eb00240ba8951037215244b941b9801224a434990cd130d06de03d807f105d05d60048929001205d447a80090d26020403f81b713e2381c4f0845b22b626ba0dbc009036e25cc26389e101aa30243a941b7801210cc4c8869300fa0f4486683a482eb0024219899100f601fc24384910f2d002621980090de20afc4d340ad847622d2004c4930d461bc411681b7001244b4056876d00fa01fc2998dca815b18bc12a4009836e08b424986f10d4601f403f81b9001236440ba80ad0732370a0bac07f00fa37143b686250c5606fc0ba8da51b82100c4ab916b120d02b602a876d09d64af2004c07d00fe06dc249822d03721db405680091b9502b61168493036e06e4372831700fe01f46e681f50eda385435180790b2a27a426681bb0c6a1a343698c2f015a25dc5cc41bb80fa01fc2da85bd0ea637cc6e385db237636e20dcce150de21a8c12a862f1b2207d42bb90c2836f08b437886a3092606dc12a862f225a364412c90c2836f07b411681bb0de21a8c36a81b9036e06142508c9883db08b40dd81851c2a1a8c03c807b00fe3e648968e1103da18941ff89d5107e064468a836d12d60b5c22e8ceb0cc106ee70a86f103761b542768d6b0c4a0614896422d862608b40f692c924a508b61898493045a1bc4351807d010201fc6e482551f16430c188801d06fa44b4510863f015a14d47bc437d810201f403f8dc909260c4c378822d0dca3cac6ee81bf1b52374c1be85971bb50df603e80810d82377a189c493045a1bc4351807d010201fc6c8837d1b92375c6be825506263cac6c98dbd044206fc0ba8db51b52374413d840311690df67cc89b324a508b637886a3010201ec03f8d1706fa09541168f991b2226cc7958d9315f908b637886a300f6020403f8d1704aa0df47c590c3045a096469b93731a4a10fc4918d2f066a33b42a88d1f15ca22f2250c07b00fe0e6468a449d93ca0a7c1a883bb07f607f224dc957130e241a249c6f107961082248c78722c1121e94c88d2890b27ac4c344339cd224a42198973130e1e9c3c387e1090a226c15f84871eea23d2243c08100f601fc47889e121ba116c4d7448587921bcc21044338de60f04210c2bf0da908d634385390a6a14dc2198421046a00ca09bc17b1f41013e1e5861b009e04da23dc6632686166223aca3b03fe2f2a239c99309ea0eea236d04705dd10ce01886410b7a0a74219444d806625649c0443d92860712219c6350fb618e2217ca9d03fe2812212c8a3054110662d28a9083d3081c0154047808e0eba055c1e9015510562cb8e52870b0e1487243ed892a43921f4ce051aae0b9a1f3c6a3087d0e1628a90ed0c163d72171c2e3037d01ae1c2806b1699) (q (ReplayFast.packedGroup 6 0x2f3c5a786931c5a2aca14ece69053a30340d482b7169d0a7629e81a8852b1a4c1bd41d984762272056ccdb162902062d686ad06921a340ec83f7010220b40564287848e2b32124c2870181076632a863d0b5a0d241fb81d92271030635986990d2e0a540608b4f053a2d32060c6b30d6e0a5434b82af1ae623f412480c0855f0a7414a86b30d321adc1b29379179a385c1948ab0853b1adc1b286551c0230c452c8221154d0a56359867506710a0e12683fc84df157449d400980123f72132c0090e49095e004880e8497030c9ea42439a7a0fa211eca870dfe151210dd21b043506be30881af0c2508b6349822c845f08ec1c5422d864a461a08ac1152725079612e83291cc106fe0df869108d204fc37886a305e62aba0dfc6a311222cac5378329037e276c99885c6837f2d2c3518891165629bc194813f0de2156427f866d143220ec1b3881513bd06ee9cb812a827f04fc0df81ba83a3053c0aa81c8837f0adc0e841bb827e06ec56b8c06837707449bd933b0ab62aba0abc15703750426404883b0b3a07dc0848668829b053460c407d87d601f4125413f837e2fcc0e88abd08aa11a460c409981321c2c654411d8e5620aa05ac1e50e5602d408e813f08a601641198795203240245b3413f816a04741e086f3027e08b411d900910624b3a116cad9201208cc060413f950617ac804411d900a282a05acb0d157a02d46ba864b0f1204fc5d740b5957a2c341928b8d023a0b140d480b508a630745ff82bd01262ebc1508a4a83cb07945868abd18320c9418c828508161dc41418257045a2e3461991ff183a195423e8c7a845b0c641428941175e0d0c1ee8369183a4de40d441e583ca276c40f41e595722c1c11d83332012192c6ba8b8683a306fc5ad8a6f03a22cac1948e1683a32d6c395891903a221cc58d41d191ca237c1ca8a1b100a16520dfc1bf03a239a45de41d1837e07940e881bf166e081e3498e2c83cb06fc00586f107a62bc41938aeb166d06fe0df86f11f7a2d5c97f8b550ac229bc86c8b2b06524cc493441bf8ac243643788fbd25fe2bac0eb81bf0de23ef455d92ff18122ae20dfc32917ae2f541b48343068206fa0ebd2e925ae2b9a0dfcb9b03422dba0d7c56721b101ee0ff807a8357138c268419d88da26aa0bec379047e30820bcd375089218520a2c19b028a00820abc5cf0c2104765c68abd0bc22c3207ecc1118323cbc48540218de600840a580210d5600bc354819d0de61a0c08e80fd0de60cbc198866101be164c376411d8b224ea43764119804222b402c86a3005e1bcc35486850d061b54916805f05c20b4c16e86111a9e1abc1b288ed037a10b46a0816b11fe075a010c0210d2a1acc42b87070cc61bcc010811906ca1a543598859101a192c3768589108e1a543ce41198de6415c02c87750499008635586a30de61aa40d4802102321dd47f5878516162114587870725cd04665448a7714ca0d041218775157d008635486a303521aac08e8119151229dc55b8a6515860d0401081db0486115455f41198232055c590817915a5055e2d5815708822b7a0abc693043d04760d4811d0c9a046208ec64d158504665cb83790bc22c4a07ec42d015f058428d402f823a02bc37986a90d560e24215842901fa1a8c3428683245a1b5419b906b20aa0c1c18688ed041a190c31e815100b2055c01781991b9e04620abc1a90912173446d41519f8a451c1d6411d823a1bcc35486ab071210ac35186111d96055c0f2411d815e1bcc35486ab085210ac351811d17222a24590823f0daa18449528e46823b03f40fb86f30d5614f45bf88b30b121bb48b78151061a0472057c6f30d521aac1c4801108520c6c3518695015e1624376864b0a6206a4619858b037d02be351822f047a29dc3558a890de610ac21486a9071206ac532869503ee08b40d780111866099488d8abf0a5e03f48518207194202bc5028d290fea05f47ab86df0a2205ec54989cb0e5d09963518a770d562a241a0852f0d021e443cd8701070216ac55f8ac30c7a18da11ec6a90d561a8c3798389002208bc21581f703561a5411681af04ba2c8456f823b047a09347228f570dbe1cdc2ff423d8d4608bc35586f3085610a4354838903562b7c34a81f7045a0044619852f01fa428c5bd8207145202bc0498d290fea3d5c36f851102f605f44e5872f16d5081e3798f35040e18f48358cf307b508be35586950d521a8c379842b03ee0e240d588b3045906be35186ab0d5206a411e8265045e06bc55d4265835e2d5a11ec1af171108be35486a3035206bc2ad8bbf161108b61c4822d03522acc5808b4f170208ec804422da04a06fe5c280b7156d06ae37986a9037e14f4116922d03563032116c1bf0a7a1bcc116922d0d5206ac60b422d837e07dc0d741bf8de61a8c35481a9245a06ae35186a90c2206ac76d87371ead06ee35186a90d02373c9ba41ab8d461aa43088edb0dbe236a0ced3c50511006e0ce819b003611ca0bac2a119060abc06492de82130c6c095407f87222764911407d87d60f24379800d053e243c41a809f077607bc6f7407b90564c2203cc83b11f101a65a48a1f01262b4a004c069035620ec78a800903562144359869900f223a400481ab10a205d43598699045a01f403f89e712c222f44db807b122501e60dd822d0c7a00240d5885102ea) (ReplayFast.packedGroup 6 0x76c103800b01e617540ae81db08b60ca40ca825d0a422ce461d816c832b2bac58b415d82d205740ca815d02d203cc2ea81db16720be419a870904ba004461b86c11cce4bbc56480e5079e06646bc80d119ea152c0f241999f32053c0f98fb1265d05760b480f3162e2db456a8693239a20ac1e7883b1b22192c0ae4195964e0654571416d80160ca4432805d16460de43ac806f0ee611da0aed2e503b5055e0cc815703321b4c36780f3001646340ae864b0c9a22e459d415d833205a45938ac9064e18640ae82a1142a19a40ff930282bb057400580f30c8618f40b481990d9e1a8c12a8b2716462b241bc828d064e05b20ccc6d30d9e002c8c6816905f22baa0cac10503b5060e325854c82af055c1bc416d8a4230fc8c341699cd203ca0aec6450015055e31e800a828b04c418140f383962cfc34980f3178a050e422870711f2076a088c69300fd03ce005845b01e62e8c15c8af7022228e459f8be503b644ec84c822e81e70ae457b8b3f23161e1c0a180f316ed050e15c8af7167e2504142899503b504460058b3f0d2604445fc807f08b62f92088c1111746186448682a082232cfc0ed82b903b22bda079c1050399039634f901d1f523e6a057c1ff13ed02ae7b0938c81430d3c6274065878a020c04f80a5093a063c0c581fc80b300bc095404f8d021a148af86e1119100be017804f015e11e2027c3eb005e0f04010402f87d64f141e08465042208349cb8e69003e006c379804f0d0a1aa448a8d9903521c7c0cd80df005a1cdc6fb82ab005e05ac0b3805919de12bc5fc81db1aca246c5bb40598d52055c0d7404f87d64f141e086f325821ba43b480aa80734904754401f803e084435486f30caa1ba4209840f07d630c403285b51bd205a4579403590d2287a00fc01f006a00e4027801b0de6052c12680e4809f00d400f8610807300d400f8611083a104c00f86f300721ba4376802102ce05ac7ac85e307ca002a01cc41d08260e54104821107c237ba01ac6a3006a0e6c23c4035803e00d40d78396806b00d40f38289042237ba01ad0d9003e364420987a51f05007e379801f1bfe36442078774803f115429085af0c7a006c0d486151a7605747e38dff003d00ae0d485210c2a007a00dc01b245a00ac22d801a805700e4015801b006a36247e28b7503d900ae379802b009e0a8406283eb258200e40de8f79066d013e00d803500561bcc1f586e925824f141e0803904063664111835104a500ae00d86a9033233f401c802b1b123f1422d8b74805700ac00d81990d521a1437983c107d6366467e91470d8a0512015c01b0de6066431e8f348037006c379802b0792415c0f6402b8de6006c01583f303d2189c02c8a36805707b400d83c90de6415c313801b041a013c00d83c90de64f44015842b1336018c3418f3900b21cfa031c6eb0a321ba2027c04f041a006a027c3eb079e013c29e801b079200e437980630116029c1b38cc506ca1ac442887df0fee02844668ba5176102865aa837917ea2d1202cc2db00b1018e00d83eb00720f240b691f680a71bcc1f9905503d1013e6ba83ef0d56006c01c86f31c36013c02987891e5604446ba83ef07921bcc806802b20aa0dcc079818280a7237c1f786ab079200e43798f391416044402c81ef05c20712027c01b07de1aac1e480390de60444215401b849214f43798039009e006c031847f00a5018e3478365055e14f466292128037018c1f583c10072028439781430036066c016871f0555050e03180a10e5e0fac1e086f30d8902863d080638de60fac01c80630d522cf437483570376192c29e8cc50579018e37983c107d618cc01c80630de60f0478e406380c61a146cc891507fa33ec0dd81b280c71bcc3b48cc880a72e3c812404f84de002a01cc6f301420f1c78e80a100c6013c02980390de60ff46a786af1d8e052c66f40a18072013c2c48627014214f42288cc50f3e002a050c06300a600e431387ad0d560fbc6ba922f0a6a09d4050839513061174019838d15e9028629a86ab070e196c264832302860d341c94063809e164c2c88039041a018c05083530c4d028610d899a80c71bcc027803900c208341e4859100a600ac2188cf71332082c31380a1146d013e02986f30456065415f80c700c600e4115819505060afc313820f018e22541e486411336027c236804e857f0a0c44a86f31332268c3768683098637ba141c4cb22da12aa0cac0390de608ac02981950dd60fcc03183fd09ce1bcc0a5822a832b065414183c700410a0e11580390d0626f4141419584561a0c4de83fd0d02014c01c83f30dc20afc86088c103290afe379822b0dc212f434189bd07fa343c31486d4845718b411581998d2a0662115c2bf00a6237c29e80390de61bac1e7822a857f14f401c835e84571a3c36687ab2476346c5b4419986ca484a0cac22b033104662c981952159014e1f586f307820464374864b00724f4c232853d198a014c09582bd863614c2029c3c107d64f4c02985ef02d605460b0854480a704641b7403994b2014c2e7803880a71bcc2e89162807348b422d86f314b20af401c85351f8a451c0a88da119bd00e652c845b08aa48b402985210a6a4a8c82284710dbe37fc7068038857b174479a412da15e04b2056c0ad14d10ade21781a904ba2dc40ff8a28855f408c060429d853a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ecc00f8049149a0f2482b8ad1041a4c948b54049803e04a45d98b61023e2c3c7f5817308a21ff40058c11121615640098fcf0a6a16244de916f184205ec0a3401f823e007c61081290335007e0948bb31fd604bc00f811f02522c3c5b08049079201845c88abf058a014c045894c8253050c08fc9e3078e04a41f5811f115a046401780210255047e379812913c601f41e38feb10c23e5c0098f1d023d04a65d98feb025202ec456812f81fa2932094cbb3002604a45268feb10c23e5c4858c108253004c3798feb1e72218c3fe812f023f37d492e40bb825206bc05d8bb300922f7408f83d117221aac4d48b611fd6278c29a898b02da300400d845d098a3d8c01941af835e300405d8bb31fd605b20d7c12901762ecc0248bdd16c23ce400d86d70a6a117486a4129817606645d9411f80922f747f58b6101762ecc1a18f3b113a065c3668ffd20161e6c0fb83a30a3a0ad41e58b0e817745c408f83fb07f2278c0b48549172202ec5b0411f93c60f140b485491722064c5b089c907761a2c15287e5098602ee2c880df013e2b7408f404986a602ec1e489e303322ecc0c982a10a7602841068129009200ca05dc8ad0a6a3fac60089e302da2ecc0c987e501762e2c5a88d228343155c2cd8c1083372ecc5878abf07ba2d820cccb610cca22720cbc69310c106565268557091e04c44f1839f09b22d847d885450a5608d40458df5124a137a0b6c16d0aae3f3c2c483a1131505b629a816d0a8903f6600839f034603f41c884b113162fc42c483de82db04846988b6082d30034150414396c22c3c3c48b91020a2afa010c6f3133600840314137832629340bd84011fd621fc09085350a8a30442ab8142801b2d840068b0f02d22f7409b80130a7615245c8816d0f721e4c91f812104a105b61938193078a20dc20281f7079e012433c4137801a2c3c0b48bdd18220f147f586cd10c6162c3e087fd0ae204dc41b400d93c6035403289e7001a06a411b8b91073a02dc55f41698f122e445b0816d0d5205a20b6c6f30f122e441f58b610dd219540b4c1a90bc22afa0acc0650451050e7f58ad71b62349a060c3c302863fac3558a2707ee4a6c0bd829b02b2004c415886310a21ff4060934882bf4f241a4843b02bb11746134159a7920d244e48197134a1cb422585be82870f0c323905e81e74f240a180f2816b4f241a480b4829b10d409fc4950639047662e8c5e822b10ec8eb40e5965203945e68469152d03965948693022a2f4407292230c96193445c829c822b116c594869300fe2f1a072cbd301a709242e1409986ba4ab407c4079943e2c944858b5280bb1b5436c868c802b37ac6d1856b1bc9004e00980790029004e02e9321002501e603c8115013201740698b550c0e365a03cc05d0de202645a5807900162d5c237811500ba039458d86a30dce29bc59c825d0ab23a0a08ac56500b90406227846112ed039604c80d316aa116c04c805d14de0ca41cc80790a4231148c340798132034c03c8b5481a706fc02e409980ba06fc04c82071571026602e80130d26100412f81d7230d01e697f805d80f2170c02e4079849201765ad814d157a1cac415883b11f22f6c02e86451c36004a02ecb5b161a08b455e401b81320e9a009c0130036005609f826f17b606fc5ea86f116561a4c415882108b6159437c8a99179204945b78111002a2f5a009c01302be2862009c07901ca28b41a1813f0026292c2ae8ed504660ff422d933b1489004e072813f14020ca40df8a4500f228b400989fb01a60172009ca010de21a8c245888f0036291c4328a25073228f4373846f1d4a004c76640e58d2607fc09f810101ca349c2ac8aaf03fe241419487bd0f7e1c1c406866b25f61672072c1ff0d26047469340d38de20e641314079803605640df80e517aa2a6459586f100f21c243038bd70bc2045457380d317b10396072815902ba057e2358a6e82bb07fc34981d480f3039403c801b16362dbc541869305d224120acc01b0e56039403c85c317b604fc6fd811d8ab2302a080c55d1d29039603c8a2501ca48ec52540e580f22894500805d1432006c51881bf0de229144fd8a470bc2039450483cf0786180202ec01b146228045128a4900ba291c0df8267148902d614381b680f302d40ac807902ba07fc08e86ab07ee0d2400d8d911f3216242ce88110f8210240eb8a2714ea04040d085f502bd05763e88a1880f3202409f83f700f228040ff85a10b3a15642c48f99181505661fb801b17b636443258159107619ac0dc81d682b3006c3e88b2a816b0fdc09f86ab0182216440688570e0e157423d401b9cd2006c05a4157847e1f4a05ac0b5078e274c2328156816b2c345ad8157027e02d43c48baf02b24de460e83dd157905660ab81a911be302c875861508de0e547674157803639a40ab8c19171a2d6c0ac8abc82af39a400d8b5b171a292c0ab8b0d157a0b14049845b17fd055e09f801b1cd22af437988ad17fe2e343958c0b00fe307408a82f30d5206a20a1c45b069202fc222819714f903ce1e183490d560c5494d40d1a19e2a22005c15d001502660908098801703cc00586a302ae03442f288b913f6181c2fc8b0281a3034459d816917821a4c0a140d181a2057624c80f281a3002c0b4845b03b6034434e815d164e2db45dc869304ba01fc1678bc282bb) (ReplayFast.packedGroup 6 0xcea15bc3c5247a19142638f3708c2113c36e84251311099e010869303ae38b40ca4089898e116c1e28193231a022436e83b90d160a8a044c193078a099c0a380130112110c15b41a78c9a18840d342b7985e1132133c19304cd0ad629692bf02850ac66498178855f12dc00f41a183420d6208dced70ad6375206cc0bb04c6046c76340918de23e64988809101b24492146c44708961482115c58f02e103d607a82628297115424b410d8286151203cc143017501560b6810d051a00843798079108a20ac41288090286052c1bc82ab11be02ec02a822a8557050c2c485990aae21ec151cd6d04c501563548f6f0176197402a4079804221847cb8078851b191c7ba828982da043641587b9037e07fc0864071891601c2036c48b00d901ce245807283fb122c0fe400b891a002a143c46f00150a0e2ac800a84eb15a4269426f8ad23f02009c5810025099e2c1801284c71614009418d831a004a12fc4cd002509562c98012846b164400941938326004a105c3c30601046612381188357141c0d541f98de20f9a0b4c43507d9039e18d80e682830f1411a412b8d222c2a08cc1f91a7504266a287b080bb1ecc324402180420174084410d9dc205a2084c0130042116c01084510016097c0f685590b1616644048815003e23dc006403f828207b2010c021007e3fac1c881de8043077c12f801f096e004c258803f1fd60824891898b02da00842c481bf01e707fc7d2403f81e606a435481090c9600fc22a80b50a420e746228254821303cc0d486a904be082410586f3005e0fac960812b00c616244cd810902321fdc086420b83be05a412f801f041619a441d88430fbe1f041318e1d235e004a131c1bf120a05b2079c1df04be007c32685ab03da15bc0098169088203cc0dc425f81aa279c0d481b904be192c1318671088205a2131c67704bf03540d488ab04a50956105918684a7302400642518d2601a4615422b8962229c0d4410583ae073448f8a2680430f04379811907d600bc010842c8147028c0f081e5020a0652096c0b50351028e3c4822b03ae1a4c41587b91dc2065202ec44b0c8e14d42608921078604b400e802d069e0a6c4e1830100ba0894051412d88ba04b436e89ac849325ec85c8764847f0f9400541a186860d040d042379e76075a11ac351117d06d61e181b48323064400940d3a2e2004a006c0d3001901e6069807881a3034c068422f81a60ada01ac0d3006900ae069802a80d3034c034422b81a611d2086c0d30219054e06981528353034c0d4421b81a61e12108c0d31941083e06984388417034c5be420981a624aa103c0d3112d080e06989c083fb034c2af41f381a62e120f7c0d3175507b60698b5283d3034c5ce41e581a62dea0f0c0d315f5077e0698b4883b7034c5fe41d781a62f2a0eac0d3140907360698a3a8397034c50641bf81a62cca0ddc0d3164906e60698b20836f034c5b841b381a62bb20d7c0d3174d06b60698ae08343034c5b5419d81a625d20cdc0d3146506660698a2e832f034c549419581a62ab20c1c0d3160905f60698ab682ef034c569417381a629920b6c0d3143d05a60698a7682af034c54e409381a6290a045c0d31451007e069808b17c205b491680d302ae2edc0458be10de605b41e090a3180a007c5288379162616c4049818282af034c0ab8b9702da022c5f08379245a05cc589415781a60de40458be113e611941e3817680ab0154268408b81a60de400f8a5101160034561890502ae1ee2045c0d3182a007c045415d8c8a2482045ca5106f21a4c6fd855908aa002a00fc0d302fa2f841bc808b176e0d0c0ae9141035a05a400f417d81a60654379808b176e0de456183d302fa22720cac0d3011606520c1cb97058a2b0a0b9c1051585022e04582a107a605b2045c0d302e6004c15083790d261bcc0b68be102d2116c0cb8b97180a3e5c1a0808b1ec905ce098825082db034c00680d306f211a4561416982d2004c0b9816c82d3034c1bc86ab0a922edc0b483cf02ee034c5db83790796116c6028d31024206640c186ee83330de43498589063d05b6069819908b630145db83790d26218c69887fd011704840b688630fc60f2c0bd81c703be022c0fb84dd0ad63e920ccc0d3032b2edc1bc817796260764561417381a6152400983c5253e05ec1bc81971f2e05b681d8c1482d30e7c1bc815d81a62edc34991cd1ffa065c3668b1303ee402c3cd83cb0a39021e0438c270561051e4d48012828714d4009413786921a32097c9531e920672094c68d12fe02e475583c301720a7c2be40038c2e000a08fc4b9053603f6225815c8183486c15140bb8afe004a029d16f0025012619081e0803f05f4561401b8802016a006cfeb0036300400f81a3017604c40098c110a5e162c7998c21001a2ecc0cc83cb032a21e200fca4d1fd6006c00f80fd1765007e608801f17ba36c47f58fa507ae1624009813722dd006e00f801b017636c4228800b0092156460840499fd6349a00dc01f16c22f7400d8049001a05a40bb80c1172101260098c1108a2002c526801f17ba3fac2c585590f69006e009801f1766006c5268db108a2002c6088559100e242a00dcbb30026007c5b08bdd0092006c11990190f32203405381a3091e04c4295919d03ee0682024c01f17ba3fac8c48b0e803f2d84379811f0252)) (q (ReplayFast.packedGroup 6 0x45d42ab808b89622a3405d406fa55a07ca027d23f0115004e32681a8802300443208013004203540d48693009e1c84119812b0d9a00343cd806e8023004432080a7078e06ec349819d1c3607bc0cc852f0eb2162c1eb8f911206069423281a0814f06ec349801103d2218c3fe81ef0b1640ec1eb80f302f607dc66381988023190405380ab0026279c1e180d5053e090c3088b1f073a00441178e0910ba2a02055c00d032e3dd431881e8814f029c0dd869300fe06ba053d3af0b5e02fc05c80d527620d3c12f82b08047008c00382a0814b078c88a409f8c9a007a04ec02d069e088c1108d612229022665d856b197d02160428dd8810f083c24f401b8b82006a011c0230c7a004a037c5af025242c40374085801631f203ec6ab1161010e08881cc8047008c03e83c5000e1e241068131146e070c02180392356158c0b8407d8de6120201fc033054e035c31c851307c500e630b85210436093472a402f850625b2011c00700b5004e00980070542386c01193910d52200432a802f08aa02aa017c4b1000e0a840178feb007e003414280390b720c9c93781b68073001c00684b1054200bc4018f971e22060a011c007054206a4011803904a61a4c22d807f03c100e60118693000e0a840098039001a116c03e807f03c901f670d80230d261d647c89299105620ec78a8156807306a4120812a805f0f1491e81930286098c0508c2f04be2622011c013078a001c0d489a7054207b401180a1005e1b7436d848301a614bc2c58039139612c46f98f31189231342ed8c3c8073094c0d4402f878a001c150923d03da008c05081a907721a2c3448c2f0ece00bc8e38d5f0c1e0a1c1468ef2805f0f1491e800705420284617844f0ecd008e0bd81932076162c3fe87f710c620247f5845505061662009c007078a0e3c15293cb0f120a84153929f031e1aac1a481130ff6004c793818503d5004e32c8def013a0512003c3c500261aac1a4838f05364f2c1fb8007014a10ec3b3400780261aac1a48007087600e2003c02f00260f1494f819302f61aac1a4810907ee001c00680230b4e1b3c43690970dd2209c2c4864b107618740eb930f032900e61e2801327960fdc1c7829b0ece4a7c0c783490d5627bc00986ab069204241e286d5026a0a4a017c013071e0a6c355815e8027008c30c801307d60fe40178647014e3ce436c803903260ecc1d8845908762de488b825b09ed00e601783c5014e48ca017c02f00260fec1f583cf00460084003800d05660f141cf8039224a064c03e403989f208d4098803880fb0fec0118619224a050c151406381063362017c01307d60f3c003800d0046169c010869105660e7c0698085005e039410181f303b6089c19590cf096e3ff44a5821903f6193c68140398b4e1a44042802f01ca080c0f981db044e0cac8678ffd063e08640e98d02805f14bc96a81e50d42106a009c0230c320f1400986f30dee109402c802f191a00e40c3890e80731bcc37b802f0046186421287b30072207470d403980c6146428a86830d52234401540138f6600e4142829900260b1c1658089010e01f40118021000e00341e28085032608d421e40878072004c1638089078a001c01180210d0a0ee4043819280fb01f437740898f66047a009c03900260a6c3d980fc802700e414c82850f66008c0108007001a0f1403e808703260ee4345833f0d0a004c13186e9046a095425886cf01be453404f882905de071c7c88354810f003414280858b4e1a443ac8e07096e079439e81da80fb001c00680230b4e00e4142864b0d22486201cc007078a0eec1db818b03261a1401c80650d9e06d2032c6eb00bb018c8924039878a0edc34283bb032605ec003800d0046169c01080390d9e191c37586e90b12192c30e81e523fe065201cc3c5076e1a1434583bb0326062c0a0800700720e748458c971a0240bc90a8e2b19c205ba01cc0dd061a44943774023800e0acc1e281a3003e190406a815913ce0a7c03282430c22486c4af807d20720e740088e9f1a560bec10e9017195e04bc680807507f20172003c6451c36008426382b7000e0e3c7938285025a192c3498a79003d001e1ce8039078a0adc04286450042131c00f800701ba032c06d8b7905ce0bbc142829b014a008c14a81a8808b075c194819480471aa4463938d086a021a003c039078a1914011800705dd008e3228089056e00e402284c708b609d41e28085013e149c06f818b02363b42003c3c50c8a00e404482b7008a325c14d84c708b609d40428021003e0c6c8fc8007004602dc1e783b9016a063c34086a902f102de3498237096e3b4205ac6eb0dde0a4c67985ad1995008e0038023078a0ed40e24045878a032415283f905ce082c18686850ddd00e604483c508b6131c00f80210072037415283f504ea02da01cc0890042131c00f845b0072032c13a8045016a02de119839d01a2433c0f281b7096e0ca476891f91d4d01161238233098e007c01081a904e601141ce80d1016e15d40db4039848e08cc1e28089056e0214322845b098e007c0108039035209cc022839d01a2069c05b81e4808b0f143558349071e0fdc213839305a2074201cc6a900720d2479387fb118d00e619d8233073a03441388039008a182481f40398a42421401c41a7834e06a2042c645010a030c06782eb215a) (q (ReplayFast.packedGroup 6 0x448d5943705324682027c03112b20a6c53a40498006111c17b83851be601e2022c3c30ef9010e00180410092010c2b286f1024a2cb4348804501ca0a0c911886f1f9d012600180430aca1bc4092800303fe11ac1bf8910808b4ddc00140438082010c597846b14e5010e02080030de21be459c85650086039458a80ad0092000c020890914d24bfc59685a50882192c3268379001e258c20c8ac6801f003c4684043800607fc0218045079e3e642c486911f49012667a828705063a0a021c04300064bfc2358a708087000c2b28d9719ea184c22d852100860a1c1418eee808b1a4485c4043808203942358a6c808339a4001403f9c0a00444d84039811231f201ac0e51bf627fa017c003049a436419a842318ca1d3452e806b1c6a341408b8c8480571a44349837f0e9a2d32011c26b00ba420c892401f8d021a147a5401580064bfc2904013802a105477b8e570ad636da006cef11dfa002c65f400780061b0c352823e8007001c22d800d000630240d44003800e11440018035001900463458d6116ca0ef2007c457124d002604e81431ec5001e003839f001e07b40ed869310c6462c3ac88610fc620643c38f9120160024049803f02a6060c26e84b100220034478846702720a140d483d9003d0046431880d0fc6004c03f80108013003c0f680090de6008c1e9800d08d205f2011c007001e07b434987591f22060c89d817c801f0024379800f0792386c030820d026228dc9e881c30046050c0c68191238e167c8d181bd07e2012c01792050196432401c85d1089e18f42e485cd006605d411885fb0cc200aa01cc0090de6003c51b802302620f2410681c3031a050c8e38e1b0b3e468c0de83f1007200be0a183d300c6194c11a80ba8047003c0988009079208340e18a371c361bcc003839f00460f4c16f81bd17264b2413791c71d0d008e09883c9041a070c0bd8c890ac600ba007c041004614bc2c5800f0d26001c2c381cb03b20752020c0230a5e162c003800f0d2600242c38f31039a12dc58f801e8047008c01fc0090de60f1c8c6800d00be00d6425801e8047003c3498007004607840458d308047001c007869300461d647c8913b0421008e0078693000e1d647c8802303c244ec0ca402389c2462a00dc19f04c5003e0ef816d001e050c00d805510c6022c0348755036245cc0bd84b104c5006e0048feb245a01a443a814b1855003e0b681df000e162c2978045009e161a004c03f0012016440440098046001c00d869310c61ff43e887b900a600fc004820301ca012401a81fd0b4216646fd820103f61634049800f04c900d63e887b90092080c34988630ffa1fb43f7800f01264a4c85c80f3138e0cac1ea858d1fad003e7ea90031a62227402085630686068c8b28455024e14b4006800f03023c6c047829122d50026011869310c61ff402983d7207607dc0bd8009026200d2004c023000e1a4c43187fd00a6162c91a801f1216010c0068009033500d677481c08013008c003839f0d26014c1eb820110c61ff481d817f03023c4425a84b312161f443dc8207006a227402480410472002200dc053007e008c0df81ed0b1616740ff816d026211540068feb00360f2c18f4053800e0e7c0a18053096202ec131858904aa01bc4048a350b3101be01f8059a68e11540064053807e008c1c8804f88aa3faa01fc0230a4200fc10481bf03da0a0c0228143009e12c47b08059101216842cc81ff0b1205b402981470722311c2a884371fd630b423091ab14fa01f202cc7df09b5013e0038023007e07b40228143050606fc10480bb04c616240bd85991f9e2024405866f0ce63fac3d187e90f76154c0dc8287020206a49308aa6808b0a0c98692d30b1614bc95a866f1fd6007c2cc84b10c7a202c40087e903520a1c2a9403f8d26461c3498023007e21540728fcf261a16240a183a1017500fe003802306863d94090839f0d262184805918b0fc20e44258803f021a46bc00f8111001a431c60481a906d620043208f8b07b100fe34983910962155c29f8d271f9e100c2c48d1b0ad602ea011c04515d6077a00dc01b037d008629b8927007e1b4c050401380fe0abc86e401182860aac05d4007800e004401180130146077a009c01300b241ac010802323f22be412891868027008c0108013066a0e7462091868027008419a8013037e05b4034828903fe0c3a009c0130d26013c11d815700f60752027c1b3009e05ca009c02100260cd402dcc35230d004e02d83350042020405881a9002605dc0b680691852021a009c693002605cc04381d48027004c0d9804f88d6072a010c31b00b2083a008c0070021004e11d83250d26105c0068097013e087a008c1bb035a08b40cb40078022001c0dd8693002607a4422870711f2065a009c011000e0f1c37981bb032e11a48c6800c800f001c02c831b15d60082003c00700421a4c1e1801f0156013c513929b020a05ec14280a7056a19ec087801302662672027c02100de008400386930d9a1e6c02788630ffa02d491f81e5111221fc079817b0b12014a05ac021255a06da055c01f0242001c010869310c61f8c40682670156024c072884f235e0432055c0210d26218c13387fd1112022e43187e30242050c08685570116136a053c0210d26007c1e1929b050a289c0bd86ab056a188c09b85a30a8a) (ReplayFast.packedGroup 6 0x31ec7b1920100c601440d5800680d3010c04340638196031c06480632239015e078805500ae00940a840618196500202bc0550092029c30985cd0b9e015406a8161008b024c04580cb018e04342a286d5004644946c183ab015900ee40b8423001622da003c0610076016401b816302ca024c0038059011e00dc0b0803b02c6150402b80451916379c20a800b21ce393a022c0370a8200ec141806900b2023c02281610092058c05180d900160a040488eb10be209e206ccc81194609ec2018c95271632c2051c0370a8200ec141806902620164047804502c2053c02481630636341c0488c75190232540ff8a23142e48fc1b190d68123002c13e8df11d02165c0b48e8c80c3016401d803702c605940498007011e01140248cbd0a82015c728828104fa3aec6838e8a80af173c90a404580b200dc0b2803b02c6024c003808f0082012402286930eb24ab44628a7f08b62a12022c0410d2604c426c8f65230e0d7495688cb067e1f6415d8a55008a0452028c0f501b10106098804313ed00ee01b805902c600ec01b804100c231d2020c03b00a200dc0208089197a309402c8c95019e3204024813102020d8c2cb8cbf0126028c06e8cb30a9601a485c89fe80a300ec01b80510122015a06ec5152179015e0308c75019e015c6404061829e016202bc089192a037402b90bd0a2a145c0574057992a01ac02c807b0146018436786d100ae322a06eccbd196612bc2a5807b03fa0a743f5825d1fd24f82067c16100b1024601b807382c60162028c059006e058c020c037007601ac02c936d00823304047807b00e6016469f92090076328c0448cbd08a200dc1bb8c750122033c06480dd04d24c1c659854b00a2042c127914505c9024602c80370a824992020c06b00b24db402483091aae381405186cf0da201c407282ec806b010401a40238082008a001c0910005044e020824882230c1400140c180820302087c41f0005042e0208a5c821304fc001410583f2000a080c041051503f638480028137010404d400580820012076c04101d903de3828002817b02f400140258006010401240f38cce000a075c00300820d6a074c0410f1a000a072c0412115038e547800281af079c00140d59672000a069c6f900050346020826a817f01044bd40bba6e6000a05cc041113102de6fe8002816b4c4400140b39c2a000a058d253000502be8968002815b3e6400140ab808240ba053cd970005028e7de800281433644001409f80820f3204ec6cb0005025e35f800281271bc4001408f8d76000a046c6a50005022e35180028113158400140878082284a041c04104250206020833a80ff01041ff407d8c0e000a03dc60b000501c6020833480df1b04001405f8d8e000a02ec5650005015e00191430d5e486c11286d50d72005a01dc03b00e101261cc80028077000c024803700b201741cc80030c16183402c86bf0d76053c0b0807b1afe37c407481cf0076485402f403b8082399419a803b18860b6436a403b80821a2c7328335056603a45bc903900ae01bc01d806d0e1a1c443bb807f1cba01f410c8c69011a0e7c114903719e60bfc748407f859a0b2436a407d9cfe1a2c1598e5d14ea086417e8fd7051e0a446df86191366275467989471d1901ee001860b0c1a016435d80571aae4db4904837110e2175c13b8e371b0e1de476082f100762b3c036870d04ae45242828eb7062e3af2039c54110e101be7118d571c6d0176024805d00de000c13e860b0c1a01e47358411163901be02e827d009201ca02ec0030c161834024805d00de01ce30180b280df29cc53888932335017603787610e1e0172037c041042e00ec024806f048a0acc19a8be280df1034024c00300f609fc17a80eb00ae00dc02c856100fa01cc0a781610e1a1c4c3f8806f1ca235dc6f381fd0e62073c20a854b1c9a095c0fa8e4f09f24494378804880df000c02092ff00de0acc04d8241024501be03d827f01d601cc3868fdf0e1e1d84037407d80064bfc02c8037049a0acc8a18221042a08cc03d827f05ea03ac039816102621c3438a87771fbe1e3c13093a5065a0dfc03e8df9219e02ba03ed0370bba04ac501407b806e01ec00192ff00b24db48a182250d5e486c74786bb002d01ee075803700e201e42a0805f800601640a7860b0d76158443884951c463a2c7408d7f0076152c02f40798932000a038cd47000501be64792ad1bc500de001806f0ac2365c001806f0ac215146ac8059092a35541cc80370a96151c6a18f891ab500de001804100de11442b085450d061a1c34584570c1600dc0008059073201c46a884a718c21afc6ac81fd0fe21c4c52e810b05c2352a038c08323da355c19e82a8806f000c0388d4900de15842538c6101c600dc24a8d551ab201640aa806d1a861c4c2a587f103f901c6001806f0ac2129c63080e3006e12546aa85451ab2016403687130fe207f42cb854b1ab6350c1cc8f8880df000c02c8d5d0d82056c0378d550016318407b8f471a92031c065810d224a165c6ad406f9f8e000c0a68d5c80d74bfc001406980820392030c05904fa058c660405f80da1fcc0fe405d807601c202cd251000501567a88002808b000c02085650786191422d8ba9047a0074123804480a7010400183c300be3c742a2868b0a6e14e48638463008e013401281c902e2)))) (q (q (ReplayFast.packedGroup 5 0x8406b802f80b201742a285390d060124022817080430084005402b80b20174024858f010605c4010c4a701f9003602c805d0a8a14e4343800b08ae00140188875021a012406180c7019601d42c79115224a05c4010802501c5002e02c8031000a017402480710a42001c090810d0a8a21d4341868b0a7214dc02580510186032406380cb0026163c89280e11ee2011c49389ef04e200e40068461005e00ac2c5800b0069014602c805d0a42001c090800500924f54028858f010605c2028c0590a42001c090805d0092014406b817080a3148400381210a8a14e434180448097016402e85450a72043402491ab014a2d941858170806300a4228804b0242001c7a780310a51012e02c845100524f5400280a900ba116c01380490a8a1a0c07e80450c2600940b8402988a2017401440458126338a002c05900ba45940a1868b0d0e1a0c0988049012603f400280230b1e03dc15083c51d2603145a18e0301be37bc05a80b3021e096431d400580b2024c02480c7040a07c47a380048063143405740298186004c4c1401f81a2036c071400b810a002c2b58eec8037044404040138036004c025810c8027004c025801a8027016405380130b9a173c2a28029017a032402482770089004e065801b01f6015c0639125006203bc00e90c700a21b3c369864709d2007c2a281c90d062d9412680d300aa25541e78013008601dc3498112802709343b2801280ab031c011401f80a21b3c00d854100aa058c00f805e80ab0144367801b02c60272028c0a7018e006c077803101f6431c27b80cb04b6449405d86128097058c02a401b814e01e400d8497018e0154016805700c600fe09080068037184c03f804b014e0234367805f007e02b4028834b0d16019c03080b900fa015c06580c7005a44940a48263000a139400d407f80ce031c66740518096018432380a700fa093402580610c7e191c0648067055a029c1a2805080cf012c030803f0da600a4016801d0cfa0234018895912aa1a340338d95015900fe01f8061814e01f4863403f811a012c36980a700fa00a4016801d0cfa031c06486470c7e01fc043806101ee163c01f864700fa093405c8ef50c9600ac91140878096029c03e86470c7e0fdc03fc0c7019201fc1568c6c8097012c136801d006200a44bb802d0cfa023402b868d0a820dd4079404b8096015c06385410455018e0a4800480a301f41268029005a007433e80eb01d22524118404b80520074018926112b2024c02586d50162027a00dc057005a040c32981310035012e02a8057014e00b40638149000a0484049808d00620074014926112b2008c03080c90096) (ReplayFast.packedGroup 4 0x68c0008ca301ce002c08e8035020e00848098c530bb63152010cc9d01fe316a005c0210539002603c8019139e111c9ee80cf021a115c2a285390d06115400280c100660854159802f0056024c05380d70046002c2518031073e33441e1829b0dca002417181a3000200dc6318c59194e03fc64d4037806e00d408380390e763f54093803d18ad00e60ee81070d6a0e0c09d403598de31c407f8c508003348467c806d0e1a1c3c3bb871b1faa02540008127020e339c67482fb206d00c66cd8058805f055402c402b82ce0162012c06f00b1008665e8bad1965006602c816100b200ac03d807d004a431c00c806f0a8a00841d7402580f20164015806f00fa025c0b080050a8a454c78e80c1004a25e417082d501d6360a015c05902d6029a010c04d00490036294803a8017024c032400581fa0164002800b013e003422d84510052017404b861320ae1b5405493d509de001c0908545004a00ba006c05d001a01ac00a8051000e030c009812108c20eba006c00b000a01c402c8049001a1a4c3ac882b1f221ee401080f90eca03b405f85dd03121022010c417196d003602c824d009201a40218a0f140e026c5088765186a1bd2005c00500e2002c035824d001a04840108043140e026c3b2805a804301640248098801b002c002800d0056)) (q (ReplayFast.packedGroup 3 0x4f40b8400b80360014060801100f203f4309801900ba16dc075800b0116383c0138109008a18140b8865d0082005c006401180ba01cc023801327a9002e03c808b1c1e002c349805d000a03f407580c1021216dc33b86048017002c07e40038116024c03c801f004607d4001400b8c2601e404580930013022405b84a7000a0304007802d008a000600084a3007e05c2000c455088e115c06785450a7201e400280c1006600240008297053603a2000c447019e04342a28683000a115c29c8455018200cc0048215056600bc01580790d16006404980a1014e035c011810501aa128c1cf83f919a20f0c00880ab05c2) (q (ReplayFast.packedGroup 2 0x74016804f286e0002003c025001201e430980050182000c04980530242454c29080068013000c049815d0009000e07e800908b6005401f800900f20094002807d0116024c08685450046000c230868b019a04641d7400980f2022c049800900f2022c02e800501fa030430980190022002c06380290b1e) (ReplayFast.packedGroup 0 0xfd0002129c12580108003009400480790006001c00280c1001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32965 : (runProg 6 (evenMask 217) (s32965,get4 s32965 0) p32965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h48 h52 h54 h56 h61 h64 h76 h84 h90 h98 h106 h107 h110 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32965 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u48 Z778 48),(R Z4913 u84 84),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1606,Z5741,Z1606,Z1606⟩,⟨Z2663,Z7440,Z2663,Z2663⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4062,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z982,(R (R Z5093 u84 84) u107 107),Z982,Z982⟩,⟨(R Z1813 u107 107),(R Z6788 u40 40),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2955 121),(R Z7613 u40 40),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4259 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R Z5280 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),Z6939,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3323,(R Z7845 u40 40),Z3323,Z3323⟩⟩,⟨⟨Z618,Z4439,Z618,Z618⟩,⟨Z1384,(R Z5476 u107 107),Z1384,Z1384⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7225 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4954,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1649,Z5858,Z1649,Z1649⟩,⟨(R (R Z2743 u54 54) u61 61),Z7494,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z288,(R Z4123 u84 84),Z288,Z288⟩,⟨Z1060,(R (R Z5129 u84 84) u107 107),Z1060,Z1060⟩,⟨(R u98 Z1855 98),Z6832,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u57 Z3034 57),(R Z7668 u40 40),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,(R Z4295 u90 90),Z440,Z440⟩,⟨(R u56 Z1191 56),(R Z5325 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6987 u40 40),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3378⟩,⟨⟨Z651,Z4498,Z651,Z651⟩,⟨Z1461,Z5526,Z1461,Z1461⟩,⟨(R (R u48 (R (R Z2480 u40 40) u46 46) 48) u64 64),(R Z7290 u52 52),(R (R u48 (R (R Z2480 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u40 40) u46 46) 48) u64 64)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z882,(R Z5024 u107 107),Z882,Z882⟩,⟨(R u65 Z1701 65),(R Z6493 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2807 126),(R Z7525 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4166 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5185 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1899,(R (R Z6876 u40 40) u52 52),Z1899,Z1899⟩,⟨Z3117,(R Z7726 u40 40),Z3117,Z3117⟩⟩,⟨⟨Z519,Z4340,Z519,Z519⟩,⟨(R u57 Z1239 57),(R (R Z5364 u90 90) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z7032 u52 52),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,Z3428⟩,⟨⟨(R Z700 u110 110),(R Z4613 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1530 126),Z5593,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2560,Z7332,Z2560,Z2560⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3873,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z938,(R Z5067 u84 84),Z938,Z938⟩,⟨(R u106 (R u98 Z1758 98) 106),(R Z6743 u40 40),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R Z2874 u120 120),Z7581,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z334,Z4203,Z334,Z334⟩,⟨Z1119,Z5233,Z1119,Z1119⟩,⟨(R (R (R (R Z1950 u34 34) u40 40) u46 46) u54 54),(R Z6899 u52 52),(R (R (R (R Z1950 u34 34) u40 40) u46 46) u54 54),(R (R (R (R Z1950 u34 34) u40 40) u46 46) u54 54)⟩,⟨(R u127 Z3255 127),Z7778,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4387 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1352,(R Z5406 u90 90),Z1352,Z1352⟩,⟨(R u106 Z2282 106),Z7174,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3489⟩,⟨⟨Z728,Z4687,Z728,Z728⟩,⟨(R Z1577 u63 63),Z5648,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2640,(R Z7393 u52 52),Z2640,Z2640⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z790 76),Z4929,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5791 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2695,(R (R Z7451 u28 28) u52 52),Z2695,Z2695⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4076,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1028,(R Z5100 u84 84),Z1028,Z1028⟩,⟨(R Z1817 u107 107),Z6799,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2962 121),(R Z7618 u40 40),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4264 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),Z5287,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),(R Z6954 u40 40),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3339⟩,⟨⟨Z626,Z4450,Z626,Z626⟩,⟨Z1388,Z5483,Z1388,Z1388⟩,⟨Z2401,(R Z7248 u28 28),Z2401,Z2401⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3805,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z4964,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1654,Z6057,Z1654,Z1654⟩,⟨Z2755,Z7501,Z2755,Z2755⟩⟩,⟨⟨Z294,(R Z4130 u84 84),Z294,Z294⟩,⟨Z1070,(R Z5134 u84 84),Z1070,Z1070⟩,⟨Z1861,(R Z6837 u52 52),Z1861,Z1861⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7692 u28 28) u40 40),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4307 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u56 Z1200 56),(R (R Z5343 u90 90) u107 107),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6998 u28 28),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3386⟩,⟨⟨Z657,Z4531,Z657,Z657⟩,⟨(R Z1473 u61 61),(R Z5553 u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u57 Z2515 57),Z7301,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,Z5032,Z909,Z909⟩,⟨(R u98 Z1741 98),Z6641,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R Z2821 u120 120),(R Z7530 u28 28),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4171 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1104,(R Z5196 u90 90),Z1104,Z1104⟩,⟨Z1905,Z6886,Z1905,Z1905⟩,⟨(R Z3121 u122 122),(R (R Z7736 u28 28) u40 40),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z545 u107 107),Z4351,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1274 121),(R Z5371 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2196,(R Z7077 u40 40),Z2196,Z2196⟩,Z3445⟩,⟨⟨(R Z704 u110 110),Z4630,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1542 126),Z5600,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u98 Z2592 98),Z7337,(R u98 Z2592 98),(R u98 Z2592 98)⟩,Z3645⟩⟩,⟨⟨⟨Z160,Z3877,Z160,Z160⟩,⟨Z954,(R (R Z5075 u84 84) u90 90),Z954,Z954⟩,⟨Z1768,Z6749,Z1768,Z1768⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),Z7585,(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4219 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1125,Z5241,Z1125,Z1125⟩,⟨(R u98 Z1956 98),Z6905,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7788 u40 40),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u76 Z590 76),Z4399,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1364 u28 28),Z5425,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,Z7195,Z2295,Z2295⟩,Z3501⟩,⟨⟨(R u71 Z740 71),Z4702,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1581,(R Z5674 u107 107),Z1581,Z1581⟩,⟨Z2645,Z7407,Z2645,Z2645⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3764,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z801 76),(R Z4938 u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1637,(R Z5805 u107 107),Z1637,Z1637⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7472 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z266,Z4100,Z266,Z266⟩,⟨Z1046,(R Z5111 u84 84),Z1046,Z1046⟩,⟨(R u98 Z1845 98),(R Z6808 u28 28),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7626 u40 40),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4278 u90 90) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),Z5305,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),Z6965,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3353⟩,⟨⟨Z632,Z4463,Z632,Z632⟩,⟨Z1392,Z5497,Z1392,Z1392⟩,⟨(R u127 Z2441 127),(R Z7260 u40 40),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3818,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,Z4983,Z859,Z859⟩,⟨Z1658,Z6281,Z1658,Z1658⟩,⟨Z2764,(R Z7512 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z298,(R Z4136 u84 84),Z298,Z298⟩,⟨Z1075,(R (R Z5159 u84 84) u107 107),Z1075,Z1075⟩,⟨Z1871,(R Z6851 u40 40),Z1871,Z1871⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7713 u40 40),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4318,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1222,(R Z5348 u90 90),Z1222,Z1222⟩,⟨(R u57 Z2097 57),(R Z7017 u40 40),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3413⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4548,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1485,Z5573,Z1485,Z1485⟩,⟨(R u121 Z2541 121),(R Z7310 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3610⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3859,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R (R Z914 u84 84) u90 90),Z5052,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z6714,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨Z2838,(R Z7557 u40 40),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z326 71),(R Z4182 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,(R Z5204 u90 90),Z1108,Z1108⟩,⟨Z1920,Z6890,Z1920,Z1920⟩,⟨(R u126 Z3203 126),(R (R Z7754 u28 28) u40 40),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z576 76),Z4363,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1280 121),(R (R Z5386 u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,(R Z7123 u40 40),Z2207,Z2207⟩,Z3454⟩,⟨⟨(R u7 Z713 7),Z4643,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1554,(R Z5621 u107 107),Z1554,Z1554⟩,⟨(R u98 Z2605 98),Z7347,(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3654⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3927,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z964 u84 84),(R (R Z5082 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1779,Z6753,Z1779,Z1779⟩,⟨(R u57 Z2935 57),(R Z7590 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4235,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,Z5250,Z1129,Z1129⟩,⟨(R u98 Z1963 98),Z6918,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7824 u40 40),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4408,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1370,Z5441,Z1370,Z1370⟩,⟨(R (R Z2318 u46 46) u61 61),Z7204,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3509⟩,⟨⟨(R u71 Z748 71),Z4715,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1588 127),Z5681,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2649,(R Z7418 u40 40),Z2649,Z2649⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z4944 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1642,Z5826,Z1642,Z1642⟩,⟨Z2719,(R (R Z7481 u40 40) u52 52),Z2719,Z2719⟩⟩,⟨⟨Z270,Z4114,Z270,Z270⟩,⟨Z1051,(R Z5119 u84 84),Z1051,Z1051⟩,⟨Z1849,(R Z6816 u52 52),Z1849,Z1849⟩,⟨(R u57 Z3021 57),(R Z7641 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4284 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),(R (R Z5318 u90 90) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),(R Z6980 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3372⟩,⟨⟨Z646,Z4482,Z646,Z646⟩,⟨(R u76 Z1430 76),Z5509,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),(R Z7278 u40 40),(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z873,Z5000,Z873,Z873⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z6409 u28 28),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R Z2770 u125 125),Z7518,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4147 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,(R Z5166 u84 84),Z1082,Z1082⟩,⟨Z1893,(R Z6867 u52 52),Z1893,Z1893⟩,⟨Z3104,Z7719,Z3104,Z3104⟩⟩,⟨⟨(R Z514 u12 12),(R Z4335 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1232 u120 120),(R Z5357 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7027 u40 40),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3422⟩,⟨⟨Z684,(R Z4600 u107 107),Z684,Z684⟩,⟨(R Z1496 u125 125),Z5587,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2548 121),Z7320,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3863,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z919,(R Z5060 u84 84),Z919,Z919⟩,⟨(R u98 Z1754 98),Z6728,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u127 Z2865 127),Z7567,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4195,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1113,Z5214,Z1113,Z1113⟩,⟨Z1924,Z6895,Z1924,Z1924⟩,⟨(R u127 Z3244 127),(R (R (R Z7761 u28 28) u40 40) u52 52),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u76 Z580 76),Z4374,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5393 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u48 Z2247 48),(R Z7163 u40 40),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3465⟩,⟨⟨(R u7 Z720 7),Z4676,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1559,Z5628,Z1559,Z1559⟩,⟨Z2630,(R Z7378 u40 40),Z2630,Z2630⟩,Z3666⟩⟩,⟨⟨⟨Z194,Z4056,Z194,Z194⟩,⟨Z969,(R Z5088 u84 84),Z969,Z969⟩,⟨Z1790,Z6761,Z1790,Z1790⟩,⟨(R u57 Z2945 57),(R Z7594 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4254 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R Z5259 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,Z6923,Z1977,Z1977⟩,⟨Z3318,(R (R Z7835 u40 40) u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z598 76),Z4427,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1376,Z5458,Z1376,Z1376⟩,⟨Z2334,Z7216,Z2334,Z2334⟩,Z3519⟩,⟨⟨Z761,(R Z4906 u84 84),Z761,Z761⟩,⟨(R u127 Z1594 127),Z5703,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2658,(R Z7429 u40 40),Z2658,Z2658⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z779 u12 12),(R Z4915 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1614,Z5745,Z1614,Z1614⟩,⟨Z2664,Z7441,Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4064,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5094 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1814,Z6790,Z1814,Z1814⟩,⟨(R u121 Z2956 121),Z7614,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z386,(R Z4260 u90 90),Z386,Z386⟩,⟨(R u7 Z1148 7),(R Z5281 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),(R Z6941 u40 40),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3326,(R (R Z7846 u40 40) u52 52),Z3326,Z3326⟩⟩,⟨⟨Z620,Z4440,Z620,Z620⟩,⟨Z1385,(R Z5477 u107 107),Z1385,Z1385⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7228 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R Z4957 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1650,Z5864,Z1650,Z1650⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7496 u40 40),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z289,(R (R Z4126 u84 84) u90 90),Z289,Z289⟩,⟨Z1062,(R Z5130 u84 84),Z1062,Z1062⟩,⟨(R u98 Z1856 98),(R Z6834 u40 40),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7683 u52 52),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z446,(R Z4296 u90 90),Z446,Z446⟩,⟨Z1193,(R Z5328 u90 90),Z1193,Z1193⟩,⟨(R Z2078 u112 112),(R Z6990 u52 52),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3382⟩,⟨⟨Z652,Z4506,Z652,Z652⟩,⟨(R (R Z1469 u30 30) u61 61),Z5530,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2507,Z7293,Z2507,Z2507⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3832,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z885,(R Z5027 u107 107),Z885,Z885⟩,⟨(R u65 Z1703 65),(R Z6513 u40 40),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2815 126),(R (R Z7526 u28 28) u40 40),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4167 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5188 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1900,Z6878,Z1900,Z1900⟩,⟨(R Z3118 u122 122),Z7727,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z522 76),Z4346,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u57 Z1242 57),(R Z5365 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 (R u98 Z2177 98) 106),(R Z7048 u40 40),(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,Z3430⟩,⟨⟨(R Z701 u110 110),(R Z4614 u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1535 126),Z5594,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2581 u34 34) u52 52) u54 54),(R Z7333 u28 28),(R (R (R Z2581 u34 34) u52 52) u54 54),(R (R (R Z2581 u34 34) u52 52) u54 54)⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3874,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z940,(R Z5069 u84 84),Z940,Z940⟩,⟨(R u98 Z1761 98),Z6745,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),Z7582,(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4206,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1121,Z5235,Z1121,Z1121⟩,⟨(R u98 Z1951 98),Z6900,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u127 Z3256 127),Z7779,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4388 u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1358,(R Z5410 u90 90),Z1358,Z1358⟩,⟨(R u106 (R u76 Z2283 76) 106),(R Z7178 u28 28),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3495⟩,⟨⟨(R u71 Z733 71),Z4688,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1578 u63 63),(R Z5654 u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2642,Z7404,Z2642,Z2642⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z795 76),Z4931,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1633,(R Z5794 u107 107),Z1633,Z1633⟩,⟨Z2700,Z7454,Z2700,Z2700⟩⟩,⟨⟨Z247,(R Z4087 u107 107),Z247,Z247⟩,⟨Z1030,(R Z5103 u84 84),Z1030,Z1030⟩,⟨Z1818,(R Z6801 u40 40),Z1818,Z1818⟩,⟨(R u121 Z2963 121),(R Z7623 u40 40),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4266 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),Z5288,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),(R Z6957 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3341⟩,⟨⟨Z628,Z4451,Z628,Z628⟩,⟨Z1389,Z5484,Z1389,Z1389⟩,⟨(R u48 Z2402 48),(R Z7250 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),Z4967,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1655,(R Z6081 u40 40),Z1655,Z1655⟩,⟨Z2757,(R Z7502 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z295,(R Z4131 u84 84),Z295,Z295⟩,⟨Z1072,(R Z5136 u84 84),Z1072,Z1072⟩,⟨Z1862,(R (R Z6843 u28 28) u40 40),Z1862,Z1862⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7693 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z4308 u90 90),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u56 Z1202 56),(R Z5344 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z6999 u28 28) u52 52),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3388⟩,⟨⟨Z663,Z4535,Z663,Z663⟩,⟨Z1475,(R Z5557 u107 107),Z1475,Z1475⟩,⟨(R u57 Z2518 57),Z7307,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5034,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u106 (R u98 Z1743 98) 106),(R Z6673 u40 40),(R u106 (R u98 Z1743 98) 106),(R u106 (R u98 Z1743 98) 106)⟩,⟨Z2825,Z7532,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),(R Z4172 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,(R (R Z5199 u90 90) u107 107),Z1105,Z1105⟩,⟨Z1911,Z6887,Z1911,Z1911⟩,⟨(R Z3123 u122 122),(R (R Z7739 u28 28) u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z573 76),Z4352,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1276 121),(R (R Z5382 u90 90) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R Z7090 u40 40),Z2198,Z2198⟩,Z3446⟩,⟨⟨Z705,Z4631,Z705,Z705⟩,⟨(R u126 Z1546 126),Z5606,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u98 Z2596 98),(R Z7338 u40 40),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3647⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3878,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z956,(R (R Z5076 u84 84) u90 90),Z956,Z956⟩,⟨Z1770,Z6750,Z1770,Z1770⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R Z7586 u52 52),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4220 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1126,Z5243,Z1126,Z1126⟩,⟨(R u98 Z1957 98),Z6910,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7792 u52 52),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u76 Z591 76),Z4400,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1365 u28 28),Z5429,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,(R Z7197 u40 40),Z2310,Z2310⟩,Z3503⟩,⟨⟨(R u71 Z742 71),Z4703,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1583 127),(R Z5675 u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2646,Z7408,Z2646,Z2646⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z808 u112 112),(R Z4939 u90 90),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1638,(R Z5809 u107 107),Z1638,Z1638⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7474 u40 40),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z267,Z4103,Z267,Z267⟩,⟨Z1047,(R Z5113 u84 84),Z1047,Z1047⟩,⟨(R u98 Z1846 98),Z6811,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7633 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4279 u90 90) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),Z5308,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),(R Z6966 u40 40),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3355⟩,⟨⟨Z635,Z4470,Z635,Z635⟩,⟨Z1393,Z5499,Z1393,Z1393⟩,⟨(R u127 Z2443 127),(R Z7273 u40 40),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3822,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,Z4989,Z864,Z864⟩,⟨(R u1 Z1672 1),Z6305,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2766 u125 125),Z7515,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4138 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,(R (R Z5160 u84 84) u107 107),Z1076,Z1076⟩,⟨Z1873,(R Z6864 u40 40),Z1873,Z1873⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7715,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4319,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R Z1229 u84 84),(R Z5350 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2099 57),Z7019,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3415⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4592 u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1487,Z5575,Z1487,Z1487⟩,⟨(R u121 Z2542 121),Z7313,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3860,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z915 u90 90),(R (R Z5057 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u98 Z1750 98),Z6718,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R Z2851 u63 63),(R Z7558 u40 40),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4183 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1109,(R Z5206 u90 90),Z1109,Z1109⟩,⟨Z1921,(R Z6891 u28 28),Z1921,Z1921⟩,⟨(R u126 Z3208 126),(R (R Z7757 u28 28) u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4364,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1282 u90 90),(R (R Z5388 u90 90) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2210,(R (R Z7132 u28 28) u40 40),Z2210,Z2210⟩,Z3455⟩,⟨⟨(R u7 Z714 7),Z4644,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1555,(R Z5623 u107 107),Z1555,Z1555⟩,⟨(R Z2608 u122 122),(R Z7356 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3661⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z3939 u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z966 u84 84),(R (R Z5083 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1782,Z6758,Z1782,Z1782⟩,⟨(R u57 Z2936 57),(R Z7591 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4239,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),Z5252,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1966,Z6919,Z1966,Z1966⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7825 u40 40) u52 52),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4415,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1372,(R Z5445 u107 107),Z1372,Z1372⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7205 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3510⟩,⟨⟨(R u71 Z749 71),Z4716,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1589 127),Z5685,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2651,Z7419,Z2651,Z2651⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z819 1),(R Z4946 u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1643,Z5830,Z1643,Z1643⟩,⟨Z2735,Z7483,Z2735,Z2735⟩⟩,⟨⟨Z272,Z4115,Z272,Z272⟩,⟨Z1054,(R Z5121 u84 84),Z1054,Z1054⟩,⟨Z1850,Z6826,Z1850,Z1850⟩,⟨(R u57 Z3022 57),(R Z7646 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4290 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,(R Z5319 u90 90),Z1182,Z1182⟩,⟨Z2024,(R Z6982 u28 28),Z2024,Z2024⟩,Z3373⟩,⟨⟨Z647,Z4490,Z647,Z647⟩,⟨(R u76 Z1439 76),Z5513,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z7283 u40 40),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z875,Z5010,Z875,Z875⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z6429 u40 40),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2771 u125 125),Z7519,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4154 u84 84) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R Z5167 u84 84),Z1088,Z1088⟩,⟨Z1894,(R Z6869 u40 40),Z1894,Z1894⟩,⟨Z3106,(R Z7723 u40 40),Z3106,Z3106⟩⟩,⟨⟨(R Z515 u12 12),(R Z4336 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5358 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),(R Z7028 u40 40),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3424⟩,⟨⟨Z686,(R Z4602 u107 107),Z686,Z686⟩,⟨(R Z1497 u125 125),(R Z5589 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2550 121),(R Z7322 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z922,(R Z5061 u84 84),Z922,Z922⟩,⟨(R u106 (R u98 Z1755 98) 106),Z6730,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u127 Z2866 127),(R Z7568 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4196,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,Z5216,Z1114,Z1114⟩,⟨(R (R (R (R Z1945 u34 34) u40 40) u46 46) u54 54),(R Z6896 u40 40),(R (R (R (R Z1945 u34 34) u40 40) u46 46) u54 54),(R (R (R (R Z1945 u34 34) u40 40) u46 46) u54 54)⟩,⟨(R u127 Z3246 127),(R (R Z7766 u28 28) u52 52),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u76 Z581 76),Z4376,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1312 u28 28),(R Z5395 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u48 Z2248 48),(R Z7164 u40 40),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3469⟩,⟨⟨(R u7 Z722 7),Z4678,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1564,Z5630,Z1564,Z1564⟩,⟨Z2632,Z7384,Z2632,Z2632⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4058 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z971,(R Z5089 u84 84),Z971,Z971⟩,⟨Z1791,(R Z6762 u52 52),Z1791,Z1791⟩,⟨(R u57 Z2946 57),(R (R Z7595 u28 28) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4255 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),Z5266,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),Z6925,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3319,(R Z7836 u40 40),Z3319,Z3319⟩⟩,⟨⟨Z599,(R Z4434 u107 107),Z599,Z599⟩,⟨Z1377,Z5462,Z1377,Z1377⟩,⟨Z2336,(R Z7217 u28 28),Z2336,Z2336⟩,Z3521⟩,⟨⟨(R u48 Z768 48),(R Z4907 u84 84),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u127 Z1595 127),(R Z5719 u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2660,(R Z7434 u28 28),Z2660,Z2660⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z785 76),(R Z4919 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5748,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2665,(R Z7446 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4067,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,(R Z5096 u84 84),Z1023,Z1023⟩,⟨(R Z1815 u107 107),Z6795,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2957 121),Z7615,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R Z4262 u90 90),Z387,Z387⟩,⟨(R u7 Z1149 7),(R Z5283 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),Z6948,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3333,(R (R Z7848 u40 40) u52 52),Z3333,Z3333⟩⟩,⟨⟨Z621,Z4446,Z621,Z621⟩,⟨Z1386,(R Z5479 u107 107),Z1386,Z1386⟩,⟨(R (R Z2346 u110 110) u125 125),Z7241,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3801,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),Z4958,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1652,(R Z6009 u40 40),Z1652,Z1652⟩,⟨Z2748,Z7497,Z2748,Z2748⟩⟩,⟨⟨Z290,(R (R Z4127 u84 84) u90 90),Z290,Z290⟩,⟨Z1064,(R Z5132 u84 84),Z1064,Z1064⟩,⟨(R u98 Z1857 98),Z6835,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u121 Z3046 121),(R Z7690 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4299 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u56 Z1195 56),(R Z5338 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2079 u120 120),(R Z6995 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3384⟩,⟨⟨Z653,Z4508,Z653,Z653⟩,⟨(R (R Z1470 u30 30) u61 61),Z5536,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z7295,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z887,Z5030,Z887,Z887⟩,⟨(R u65 Z1704 65),(R (R Z6549 u28 28) u40 40),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2816 126),(R Z7528 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4168 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5193 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1902,Z6884,Z1902,Z1902⟩,⟨(R Z3119 u122 122),(R Z7728 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z525 76),Z4347,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u57 Z1245 57),(R Z5367 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z7054,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3441⟩,⟨⟨(R Z702 u110 110),(R Z4615 u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1536 126),Z5596,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2582 u52 52) u54 54),Z7334,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,(R Z5071 u84 84),Z942,Z942⟩,⟨Z1765,Z6747,Z1765,Z1765⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7583 u40 40),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4208,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1123,(R Z5238 u107 107),Z1123,Z1123⟩,⟨Z1953,Z6901,Z1953,Z1953⟩,⟨(R u127 Z3257 127),(R Z7780 u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z588 76),Z4390,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1359,(R Z5413 u90 90),Z1359,Z1359⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z7183 u40 40),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,Z3498⟩,⟨⟨(R u71 Z736 71),Z4695,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1579 u63 63),Z5661,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2643,Z7405,Z2643,Z2643⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z796 76),Z4935,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1634,(R Z5802 u107 107),Z1634,Z1634⟩,⟨Z2706,(R Z7456 u40 40),Z2706,Z2706⟩⟩,⟨⟨Z261,Z4091,Z261,Z261⟩,⟨Z1032,(R (R Z5106 u84 84) u107 107),Z1032,Z1032⟩,⟨Z1827,Z6802,Z1827,Z1827⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7624 u40 40),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4268 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),Z5290,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),(R Z6961 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3351⟩,⟨⟨Z629,Z4454,Z629,Z629⟩,⟨Z1390,Z5486,Z1390,Z1390⟩,⟨(R u48 Z2403 48),(R (R Z7252 u28 28) u40 40),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3808,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z4971,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1656,(R Z6213 u40 40),Z1656,Z1656⟩,⟨Z2758,Z7505,Z2758,Z2758⟩⟩,⟨⟨Z296,(R Z4134 u84 84),Z296,Z296⟩,⟨Z1073,(R Z5146 u84 84),Z1073,Z1073⟩,⟨Z1863,(R Z6844 u28 28),Z1863,Z1863⟩,⟨(R u121 Z3059 121),(R (R Z7695 u28 28) u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u106 Z473 106),Z4315,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1203,(R Z5346 u90 90),Z1203,Z1203⟩,⟨Z2083,(R Z7004 u40 40),Z2083,Z2083⟩,Z3390⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4539,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1479,Z5560,Z1479,Z1479⟩,⟨(R u121 Z2535 121),Z7308,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3606⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3854,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z912 u84 84) u90 90),Z5045,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u98 Z1744 98),Z6705,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u56 Z2826 56),(R Z7534 u40 40),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4174 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1106,(R Z5200 u90 90),Z1106,Z1106⟩,⟨Z1914,Z6888,Z1914,Z1914⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z7749 u28 28) u40 40),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),Z4356,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1277 121),(R (R Z5384 u90 90) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2202,(R Z7097 u28 28),Z2202,Z2202⟩,Z3447⟩,⟨⟨(R u7 Z707 7),Z4636,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1547 u90 90),(R Z5619 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u98 Z2598 98),Z7342,(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3649⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3879,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z958,(R (R (R Z5079 u84 84) u90 90) u107 107),Z958,Z958⟩,⟨Z1771,Z6751,Z1771,Z1771⟩,⟨(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),Z7587,(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4224,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1127,Z5245,Z1127,Z1127⟩,⟨Z1960,Z6911,Z1960,Z1960⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7818 u40 40),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u76 Z592 76),Z4403,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1368,Z5431,Z1368,Z1368⟩,⟨Z2313,Z7198,Z2313,Z2313⟩,Z3505⟩,⟨⟨(R u71 Z745 71),Z4704,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1585,(R Z5676 u107 107),Z1585,Z1585⟩,⟨Z2647,(R Z7413 u28 28),Z2647,Z2647⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R Z4940 u90 90),Z811,Z811⟩,⟨Z1640,(R Z5812 u107 107),Z1640,Z1640⟩,⟨(R (R Z2717 u84 84) u120 120),Z7475,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z268,Z4108,Z268,Z268⟩,⟨Z1049,(R Z5115 u84 84),Z1049,Z1049⟩,⟨(R u98 Z1847 98),(R Z6813 u40 40),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z3018,Z7636,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),(R Z4282 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R Z5314 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),(R Z6972 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3357⟩,⟨⟨Z641,(R Z4478 u107 107),Z641,Z641⟩,⟨(R u76 Z1426 76),Z5501,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2449 u107 107) u112 112),Z7274,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3566⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨Z866,(R Z4993 u107 107),Z866,Z866⟩,⟨(R u98 (R u65 Z1689 65) 98),Z6357,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2767 u125 125),Z7516,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4139 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,(R (R Z5161 u84 84) u107 107),Z1077,Z1077⟩,⟨Z1876,Z6865,Z1876,Z1876⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7716 u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u106 Z484 106),Z4322,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5354 u90 90) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7020 u52 52),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3417⟩,⟨⟨Z680,(R Z4598 u107 107),Z680,Z680⟩,⟨Z1490,Z5579,Z1490,Z1490⟩,⟨(R u121 Z2544 121),Z7314,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5058 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z6724,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u127 Z2862 127),(R (R Z7559 u40 40) u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4184 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1110,Z5210,Z1110,Z1110⟩,⟨Z1922,Z6892,Z1922,Z1922⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z7759 u28 28) u40 40),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u76 Z578 76),Z4370,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5391 u90 90),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2212,(R Z7153 u40 40),Z2212,Z2212⟩,Z3456⟩,⟨⟨(R u7 Z716 7),Z4674,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1556,Z5626,Z1556,Z1556⟩,⟨Z2613,(R (R Z7357 u28 28) u40 40),Z2613,Z2613⟩,Z3663⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3966,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z967 u84 84),(R (R Z5084 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1787,(R Z6759 u40 40),Z1787,Z1787⟩,⟨(R u57 Z2939 57),(R (R Z7592 u28 28) u40 40),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4247,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),Z5254,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u98 Z1969 98),Z6920,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u126 Z3303 126),(R Z7828 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4416,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1373,Z5448,Z1373,Z1373⟩,⟨(R (R Z2320 u46 46) u61 61),Z7208,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3512⟩,⟨⟨(R u71 Z751 71),(R Z4904 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1590,Z5696,Z1590,Z1590⟩,⟨Z2652,Z7420,Z2652,Z2652⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z4948 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1644,Z5833,Z1644,Z1644⟩,⟨(R (R Z2740 u54 54) u61 61),Z7490,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z284,Z4116,Z284,Z284⟩,⟨Z1056,(R Z5125 u84 84),Z1056,Z1056⟩,⟨Z1851,Z6828,Z1851,Z1851⟩,⟨(R u57 Z3032 57),(R (R Z7647 u28 28) u40 40),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4291 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1184,(R Z5321 u90 90),Z1184,Z1184⟩,⟨Z2057,Z6985,Z2057,Z2057⟩,Z3375⟩,⟨⟨Z649,Z4492,Z649,Z649⟩,⟨(R (R Z1442 u84 84) u90 90),Z5519,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64),(R Z7284 u40 40),(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z877,(R Z5021 u107 107),Z877,Z877⟩,⟨(R u65 Z1698 65),Z6437,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2803 126),(R Z7520 u52 52),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4155 u84 84) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5170 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1895,(R Z6874 u40 40),Z1895,Z1895⟩,⟨Z3114,(R Z7724 u40 40),Z3114,Z3114⟩⟩,⟨⟨(R Z517 u12 12),Z4338,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5359 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),(R (R Z7029 u40 40) u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3425⟩,⟨⟨Z689,(R Z4603 u107 107),Z689,Z689⟩,⟨(R Z1498 u125 125),Z5590,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2551 121),Z7326,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,(R (R Z5064 u84 84) u107 107),Z926,Z926⟩,⟨(R u106 (R u98 Z1756 98) 106),Z6735,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u127 Z2868 127),(R Z7573 u40 40),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4199,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1115,Z5218,Z1115,Z1115⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6897,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u127 Z3247 127),(R (R Z7768 u28 28) u52 52),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u76 Z582 76),Z4379,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5403 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u48 Z2259 48),(R (R Z7165 u40 40) u52 52),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3471⟩,⟨⟨(R u7 Z723 7),Z4679,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1565,Z5641,Z1565,Z1565⟩,⟨(R Z2634 u52 52),Z7385,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4059 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z973,(R Z5090 u84 84),Z973,Z973⟩,⟨Z1794,(R Z6774 u40 40),Z1794,Z1794⟩,⟨(R u57 Z2947 57),(R Z7596 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4256 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R Z5277 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),Z6926,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3321,(R Z7843 u40 40),Z3321,Z3321⟩⟩,⟨⟨Z609,(R Z4435 u107 107),Z609,Z609⟩,⟨Z1379,(R Z5473 u107 107),Z1379,Z1379⟩,⟨Z2339,Z7220,Z2339,Z2339⟩,Z3522⟩,⟨⟨(R u48 Z773 48),(R Z4909 u84 84),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u127 Z1597 127),(R Z5723 u107 107),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2661,Z7437,Z2661,Z2661⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z787,(R Z4921 u90 90),Z787,Z787⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5790 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2694,(R (R Z7448 u28 28) u40 40),Z2694,Z2694⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4071,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1025,(R Z5097 u84 84),Z1025,Z1025⟩,⟨(R Z1816 u107 107),(R Z6796 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2961 121),(R Z7616 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4263 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),Z5286,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),(R Z6949 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3335⟩,⟨⟨Z625,Z4447,Z625,Z625⟩,⟨Z1387,Z5482,Z1387,Z1387⟩,⟨(R Z2347 u125 125),(R Z7243 u40 40),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3803,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z4960,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1653,Z6029,Z1653,Z1653⟩,⟨Z2749,(R Z7499 u52 52),Z2749,Z2749⟩⟩,⟨⟨Z293,(R (R Z4128 u84 84) u90 90),Z293,Z293⟩,⟨Z1067,(R Z5133 u84 84),Z1067,Z1067⟩,⟨(R u98 Z1860 98),Z6836,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u121 Z3048 121),(R Z7691 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4306 u90 90),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u56 Z1197 56),(R Z5340 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z6996 u28 28) u40 40),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3385⟩,⟨⟨Z654,(R Z4520 u107 107),Z654,Z654⟩,⟨(R (R Z1472 u30 30) u61 61),Z5540,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z7300,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3594⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3835,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z897,Z5031,Z897,Z897⟩,⟨(R u106 (R u98 Z1740 98) 106),(R Z6633 u40 40),(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨(R u126 Z2818 126),(R (R Z7529 u28 28) u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4170 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1103,(R Z5195 u90 90),Z1103,Z1103⟩,⟨Z1903,Z6885,Z1903,Z1903⟩,⟨(R Z3120 u122 122),(R Z7734 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z531,Z4348,Z531,Z531⟩,⟨(R u57 Z1248 57),(R Z5369 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z7068,Z2194,Z2194⟩,Z3443⟩,⟨⟨(R Z703 u110 110),Z4626,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1541 126),(R Z5599 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2586 u34 34) u52 52) u54 54),Z7336,(R (R (R Z2586 u34 34) u52 52) u54 54),(R (R (R Z2586 u34 34) u52 52) u54 54)⟩,Z3644⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨Z943,(R (R Z5073 u84 84) u90 90),Z943,Z943⟩,⟨Z1767,Z6748,Z1767,Z1767⟩,⟨(R u56 (R (R (R Z2901 u40 40) u52 52) u54 54) 56),Z7584,(R u56 (R (R (R Z2901 u40 40) u52 52) u54 54) 56),(R u56 (R (R (R Z2901 u40 40) u52 52) u54 54) 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4211,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1124,Z5239,Z1124,Z1124⟩,⟨Z1954,Z6904,Z1954,Z1954⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7787 u40 40),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u76 Z589 76),Z4391,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1363 u28 28),Z5423,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2288 76),Z7188,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3500⟩,⟨⟨(R u71 Z739 71),Z4696,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1580,(R Z5672 u107 107),Z1580,Z1580⟩,⟨Z2644,(R Z7406 u40 40),Z2644,Z2644⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z798,(R Z4937 u90 90),Z798,Z798⟩,⟨Z1635,(R Z5803 u107 107),Z1635,Z1635⟩,⟨(R Z2713 u120 120),Z7470,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z263,Z4092,Z263,Z263⟩,⟨Z1044,(R Z5110 u84 84),Z1044,Z1044⟩,⟨(R (R (R Z1839 u34 34) u40 40) u52 52),(R Z6804 u52 52),(R (R (R Z1839 u34 34) u40 40) u52 52),(R (R (R Z1839 u34 34) u40 40) u52 52)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7625 u40 40) u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4271 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),Z5301,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),Z6964,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3352⟩,⟨⟨Z631,Z4462,Z631,Z631⟩,⟨Z1391,Z5494,Z1391,Z1391⟩,⟨(R Z2427 u63 63),(R (R Z7255 u28 28) u52 52),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3809,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),Z4977,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1657,Z6245,Z1657,Z1657⟩,⟨Z2761,(R Z7510 u52 52),Z2761,Z2761⟩⟩,⟨⟨Z297,(R Z4135 u84 84),Z297,Z297⟩,⟨Z1074,(R (R Z5157 u84 84) u107 107),Z1074,Z1074⟩,⟨Z1869,(R (R Z6846 u28 28) u52 52),Z1869,Z1869⟩,⟨Z3071,Z7698,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z477 76),Z4316,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1210,(R Z5347 u90 90),Z1210,Z1210⟩,⟨(R u57 Z2095 57),Z7016,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3412⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4547,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1481,Z5564,Z1481,Z1481⟩,⟨(R u121 Z2538 121),Z7309,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z913 u84 84),Z5049,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u106 (R u98 Z1746 98) 106),Z6713,(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨(R u56 Z2828 56),(R Z7547 u40 40),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4176 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1107,(R Z5202 u90 90),Z1107,Z1107⟩,⟨Z1919,Z6889,Z1919,Z1919⟩,⟨(R u126 Z3201 126),(R (R Z7752 u28 28) u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4362,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u121 Z1279 121),(R (R Z5385 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2204,(R Z7102 u40 40),Z2204,Z2204⟩,Z3451⟩,⟨⟨(R u7 Z710 7),Z4642,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,(R Z5620 u107 107),Z1553,Z1553⟩,⟨(R u98 Z2602 98),Z7346,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3651⟩⟩,⟨⟨⟨Z164,Z3881,Z164,Z164⟩,⟨Z961,(R (R Z5080 u84 84) u90 90),Z961,Z961⟩,⟨Z1773,Z6752,Z1773,Z1773⟩,⟨(R u57 Z2933 57),(R Z7588 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4231,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1128,(R Z5249 u107 107),Z1128,Z1128⟩,⟨(R u98 Z1962 98),(R Z6912 u40 40),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7823 u40 40),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4404,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1369,Z5435,Z1369,Z1369⟩,⟨(R (R Z2316 u46 46) u61 61),Z7202,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3506⟩,⟨⟨(R u71 Z746 71),Z4714,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1586 127),(R Z5678 u107 107),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2648,Z7416,Z2648,Z2648⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3778,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R (R Z4943 u90 90) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1641,Z5823,Z1641,Z1641⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7479 u40 40),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z269,Z4113,Z269,Z269⟩,⟨Z1050,(R (R Z5118 u84 84) u107 107),Z1050,Z1050⟩,⟨(R u98 Z1848 98),Z6814,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u57 Z3020 57),Z7637,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4283 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),(R Z5315 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),Z6976,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3359⟩,⟨⟨Z644,(R Z4480 u107 107),Z644,Z644⟩,⟨Z1427,Z5504,Z1427,Z1427⟩,⟨(R u48 Z2461 48),(R Z7276 u52 52),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z869,Z4996,Z869,Z869⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6405,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2769 u125 125),(R Z7517 u40 40),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4142 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,(R (R Z5163 u84 84) u107 107),Z1079,Z1079⟩,⟨Z1879,Z6866,Z1879,Z1879⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7718 u40 40),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z512,(R Z4334 u107 107),Z512,Z512⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5355 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7024,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3418⟩,⟨⟨Z681,(R Z4599 u107 107),Z681,Z681⟩,⟨(R Z1495 u125 125),Z5582,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2547 121),Z7316,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R Z5059 u84 84),Z917,Z917⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z6726 u40 40),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨Z2863,Z7561,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z329 71),(R Z4191 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1112,(R Z5213 u107 107),Z1112,Z1112⟩,⟨Z1923,Z6894,Z1923,Z1923⟩,⟨(R u127 Z3243 127),(R (R Z7760 u28 28) u40 40),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u76 Z579 76),Z4371,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5392 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2242,(R Z7158 u40 40),Z2242,Z2242⟩,Z3458⟩,⟨⟨(R u7 Z719 7),Z4675,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1558,Z5627,Z1558,Z1558⟩,⟨Z2629,Z7364,Z2629,Z2629⟩,Z3665⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4055,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z968 u84 84),(R (R Z5086 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1788,Z6760,Z1788,Z1788⟩,⟨(R u57 Z2941 57),(R Z7593 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4248,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),Z5256,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1974 u110 110),Z6921,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3317,(R Z7833 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z597 76),Z4422,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1375,Z5452,Z1375,Z1375⟩,⟨Z2332,(R Z7210 u40 40),Z2332,Z2332⟩,Z3517⟩,⟨⟨Z758,(R (R Z4905 u84 84) u90 90),Z758,Z758⟩,⟨(R u127 Z1592 127),Z5700,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2656,Z7427,Z2656,Z2656⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R Z4950 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1646,Z5855,Z1646,Z1646⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7491 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z287,(R Z4122 u84 84),Z287,Z287⟩,⟨Z1058,(R Z5127 u84 84),Z1058,Z1058⟩,⟨Z1854,(R Z6829 u28 28),Z1854,Z1854⟩,⟨(R u57 Z3033 57),(R (R Z7650 u28 28) u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,(R Z4294 u90 90),Z436,Z436⟩,⟨Z1187,(R Z5323 u90 90),Z1187,Z1187⟩,⟨Z2069,Z6986,Z2069,Z2069⟩,Z3376⟩,⟨⟨Z650,Z4494,Z650,Z650⟩,⟨Z1447,(R Z5523 u107 107),Z1447,Z1447⟩,⟨(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R Z7285 u40 40) u52 52),(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R u48 (R Z2479 u40 40) 48) u64 64)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z879,(R Z5023 u107 107),Z879,Z879⟩,⟨(R u65 Z1700 65),(R Z6473 u40 40),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2806 126),(R Z7524 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4156 u84 84) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1099 u54 54),(R Z5181 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1897,(R Z6875 u40 40),Z1897,Z1897⟩,⟨Z3115,(R (R Z7725 u40 40) u52 52),Z3115,Z3115⟩⟩,⟨⟨(R Z518 u12 12),Z4339,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1235,(R Z5361 u90 90),Z1235,Z1235⟩,⟨(R u106 (R u98 Z2164 98) 106),(R Z7030 u40 40),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,Z3427⟩,⟨⟨Z692,(R Z4608 u107 107),Z692,Z692⟩,⟨(R Z1499 u125 125),Z5592,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2556,(R Z7327 u40 40),Z2556,Z2556⟩,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,(R Z5065 u84 84),Z928,Z928⟩,⟨(R u98 Z1757 98),Z6741,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u127 Z2869 127),(R Z7578 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z333 71),Z4200,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1118,Z5220,Z1118,Z1118⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z6898,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R u127 Z3254 127),(R Z7777 u40 40),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4386 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1341,(R Z5404 u90 90),Z1341,Z1341⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z7168 u52 52),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3472⟩,⟨⟨(R u7 Z725 7),Z4686,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1574,Z5645,Z1574,Z1574⟩,⟨(R Z2635 u52 52),(R Z7386 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4060 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,(R Z5091 u84 84),Z976,Z976⟩,⟨Z1797,Z6780,Z1797,Z1797⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7600 u40 40),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4258 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),(R Z5279 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),Z6932,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3322,(R (R Z7844 u40 40) u52 52),Z3322,Z3322⟩⟩,⟨⟨Z615,Z4438,Z615,Z615⟩,⟨Z1381,(R Z5475 u107 107),Z1381,Z1381⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7222 u40 40),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3524⟩,⟨⟨(R u48 Z774 48),(R (R Z4912 u84 84) u107 107),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1600,Z5730,Z1600,Z1600⟩,⟨Z2662,(R Z7439 u40 40),Z2662,Z2662⟩,Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32965 ok32965)
