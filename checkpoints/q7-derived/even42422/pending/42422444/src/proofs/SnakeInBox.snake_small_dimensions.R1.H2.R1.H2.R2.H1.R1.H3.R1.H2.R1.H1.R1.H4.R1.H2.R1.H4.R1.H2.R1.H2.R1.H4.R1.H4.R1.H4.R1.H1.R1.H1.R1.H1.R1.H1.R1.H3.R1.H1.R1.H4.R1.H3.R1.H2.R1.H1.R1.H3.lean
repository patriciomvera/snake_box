import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s38123 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342703) (lf 8191210137324945391642) (lf 90117)) (node (lf 125905692565637) (lf 105564659515436) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 8486457137089800208438) (lf 48933166948361) (lf 48933166948361)) (node (lf 136354878750920) (lf 6493929528659879837704) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 109960357789828) (lf 15301640203) (lf 828755801064947750) (lf 109960357789828)) (node (lf 846771849111306380) (lf 819740897712603164) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698586323) (lf 8265123239698251857992) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 5534689831825006821388) (lf 16712130743) (lf 16712130743))) (node (node (lf 96766755176584) (lf 981879282806915079) (lf 999917876880851032) (lf 96766755176584)) (node (lf 105015642841239) (lf 954857684640038952) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765561280206010400794) (lf 9372063008604333998182) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326223) (lf 7231979437793722482700) (lf 3326223) (lf 3326223))) (node (node (lf 10478164982626875817996) (lf 123151745466379) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115490054320) (lf 8486322023603420708908) (lf 106115490054320) (lf 106115490054320)) (node (lf 12986944727638820388896) (lf 134701315129382) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522875) (lf 999880487445594132) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204359) (lf 3219847) (lf 972874282441244704) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 136351656640566) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 9371972910223507357750) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 74772159660040) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 80999653353768227677749252) (lf 954848888546885643) (lf 7969876236634862157862) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 8486276978811053899804) (lf 16040468655) (lf 16040468655)) (node (lf 121510330785989) (lf 1008922871206690900) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007261) (lf 5682272791614206427148) (lf 2007261) (lf 2007261))) (node (node (lf 7748434236364146507923) (lf 100064886964278) (lf 999906875724660804) (lf 7748434236364146507923)) (node (lf 16644513974) (lf 900825483422728232) (lf 16644513974) (lf 16644513974)) (node (lf 6241869853) (lf 1103500665089097736) (lf 6241869853) (lf 6241869853)) (node (lf 3391773) (lf 828747003763834900) (lf 3391773) (lf 3391773))) (node (node (lf 4228128799) (lf 1035947770123173978) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 8486403088396713525292) (lf 14161633475) (lf 14161633475)) (node (lf 1892579) (lf 134704671424600) (lf 1892579) (lf 1892579)) (node (lf 3342663) (lf 6494001593950499291158) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 123154362793995) (lf 828753601907441700) (lf 2483134469)) (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (node (lf 12249124504285802479684) (lf 981890277923536960) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1949872) (lf 8191102041038283653128) (lf 1949872) (lf 1949872))) (node (node (lf 647199) (lf 94567060045864) (lf 891813893100847152) (lf 647199)) (node (lf 11215908654132681310224) (lf 8265042150715703230492) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232641372183) (lf 9372062998708729348180) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204243140798) (lf 747674506507845644) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 47830836371475) (lf 1026926277217255488) (lf 47830836371475) (lf 47830836371475)) (node (lf 35738356211759) (lf 1144024264971190312) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034767) (lf 134700107169812) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 6493992585651732906004) (lf 3309863) (lf 3309863))) (node (node (lf 10625612834976808796176) (lf 1117018059967332363) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377182341) (lf 8486484153190006341676) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 134705073340496) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 7969849206241004863510) (lf 3424597) (lf 3424597)))) (node (node (node (lf 73735) (lf 13422878792) (lf 101166076264484) (lf 73735)) (node (lf 11068262641749675245580) (lf 123159932829786) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714443) (lf 9150620994035402981440) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 855758701360300040) (lf 2040053) (lf 2040053))) (node (node (lf 1695919) (lf 125353386082344) (lf 1071961177267748926) (lf 1695919)) (node (lf 1499191) (lf 8265123215508996046876) (lf 1499191) (lf 1499191)) (node (lf 12691900407449987498056) (lf 8486511200076538052698) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178761) (lf 828753600296828940) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 116557561380948) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019871287591070) (lf 1144034160575987752) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1144037465621479630) (lf 134705073340448) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3309873) (lf 882806691967041556) (lf 3309873) (lf 3309873))) (node (node (lf 15235080355) (lf 125354795368476) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 8043645207327418089526) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526599) (lf 6051198663690790535176) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408225) (lf 84667764310042) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3424627) (lf 101166075904032) (lf 155659)) (node (lf 125355399856260) (lf 119858310889516) (lf 125355399856260) (lf 125355399856260)) (node (lf 12101460473106039078920) (lf 1008906378532274230) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15235375275) (lf 675614716265152520) (lf 15235375275) (lf 15235375275))) (node (node (lf 106507) (lf 16643981319) (lf 7969786164642314584102) (lf 106507)) (node (lf 3288719399) (lf 85767678656540) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 9371927884122838220872) (lf 14698569875) (lf 14698569875)) (node (lf 1144050661371723958) (lf 6124985642184786214924) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 5570207763) (lf 1026915282100977708) (lf 7969885257028256448574) (lf 5570207763)) (node (lf 135802505322647) (lf 1026915279751708712) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 1103466580228128776) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277077) (lf 882782498147827724) (lf 3277077) (lf 3277077))) (node (node (lf 103914386186381) (lf 125351037157387) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033746499) (lf 864785692227010604) (lf 5033746499) (lf 5033746499)) (node (lf 15101313244) (lf 134702523826218) (lf 15101313244) (lf 15101313244)) (node (lf 3375425) (lf 6051225692985136201750) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3441021) (lf 118759604551712) (lf 1335435)) (node (lf 1035923583015338118) (lf 12885606464) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698537163) (lf 7822320312737077985344) (lf 14698537163) (lf 14698537163)) (node (lf 1958095) (lf 828752500516749320) (lf 1958095) (lf 1958095))) (node (node (lf 6346382602072256233604) (lf 981870489734168604) (lf 972868784883367974) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 7822239228152575868956) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237781) (lf 8265123246295321624660) (lf 121510599237781) (lf 121510599237781)) (node (lf 2089087) (lf 7969669056758351577100) (lf 2089087) (lf 2089087))) (node (node (lf 1946329093) (lf 1026920779659116598) (lf 999917870841004112) (lf 1946329093)) (node (lf 21072691242) (lf 1008911876090232872) (lf 21072691242) (lf 21072691242)) (node (lf 761941) (lf 134702523580428) (lf 761941) (lf 761941)) (node (lf 3178785) (lf 693635711844433940) (lf 3178785) (lf 3178785))) (node (node (lf 6375596059) (lf 1144034161448697946) (lf 6375596059) (lf 6375596059)) (node (lf 4899512387) (lf 8265096202707324796972) (lf 4899512387) (lf 4899512387)) (node (lf 1876069) (lf 1103512763341062206) (lf 1876069) (lf 1876069)) (node (lf 3490121) (lf 8191102048734865047574) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9463472261) (lf 10470121500) (lf 828755800930730020) (lf 9463472261)) (node (lf 11745468587) (lf 119860995244116) (lf 11745468587) (lf 11745468587)) (node (lf 5436465227) (lf 1116998268757917760) (lf 5436465227) (lf 5436465227)) (node (lf 203417570787410) (lf 7453277314084833198088) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 1187975) (lf 105562176487464) (lf 7969849220534656024624) (lf 1187975)) (node (lf 106114751766673) (lf 9371846795140289593372) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 1117012562409111638) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 882782497342226444) (lf 3195139) (lf 3195139))) (node (node (lf 10256777031044682629126) (lf 1116998268757737483) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8523341855) (lf 1117009263874179112) (lf 8523341855) (lf 8523341855)) (node (lf 69825498701903) (lf 134702523662358) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162411) (lf 738671708118220820) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 1144039659006836836) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 8486511174787770613804) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 65427854647335) (lf 5460866824533992112136) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359063) (lf 891795194960723990) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122439) (lf 14228217940) (lf 7305766427282834440228) (lf 1122439)) (node (lf 97318390292645) (lf 139652607492186) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 8043735289215570313288) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523817079) (lf 882780299124572168) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731789) (lf 136348502523944) (lf 972885284000301124) (lf 2214731789)) (node (lf 1396180759832092694) (lf 9371927859933582409756) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 136904298930377) (lf 9150612001129799385178) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293449) (lf 7453250294686092181516) (lf 3293449) (lf 3293449))) (node (node (lf 711654513434574986) (lf 1008922873824018516) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 35738356162593) (lf 1035953265466703912) (lf 35738356162593) (lf 35738356162593)) (node (lf 1144037465621381278) (lf 134702523777060) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3473717) (lf 855765298430066708) (lf 3473717) (lf 3473717))) (node (node (lf 1351717) (lf 11543085096) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 9371810780636921724982) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 135805189808295) (lf 7010429355525432049672) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342691) (lf 828753601236353050) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 792724797103849504) (lf 548883)) (node (lf 30239724216359) (lf 139649520484396) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270279) (lf 1144014369366655030) (lf 14564270279) (lf 14564270279)) (node (lf 15168258218) (lf 828747002958528520) (lf 15168258218) (lf 15168258218))) (node (node (lf 1155211) (lf 17046790270) (lf 909828290939273254) (lf 1155211)) (node (lf 4228243499) (lf 1116978477548240924) (lf 4228243499) (lf 4228243499)) (node (lf 46734814781461) (lf 9371954905720602493000) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307161176) (lf 7010429357724455305228) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10403094675) (lf 1116987274916986924) (lf 8191327250706466537534) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 864791188308672552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253867162) (lf 1103475376321282056) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293463) (lf 972854491232206860) (lf 3293463) (lf 3293463))) (node (node (lf 846763051944411276) (lf 136347495612427) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 97322144410151951708749891) (lf 8486367059599694495788) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6913040483) (lf 134701986218032) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 693636811356061718) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597603) (lf 3359103) (lf 999903577189629984) (lf 1597603)) (node (lf 26940786663461) (lf 126456722931776) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315529803) (lf 8412616123096857378880) (lf 7315529803) (lf 7315529803)) (node (lf 17114718383) (lf 738665111048454152) (lf 17114718383) (lf 17114718383))) (node (node (lf 774704907278172292) (lf 1008892087498440732) (lf 7969786166841337839658) (lf 774704907278172292)) (node (lf 35737416622125) (lf 9371765730346996776988) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834406036) (lf 8412724220483030745172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1720444884563509310) (lf 828747003226963980) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 117108525670547) (lf 900825487650652224) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559213) (lf 1144019866924613672) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 134700106776596) (lf 14832853205) (lf 14832853205)) (node (lf 3326241) (lf 765693303332274196) (lf 3326241) (lf 3326241))) (node (node (lf 10671579287) (lf 1026943869671735392) (lf 10671579287) (lf 10671579287)) (node (lf 6778593349) (lf 9371900847131911159852) (lf 6778593349) (lf 6778593349)) (node (lf 1603340847750594596) (lf 1103512763743715396) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3457357) (lf 8191147084731138834454) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000375941) (lf 11543830572) (lf 7305703376888051138596) (lf 10000375941)) (node (lf 26941055131685) (lf 136353669906516) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 8486484164185122619456) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 882806691161735176) (lf 2007219) (lf 2007219))) (node (node (lf 1302667) (lf 116557292929064) (lf 8191246178216592326704) (lf 1302667)) (node (lf 864788446912544912) (lf 8486457122796149047324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348809) (lf 1117015860944044118) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260675) (lf 6125057699778824273932) (lf 3260675) (lf 3260675))) (node (node (lf 86871553228934) (lf 954873081494143048) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200686117047) (lf 125351037157416) (lf 140200686117047) (lf 140200686117047)) (node (lf 105785658223678075989245982) (lf 1103500666028621846) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326251) (lf 7231871355800711905300) (lf 3326251) (lf 3326251))) (node (node (lf 2886000675) (lf 94568469331996) (lf 2886000675) (lf 2886000675)) (node (lf 47833655337027) (lf 9150611975841031946284) (lf 47833655337027) (lf 47833655337027)) (node (lf 15504007367) (lf 6051162634893771505672) (lf 15504007367) (lf 15504007367)) (node (lf 3359067) (lf 8191327228716233981974) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122313) (lf 14630838362) (lf 8191237164420267802660) (lf 1122313)) (node (lf 95119232770189) (lf 139653010145376) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 9150539933640156676168) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 7969885227341442498568) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473609) (lf 139646432772107) (lf 108863999836230) (lf 3288473609)) (node (lf 101717107957911) (lf 9371954881531346681884) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354006204616) (lf 9372063002007264231514) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244301) (lf 7969786150348663422988) (lf 3244301) (lf 3244301))) (node (node (lf 981871590588432522) (lf 1026937272601968724) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691421881) (lf 1144040757645852712) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690018385) (lf 134701180911652) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408183) (lf 882786896194338836) (lf 3408183) (lf 3408183))) (node (node (lf 55528357437477) (lf 704552) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453701) (lf 8265042165009354391606) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504023753) (lf 666607517010395144) (lf 15504023753) (lf 15504023753)) (node (lf 3457381) (lf 7453250302382673575962) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 972868784883023904) (lf 1138821)) (node (lf 56628540203047) (lf 12214517814) (lf 56628540203047) (lf 56628540203047)) (node (lf 119310502109321) (lf 8486511180285328752694) (lf 119310502109321) (lf 119310502109321)) (node (lf 892973) (lf 747672307484590088) (lf 892973) (lf 892973))) (node (node (lf 1155085) (lf 819740903148535836) (lf 1071957877524906022) (lf 1155085)) (node (lf 7449600047) (lf 7822194192156302082076) (lf 7449600047) (lf 7449600047)) (node (lf 12544200348022960848916) (lf 9150620998433449492552) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16711884985) (lf 666609716033650700) (lf 16711884985) (lf 16711884985))) (node (node (lf 12013723795) (lf 900819990092513334) (lf 8191246189211708604484) (lf 12013723795)) (node (lf 136902151184567) (lf 1008906378532012072) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 1103489669972656136) (lf 1810525) (lf 1810525)) (node (lf 3244315) (lf 6051225691885624573972) (lf 3244315) (lf 3244315))) (node (node (lf 990895282651824268) (lf 139647305891926) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 15235326147) (lf 900814489246040108) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 134703329247300) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 6493992586751244533782) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 972886377069330464) (lf 1409359877)) (node (lf 1333091880732508196) (lf 13422477384) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7315529797) (lf 8412670166292385923136) (lf 7315529797) (lf 7315529797)) (node (lf 17114718415) (lf 7231871349203642138632) (lf 17114718415) (lf 17114718415))) (node (node (lf 385035) (lf 1116978477548142603) (lf 891806190077001770) (lf 385035)) (node (lf 35737416572945) (lf 9371810766343270563868) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232775721031) (lf 8486529211176512684116) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204310257855) (lf 7453178237092054122508) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 116558702747794) (lf 105558888153099) (lf 116558702747794) (lf 116558702747794)) (node (lf 1564735) (lf 1008916274136809512) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 1103478675661520916) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 891794094777696276) (lf 3162407) (lf 3162407))) (node (node (lf 14966579351) (lf 1117015862219309152) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 1035922479141011500) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789637) (lf 1103512763877933126) (lf 15369789637) (lf 15369789637)) (node (lf 3260753) (lf 101165136740374) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221666949) (lf 12214951990) (lf 855785095276511268) (lf 13221666949)) (node (lf 59926403964941) (lf 15301640278) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449731143) (lf 9150593972437638709312) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 972878683709308936) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 119855827861544) (lf 891817192172601406) (lf 1433735)) (node (lf 2523172) (lf 1026906483659030556) (lf 2523172) (lf 2523172)) (node (lf 66526963769429) (lf 1144039658134208598) (lf 66526963769429) (lf 66526963769429)) (node (lf 3449251) (lf 7305649320498383061004) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 1117002666804314123) (lf 1269787) (lf 1269787)) (node (lf 140200551833759) (lf 1008926169741606952) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862863) (lf 16443179040) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522861) (lf 828755799856988180) (lf 3522861) (lf 3522861))) (node (node (lf 12013838499) (lf 116558702215196) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 9372062976718496792620) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911015) (lf 7969624018563054534664) (lf 16040911015) (lf 16040911015)) (node (lf 3539291) (lf 101165404782618) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760605864921497911300) (lf 15033171979) (lf 8191264186018032074788) (lf 79791760605864921497911300)) (node (lf 103915728511117) (lf 136354877866086) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107619411) (lf 1026930672914841672) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 999873890375827464) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 900814492534374444) (lf 999910180299456586) (lf 5436219409)) (node (lf 101717107859607) (lf 9372062967922403770396) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 9150621011627589025888) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 909828289194442764) (lf 3211535) (lf 3211535))) (node (node (lf 51129505521691) (lf 1144030862913814612) (lf 51129505521691) (lf 51129505521691)) (node (lf 869299194305118384) (lf 7822239236948668891180) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 53332287299617) (lf 134702523793446) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391803) (lf 7969885233938512265236) (lf 3391803) (lf 3391803))) (node (node (lf 6778363941) (lf 15435874344) (lf 6778363941) (lf 6778363941)) (node (lf 44535120453641) (lf 9371846809433940754486) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040037) (lf 5682272789415183171592) (lf 2040037) (lf 2040037)) (node (lf 3162479) (lf 101165405175834) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 891797393983979546) (lf 155653)) (node (lf 94569074278532) (lf 109962706092076) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852041) (lf 9150539923744552026166) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040878283) (lf 828744803935240200) (lf 16040878283) (lf 16040878283))) (node (node (lf 109960827576454) (lf 15436144742) (lf 828759099599880230) (lf 109960827576454)) (node (lf 846773498580074636) (lf 864776894657396764) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916739) (lf 8412697192288196706376) (lf 14295916739) (lf 14295916739)) (node (lf 17114783975) (lf 5682263784414951669772) (lf 17114783975) (lf 17114783975))) (node (node (lf 1204243) (lf 1008900883591462956) (lf 1071975470918910040) (lf 1204243)) (node (lf 100617327796375) (lf 94563771711528) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287405265141786) (lf 1103458883646619656) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178773) (lf 7969849200743446724620) (lf 3178773) (lf 3178773))) (node (node (lf 10478164980977407000588) (lf 123154631229526) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 9371765739143089799212) (lf 1597507) (lf 1597507)) (node (lf 123710025212121) (lf 1103500667102363686) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277119) (lf 1071938082557263892) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335431) (lf 3375485) (lf 104465953177632) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 139650191573046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107553867) (lf 9150620988537844842550) (lf 6107553867) (lf 6107553867)) (node (lf 13503584176538181550126) (lf 972852292208558088) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 86321394720901) (lf 954848892238331932) (lf 891803991053746214) (lf 86321394720901)) (node (lf 11745452199) (lf 9150359765465805717532) (lf 11745452199) (lf 11745452199)) (node (lf 121510330785941) (lf 1026937269984608340) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007229) (lf 828744804203675660) (lf 2007229) (lf 2007229))) (node (node (lf 1220629) (lf 981884783385329718) (lf 972886377069412422) (lf 1220629)) (node (lf 136352328261814) (lf 954868679756480552) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321749) (lf 1103503963624030216) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 7010456383720266088468) (lf 3440925) (lf 3440925))) (node (node (lf 6375612447) (lf 1117012562409111563) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 9150485875051465343020) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 134705074077790) (lf 15504007331) (lf 15504007331)) (node (lf 3375433) (lf 828753600967917590) (lf 3375433) (lf 3375433)))) (node (node (node (lf 2483200005) (lf 136348770959367) (lf 7305658340891777351716) (lf 2483200005)) (node (lf 3154485291) (lf 136352864600136) (lf 3154485291) (lf 3154485291)) (node (lf 12249052440094292082700) (lf 1008911876090413120) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 974947) (lf 828755799051681800) (lf 974947) (lf 974947))) (node (node (lf 647215) (lf 94567328481320) (lf 101166881570864) (lf 647215)) (node (lf 106114751783085) (lf 8412616103305648078876) (lf 106114751783085) (lf 106114751783085)) (node (lf 65426780905495) (lf 1008926169741606998) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203706269886) (lf 765688905285763084) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 47832446984211) (lf 1026926274868150283) (lf 47832446984211) (lf 47832446984211)) (node (lf 69823350956087) (lf 116554004594728) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701915) (lf 1103500665894404116) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326247) (lf 828752501322055700) (lf 3326247) (lf 3326247))) (node (node (lf 10625756950164884652048) (lf 1117018061242564708) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1026937276696404162) (lf 9150566939844758159404) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61029808365639) (lf 134706147213392) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473749) (lf 8191210135125922136086) (lf 3473749) (lf 3473749)))) (node (node (node (lf 188423) (lf 13422362635) (lf 972878685588357156) (lf 188423)) (node (lf 11068532859376786292772) (lf 125358956118106) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966972615) (lf 9371981922920320254016) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 7969849198544423469064) (lf 2007269) (lf 2007269))) (node (node (lf 7600842271574581133446) (lf 125351036780555) (lf 891820490707484740) (lf 7600842271574581133446)) (node (lf 34638307581975) (lf 8412697168098940895260) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493385) (lf 9150593986731289870426) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211529) (lf 7305658327697637818380) (lf 3211529) (lf 3211529))) (node (node (lf 87421711769747) (lf 981901273039798283) (lf 87421711769747) (lf 87421711769747)) (node (lf 9371810785588483047582) (lf 1026943867054456872) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1008928926708908190) (lf 1103473179177041956) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375413) (lf 891813891221798932) (lf 3375413) (lf 3375413))) (node (node (lf 12013887651) (lf 126454307012636) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 8412580088802280210486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 6124985639985762959368) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440993) (lf 972862187813208090) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286731) (lf 3506547) (lf 891802890870751264) (lf 286731)) (node (lf 1026915284114751620) (lf 125355869110316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 1026920777310191670) (lf 119310502125765) (lf 119310502125765)) (node (lf 15973761226) (lf 7969669054559328321544) (lf 15973761226) (lf 15973761226))) (node (node (lf 221195) (lf 16644104312) (lf 855785095410728998) (lf 221195)) (node (lf 4228259887) (lf 981870486713860124) (lf 4228259887) (lf 4228259887)) (node (lf 981901281160872082) (lf 8412724213885960978504) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2039929) (lf 6272559594774731063308) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 1026915282369413164) (lf 8191246185913173721150) (lf 1812127763)) (node (lf 135801968320663) (lf 1035922479140667432) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 134699301470216) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 7969876222341210996748) (lf 3162391) (lf 3162391))) (node (node (lf 121506572230797) (lf 125353654517846) (lf 121506572230797) (lf 121506572230797)) (node (lf 5570617411) (lf 8043645201829859950636) (lf 5570617411) (lf 5570617411)) (node (lf 15101313240) (lf 1103512761998884906) (lf 15101313240) (lf 15101313240)) (node (lf 3408193) (lf 6125012669280108625942) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3473789) (lf 130854232637472) (lf 1597579)) (node (lf 1035927981061849222) (lf 119859653066816) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698504387) (lf 900825484362317888) (lf 14698504387) (lf 14698504387)) (node (lf 1958063) (lf 7231862342004387381256) (lf 1958063) (lf 1958063))) (node (node (lf 702640716170477700) (lf 981870486713761803) (lf 999890383050244134) (lf 702640716170477700)) (node (lf 16040452263) (lf 8264961085922410414108) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 8412697198885266473044) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438225983) (lf 6051225687487578062860) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5704491029) (lf 1026920779927552054) (lf 1071975465952673872) (lf 5704491029)) (node (lf 21072691226) (lf 1026926274868150312) (lf 21072691226) (lf 21072691226)) (node (lf 6241820701) (lf 1103489670241091596) (lf 6241820701) (lf 6241820701)) (node (lf 3211553) (lf 7969687075554907602964) (lf 3211553) (lf 3211553))) (node (node (lf 4228112407) (lf 1026943867054456839) (lf 4228112407) (lf 4228112407)) (node (lf 5704818755) (lf 8412670155297269645356) (lf 5704818755) (lf 5704818755)) (node (lf 59930162520133) (lf 1103490773510832196) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195211) (lf 7305676347593705472022) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000343173) (lf 1105960) (lf 7453250307880231714852) (lf 10000343173)) (node (lf 11611234467) (lf 123159530176596) (lf 11611234467) (lf 11611234467)) (node (lf 5436465223) (lf 1144019866924793920) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 792708306576998408) (lf 2023669) (lf 2023669))) (node (node (lf 1302673) (lf 105557411561483) (lf 7305793455477668479024) (lf 1302673)) (node (lf 12953460909) (lf 8043735265026314502172) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348821) (lf 1144034160575987798) (lf 53332287348821) (lf 53332287348821)) (node (lf 3219847) (lf 891789696731185164) (lf 3219847) (lf 3219847))) (node (node (lf 10256777044239291965446) (lf 1144019867529101376) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 96114251527134608588390430) (lf 1144030862041055272) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825364451415) (lf 1103489670912180246) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 7969732111551181389844) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 1144040758250029158) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276495052932) (lf 9150593961442522431532) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400242012121219110) (lf 5534653800828964536328) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490135) (lf 7969885235038023893014) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1237127) (lf 1106006) (lf 7305793448880598712356) (lf 1237127)) (node (lf 103915728511147) (lf 125359358771296) (lf 103915728511147) (lf 103915728511147)) (node (lf 6510223433) (lf 8265096218100487585864) (lf 6510223433) (lf 6510223433)) (node (lf 8121147495) (lf 7969876220142187741192) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 136347495235595) (lf 999906881764573252) (lf 3288473613)) (node (lf 1396180759362191382) (lf 8412724189696705167388) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1117015867454554312) (lf 9371972930014716657754) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326217) (lf 7969759128750899150860) (lf 3326217) (lf 3326217))) (node (node (lf 8043492070650799079562) (lf 1008922871206674443) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028272) (lf 1117018059967332392) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144036915530023070) (lf 1103486373316771876) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3506485) (lf 7969849205141493235732) (lf 3506485) (lf 3506485))) (node (node (lf 2751766563) (lf 12885426216) (lf 2751766563) (lf 2751766563)) (node (lf 1035941177416278150) (lf 7822320307239519846454) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076870067985174806694) (lf 7231790284410349322248) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375461) (lf 8191102050933888303130) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 101166210138144) (lf 548899)) (node (lf 56628003282983) (lf 105565330604086) (lf 56628003282983) (lf 56628003282983)) (node (lf 119310502125705) (lf 8412697182392592056374) (lf 119310502125705) (lf 119310502125705)) (node (lf 130857051963562) (lf 7305604282303086018568) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1269899) (lf 85770966990876) (lf 101166210482214) (lf 1269899)) (node (lf 7449468971) (lf 1144000075715117084) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 8486529204579442917448) (lf 48933972254741) (lf 48933972254741)) (node (lf 25233924184) (lf 7231790286609372577804) (lf 25233924184) (lf 25233924184))) (node (node (lf 12013707411) (lf 1144008872412823596) (lf 7453376426261984362564) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 900819985864507432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253801626) (lf 1103478674856214536) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326231) (lf 5682272796012252938260) (lf 3326231) (lf 3326231))) (node (node (lf 990878240020267148) (lf 136348770959446) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13356277955) (lf 9150449846254446313516) (lf 13356277955) (lf 13356277955)) (node (lf 6913024067) (lf 1103500667773452336) (lf 6913024067) (lf 6913024067)) (node (lf 3547567) (lf 891795194289324054) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 891820483057057824) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 136352327729216) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436432397) (lf 9150485886046581620800) (lf 5436432397) (lf 5436432397)) (node (lf 17114718439) (lf 7969732104954111623176) (lf 17114718439) (lf 17114718439))) (node (node (lf 385041) (lf 1008892084880637963) (lf 855785095679164458) (lf 385041)) (node (lf 35737416622121) (lf 7379562406379015110684) (lf 35737416622121) (lf 35737416622121)) (node (lf 9002984002601856041108) (lf 8486511196778003169364) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1720444884026638398) (lf 7010456379322219577356) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 117108525670533) (lf 900825483422728203) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559197) (lf 954873077803057192) (lf 12953559197) (lf 12953559197)) (node (lf 14832853149) (lf 1103472078591655956) (lf 14832853149) (lf 14832853149)) (node (lf 3195173) (lf 101165002129428) (lf 3195173) (lf 3195173))) (node (node (lf 12819095707) (lf 1035951068658057312) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 981879282807259180) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603336999258325028) (lf 134703462613062) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490125) (lf 855785094336987158) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074117765) (lf 11543085067) (lf 7453277329477995986980) (lf 11074117765)) (node (lf 26941055131661) (lf 139652204838996) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 9150566950839874437184) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 891813890416492552) (lf 2023651) (lf 2023651))) (node (node (lf 1433739) (lf 116553870016523) (lf 972874282441506864) (lf 1433739)) (node (lf 12282388643) (lf 9371900838335818137628) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 1144037459110920278) (lf 66526963769431) (lf 66526963769431)) (node (lf 3318163) (lf 6272631652368769122316) (lf 3318163) (lf 3318163))) (node (node (lf 100065692762246) (lf 109960223178824) (lf 100065692762246) (lf 100065692762246)) (node (lf 140200686117039) (lf 126450683002920) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025195727) (lf 1103512760656707606) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375405) (lf 7305658332095684329492) (lf 3375405) (lf 3375405))) (node (node (lf 6644097059) (lf 100066027552796) (lf 6644097059) (lf 6644097059)) (node (lf 56629748359235) (lf 9371972904725949218860) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504007335) (lf 6124949611188743929864) (lf 15504007335) (lf 15504007335)) (node (lf 3391835) (lf 738675003700281370) (lf 3391835) (lf 3391835)))) (node (node (node (lf 40134926016521) (lf 14630469643) (lf 891802891542118436) (lf 40134926016521)) (node (lf 103915460059277) (lf 126459138850916) (lf 103915460059277) (lf 103915460059277)) (node (lf 5839167571) (lf 9371900862525073948744) (lf 5839167571) (lf 5839167571)) (node (lf 8523800663) (lf 8191246156226359771144) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957257) (lf 819749699241558060) (lf 972886383511928902) (lf 5435957257)) (node (lf 105015777091751) (lf 8486529180390187106332) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354476007624) (lf 8486529217773582450784) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260685) (lf 855785093665898508) (lf 3260685) (lf 3260685))) (node (node (lf 1286173) (lf 1117009263874179083) (lf 1286173) (lf 1286173)) (node (lf 106115691421873) (lf 1144050653250650152) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690018337) (lf 1103500666968145956) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424567) (lf 7969876226739257507860) (lf 3424567) (lf 3424567))) (node (node (lf 2751766533) (lf 14630469672) (lf 2751766533) (lf 2751766533)) (node (lf 48933166964805) (lf 8412616117599299239990) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040039) (lf 7969660047360073564168) (lf 2040039) (lf 2040039)) (node (lf 3506533) (lf 8781415875692177211418) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 101166478606368) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 123157516910646) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490495625) (lf 9150593966940080570422) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 792708304429383688) (lf 1957999) (lf 1957999))) (node (node (lf 3020038157) (lf 819740903416971292) (lf 7969849215037097885734) (lf 3020038157)) (node (lf 11879702699) (lf 774704903586414620) (lf 11879702699) (lf 11879702699)) (node (lf 12544200349672429617172) (lf 9371981927318366765128) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1121531563521802424) (lf 7969660049559096819724) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161207443) (lf 954863185621057590) (lf 8781541999571487998020) (lf 14161207443)) (node (lf 12886417590) (lf 1026920777309929512) (lf 12886417590) (lf 12886417590)) (node (lf 6510321755) (lf 1103490769484300296) (lf 6510321755) (lf 6510321755)) (node (lf 3277083) (lf 6125012668180596998164) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 1008926169741606923) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 8043681230626878980140) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 134703463465030) (lf 1876195) (lf 1876195)) (node (lf 3227975) (lf 828752501456273430) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 1105931) (lf 118753162035232) (lf 2483101701)) (node (lf 1333088032240467976) (lf 119860189937736) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436383245) (lf 8486457142587358347328) (lf 5436383245) (lf 5436383245)) (node (lf 17114718383) (lf 7305658325498614562824) (lf 17114718383) (lf 17114718383))) (node (node (lf 647179) (lf 1116978478823964700) (lf 8191327239711350259754) (lf 647179)) (node (lf 91880723694654925561987088) (lf 7822320292945868685340) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775720983) (lf 9150611997831264501844) (lf 52232775720983) (lf 52232775720983)) (node (lf 140203773386943) (lf 693631313797922828) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 116558232961156) (lf 981890277923356683) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362592311) (lf 1026930672914726952) (lf 4362592311) (lf 4362592311)) (node (lf 1008927827197329564) (lf 134702523645972) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3211559) (lf 81369229426708) (lf 3211559) (lf 3211559))) (node (node (lf 14966841503) (lf 1144037459110920203) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 1116987273641639980) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789605) (lf 1103500669518282826) (lf 15369789605) (lf 15369789605)) (node (lf 3293521) (lf 972878684648833046) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221798021) (lf 12886007872) (lf 882806693040783396) (lf 13221798021)) (node (lf 26941055082509) (lf 15435874390) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 9371954901322555981888) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 999900281473581064) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 119852807553035) (lf 104465953325118) (lf 1695879)) (node (lf 2523156) (lf 1035913683047989276) (lf 2523156) (lf 2523156)) (node (lf 66526426865737) (lf 1144040757645852758) (lf 66526426865737) (lf 66526426865737)) (node (lf 3514795) (lf 7453223273088327909388) (lf 3514795) (lf 3514795))) (node (node (lf 6107144219) (lf 1117002668079775816) (lf 6107144219) (lf 6107144219)) (node (lf 864796144030826654) (lf 1026940568519524392) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140202833862815) (lf 134703462531104) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178801) (lf 828759098391920660) (lf 3178801) (lf 3178801))) (node (node (lf 15235063971) (lf 10469687324) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 7379562420672666271798) (lf 56630687883331) (lf 56630687883331)) (node (lf 16577781959) (lf 5534689829625983565832) (lf 16577781959) (lf 16577781959)) (node (lf 3244383) (lf 855768595756744730) (lf 3244383) (lf 3244383)))) (node (node (node (lf 9740205152083120300038) (lf 15033524320) (lf 972867685371740196) (lf 9740205152083120300038)) (node (lf 103915460010125) (lf 139653412798566) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839151171) (lf 1035937872303800392) (lf 5839151171) (lf 5839151171)) (node (lf 7986667575) (lf 8191327221019652587528) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940489) (lf 900814492802809900) (lf 118759604551760) (lf 9731940489)) (node (lf 135802102669479) (lf 819749693805658152) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955625001034) (lf 9371981940512506298464) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244303) (lf 101164465651724) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 119855827861590) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624304824) (lf 819749695953223724) (lf 106115624304824) (lf 106115624304824)) (node (lf 12986944728738600517712) (lf 1103489671985922086) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440955) (lf 8191246162823429537812) (lf 3440955) (lf 3440955))) (node (node (lf 6778298373) (lf 16643981352) (lf 6778298373) (lf 6778298373)) (node (lf 48933166964745) (lf 954863182332723254) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876169) (lf 675614713043927048) (lf 1876169) (lf 1876169)) (node (lf 3244399) (lf 972878684917268506) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 747687700647411744) (lf 286725)) (node (lf 125355869642914) (lf 116559775957036) (lf 125355869642914) (lf 125355869642914)) (node (lf 12101460473106039095364) (lf 9371900852629469298742) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16040878251) (lf 7231799291609604079624) (lf 16040878251) (lf 16040878251))) (node (node (lf 109960827576452) (lf 15435874315) (lf 7305703377987562766374) (lf 109960827576452)) (node (lf 1433647) (lf 900805692213231644) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 8486484168583169130568) (lf 14295916691) (lf 14295916691)) (node (lf 17114783927) (lf 666609712812425228) (lf 17114783927) (lf 17114783927))) (node (node (lf 1543675923) (lf 1008900880973791243) (lf 7305793463174249873470) (lf 1543675923)) (node (lf 105015642742935) (lf 981879282806915112) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610379350219) (lf 1103463281693196296) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195157) (lf 8191210129628363997196) (lf 3195157) (lf 3195157))) (node (node (lf 86322065875085) (lf 125351037157383) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 7379562415175108132908) (lf 4765294659) (lf 4765294659)) (node (lf 123709958095064) (lf 1103503965637296166) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309887) (lf 8191327227616722354196) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597575) (lf 3391869) (lf 108863999754272) (lf 1597575)) (node (lf 127005875298467) (lf 109964048269376) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107521091) (lf 9371981917422762115126) (lf 6107521091) (lf 6107521091)) (node (lf 1958119) (lf 999873890375434248) (lf 1958119) (lf 1958119))) (node (node (lf 95118293082253) (lf 85770967367708) (lf 7969885243834116915238) (lf 95118293082253)) (node (lf 12819226795) (lf 7084369465202851627036) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 1035944469373567060) (lf 117112149942421) (lf 117112149942421)) (node (lf 1810621) (lf 7305586270103599759372) (lf 1810621) (lf 1810621))) (node (node (lf 1946329107) (lf 981884783653765174) (lf 999907975236288582) (lf 1946329107)) (node (lf 16644571321) (lf 105558888153128) (lf 16644571321) (lf 16644571321)) (node (lf 794717) (lf 1103463281961631756) (lf 794717) (lf 794717)) (node (lf 3490077) (lf 7231817312605183361044) (lf 3490077) (lf 3490077))) (node (node (lf 2080595991) (lf 1117012563684425818) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 9371846803936382615596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 134706147819630) (lf 1859779) (lf 1859779)) (node (lf 3424585) (lf 7305658333195195957270) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630683653) (lf 10470088732) (lf 7453232293481722200100) (lf 4630683653)) (node (lf 3020251171) (lf 139651399532616) (lf 3020251171) (lf 3020251171)) (node (lf 12249124504285399777292) (lf 1026926274868330560) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 974931) (lf 828759097586614280) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590002182) (lf 100064618266664) (lf 972878686393663536) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 8486403079600620503068) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151174) (lf 1026940568519524438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162371) (lf 101164465258508) (lf 3162371) (lf 3162371))) (node (node (lf 47832447049751) (lf 1035933476472012864) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309039) (lf 1008922871206674472) (lf 4228309039) (lf 4228309039)) (node (lf 69825498701911) (lf 1103472078725873686) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408169) (lf 7231862348601457147924) (lf 3408169) (lf 3408169))) (node (node (lf 10625756967207516225552) (lf 1144039658134208519) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 954873085387358340) (lf 9371927868729675431980) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 56631493189671) (lf 1103503968992739416) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490133) (lf 7305793441184017317910) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 14228185172) (lf 999900283352629284) (lf 319495)) (node (lf 11068532857727317475340) (lf 126458467762266) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714439) (lf 9372062987713613070400) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 8191210127429340741640) (lf 2007253) (lf 2007253))) (node (node (lf 1187857) (lf 125353654517800) (lf 909834889216999492) (lf 1187857)) (node (lf 65424633159703) (lf 8486484144393913319452) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930389) (lf 9371954915616207143002) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 7969741114352389636108) (lf 3227913) (lf 3227913))) (node (node (lf 120407194837147) (lf 981901276328181844) (lf 120407194837147) (lf 120407194837147)) (node (lf 1144019320927797406) (lf 1117015860944044072) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1144037465621479582) (lf 1103475378200330276) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3391797) (lf 101165002522644) (lf 3391797) (lf 3391797))) (node (node (lf 15235113123) (lf 136349911810076) (lf 15235113123) (lf 15235113123)) (node (lf 927851487757353094) (lf 8486367065097252634678) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 135805726941383) (lf 6493920521460625080328) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490145) (lf 828752501724708890) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548875) (lf 3539315) (lf 972867685371379744) (lf 548875)) (node (lf 125355869642884) (lf 126455380754476) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490512069) (lf 1035927976699150390) (lf 13490512069) (lf 13490512069)) (node (lf 15973761194) (lf 8191029983444245594120) (lf 15973761194) (lf 15973761194))) (node (node (lf 352267) (lf 17046757502) (lf 882806693175001126) (lf 352267)) (node (lf 7449485359) (lf 1008892084880736284) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 8486511190180933402696) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 6493920523659648335884) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5570224147) (lf 1035922481624170540) (lf 972881979022901310) (lf 5570224147)) (node (lf 7010591510958326464662) (lf 1116987273641295912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 1103472077786349576) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 891789697402585100) (lf 3227927) (lf 3227927))) (node (node (lf 103914386137229) (lf 126452897726550) (lf 103914386137229) (lf 103914386137229)) (node (lf 6644359235) (lf 8265006130714777223212) (lf 6644359235) (lf 6644359235)) (node (lf 15101296856) (lf 134702523875376) (lf 15101296856) (lf 15101296856)) (node (lf 3440961) (lf 828747003898052630) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3506557) (lf 104458973855776) (lf 1335443)) (node (lf 1035927981531652230) (lf 123158187999296) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 981897982089117834) (lf 8043681241621995257920) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114718439) (lf 7305649318299359805448) (lf 17114718439) (lf 17114718439))) (node (node (lf 774698310208405636) (lf 981870490002604060) (lf 8191327237512327004198) (lf 774698310208405636)) (node (lf 16040583343) (lf 8412535038512355262492) (lf 16040583343) (lf 16040583343)) (node (lf 121510330671253) (lf 8486484175180238897236) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884563640414) (lf 6125012663782550487052) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5704425477) (lf 1035927978913873974) (lf 5704425477) (lf 5704425477)) (node (lf 172627486654490) (lf 1035933474257109032) (lf 172627486654490) (lf 172627486654490)) (node (lf 761885) (lf 1103490769752735756) (lf 761885) (lf 761885)) (node (lf 3244321) (lf 738671705165398036) (lf 3244321) (lf 3244321))) (node (node (lf 6375596055) (lf 1026943869403299936) (lf 6375596055) (lf 6375596055)) (node (lf 6778560579) (lf 8486457131592242069548) (lf 6778560579) (lf 6778560579)) (node (lf 59930162274341) (lf 134703328395332) (lf 59930162274341) (lf 59930162274341)) (node (lf 3342667) (lf 7305703369191469744150) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074084997) (lf 327691) (lf 7969759141945038684196) (lf 11074084997)) (node (lf 783720904639398026) (lf 125358553464916) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 8265123235300205346880) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 7969786148149640167432) (lf 2007267) (lf 2007267))) (node (node (lf 1433745) (lf 109960223064104) (lf 891809488611885104) (lf 1433745)) (node (lf 11879686289) (lf 8265096193911231774748) (lf 11879686289) (lf 11879686289)) (node (lf 48934106603593) (lf 1026943867054456918) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227907) (lf 76971182915596) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279781031942) (lf 1144019866924613643) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691372719) (lf 119852807929896) (lf 106115691372719) (lf 106115691372719)) (node (lf 105784551419033653416149022) (lf 1103490770423824406) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244331) (lf 6494001592850987663380) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 1144050654123114616) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276696404100) (lf 9371954890327439704108) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13208400242012120989734) (lf 5682227753418909384712) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3211609) (lf 8191246163922941165590) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1368199) (lf 704523) (lf 882795692287361060) (lf 1368199)) (node (lf 97318390292621) (lf 126458870415456) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223377) (lf 8412670170690432434248) (lf 6510223377) (lf 6510223377)) (node (lf 8121147479) (lf 8191237149027105013768) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957261) (lf 136348770959400) (lf 1071964475802632260) (lf 5435957261)) (node (lf 105015777091763) (lf 8486511165991677591580) (lf 105015777091763) (lf 105015777091763)) (node (lf 123159866671304) (lf 9150621008329054142554) (lf 123159866671304) (lf 123159866671304)) (node (lf 3178765) (lf 828759097855049740) (lf 3178765) (lf 3178765))) (node (node (lf 981871590655615114) (lf 1008922874092453972) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 175926223028256) (lf 1144039658134208552) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843297) (lf 1103489671851704356) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 7305793440084505690132) (lf 3522869) (lf 3522869))) (node (node (lf 6778298403) (lf 13422362664) (lf 6778298403) (lf 6778298403)) (node (lf 1035941177349128326) (lf 900819986804178998) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892581) (lf 7305577260705321746440) (lf 1892581) (lf 1892581)) (node (lf 3391845) (lf 828755800259641370) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 891803990382395424) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 109963377180726) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490512009) (lf 9150566945342316298294) (lf 13490512009) (lf 13490512009)) (node (lf 893029) (lf 693629114774667272) (lf 893029) (lf 893029))) (node (node (lf 1400971) (lf 774704906874748956) (lf 972878685722574886) (lf 1400971)) (node (lf 4228243495) (lf 6715389547731715719196) (lf 4228243495) (lf 4228243495)) (node (lf 12544200349672429731908) (lf 9150611991234194735176) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16712130777) (lf 7305577262904345001996) (lf 16712130777) (lf 16712130777))) (node (node (lf 14161191059) (lf 1144008871808172043) (lf 891820483728162884) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 954863182198259752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990912328639266970) (lf 134702523547656) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162395) (lf 675621313334919188) (lf 3162395) (lf 3162395))) (node (node (lf 990895282651873428) (lf 139647037456470) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13624713411) (lf 9371810775139363586092) (lf 13624713411) (lf 13624713411)) (node (lf 6913024035) (lf 1103503966308384816) (lf 6913024035) (lf 6913024035)) (node (lf 3457347) (lf 82468741054486) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1089541) (lf 3408255) (lf 999906875724562464) (lf 1089541)) (node (lf 26940786663433) (lf 139650862661696) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315480645) (lf 9371846814931498893376) (lf 7315480645) (lf 7315480645)) (node (lf 16040911055) (lf 8191093033839028895752) (lf 16040911055) (lf 16040911055))) (node (node (lf 647185) (lf 1008892087766876188) (lf 972878685991010346) (lf 647185)) (node (lf 35737416605737) (lf 7822284264148849655836) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002017000365523092) (lf 9150593983432754987092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310388959) (lf 7231817308207136849932) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85771907383428) (lf 954868679756480523) (lf 85771907383428) (lf 85771907383428)) (node (lf 12684992669) (lf 109956934729768) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 1103473178103300116) (lf 15101305045) (lf 15101305045)) (node (lf 3227941) (lf 855765297221861396) (lf 3227941) (lf 3227941))) (node (node (lf 14966579355) (lf 1117015861950873696) (lf 14966579355) (lf 14966579355)) (node (lf 6778691653) (lf 1008900880974135340) (lf 6778691653) (lf 6778691653)) (node (lf 13134568224772871192612) (lf 1103500669249847366) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3178833) (lf 882806692101259286) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 11543863340) (lf 792723699739787300) (lf 13221601413)) (node (lf 59926672416811) (lf 14630469718) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731147) (lf 9371927879724791709760) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 909828288926007304) (lf 2023635) (lf 2023635))) (node (node (lf 1695883) (lf 9060401192) (lf 8191327243009885143088) (lf 1695883)) (node (lf 12282388627) (lf 981870486714236956) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 1035953265466703958) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326211) (lf 6493992581253686394892) (lf 3326211) (lf 3326211))) (node (node (lf 100066162565254) (lf 1008916276754251848) (lf 100066162565254) (lf 100066162565254)) (node (lf 140200686117023) (lf 136347495612456) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202833862875) (lf 134702523695130) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391789) (lf 747678907372978196) (lf 3391789) (lf 3391789))) (node (node (lf 11208532131) (lf 105563585773596) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 9150620983040286703660) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577847527) (lf 6493884492663606050824) (lf 16577847527) (lf 16577847527)) (node (lf 3440987) (lf 747682203089240090) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740061023700435124228) (lf 14630871130) (lf 7969885242734605287460) (lf 9740061023700435124228)) (node (lf 103915728511141) (lf 136354743648356) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107603027) (lf 981894675970048072) (lf 6107603027) (lf 6107603027)) (node (lf 8523800631) (lf 909801896888844296) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288604689) (lf 819749699509993516) (lf 999907981276201030) (lf 3288604689)) (node (lf 105015777091735) (lf 9371972895929856196636) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454554312) (lf 9150612004428334268512) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293453) (lf 882806691430170636) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236565) (lf 1117009265149542484) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 7084369473998944649260) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 1103503965503078436) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522871) (lf 8191237155624174780436) (lf 3522871) (lf 3522871))) (node (node (lf 6778331173) (lf 15033172008) (lf 6778331173) (lf 6778331173)) (node (lf 40136939708425) (lf 8486403093894271664182) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892553) (lf 8191020976244990836744) (lf 1892553) (lf 1892553)) (node (lf 3539301) (lf 828759098794573850) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 101166881308704) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 125356540198966) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270217) (lf 8486529194683838267446) (lf 14564270217) (lf 14564270217)) (node (lf 69826438291535) (lf 101164196823048) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3020005381) (lf 864776894657298443) (lf 7305793449980110340134) (lf 3020005381)) (node (lf 11879702695) (lf 8264916049926136627228) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 9372062992111659581512) (lf 119311307530437) (lf 119311307530437)) (node (lf 893021) (lf 8191020978444014092300) (lf 893021) (lf 893021))) (node (node (lf 12013756563) (lf 954863185889493046) (lf 7969903274725300846660) (lf 12013756563)) (node (lf 136352328261814) (lf 1035927976698888232) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869909) (lf 1103492968507588616) (lf 6241869909) (lf 6241869909)) (node (lf 3326235) (lf 6272586620770541846548) (lf 3326235) (lf 3326235))) (node (node (lf 2214846491) (lf 1008926172627337306) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 8265042159511796252716) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 134703731900490) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 738672807629848598) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 9060024331) (lf 122052099571744) (lf 4630585349)) (node (lf 1333091880732508168) (lf 123158724870216) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 6241787917) (lf 9150539929242110165056) (lf 6241787917) (lf 6241787917)) (node (lf 140203773452463) (lf 747672310303211528) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 385031) (lf 1144000076319801372) (lf 855785096081817648) (lf 385031)) (node (lf 11215841098488869093392) (lf 900805693153017884) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 9371972926716181774420) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204243271902) (lf 7969687071156861091852) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 954848892909928580) (lf 1008911876090232843) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592303) (lf 1035937872303685672) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 1103486372243030036) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 972858889278324756) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293661) (lf 1144037459983581280) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377215173) (lf 1144008871808516140) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 1103512764146368586) (lf 15369543845) (lf 15369543845)) (node (lf 3342673) (lf 999900282413105174) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7231862348606289805445) (lf 12885426187) (lf 891813892295540772) (lf 7231862348606289805445)) (node (lf 59926672416805) (lf 16643981398) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893198023) (lf 8486529200181396406336) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 1071957875511640072) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 123154362794024) (lf 972881985465417790) (lf 1433759)) (node (lf 20669825044) (lf 1116978477548617756) (lf 20669825044) (lf 20669825044)) (node (lf 66526963769417) (lf 1144050653250650198) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 7969732107153134878732) (lf 3547567) (lf 3547567))) (node (node (lf 6107160603) (lf 1144024265575612488) (lf 6107160603) (lf 6107160603)) (node (lf 1144019871287656622) (lf 1035947767908483112) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202699612367) (lf 16442327072) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211569) (lf 792714903646765076) (lf 3211569) (lf 3211569))) (node (node (lf 11476983971) (lf 119857237147676) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 7822284278442500816950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781927) (lf 5682263782215928414216) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 882790193923620890) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79174032212100) (lf 15301640199) (lf 999889283538616356) (lf 79174032212100)) (node (lf 846773498580123812) (lf 139654620758136) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5839151123) (lf 1117002666804428872) (lf 5839151123) (lf 5839151123)) (node (lf 17114800375) (lf 8781623031379431981064) (lf 17114800375) (lf 17114800375))) (node (node (lf 11879456909) (lf 954857688062918700) (lf 122058139484240) (lf 11879456909)) (node (lf 135802102669463) (lf 864785690750451752) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287955625000986) (lf 9372063005305799114848) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260687) (lf 972878683977744396) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 119856096297046) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624304816) (lf 8264961094718503436332) (lf 106115624304816) (lf 106115624304816)) (node (lf 12986944728738600517664) (lf 1103490771497566246) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3473723) (lf 909808493958610964) (lf 3473723) (lf 3473723))) (node (node (lf 88255274378863047984037892) (lf 17046683688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852101) (lf 8265096208204882935862) (lf 48933703852101) (lf 48933703852101)) (node (lf 16711983305) (lf 6051207670890045292552) (lf 16711983305) (lf 16711983305)) (node (lf 3285391) (lf 999900282681540634) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 792723697592205344) (lf 548869)) (node (lf 1026915284114751620) (lf 11543429164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460469257547055112) (lf 981884780365398070) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040681643) (lf 7305586267904576503816) (lf 16040681643) (lf 16040681643))) (node (node (lf 1138699) (lf 15436177510) (lf 792724799251415078) (lf 1138699)) (node (lf 3288719403) (lf 954848888546983964) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 9150566955237920948296) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 6051198665889813790732) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 1026915279751708679) (lf 891817185193279550) (lf 1812111379)) (node (lf 135802505322663) (lf 1008900880973791272) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066955) (lf 1103464381204840456) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227925) (lf 7305793435686459179020) (lf 3227925) (lf 3227925))) (node (node (lf 103914386186389) (lf 125353386082390) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033730115) (lf 7822284272944942678060) (lf 5033730115) (lf 5033730115)) (node (lf 123709958095064) (lf 1103512761730449446) (lf 123709958095064) (lf 123709958095064)) (node (lf 3350935) (lf 693636808134836246) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3416479) (lf 12348686368) (lf 1204363)) (node (lf 819750800901554310) (lf 116561118134336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175256455500754599946) (lf 9372062982216054931510) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2089199) (lf 6125057697579801018376) (lf 2089199) (lf 2089199))) (node (node (lf 95118293049477) (lf 85767678558219) (lf 8191246172719034187814) (lf 95118293049477)) (node (lf 16040452267) (lf 7379517370382741323804) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237829) (lf 1117009263874195540) (lf 121510599237829) (lf 121510599237829)) (node (lf 16376365244) (lf 675616915288408076) (lf 16376365244) (lf 16376365244))) (node (node (lf 5704425491) (lf 1008906381418037302) (lf 8191327255104513048646) (lf 5704425491)) (node (lf 4228210715) (lf 981890277923356712) (lf 4228210715) (lf 4228210715)) (node (lf 6510321693) (lf 1103472078054785036) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 7305604288900155785236) (lf 3522845) (lf 3522845))) (node (node (lf 4228112411) (lf 1144034160575987723) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 954857684774584364) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 1103500668712976446) (lf 1859747) (lf 1859747)) (node (lf 3457353) (lf 747680006884605974) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630814725) (lf 10469212171) (lf 7969741127546529169444) (lf 4630814725)) (node (lf 10994466657705893576714) (lf 14227783764) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 1035933474257289280) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 7305703361494888349704) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 100059182333963) (lf 999900284157935664) (lf 1187979)) (node (lf 12953460911) (lf 9150485866255372320796) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151126) (lf 1035947767908483158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 855760899175350284) (lf 3187075) (lf 3187075))) (node (node (lf 10256632915856606773254) (lf 1116998269764829248) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8523341879) (lf 1026937269984591912) (lf 8523341879) (lf 8523341879)) (node (lf 53332690001951) (lf 1103473178237517846) (lf 53332690001951) (lf 53332690001951)) (node (lf 3457321) (lf 7305649324896429572116) (lf 3457321) (lf 3457321))) (node (node (lf 10625756967207516209168) (lf 1144039658738401380) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1026930679425286276) (lf 8412724198492798189612) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029808136231) (lf 1103512765488545886) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539285) (lf 882787995705966614) (lf 3539285) (lf 3539285)))) (node (node (node (lf 581639) (lf 14227767307) (lf 1071957877390688292) (lf 581639)) (node (lf 11068532859376786243596) (lf 136354072559706) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040845519) (lf 954873077937373256) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 7305793433487435923464) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 126453166161960) (lf 107764488208452) (lf 1140957193)) (node (lf 1396180759832092710) (lf 9150566931048665137180) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 136903762026697) (lf 8486529214475047567450) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260681) (lf 828755799320117260) (lf 3260681) (lf 3260681))) (node (node (lf 120407060603027) (lf 1008922871206674439) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 1144037459110920232) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161129118) (lf 1103478676735262756) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3424565) (lf 972878684514615316) (lf 3424565) (lf 3424565))) (node (node (lf 8338730055520019054755) (lf 139648446742556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 9150449851752004452406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 828743704423596040) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 6272640667264605274138) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 999889283538255904) (lf 286739)) (node (lf 1368103) (lf 136350985551916) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 1116992771199778870) (lf 110514274869385) (lf 110514274869385)) (node (lf 15973564586) (lf 693629111553441800) (lf 15973564586) (lf 15973564586))) (node (node (lf 614411) (lf 17046683659) (lf 891813892429758502) (lf 614411)) (node (lf 3154468903) (lf 1026906483658653724) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369429) (lf 9150593976835685220424) (lf 48933972369429) (lf 48933972369429)) (node (lf 25233924214) (lf 828743704692031500) (lf 25233924214) (lf 25233924214))) (node (node (lf 10134659219) (lf 1116987273641295883) (lf 999903577189777470) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1144008871808172072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999920078253867210) (lf 1103473177297993736) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277079) (lf 7969885229540465754124) (lf 3277079) (lf 3277079))) (node (node (lf 121506572181645) (lf 136348502523990) (lf 121506572181645) (lf 121506572181645)) (node (lf 6644392003) (lf 8412580083304722071596) (lf 6644392003) (lf 6644392003)) (node (lf 1859683) (lf 1103490772168654896) (lf 1859683) (lf 1859683)) (node (lf 3506497) (lf 7305604289999667413014) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 3539325) (lf 972881979022753824) (lf 1597587)) (node (lf 8486322024707295297670) (lf 125357211287616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436432453) (lf 8265042170506912530496) (lf 5436432453) (lf 5436432453)) (node (lf 17114718415) (lf 7453223270889304653832) (lf 17114718415) (lf 17114718415))) (node (node (lf 774704907479523466) (lf 1008892084880637959) (lf 828759099868315690) (lf 774704907479523466)) (node (lf 1450033) (lf 8486322014807327686684) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 9150566961834990714964) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1720444884563640382) (lf 6272586616372495335436) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10182981046450943836164) (lf 1116992772475125814) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 21072527386) (lf 1116998268757737512) (lf 21072527386) (lf 21072527386)) (node (lf 15101305051) (lf 134699570298892) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 747678904554356756) (lf 3277089) (lf 3277089))) (node (node (lf 6375858207) (lf 1026943867054456843) (lf 6375858207) (lf 6375858207)) (node (lf 5704851525) (lf 9150539918246993887276) (lf 5704851525) (lf 5704851525)) (node (lf 1603340847750594628) (lf 1103500669115629636) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3391821) (lf 792716003158392854) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221568645) (lf 1138728) (lf 828759099465662500) (lf 13221568645)) (node (lf 1417261) (lf 126458065109076) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 8412697187890150195264) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 855785093397463048) (lf 2007251) (lf 2007251))) (node (node (lf 1695889) (lf 109955994943499) (lf 7969885249331675054128) (lf 1695889)) (node (lf 12953460881) (lf 8412670146501176623132) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882133) (lf 1035951066443415638) (lf 66526426882133) (lf 66526426882133)) (node (lf 3252619) (lf 972854491231813644) (lf 3252619) (lf 3252619))) (node (node (lf 819742003734659206) (lf 954873081225707592) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691372703) (lf 123151745466408) (lf 106115691372703) (lf 106115691372703)) (node (lf 105785658228184424664121374) (lf 134700241387542) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309867) (lf 828753600833699860) (lf 3309867) (lf 3309867))) (node (node (lf 6644080675) (lf 10469310492) (lf 6644080675) (lf 6644080675)) (node (lf 1630279) (lf 8486529189186280128556) (lf 1630279) (lf 1630279)) (node (lf 16040911075) (lf 630578716770140168) (lf 16040911075) (lf 16040911075)) (node (lf 3277145) (lf 972859988790345750) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1630343) (lf 1138774) (lf 7969876235535350530084) (lf 1630343)) (node (lf 103915460059301) (lf 136354475212896) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396644407632502259728) (lf 8486457146985404858440) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147447) (lf 891787498379329544) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731785) (lf 139647037456424) (lf 909835988728627270) (lf 2214731785)) (node (lf 101717107957927) (lf 9150593952646429409308) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354476007636) (lf 9371981937213971415130) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195149) (lf 7305703363693911605260) (lf 3195149) (lf 3195149))) (node (node (lf 981870491076804746) (lf 1026937269984591883) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 175926222913568) (lf 1117019159478976552) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690051105) (lf 1103490771363348516) (lf 53332690051105) (lf 53332690051105)) (node (lf 3359031) (lf 7453367392674450538516) (lf 3359031) (lf 3359031))) (node (node (lf 3020234789) (lf 14227767336) (lf 3020234789) (lf 3020234789)) (node (lf 1646665) (lf 8043681236124437119030) (lf 1646665) (lf 1646665)) (node (lf 16711999717) (lf 7453151213295266594824) (lf 16711999717) (lf 16711999717)) (node (lf 3424613) (lf 7305676349792728727578) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 91264834125856) (lf 1106053)) (node (lf 30239724199971) (lf 116560447045686) (lf 30239724199971) (lf 30239724199971)) (node (lf 14564270277) (lf 8412724203990356328502) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 738665108095631368) (lf 7315693613) (lf 7315693613))) (node (node (lf 1663115) (lf 774704900767711243) (lf 999900283486847014) (lf 1663115)) (node (lf 7449468967) (lf 7379472334386467536924) (lf 7449468967) (lf 7449468967)) (node (lf 12544200349672429731860) (lf 9371972920119112007752) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16712130745) (lf 7453151215494289850380) (lf 16712130745) (lf 16712130745))) (node (node (lf 10403111059) (lf 864791193073483830) (lf 7969885260326791331908) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 100061329932328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999919527894007962) (lf 1103486371437723656) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195163) (lf 8191029990041315360788) (lf 3195163) (lf 3195163))) (node (node (lf 990895282651873420) (lf 139646433148939) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14161584323) (lf 7822320301741961707564) (lf 14161584323) (lf 14161584323)) (node (lf 13060754226330580041762) (lf 134702926594110) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3162439) (lf 6125057705276382412822) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 3441023) (lf 108857020432416) (lf 872488965)) (node (lf 26940786647049) (lf 116561655005256) (lf 26940786647049) (lf 26940786647049)) (node (lf 5033730061) (lf 8265096213702441074752) (lf 5033730061) (lf 5033730061)) (node (lf 16040911023) (lf 828753600028393480) (lf 16040911023) (lf 16040911023))) (node (node (lf 253963) (lf 1026906486276390940) (lf 7969849217236121141290) (lf 253963)) (node (lf 35737416605713) (lf 8412580074508629049372) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834291348) (lf 9371954912317672259668) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204310388927) (lf 7305604284502109274124) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 954848892909928580) (lf 954868683447631936) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565801250972) (lf 981894675969933352) (lf 105565801250972) (lf 105565801250972)) (node (lf 15101304989) (lf 1103475377126588436) (lf 15101304989) (lf 15101304989)) (node (lf 3309861) (lf 882786895388737556) (lf 3309861) (lf 3309861))) (node (node (lf 12819095703) (lf 1117015860944044043) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021381) (lf 1026915279752052780) (lf 55531042021381) (lf 55531042021381)) (node (lf 1603340847750348836) (lf 1103503967784779846) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3244369) (lf 891813891356016662) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074183301) (lf 12214919222) (lf 7969786163542802956324) (lf 11074183301)) (node (lf 24741897609229) (lf 15033172054) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 8412724209487914467392) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 101164197216264) (lf 2023603) (lf 2023603))) (node (node (lf 1302663) (lf 5771689995) (lf 882809992917844030) (lf 1302663)) (node (lf 100067571941522) (lf 1008892084881113116) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332287332425) (lf 1117018059967332438) (lf 53332287332425) (lf 53332287332425)) (node (lf 3350935) (lf 828752500785184780) (lf 3350935) (lf 3350935))) (node (node (lf 819742003734659206) (lf 1117002667811340360) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200551833775) (lf 139646433148968) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025195679) (lf 134701180551200) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457325) (lf 7969741118750436147220) (lf 3457325) (lf 3457325))) (node (node (lf 11476967587) (lf 109961632350236) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 9371981911925203976236) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911047) (lf 828739306377019400) (lf 16040911047) (lf 16040911047)) (node (lf 3490139) (lf 765696601867157530) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205138888510980100) (lf 15033491552) (lf 8191246171619522560036) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 139653278580836) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933443) (lf 1008916274136924232) (lf 5704933443) (lf 5704933443)) (node (lf 7986798679) (lf 972852292208951304) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436088337) (lf 864785690750451723) (lf 111063023091786) (lf 5436088337)) (node (lf 135802505339063) (lf 9371981903129110954012) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 9371972933313251541088) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 891813890684928012) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 1144030862041055243) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557171377) (lf 7379517379178834346028) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332555735073) (lf 1103478676869480486) (lf 53332555735073) (lf 53332555735073)) (node (lf 3359035) (lf 891794095449096212) (lf 3359035) (lf 3359035))) (node (node (lf 3020201989) (lf 15301640232) (lf 3020201989) (lf 3020201989)) (node (lf 48933703852103) (lf 9150485880549023481910) (lf 48933703852103) (lf 48933703852103)) (node (lf 16711999689) (lf 8781316786604770230280) (lf 16711999689) (lf 16711999689)) (node (lf 3457383) (lf 891813891624452122) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 891809487940616224) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 126456051843126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 972888033719779464) (lf 9150611981338590085174) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1648378493358686254) (lf 891787497707929608) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 3020136461) (lf 954848888546885639) (lf 882796791798988838) (lf 3020136461)) (node (lf 12819243183) (lf 8412490002516081475612) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530389) (lf 981901273039814740) (lf 119311307530389) (lf 119311307530389)) (node (lf 25502253148) (lf 8781316788803793485836) (lf 25502253148) (lf 25502253148))) (node (node (lf 14161240211) (lf 100064618528822) (lf 972885277557784644) (lf 14161240211)) (node (lf 136352328261814) (lf 1144014369366392872) (lf 136352328261814) (lf 136352328261814)) (node (lf 761947) (lf 134699301863432) (lf 761947) (lf 761947)) (node (lf 3375389) (lf 6493947549655459119124) (lf 3375389) (lf 3375389))) (node (node (lf 2214846487) (lf 1026940568519524363) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 8412616112101741101100) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 16443179088) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 8191093041535610290198) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 9060401163) (lf 999917870841004064) (lf 1409392645)) (node (lf 1333091880732491784) (lf 125357748158536) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7315529741) (lf 9371900858127027437632) (lf 7315529741) (lf 7315529741)) (node (lf 1958065) (lf 7969741112153366380552) (lf 1958065) (lf 1958065))) (node (node (lf 385055) (lf 1144000075715018763) (lf 882806693846089776) (lf 385055)) (node (lf 11215908654132681342992) (lf 8043681221830785957916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 47834326425623) (lf 9371981933915436531796) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204243271870) (lf 738667307118886924) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 116558702747780) (lf 1026926274868150279) (lf 116558702747780) (lf 116558702747780)) (node (lf 8523358271) (lf 1117002666804314152) (lf 8523358271) (lf 8523358271)) (node (lf 53332690034775) (lf 1103489670777962516) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 6125057704176870785044) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293649) (lf 1117018060974129252) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111478853765) (lf 8412697176895033917484) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099004218327990436) (lf 134704670638160) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391829) (lf 7305766419586253045782) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1105927) (lf 13422362631) (lf 909828290805055524) (lf 1105927)) (node (lf 59926403915789) (lf 17046683734) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972619) (lf 9371972915721065496640) (lf 14966972619) (lf 14966972619)) (node (lf 1108019663920054450) (lf 7305766411889671651336) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695903) (lf 123151745089547) (lf 999903583229689918) (lf 1695903)) (node (lf 20669825044) (lf 1144000075715493916) (lf 20669825044) (lf 20669825044)) (node (lf 12691792317210438565960) (lf 8412724223781565628506) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3383707) (lf 8781388846397831544844) (lf 3383707) (lf 3383707))) (node (node (lf 6107127827) (lf 116557292945492) (lf 6107127827) (lf 6107127827)) (node (lf 1144019871287656606) (lf 1117012562409111592) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 140202699612319) (lf 134704670638112) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244337) (lf 855785094202769428) (lf 3244337) (lf 3244337))) (node (node (lf 12013854883) (lf 123155772080156) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 864791189785149494) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 666607513789169672) (lf 15503777959) (lf 15503777959)) (node (lf 3342687) (lf 891797393312579610) (lf 3342687) (lf 3342687)))) (node (node (node (lf 900799099506311300) (lf 15301927012) (lf 8191327236412815376420) (lf 900799099506311300)) (node (lf 846773498580123788) (lf 774704900767809564) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6107586627) (lf 1144024264971305032) (lf 6107586627) (lf 6107586627)) (node (lf 16712130791) (lf 8781650052977196253192) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456905) (lf 954857688331354156) (lf 130854232637520) (lf 11879456905)) (node (lf 105015642841255) (lf 900814488306286632) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765570287955624935450) (lf 9371981942711529554020) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293455) (lf 999900281742016524) (lf 3293455) (lf 3293455))) (node (node (lf 51129505521677) (lf 123154362794070) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115624272048) (lf 8412535047308448284716) (lf 106115624272048) (lf 106115624272048)) (node (lf 12986944728738332016672) (lf 1103492970520854566) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3506491) (lf 972858889278717972) (lf 3506491) (lf 3506491))) (node (node (lf 125905692565667) (lf 100067101294636) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 8412670160794827784246) (lf 44535120437257) (lf 44535120437257)) (node (lf 2040009) (lf 6124994647185017716744) (lf 2040009) (lf 2040009)) (node (lf 3309935) (lf 7969849208440028119066) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p38123 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1843748711247148be91782208f071ff43c152bd849e0b4295dc70d0e31486600a80c524321b223a7c7dd0e9d4ae608792b682a701ac0a952b780d606e40a852b583ae09fa3d0c7870f414ace20b84f0a56349bc957d1d105b14ab602982712557075c10146f98df203128acc0c508de456437b52a9a4fa0dba953c0fd05a14a9692a81c0a44b075491252a38d160c820a7c06b036e053a94fc06101ce4a7a950c68b06494a7e0508077253b494c378529b8216051a94cc51b08f214fc27e52978a7e33da8fcc06d23f14a5614f8360a52708e43a38818a5230ad41b7528f867e0daa946d26723a94a2e41a8779904e1de2944c06101de067c0e08147250f1c3439651bfa37e1e2a942c5ed04114a0e16d876d0f26207493752818d320c9237ac74f0fba1bd293fc0fd04ee0b42921c09101fa09dc921527d902a1e3293dc33f249d49e6409926ea4ef0a7411352758d1e49ce34f8813104e20923a3c8030e8d49c6035810f02a51b6e36d87c4a3f30a748fc526f8cd21a3a936c8350fa7209c3e951e18cde4782935c66f0d1d205640b8814a4d31bfc0625267906a46fe413877906551efe41387be8eef0dac8df8776a4cb19cc2a286b0a4c706cc1b25261868e0caa418c8331062475292fc4670acd1b5e07d86d68e97091c06292190e95497640f8748a4b701348c1525983a2171c111473d901e1cf292bc1b705ea055292ac72d24a7203c372415580d60552922c065046a4912928c063018a48c40a6524f85b246bc195524d90661dda925c0df06c9492616c9247a3a21a3a056c09101591d763a5875d0579491601c80748ddf208437751ffa3fe0af28a8c6490d3e454440246df8dbe4752921c05301514906410874aa45f48bc39e522b80ca48ea36bc091009202a2369c7a1018a1b5c38046c78e721d0436386d30dc21e7c915479b8df60312367c0c50dee1bec36386cf0dc21e6c915d22b00f148fe407879aa47b1d043ee879ea477074410e523980ea000c0a3523781420aec377875d90421d7291ac04b00f948ce91880c4a45b48b4062470d901e1c32918c70d245f203c37d522d8dfa45cc0a342bf818a1bfc15f87618da61d82915c00707bd1c2e40f870a8d97018c365522980c600ec077922780ea47f606291fd0dc14896154806d05e6089a38dc7fd0e35488e0fa8ccca4431e5c39440ab812202aa906d20d0e71487e0d28146a43b207c39c471790421c5a90dc45f0ad51e5e40f8796a433208437c52178e52070a0b6c09302d9485606582d08d97042c06286f70df21bec36386cb0d9e1ca438b870d0386058429f8148a42703ec03e473f821e053a387c70f0ffa1cfa908c14700ea483e385920d903e1b82905c72b2413208438252078da61d02106c741018a1b4c37f4205840a00741065205883202020b8c09302e1480e0e8821a82e3045c0b85201857647fe062875b23fb207c37b51fb819603341b251f983aa089a040c069010147de29e8588a3eb19b45de51f38cd21abc8f8d1450d1947be037839307d147b600f91eb8062080a8f4c6af0dbf20c436f882390461a7a8f3ca0709aa280a8f2c09302e1451e26a8bbc86bf19a48a3435d86be03741ae51e381be0d823bac62d0d7d1b7636e8774a3c30cac3bb86df10221a3a8d7d1af0eed477e0ef81e10cbd477624b91db8f8a1a4436dc6db103546ae29291aaa3b3199435351d78cd61a328eac6690d61467e8cf8776a3a70b6c8e8c8130ecb209c3b251cf90261a4236cc6d9102a1a328e6c8150db21e341b551cb855e0daa8e4c67707b213128e3c1bb06c247160708568a3871a0433083190d3547060ed8032a37f1b7c3c451bd83ae014c10351bb8cea1ac28dcc36d05d246de3c4876f90661dba8dac57b0f7e209c3f051b3837a0db23b3c76706da1b643c651b1906246be4198762a35b0b6c8b3c69f22ce1d9a8d5c46b0af546a610a82e69013202432447c1902e1f023e8c7d110661c7a8d3c67d0d7d46961ba8640a3471f5c3f3877ea34320cc3e8519f906620428cec6490faa205c40447c990661f22391c7232337205c3b35199859e0b1c071519786661a9a8cac2a50499464e34691918af6205440b87e2a31f13348c6c4730929462e00d802f0789462602c83cca30f075c137824ca30b01a407f807ca30701a420e80808acb0e6c2b25181826a00b4104517f857a45f639c881f0eb545ee06580cf0ac545e623181b90ac545de19886a687cb01bc1f251758f3a45ce3fe870ea2e30f9c8b7c5d10bb6197a8b6c1b90ac21a140ab516b8b6e45a634f87ef22cf205c41441db83b2076c32f516580de11741f251638cfa15827bdc46701c53c5e7c28f17097a3dea8b0c06900f9457e330867d0d35457603480ff00fd456e034841b00fd456640f87b48acb025c22e842c8ac3159406f8560a2af1a7c1b58825104e1e2a8aac3350d4d454e34f87d122a320cc411514f83ba09328a6c68f0b62204c3f6c8270fd9098e28f861904c6452e34f8757100620aa8a4c51b09f9451e34786af228b20448a1c8331061450608f816aa27f1374349513d8cde1a4289dc483090a00ca89cc33b065144de0ee82a3045d44d628d853f226711e427d513189a211ac2024c439886134c26a8c2e988730ac26e8c42a25f44bc5f684dd181144be26984d517e144b66248c5909a230ca202c3d90809) (ReplayFast.packedGroup 6 0x14c9b15365866a0a029b1c27701593dee0dd8f7a8e6b0734123873503f94d861c283dca6bf18a4071535d8ffa1d0a9adc6ef0e554d66294869ea6af118c1f64f7b855a3dea9aac46307d54d4e2cd8610a6a349540e1534f87264d3623183e4a57f095c95f46f5806e039c37a534b806e01d29a4c69f0f020ca29a3d1af06514d1612986f4a6870b643b2878b06d54d062bc81c2a67f10341f2533d8bae0fb299dc70f04451b468b986d084f709ec35353398bf2081299bc39307c94cd601883c6a667100c03d53318cc21a9a943c5730976070c9438148a65f13040a652178fce485a996c493025d4cae0b9813ca577052495d8160a6531aec1ae532787260fb2992c02304054c8e35d8364a64317041f6531f80a602aa98ec46507260f9a98dc04d22c14c6635d8360a6130b8418d52fd870a0f7a978c04901554bbe3c8869ea5bf1aec15683628e9b0a1c3a652db8b7a0f22969c7cb0f294b460db81548de7042c0ce86f10de61c34397814703820b841b3835aa59b0e4c1e452bf8082073437ac0a10dea091a94fc69f0f220db293bc399072e197a92cc1a90fcd491603a920f229d48f6173923b8ede1d8a3aec28704a207343a6c75d048d1cd639a874ca473012c8b05237901a48d63f2857aa32b0a2411880eb0082096c8ca522f8f662032914c10f02a1487e3f49211a3360b6218ac3ef26210c3618686570629480e91e83de8d9706a43655195811248da8c0c065259945f6032922ea2e301bc8b846d388a21b4a8b6c28922f91b1e03386c6a25b067c9144833889a4842417c28b247120b604792f090570a5496f482980ce4962413c089253d209602b91809043310c896481f833e4c2240bc06f25f9203e0cf92d29017067c95f480988964b6a401c05704052006035916c80f3018403c407580c201d203bc06100ed01ee030807a8437019410d4247811a091a0b0c08b02c10f7e03383de8143022405043dd80ce0f721f1c06707c50f8603383e0843f019410f422380ca088a10ec065043908860328220829b018c0a6414980c605220a5c0630295051e0318146884f023c21347ff80d648d23fcc81710111e9640b87a48ee7205c3b947ef902e1fba3fbc82710151ebe41387ae8eab209c3aa4721904e1c82366c80f0d991cd640787348e0f203c38347e7903e4b42362c81f0d891e4e40f87f88f231e4c3c847818f261e023b6c7930ed91d663c987588e4f1e4c39347e58fce1f923ebc7e70fad1f2e3f387ca8f8b1f9c3e247b38fce1eca3d4c7e70f511c963f387248723200c1c847f190061fda3d8c8030f611e9e40187a68f0f200c3f846d590661b522cbc7870b2d1ff63c388008fbf1e1c3ef47bd8f0e1ef23eec7dd0ffd1cde3ee87368f9f1ff43e7472f8ffa1cba364c8210d911cce41087328d3f20bc34f480d905a1a7a405c8250d3d2016415869e8fd320a434f4649901a19223cac80b0c911b5640286488b2f1fa42cb43918f2a0e4200ac6d500291b4636880148d9b1b3400a46c98d920052362c6c50029461e07780612631459603292eea29f042c031921ea28301b493b5137812a46523a4c095230d10b604b842c81630244058422780da089a117c06d045d08ae036822a845301b4114422d80da08b2126c09504991ce604a914e8963199425843e780de0f9a0abc06b02ad020e03480828153024405440af812202ba0a8c06b02a116fe33185be896f199425b44b38cca12ca257c665095d12d633284b480ff01a403f469b8cc21a6a38ac093228105ae049816a82d3024c0b4416f812605ba1f4c06f07d10fae03783ea8e0b0e6c8b246e5809a457223fc06d226d095611a80f5033a0744045828900ca041c0ba8039248a1b8437186e5103e208440786c50e2a1ce43a487050e5a00540b0923b2406091c09781c30b2611fc33c82550a46454298cd2a500e91cfe035873ea62f1694019475790061d5a98ac0f12489064e198827c8323064c3528190a6270a2c07a836905754a6e0d3806505c64a6a1f6c06f07d94c4634c84f2a61f189c36147858fba1e12986c54517651eb63c387aca617207c38a5309820a051a983c02f07954c160fa914ca607075415592f780da4bda980c0cb019e15aa37ec069009a01fa062c6fd0189484e024806924254bfe0269184a5fb105403f407d8046007403e4085809e0212384c7fd0e114bee12782bca5f30da40e052f78bb208a297ac7970dc11b4e030808f0da64b628bec06122f94bce94381c4a5e30e24213522fa45e0312977c28f24051eae41087aaa5db025414d80e28def018406286f7103e1b8403c800525994bae16680e2a5af018496b52e982b62122918c0c524620522973c06d053a038a96fc1a701164b7a972c36915654b8e1718740a5c3119c2b552df82160b8c92846ff818a1bfc96ec7dd0ffe18828bec23522f94b66224806107124b6296dc06125b30fe41ef517da2fa480a37dc0c50df6494c03c52d7800e01da380c70101894b5625584f4a5a701840a451598aea4562367c0610d9d4b4637b80c4a59f17b410252cd841a08728bed17d05814b2e34c831e900f209c4038648a59315b423752c780ae04d2962c061046600ec03a52c385960df2960d2530ebd47f68fe807aa57f03bc11a82890e8148e61b482c0a42315d4237474180c248e43ee87410436003c0029210a473)) (q (ReplayFast.packedGroup 6 0x3442b1930e93330d1c19c948328fe2154293898b0c2e208c8d0856d01aa034c06880910052024c94c89990ac61b04341822f013e3a824c5c66f0a4e025c04a86190fee204c34884d326a6262aa32c855109e5192a4bc61b0d5d519629384d9292e1f1424681730122009c00c812b027a125c32286911d1e519440954979036203489e892a9e673ccc79081771d1d3e1e04b80951f0d5256095949385b61db440e86909f0f18549a9890a9e47024400c8095005208241404eaf9d5e3c8c1938f86a923024404a827ea91f138c257548d8b6252263c38768a81b0cc40488095059609fa789c3330122024c789538f8fba49a27ebd48b290621d2212cf2d02ee3a1a211c423084a4862759c34706bd3a867508ead05c63aca7c5d40d0d3d3e1e04880931f0e3c8a7c4c61927893cc63b282d891cb07bc0fc88e4909f213c1904ec3812e024c2aa85129d5f02547578ec302ee05ec7984ec39d5e024404a8e8b02ea3b0a789c537032d213e4278333271d221e23a8496909f034c014822728fe5224789884910b2520c0138019026a213c43a815b1fae213c063801922c200a40498f8b1bf2085411988871f1217bc1044fd7818e00648b0948d1fae0b8c119924ea91b02440498dcd02fa383a789c8492912520c0138019026a034c014822728fe3c4c42c5483812e024c2989482a913522ca448858a91721240958868a91321a42948849004e006409a80d30052089ca3f94891e27024c43a82db02b61d8c7898f1b249a0b8c1955489804e006409a80d301a2025c049948b0a2652242aa836511220d1c791548b8a5e522643d82db0ed61f14a0c886ea90f125ca42c2db0eda1f1a9c7c091004e0064049938f0321520e2408514a903006401482029f0f3f5c1718f131f0e05f4750547f81a2009c0ab45cf8b9e197a7ebc09101263f5478d817d1d593c769d88280900b20143c385ae9d5f024404a80931d5e3f5c0be8f1ca8fb26a41a38924a8f300640148208a8e30ba436e868e9fb7025c04a93709e4702440498ec79d8e3c8a79ac66f28f13b1ea388f3502f63b1a791cf231fb551ee04880931fb23ac40be8f20a8f30ba434886dd8dba2072495c097012a185c49546df8a7a0d1c36f492ba6a624aa8dcc66f067646e275dc17d02ea3aeaa3bd407092951d63528380a8e7189c3204f239e4605f4759547182ea05dc748546f82f63b3aa36c2a303ba08a2a35d20f028d51a614e945ca8cf2d1c1d88b32a8cb1d943fb825f05bd518e9268328a8c3078c0f2865ea8bf02341439268a8bb0754114545b831209cc058545980ca072c3625457821648c2a2ac295035e1e6aa29c5730af239e2a28c0f101e64152a27c0fd04da02b2a26c1b302d1512e33886aea89343a41ff90faa88f3d941ff8f60a88b11941f55443853609a4a20c1d7049920c64188810a87f10cca1ec42f1d254ea69d483dca4db49b427e543b885a184aa1cc057027550de14f835aa53b094c98a929d014150d63f2880ca65b01149965433812a0a940715431820a042c741523180c648c2a17c05b285b16f4104542b8d0e197aa14c287039a0944123542781c2033c114801d00fd50960d8811702ad503e22e940ea467067c919814aa84706cc152835aa84303f4056541fa3361e32a0ec347227a4514358541b8b2216c2a0cc4730996125aa0bc5350d4d505629a84ae827f04440b44139827e006c09c53ff8c2a4ffaa09c481095d1d261538748a8231394a01540f87360f9aa06c72703050f36330915487870f0c00f83cca817016c1e6540980aa0e541e254078f8a2032a02c51b0af9500e2988481096150063df87ed0b5e191c24a53ff876a11129fec54b0a054fee24084b4865b0cfc19653f983d20b629fbc34305d14fd609193f3a7b64fc63bd919b05b5477626791dca7df166c30553ed8ef24f6a9f5c7bf0a8a1f842bd53e98a8613fa9f3c08b011e4efc23a87d50f82125a9f2c6690d214f8e1528360a787149c9e153e18902143a975c2c525d54f7e3ec93dd8f024f6e045808d065d4efe28e93bea7b318c407153d7a4fa0db29eac12b03054f4e26793c4a7a30ce41b653cfa49a1c7a9e6c823249a0cba9e5c2cb0c814f2619c93c78c4e1afa9e2d2730d214f0e0458089278306f40c046d98db21f529dfc4750a01498e1529262a77b01943cf923f240e1e6c005821ca777006c10153b98726102c1f253b780aa02aa9dac05704114bd61ef92f500f14ece0be80a0a763198c10453af8b42182a9d6c53703314eae01e83f507be4ea697a8076a74f006c05553a5812615642aa80e3004205aa9d1c5090e294d6e050935b03854e8607f915b809e456a9cfc3690342461a9cec1ab05c6051a9cdc5bd078e0f2c20b853109614e66026841d00fd4e5e02a80aca62f169c98b45e589ee158a2f0c5e10bca197a9cac2790d4d4e4e29c86a6a7231a1435e439f873e0e7432f520da41a087294dc2e325361c3c10d538f82764e3629c8196a7171fe43ea84faa71311d427d53878a7e070a9c2c1cb258a483410d5383889a1f9a8b3d16705b94e0603581b701c54dfe0168134a6fb0ddc353537b880601dc9bcc6eb0f7a11ba9bbc5f9064946de8db836aa6eb18e435e5373836e0a7c1ba82f506b54dc6313860ea6df16442da536d85261e6a9b5c01701554da60dd835aa6cf0144055536381fa) (q (ReplayFast.packedGroup 6 0x3932a51c893037a40e273ec06f00d239f42e38e70a8cb4b0415e512b81ae01bc0358fcf22460b8c2e3910d25be44aa96bd465294a01a473b884b002e008ca51823325ae41eaa51c5f9294552962ff94a0a947212c03680170046082443f81f5208d528643b886109a221aaa4fc06f00d601a473d8e0d097a39ca0a6c2230e1e0532a4ec021002e04eaa4cc3432376522e1b594878f2220e2a32c69928c951fe29c83c4a8fb09a4168490983de07d4484547b8a661a9aa32c5ff0be601bc8789435910621841ec886aa7a708d4119904ea71f08d4425538d80de01a4729930784664172974c0170046082296bc5f904113c763518f1ca5771074041520da2c2007411352058dce1e741fc92d707b9468e14491808d8f1b1c10e51538cb219740f351518362054286fc38507e60f7282fcad909a62baa784c1cb1e030a5c10e4ec38a7212ba492c04912493abe0279204939b007c012802b006244ec25949c388ca0f9a4dec5df28b926c61ca842c93531a1435f49a58a1247924ced1df044d25c603181ad24d1256e1d1865e92a3142c2b2492f851e088a09fc185027d24ae0d2810b02ea4aea492c0fb00fd1d0e10e89250e85249e1238751124b1ff430f4921a71e187a48ec3c100ae16fa488d3d70d25243619a8197275a242e08891e491ff168432293af0c1a108412084fb23460ca247dc151062d23d64f0812b149923b6422812b10c923860fc81ef11c1239603682290052038a3e8c8130fda16ba0c0c7d1030122ee31686830d7922b630c84408b6b18542da48a38096020243dc7c710eb1db416e486f8c8a521a42cc5370b11215634283510d8116d61d885ae8923191c24885b48e93166c9a987490c1521262c886150b5e11043d987f29087166c124860c8dbf006c98344238c2e07c415a826684b30d0c1b6424580aa02c2121ce37211a0fd4847420ba81a026a0afd20d00f10276217908c81371b7c04d809d10aa3c4c424884f115a213c4518f131fae1a6c272815f0a5e21d20afc027003204dc43a947f01a6034476183651d5d027604d8f130dbe096442789111176025c04880950126027c9a9809d10f6269204ec9c301a60344048802b0032520c2978ec312ea0f2c1b289cd076a0d1c780409b84b22164427886f290626944888843012e02440438019012a00a404993531386082c0fc8fe51dae417c824815d02be027404d8243048a108a43dc15b1d611dd6341877490df096442c884f10de17ec43d489184b63b9a43dc8ed12ea244401580190052270c1e58207076a07c482d486f92ea26e4015801912e2256a42cc86f109e216419988910a7a23d4472887a91eb025c04985330a25224642c8333109e1b7c44888e58cfa1a6c4cc88c38cc24e4a448c84f01aa034c06883650ad2437c1a3889090f721ec4ce8545135121ee29f854b1379216606a80d110b2158c42788c310ea14fc43d48c381263ff497488749147034c014822690b31b7c42794831186025c048802b0032025447283c510b2228c4b68951013e11ac78483b128c9216630c887b0a462162472c027003200a42fe8207026e522c4728f4291870354069802b003200a447f85f90be617fc48583cb044e230c48683ed11f60ed410a83d921392166a03885891370b5c32f4859a916506236fc259109e025c049892f11ea24ac36f892710b22494a41891d0a4620343e289211362506429e85130a6604ac44d49b19256148c40687c50122024c265847322a2125c0918191113605d4a3d48598122024c42c889b06664e344d85151a86a15f24d8c9b11faf025c04a86530c2126c634d89998bfe13b24b8c3c508d60ebc873485982b6249c28d88f5125624848a992988dbf213c42c8f131136056c36f88f490b3025c04a8093124a14bc28a86590c210966427885510b2526412c892b113625c448e852b124225e633693d292e3520c49288ad82b61b7e0488093013e3ac212cd47f109e215442c94990dbe22b412c86190a5a1a7c3b68fd705b509660698091012a00a4049852102b63fb47588f8d04b21a7c3c0832b05c6089c7f448ada90622b44cc866f116f147c93a46df90aa2164a4c88b7012e025436f896d0a564d4c4d888b58c2e1a7c3b6949a8dbf215442c884f293222d445b809701220254049915126a625c430b809f0a5a3ac40ad89651d86144c36f8978a2a3215442c884f293222d445b852b0cde025c04880950126183c308861b0cb2145430c809f1d62189c411815b28fa26a48a186ae916f228c4cc85290d3e1db404b809526a622da45ac85510b2526445a852f0a3219bc8a8884f012e024400c809500524d4c103809f11ca3b5a8a8c097012a266445188ad08ea18442c79150916b213c45a809f12da025c048802b003202549a989b107960ed477a54999e2621ea3cac79513171f1424a485990aa262ca4c8858916f22dca4dc1f905b1266604b80951331526643488489333185c9a988b690d314e419991d890b321644cc852310d1266643484d9133151969a98970933344f440986190fed262e42a852728ca262c495891d1046520c8d0892502b64a64490498ba8ca149c42a898b0c2e1fdc4098999227a134c4b0499990aa149c4c586170fee204c34f878129062664195815b227a134c4be4999a9060ce44cc815b2931266619c948313325266a3e856d01aa) (ReplayFast.packedGroup 6 0x1ac0348e1f1ce2514c70384bb12fd02ee1f7810d25aa536ca6b83f907ea0fec05d949d223d02ee05d92d50b1953a61b8835aa9cf07448c054e58c2e07e416f94e3a91216daa6bc10d01764b54a6d806f004637cca6b840108064454a6794c1a98241caa6bc06f07de448c1ff94d7222d48ae147922aa9c309d4401538584664e12a6fc2af046a4212a6ec2412271536e96a80bb021a0fbc037806929b639c473783fd29ae399aa6dc06907de536c73b83f129ae39aaa6dc06907de0fdc1f994d71cd15366418926ea9af52742c654d580de01a47298e5907ee395a709c1691c25534e39e821ca98f01bc0348d211a360fcc68c54bf8462468aa58d24705b552a601280170cca198c1e4549d804a005c25683c4a5d3008400b86650275221e28e8886a5bf017c41d888b10d62234336926f1022450c3e486b10d5a131414a82e3089e11f491652d5821a02ec264949d09ca531a7c1c66d29253d1e81383f9204939f6255949c9bef009400b83c49beb4d4496240bba96237d405d810d1bee0fe41fd8f471f0537de6fa80bb01b6035c0348df71cf64b544d985691cfa01bc03685a10c5a17aa96ac3d912fd3e0e1fa8f7587f2447a7b4c335120537d6a58806f00d237d46fb8e709beb37d40378df7222e0ffc8914df581764b5c4da8df502193d1e0368023299e533446e4df781764b5c6fb89b49e2b0b8c8834df59bea37de26a897e9beb0fbc0128017078a12ac6f9806f00d2008c738838ba99e0e2c6f74df380de01b485294a9214537be83a840320e50436086806f1bbf3ddc03780691bda52dc0368f5307de009400b83c70b7a53047a34ddb846a23721c5c23311b904361f7810d07ea0fec1fc80bb1bb63d947bf86991e7603bc0368f551eca01ac78a805f10d620ec44583d9097e130c1ea868d10220b941c58297052a3e0c7b491f325bd377606b802123c9376e7ba88e9804a005c1e381d38bda50d2086c0691bea02ec034806d1bc601ac6ed8de701b6017c6ef819f1c9637cc6f894b708960fc407b8699021a0f6425f84c303a623a41c5808f011637bc6ee89bf8a1626c2474c06900da378c14b82891bee18fc6f2438b833e0314934872f240e0e2a0e9c0691be6379c34c806d1bc6072c0e982e51bc21fac40885bd0b661a344df438b833e088c170832306ce0712172c1d30da90436034806d1bc601ac6ed805f107e263c172838b052a0b8c3cd9251247e004408683e30b92171489f438b80d223a46fb42e58b8e0a5c3cd923f07c600441c6838b24a20b9489fc68d1ceb1b544084e4b897a21aa6f4cdf307ee37c2474cde906be1aec4ca40bb80d215b423588e9017637c270ac79d247e45cc3cd8009029102ee2b688e908d601bc03480bb1cdd1f8e01080170d4e0ccc09a40bba5ae52fc23588e9017601a401080170046347c7188e77287212a409a9155100502ee23592d7017652fc2bf87e3102a44fc44540bb91d211ac96b8069017652fc73b40bb80d211ac73c8e571a3e0fbc96b84c925aa39a427a8385008e12a441d80bb1c960f5e3538377064902ee03580691c12067c0368e3d039608c407a80bb0512017c37c91a30d9217242e2810d0daa2044346888a817701b40348e3d051201ac70480d700be008405d83d708a2087473a873b0d92042c70a850b23c923a6a58846b25d20fec47486931026206c40e87650fca1e442bf857b0a4e534c0f482dea9a701b4a668f80a9a316442d74f8181de01b40358fcf215244a483d819f0076072c03a91870dc20d9c90e8f8106d644ae14a92e29f0301b4854806b1f9e0a24405821d05c244aa474d2e907f60fd47c0846b25ae01b4011911f11d2533e2de93b491d323a4a66d07b046642a2974d2d7297e11ac0379122a5bf1aec44651918eca0b7a7c0c46b00de3ddc23583f507f63dc48c88f8125d23d227c0c06d1eaa01ac78a92d704663e047ae883d11d21a4c31f881b1f061f9422c8297225a15fa7c0c06d1eaa08cc01d8f8100d63c5496b92df06ce23a4349881b0fca15fc2bd819f0a4e461a96fc06d1eaa0a2407881cb046601ac78a80d71e76067c40592c525c60b843708f69243a4b7c10e85c71f0546460368f5525ae16f47a4823311d21a4c2929190a99743c4a64c3f521cd4b6e012801725b54dae2de92e89fbf03249b54eb79d6e3f7c0bd8eca9d6f05f40ba8eb6a98f373c44554c58cc61a9aa61c6690d595306119884a84f309e416854bf89ba13444c754bda5ae13aaa56c33f23a9515e0d294569cfb01b40348e3f00d6382c34286b50d061ae473e94ad1cc5383e0fa82d89b9f474c3494dcd9b9a377c6e481771bb937366e68dcf02f6383a6e6c17d02ea3732a58c3ef271b13cc96bd2d7294a0fbca58869900de01b4847884b0bf24ba49c654bba96a394a97ac013000a4bd2a5cc33105960e02a5bc06f296e0fe41ff8f6ca96f01bc0348ded07e237aaa5ac3f907fe438aa56c2e312594b5e96b94a58bfe218296bd4a5295a4b5aa59c3750c7e469aa56c06f00da005c01194b307f24294a56884aa9670fbc03780691ce252c62f99434a95f39ec1fc9126a95b17e4119820920e93e5e25e8f96a7570e149d554ab83ea2502842c06f00da01a471d9043a08608dc84254a980de01b403483f7080638ea843c237210d529ea538955099a25faa53c4cb09ae254a726c2310466)))) (q (q (ReplayFast.packedGroup 6 0x4b6c082848d025d09e613c806f1bd221046cd94b71d4b14dc35348419d4a11ac08683ff1bd234b413c80bb01de0fbc02f8f07033e21041ba81c30e5a1c34984881e908309e46f4810d1d4a0ffc77780bb07de3c1c0828d2d01de00e409180d900de3b8c1b38841091a14e409781990e061c2493f870b0dce4e74962906890830fbc05d810d1d4a0ffc13c8de91dde3c1c082819f01de01bc02f8025002e18fc1e2949d220a446c353829505c6113c29b922d08d62102777c06f07de01b401280171afa3bbc84e4f0780de01ac01280171a9a3f14777d47f0d4d3b8e077803900de067c94481c1230e0b8c3968233220a1c1c834812f091a4b6a752cde91a5a09e408680bb00de01b403590f121463f240828ea506ce0dd478a92889d4b01bc752900300de36cc06b80210d4e14cc8f24ea580de01b4851812301b205640c8927f298137a669688449bbb067c08280ef00721b8c37392090e5e04bc0e1848d0ada52f2696c0bb01ae01bc010817302ea34b40b490029a5b02ec0b9810d07fe100c0be827900de0fbc7ef8f071a5a3c3c481cde90d4d09e608680bb01de01bc06480170d4a09e42c4858d12063a940b981751dc637740558eb69dc701bc7868fab20053a9613c856d021a02ec077803900de01ac4228ee31f923a940cf8f6c9dc7043405d82790d4a16342c48845120615b4077803900de01ac6ee8ea500ea1b9c39781c3033e06747c74ea586660cd406c80c929453776264853d00de01b40358ddd1f5615547718ea51dee067c34c92de92071a9413c85890a7a163408680bb02460fbc06b80250042005c04c817d108a064419991e50aaa142c85c83ff12060f14272885b111622346edc33f29b1240e0378433222509e608680bb0072048ca5b8ddb04f202640be89030322529c235806d00de428c4498eef046a4c9413a90cc84f352dc6ed80bb024601bc13c81911d6e3c3494ec46b116109e66ed86a50d46043405d92d51dde11ac46e908526fa09e2777c0ef0072036406b806f00da01ac8518fc9200641cc0cf81750466461c922836705c20b8c1ad91069bb70434037806d1f564a747868ee308d6533c6ed8eeea99f01b40378ee30d4a1a8c06c80c926fa2374168823304ea3b62a5bc06f21e211ac43b529d817605f47d58903021a00e406b8021294e11ac0b490b980da01bc85180d90192008c19a8333049a42e494e82d121994a760be80ef00724a72a53c19f01de0364064935b11623db4127833329470b449929084920702ec037806b1f6e3f24752846b12053eae06b8021031205a2481c0d900de01ac011817d11620cd412689031f56094c12b86a50d4601bc992939520a109e606c80c904f14216a6f806f210a52861199050a64b005c992539581b203249be82d0a6a305a475b53118d520d8a709cddf0b19381ea0183c48e331c1c38c4ddf804a005c29a83c4821b04346ef8535017601a40378e53021a15b470f8e6f01ee381c68d86a69c0f01a4037806b1c0e067c082806d1c76036406b805f1c26070c396870d103e4e7417094e91cbd384e06b806f00d200840b981751c254b5600b802304f6080a6efc86507de01bc0348025002e0f141d78e66936b196425a410d80d201bc0868e52862b134426a81d3a5ae26d2086c06900de0fbca5093111ce102ee6ef81d300de01a496a810d01760c5296ace531ca20fc472b4defa89a384205dcddf03a602ec8fb8021002e14d429b81371bdd37ce03580691c0a0fc47044def80d252dc6f84ddf80de01b46ef8def07fe428c6f783ff1bbe074c086806f21e23ddca4e8df32981433e171880a9edb4d4403a4e7d8a6e13d26f9c6990042005c011813b064a200c25491769bdf377c0e9810d01760fbc03790e3062a01bc87186991eda14f427884a90b11377e1fc83f503a602ec035886b09823f1a0e9c3ef004a005c1e38ddf07de074a6f6c0d901924df49ca82d09bbf01bc6ef8e7d021937a60128017094e0f1241fc83f1ca61004871483f87f60fcc728438b8cda1a42086c83f017601bc0118de91bda37bc0868df3219e448c81c83ff0aea0e2c88b50cf87de01bc03594a70802100c88a8fc9095a12ec4af4def9bda0fbc0348def294e0fec1fb84b907e6257c2568e689bdf01b4035802325aa0fd41fc911f21523f3ca6784c120f608cc46a4ded8042005c29b8535026d20fe05d853d1bda37a441f8def219e161496a50cf8a7a0fbc2c294a09bdf01bc034853d00d639bc7388e070ae212ec2c2897e907f01bc035883f1be637bc2018fc9219a12eca514def80de37cc29e806b0046448c8678fcb07fe113411a8289222e533c6f78585207215d4420912c907f01b403583fb07f242a47e790d308ae017c0d684c1107e531e078823505121f9c91886e1000601d2a51c23511a93de629e85869bdb528c6f4c06f1bd237b47bc84031eed37b61fd83f91efd37a603780691bd237b2a51c0bb0a7a01a401194c729aa1614a7094a3021a4b5425c83f712fe15cc71054a380da01aca5183fb07f23f3ca6684c111a9528e1bb80d9019201bc6f98def04660b4446a88c911ba0cd426894a2a9ab01bca6a94db07f653ae1fc90faa9b743cca6bc40321e1531e1f7806f0d4e52a4a63949d07f20fd41fd911ea93b36cca29c3ff1b554b5603580691c4639dc7058575098225fa086c53d00de) (ReplayFast.packedGroup 6 0x3a49ad528783464a1a93fc0eb26893c360798f0c84f303d413c520581e64812424c3b1109147c607c82c0a30f0194a2a516d81de070a8a8c29525351b4e07986d2a23703c48b6511388f24ff2882c51b27d120ce07b8832905f03d441750cd88a220b2414c2931051209e01b8826a17314d4a474fa783be3e9a777c05b1ddd42160da8df6a0d3045c8a85053868646ea821c523283140ce28e93e6903f018c40f501f81fe205a4d2c1b5134925fe2e9897ea02b06d49d1473985461ce2363c5c70d8d402e92693da9c93119c15380e29c5f3924717823520a5392611882331c913e4e11b8f92a007118c9dc47238e460b6a7f1c1f904c93f7e27185849f9f07541134fcb89ca1a6a7e4c35113513f1e19c89a89f8b07c430b941a9f5f0a741164fab805a006c1044fa785de08aa7d2c1d504553e7607886c69f2b483c03b4f9380724e7a7c8c25126251b1e97a86c68acf119c0dd86bb0acd24be0e8892e9f1f015c09e487790ee51bc7f14f818a6a12c27b4c6770cda19cc6804f1598da04ac56149a5823e2692786c4030af211ba783c1cb052a086a780c0fb25e13bbe1348ecb8b7a075c1034ea78a5e39d624085109c1719a47654e098bae270a702c11f0a1a47926fdd043046a52826f9c36127220d6a6f6cded03de07d454f4ded94fe07e45474ddf8a6e45526e5c09700d60c2c18191df0cbe0e8c019497f8ca6193432c91df053a08a24b4c08b0216069490c495f81fe4aea481c0830102033c474c01f07c922c630a85ae8fa319ac2c887d10d1d110e221896909a6257a221c4d9099e25fa1ebc5250885085e30a914c821b164473a868e81b3171c78040bb80d602ec10b810d01b20fec1fc8fce81b301ac0348e0b07ee382205dc0bb042e04341eb83ef07ea377c06c43d780d2085c0358d07017604341f780d9920623a205dc217021a02ec1d383f51be502ee06c83d700d601a410b810d01763a9c6fd8e051c1201a410b806b01b202ec235936b1bfa37b47008eef1b963eac4208df9066a05d44584eef88d602ec0be825b1ed24a726f6c6a50d4601ac0348ded272a372c19a817d11613a9e35286a300d601b401c83f911d23e9c9b58f9d04663e5407792c50dc21b8c3778eef1f5e37b49ca8ea7049e4eca777d21d00d601b47d381cb051208741e982791d4e3eac7c8808b020e516213cc17d04f1377e03594a91a950f5e10b8eef00d601a408688e907ae4dac6fe43d780d6085c0348eef07de036408688e92952377c34c83d71c0201b46ff823110953bbe1f7810d042e23a46ef80d90d32085c086806b07f20fbc47494a901b23bbc1eb8fae9ddf085c035810d07f201b49c78fa691d301ac6f983f507f23f1a261c3f11cf1085e10b83ef271a085c06c84c30d32222a261c8e9042e132408680bb02460fbc037806d0d1621aca1a84f10982130c29a84b50d1a195432c88110bd6450c30d86ad0c5a2232771c51d08ea1252765d1f10d5923a61f788e902193af60e594be9c97129c3534e13a39a1a4a6fbc50b02d537be17b82ed0cbd37a60cf80f52461377610185be9ab7199433084ea9a5b0b84a1148d18c420dd4988489391a204ac44943d18916197a10bc3ef07a2043410b83f907f60fd4709911e90ef05f40ba8ebc87a30f441ead2d711150f46086821707f20fec1fa911f00da42a405d812307de036c06b886b0982130c894868d0ac6206c40e94030fca1e4496d907b0466237403690a920f608cc2bf857b0a4e3e0210bc2171c96043210bc069021a0fbc73b83f108d639ac70988768423195432e831681b3085c0348e57021a112c05d806b1c0604140368e3701b2035c064805f1c3a20ec0cf80f708d621dc1e8870d273a207c0a48e4f05c2130472d8211018a1cbc0e281c306ce05cc0ba8363274a3842108c06900da38dc108884a87a301a40358e03033e01b471b805f00421cb43cd81c3052a05cc0ba8def1c9d085e10b80ef00de3d1a10bc10d07f201bc03682172996424c962936b20c1085e05d806b10761b8438586e3021a0fe401c806d00be409c7dc9093103e067c082814907a20f5410b86c8875306b418ac4c10291085e10b87e684f3096c050410d821a02ec037806d04f2409480a8315203e0ea44208277201608cc0648017015601bc6ad8ded0a6e237423590369083032400b80ac875301bc0358f93020a01b480a803907de017c01280171d96022407388411a5a1bc4050824f264a402c96281cb0dc61b2490483a9025e40cc24683c49a5b21040378ecb01ce01ac7c9810500da405401c83ef24a61c1c962812f2016123496d903307fe40da420c06f01ae00840b99350862b02ec0378279021a035c010831502e64d4405d810d04f201bc18a817300da405498a86e90ec20a2411a80f10192005c97d80a8862b01bc0358f93020a01b480a93150dc6482401c83ef025e12346fb83af206509e605d810d00720fbc037806d00d634b413c8315017e067c0d08fb71f4a3f247d683ff08064c5411a8fc51f961b843718699243a48246fb848d025e003c10d8f3511150c5608680bb01de00e41f7806f00da01ac42090a31f9243340829315046a1b847b6870b0ada203c18a8ddd2245210608680bb01de00e41f7806f00da01ac1ff846b03861cb4929870700ea42146f493151f4a210484e4de980de01ac8658fad1083)) (q (ReplayFast.packedGroup 6 0x133452e54e3a9c60b62b09c51f0fd158460fc92b0ac1f02ec47c560d8a3e299ab05c68928c1582606680cb06c5581ead6868cac0b0d0c1b5541983f25062b01c4e90b191d663ac8266a4db19cc2a5847924da1ab2b00c67323d13ed634c8fb4abff1564361555588ea5552afec529196157ee29c84b0a4d71db440e926aabf346641c055f78a962ed2afac7bd0e6120c63348830abe71514a6c55f1884213eaaf7c52912f144fe337913eab43204cad055ed899e295aaf5d3112bc2158aa9dc1f92a7555c60fa9570ab630ed426595b0abd329a43f9c53f14bd1ea63d487f2abcf07bc15a8262a61b150c98655e5a0a646c68d882d8ab23150c2a28a548feb150cac847598eb21fd2af1c2a7234d57868d384672621577e22f8562a91b523416c53d18a7a4f4498855dd873e0fb288ed11f223a10cc78555db832a065c028813aabab575451b55d7abae28f2aecc11b02a548269048798abaf133452b55d589a2291a9f5c4d727d6463aae9c3af08d6135c8dad1b51dc547ae02d91eb0789574601680310915573e0678568ab9b0ebc8c755cb83de51522e5c8190fe2172aae4c159032932a62948ca88883135c1d7846b092a11043d887c2ab8f19bc93a51db89b60ebc8ed8ee2ab8b007401883c49953149428f8ca8a8574f1432294768b33198c2cc942aab87149463555c18cde19ac60055bf83de487aadeccb709ba31caaddcc1b09ae2fdaadcc66f05cd56de15a836aab6b2ff426d8bf0ab6729bc52184d714a147266258c352392318aad8c47328ed54c605d886098fb54c463e910f14a154c6ad995312b6156ce6508cb509aa31aaad8cc8f099a3342ad7cfbb212a39648629029219e4372ad6c6690cde19ac61255ab82a20c326eec031003e16746ee55a988be1184a9555a789e612baad2c30d0d11443e26984dd147140c651e84d514ad40b6816910f0af240c2816c5730ae240b2ad1d02f221a15d488855a18d22567e337866d17bd56760708562ab3704bc90581c2ab331db4acbc5250d3d48be3349492915b48bc456559588d622b2ac9c4d309ba31fa77fd0f921d610dc77f558988e25622ac8c5451881522ea4586aeab1f152ca61558d8246524aac5c54509a6382aac4d4bd0969561e0f49248ab0b07bc16c5121a24244941fa8e78842f164410b558387b241d2a0dd489283556060fc8bc0a9db150ca76557f83f207d4583557d8bf613caabdc5a30cbd55e607e8640aaef152c2a18cd099cb149428f8ce4aaeb149428f8c4caae7147c66f4ccb8cd2332aab8c1f91609332e3368ccaaadf19ac3368cda8e471c8c0c1556d8a6212042579403072a55ae02c83c6aad32f340f78b66aacf15146245565973a13545da4b6383de2d8a577c52d0a4a2bbaab0c5252ac1558e2968a8caac314b4575555f8a4a14b4578555d8a621204aadc05b00ae12d2aacccb117523f145a251cda39a1a3aaabc61b2a45555623c8ca6aaa7185c3fb555193161fcaaa7c473199155360fc81f515f9552e11385eaaa931fbc3c6554788ea51daaa2c3b52801550e2a58cccaa83133c669553f8c2a1fdaa9ed485093554ee0fa8b0eaa731514356514d8b2219ac8a655378cf21b52a0cc1f516011f2e3f287cb0f8a19cca0c553589b61364560541988e61514a0c5533a90a410aa98c4cf09b631daa97c1f92a5b4abc89e552b8cfa1af2a94c61b0c81549e07f82d092b70e844ad516783f2459a1d1c031003e0e8aa92c09f0889548e157864084cb452c13243a387460e546ee55218b7e17ec1e2551f89b25476095886e959b14a4296852515992ad62968ab4aa3706f494f487590ea1fd2a8cc2af04f9545e1da88b0aa2b1364437c86f2925544e09591acaa2319ac347550f8cd652c2a86c1f5283521262358848aa1704aca5855098c2a1f42a83c6850d81541609582daa80f501c24d54b7a96e33d2a81c3b50c2a51daa80c615278953fe23a8473198953f68b485b0a9f70ab432053cfa79e4f6a819c12b206553e60de8a6aa9ef056c56154f584d61902a79d41d0d2153c604b913b095e12c41ca8131006553be53584dd147d53b62a28cc4a9d30cc499854e1822204d2a6fc33b2719257605d895c92af02ec4ab54db817624c2a6ac34327194b5633692d4a99f0a94a65c1b306c15306017801f027552fe01691e4a97b048c16d52a9a5521a42a5bc4cb19ad52a61928d68a94f19d41a186aea9474bac32054a1867e49bc8cf8328a91f1f143f9547f8d0617aa9add35b106d51be26c93c4a8ab4abc34954498d323872a23d4471bcd431e3b182d8a03b430c80e8575218d50d609589e6a83b46444095419892a13141f8857a999f152c66753fd825627529f4c54329b14e462399390a7cf512472c53b3803e08229d2c64b0d4d4e8e2308640a3bb11cc8ee539f85920a0a8d7c32f235e0b62418c8310d214e6e2a2857ca72b0ecc8c753918256477633691dca71f474c89e538da7ae44f29b5c2010b7d4d6e40a926ea6a31fdc93c523380c648ca9a2c4d709b2325298ac12b10f6126a4a7c0bb129d4c4e65184d118d94c4633e86c0a613044409e4c7d89ae13642658c7ca5eb135c2658a38a5b7134c5234d61a5b615c42bc8d609f1704ac7c552f18cd24f1296fd2730d254b6e6af85751b894b5626993c49edb03bc7b6490d8a6e243294ec67528394a6e02d939aa513) (q (ReplayFast.packedGroup 6 0x13ac2208255067e4abc9f295bc84ab40bc7ff8f6b2192398c85b825521351106a2a8bd919fa330464e86190a4a11020b1c16303294fde33a93f6a7a71304a2b530d8676309a6eecddd203609842cd85bf00a647248a9523b867e0db27f2cfe52b6d472605680cf0859454e2cd93ef0c22075cb274ddda03609846ee510fa1364324731902f10163f0285dce7b2176435488d90ac9e8f3d1c70e501b8b36406a657d5552a9e32ba859c2d924764fda80dc2610b7e09c4b104ff582ca14427f2cf310f152fde5f58bf109b22fda7c9c5c716dd3d6659f846b16c909862f682609c871a1ca2d865e97cf0cfc5f34ddb807201da498c61904cd0986498824f00aa50842de8931049e24940b9866304c2190485993972ca6181c7528189031a0c946ed8e431eb209441938fe49eb30c9c7fa4e43a09242bc721901b1f263d62859c26121664d4a598cb1f06762cc2859c5371262093c02a858d0b1216e43fa8031078a00b4a368663093a4e5c19292b728c2594cad242619262093c331826128124e5c06789b10902093c9cb80cf019658d27c4c1ef235d37d61a3833f1621376e859905904a242f23fad64f27dd1ab66ed8e2927a64102130d30d1262093c9cb80cb019e15a462a83a701321fd49a9824127de186c7c482612c8a312462c8c3318c21ab489888378f4a20da130cf8904c22d940f7962284c33e246fa86ad106e1e941308b55167e44c45b74261906a1d541304f8998ca2dccaf38cf08feb24c41d380992ade204c40c87550f4e1fd44108f8926a540c688790309f1309049f7861b2c4a09848e447f5a61a24c412787f50e724d4a62ac4812c711fd6498824f272e032c06785390ad23154ab788130eca198c9f7861b0d4e0d7c70581890a260cfc3fa8ce5ab0a2ca262ad56f10221f2440c87a710261d541279397019216f402a83a72392315423886452c7233947c44c5581220264b2e8481227631548a9824104c15976b1c8c5504c209049a951c9acba2d9a62acc55239159765ab8b4122622dc2130c1ef056a0982b2dd5851645596618996558236197ab29c0cd01960d82986c931049e01549cb83c5019a00c41269352a16b43148318251216924c602a893128424c32b27c6110c560932b23cb9d09b22e5a986c9310cc64c34a079409272e033c4d89397019a032c1b080cf0a72591c2c486410a7a186c1928a1126b62eec5c98ba317aa0f6419f90d8ac8f1204b1ac5390ad214440c486a6ac67204c3bc832ca8b70b4cb1a5147a28e2f62986c5b91262198c9f786110c3618a4315932726192f0e5e5854317854a2e9ad928aa61b0934018824100aa4e5c1e280cb0a721a9ca2d8539261a16242c6856b093a1452986c5690a264c34b19964726b62eec5d184d117954c365e2930d179652845c64bc5979a2f1429f8bbcac8f58cc705928ba5162e4ab19cbcd174a2ef45eb846b2c65376e6ed964eac435884306563585aa00ca466c0bb1199586615582288d5b1ab43598671067e3182a63c065298d316e2928c5a97cf0d1c5f34c5b88d6160262acc5b189614fc62a4df58a861514a508cc8926301546fa83350cc6166c9f7860d10863a94a04824b0a7224c406d84f329e1376e11b82311c6d24c6a0480a5066a015404889b12c32257405d895712a6255449885451bb5586629c80e329e2059425581949beb0cd4331947b17c317ec2fc8663066a4e4c5f04cf98a7244ec019813109612f8631486252c42181c125824904820cd42cd86630c7e08a4353853719f22f8414181e90b7a37d463e911d2c4656f6b1a8c58a23b4abc9f24df59bea39f6b2a96532b7937d688e945518452f8629b863f012a09040b980a5014e09c449285bf2a420e9c01280e31cfa0c945f08c7d064a066c6fa4be18c3614f4b238be126b656ca73ec19b064a1584b0c8df5a18a4254814910120c6396487d80f50aea37d267cc663066a39f43534ced8d66512c676854319f1308e64e83af19812f866118be0acaf197418755bbab76300ab2acc9d1982135c67e565389b613646484c23aba6308c41a87792ca644e46014c23a94e59243388c22aca71de43df8ee322723052b24c33f0d5d574e19f91f297c3574cb22964927ca204c3df8ee31d662f82b28c33f06515646ac88a610a96295aaead2f52ba9593e84193d31c89593616b9276ac97016409d4bdd868e2f72b24ceb317b9591e2b381b906194a2e19f832925161acab22cc530a863162ae9cca926b6574c62c56438ee620dab20c537266158fe08981150cbd58f616a830eac7747940c856398a66143ab11c2d9067e4d1a77fc53f1dfd1d9e3b382d8ac430cd4b10863f04f958862f681ff2c420cd4331862b045217e42fd863f0d4e09fc29c818b031e2494b1155d398a630f4ae98c32ac4713ac63e83252c4558de344865ea23f32bc88f8c86ac6b30cc88f8c3cac670f64892511f88d6447ab18c2d90eda2074ab7562f814a065a486c0e3014a2432b16c66d16ad58ae2448510ac530c94ad5556f8d1e49bcab756278cd6336ab12c33f06bd4d0e19d9342ac47431472c9029212a42d47fd82551ecd447e1d784d7223d58863318ddea6b74d6ca61561f814a09fab0ec34323e5586e29b9176ac33294c52284cd14bd5856b0a8a50a28f451c5d2561789b6291a5d3cba709b6133c5cc4ba7974e13545cb56159486) (ReplayFast.packedGroup 6 0xb622cec61b23ee382a222c3a70b36553c8f59577084205cc2ce8a0f17120cfc2228ce50a522d22672c1ef1fc9111619f86190fd21a7c406915723361e043d982b1056e0b6419492bf08892e2661e8b2f0c3214a490f459da7ca204c40e87650f2216745c48c55867e377416c4bcb84a20daa5c4d3e510261d94b3285292cb516769f288130f7e16745c2d4a1067e090480d91f28b3b2e1c5c28529231e2e220b2c5ed0b3a166c0b28c550b7d05960b283a7179633947b5ccfd16e607bc8644ced8a4a487a672cbcb0d26204c3b295690c32149496f4bcb97b22f345eb8ba50d2620643d39131177905962f68164915b1894306483786d60b64128832884f74f944098765067e3dac16c41658b361674b34965302ca1674aa79669074e55544569353048209ec8d888369787555413d8bcb178509ee13d962297970cfcb118ced290e2f2a5e1cbc3251522b6aaa83a70b3610846728481106e22b413d86b2915b1acc0f788ad167d1ace19f962324f60b6412081590ec6183428891430c3614f435948ad88d6186429288aca3630cfcb118bcb23621e2a5e5c36b065209743c09596906f2f2c5d18bd508d60cfc5dd9265106e1012672c3c119c955565c98c59165e432616c86192b3105960b2859b0b7e167462ad6692aa9059662a95d32a9e4f9440e87912cd216748648c55078233942148481012e0f042cd82552b2a183430d863f0c56382c29e851101020592acac241294152fe355905899cb599cadb4c55874e553cb34859d297e4f94409881519ca10849f7861b1c1614f462a95750c321fa2672c76519ca1ebc3b282d903de2c842929594a97f166ca5f96538b7e5556aaa95bd984e510cb2e54bfa7ca20643d383a7297e16f4ae995b7090256f2ae9d5d327dd56f69f288190f4e0e9ca5f859b2b6e0cfcade563384820ca2aded3e51022450c8f991d50c3614f4306851104820564b1955b7acc256d2a5fcb8517222e348988b88a1db0cfc7f24b2f83de2cba857c33f2b6d41262948525196922468578891209142d6a5f824c8b3b553c12a859d23d613ac1929652a09b435c87586ab21d91676b2285ed0b361674aa795770b7e4134027801d0c82181cb0c84eb064a42d43568b0ca193536c19f90c8ab4f14942948cb6a163025cade504dab4e5482775ceeb21623bc412b90569dd74134128825b1dd5413676e825320995a1619f832aad075334204568183d24abaae9c61b2ba516762ce8031003e0e8c10195768b3b59a4331859d0d4e1d24abb567d83d25152ab4d56905b11676b3e869310261d94b22825527f21672b35c04d010116762ce80970b3616fca908017009e0164320862b032205960b2966aacff015c0cc567dac8a4e8ab15c0c701a60b420b3c1672c55597e070965eacf74aac306567985360a8430656458b365914abb83a30c7e54843069677803a59c614d824cacd314e4299954f2cd25974b385675809e0202b39c32321b959c6af3859d2aed59be8318efd04b64312b36d0bd1de6096c82c566b8202038a90ac0dd242959a6b229660accf4aac61356658c324bc2b31c63f27dd59862cd85bf0c7e4fbc3068395053610b4b2fc0cf05a1553e199866327260ccc331954f0d4d59768a9859d2bcf18a49d193eeaa9f14ccaa7833304aa198caf38201059652e413f837d0b360c8404082f705da0d3c32f93cb0c520404a198021004a122ab29cefd21f610ec8745645a88658e62cd96358c7e1832b07c1b323c9579eaa793bb2872553c9dd8533066609540c891e503660df4a218c26a77700b49dd554f8666198caa786a6ab7b0e5401955b5872a56ce9d1842cab4f0e542df5577ab4e4fbaaa7c25506660e5c299954f2aee569e2cd964f2b4b00740189520aaef095419983970a664fbcaa7c3a30b36309ca90842d003a03841265225829200243f351c9820a0522613c59b0c1a1844314859d874610b21cbc2cb0505098619094b884ab0954331833327260954199866304c217b485d85371bde0154a0483c5231600c4012859d072e1fd405282cb04fa0df412093ef0672186c3149433069e31f416b865f0cce47248d88c26a3931abc41a91b18ef20ca288fd1b10d5d37be2cd85be84f72f2c0f78b6484c3095419986631d4a16f412a83330cc609ec85d853304c20b2ca5c837d0b7637bc1904c278ee2204c3468b731a0246a4613426180a6080c2cf8260a1770ccca62427b84aa0ccc33186590d4e14cc13080a529724ab432c826105960df419c8367124a024419082e1069a0d3c912827b14e24f2c73e84f50ace57a485d4957874210b213dc4f505960d9c13d89572b66038c9e58467217655dc88f8ce284f75644a6c4261a55a014c10180312392184212ad54f04aa14e413086632b4a12d413d86590b7d56960c68ea484f7014c331954f04aa14e413084b5090209ec2c493010159553e33182552a9e4e4aaaac4812b4d553e12a853904c2063427984b6a8af55dc664854519c55086ada84dd17ed4326b0788cd2b6e536a85bc6ad167d426e264858ca05f14dc2c3501b8c3618327ffc4f10b0d3dae937881d0f2237761b582512941095612a853709e21632660c2a90451110623183e684ab377480d82610bda198c2cd85bf22a631f402980ad019a5174b2980fd019610a421081e90a66249495686a7031206342b4851108e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4454891f1246226446cc15b253122a605d86670d22206c3f289690afa15ec07b80d70042479440887c906ce54b4a49804311b20ce40d0898d1152229423c84c705c639024c6c06d00d605d40be8ea092d3146c29388a891b3199c34186850d2220443b794932a5a02ec06b802123ca206c3f2881306ce01a446c851b0af64f1407b89690d6e3c14732900102f6097c41349878cce1a0c342869110361f94408876f10260d9c4c383390d6e14942bd857d01ee23644b487d30ef2194c48f913506521084120861292d302ec3e4876f0fa61de43b2805f05ce0ba473f898d08f244d494c82db05b20ca426282e507121144021828f12d139fe10a89a1033e1f4c3b2807b0dc21b9c385872f03820b6c0ba92992391268603780691ce6171c73f48d99246268446c82e6930f261c3614e4180da01a47208feb00ee05d495242178d06074c26982171319261e31f837c91ab074c1ea950927b1085e05d89530cce17ec46a898703ea085aa84d5092aab134c43555098d06199c32a869110261d94aaa9577002e008409a80bb1106218416d88ed0a6212d41d383bd2a1221faaaac3332aaa55de43595698a7e21c2aaac64b28f5553e30a92d4a7b34f640e955478b8a44fa46cc21511b153ee2e38e0aa84301ac1718fbca82703bc0e093eba4aa01da9ecc88d0a8a21aa9ebc511275b035c9d4c0210d4e4e7e1998168893714ac24d535980de01b484784c1212d4c363b286d50fee1464ac449559c6e171c72948dd882e12d20e9c8dd12aa074a4d9c4c1101d26b619d82e692ab02ec4aa85fb136626b2982c62727dd26ce98689b30b2219ac30a9304a61b02ec2fa8954936b26d42df52bf8bce586213cc03f04f147c614691f082cf14cc0b3528b8a62504a916c06324591b2e04586ca9c2b018c70a52038b8e480c06c527f833e4722902c3ff007a01da407d20507f245cc407801100064ea2923c04d23810b0e16482c301c534062978d00a46f01648c58136a3d719f435e82ad262146c62788da08c7b1a0c31e86bea28f14a4ae6511fa3321902865c059078943262ad85889fcb4f5c3474f798c5e4f627b5c29f29f53da62ac93749d4f0d541a980e29a0315542c44c61837a149c2be4c558a8646ea624c0a5273d309e02a80590321308e30687390bd52f8629193ea97b30bdc32f4bd58caa195c0904bc381f602b25dec51d2a8d2eee38b86e2975f136c51c4b9386664eb224cc47509312e260dd8360970b14a4ae14b73a84256ea5b8c52525a90956240848523c905960b2833504aa2cbe29c94c484ab059419a825529891e8e0cc8197022250e212ad54f02ca095429987a30b3658845f08a01a88619023d1cdef2316592c50089b10f45280606f963a93174c34632495da11608cc727459f8b3e56923d2cf692c4d1e8e5f093ee8f13151491b41658bda059237ac33f223d101631596790c8105962028165099259a42c646b39ef25362222c33f19ca27b2202c165080a451c7b5959319f655a4203c66b248d10160b284c92cd21014203941318f9101e202954f02ca1324b348255080e1204a018325088a061c28a8511085240c4aaa91c70ad2283c90a833f0b7a59b2222d6692989101e63e8164880b10142cd95bd0b7d1016aa78165184e56f412095b727de186c8188bc282cb17b40b241f3a41604ba0b2c4452a9e07cc4ae81652cd209544c58407074e101453e44078902520c3318ea50b3616fc25a84af22a65574955925b030e10a4203860c880b111412a954f03e6166c35985bf22a60e8c20246b3877610161f48a110c321a4c40c87a710261d9416c87f703de2dc45a0840516ad11160f9859b2a9e591422283a7184659f42df4445abce166c37a91eb22a6503c2228c6517b22dcc64e8d01056a1acc86546f58b7e4c9c2228c6517b22dcc64e8d01056a07bc82886b387b23372222c4450d26204c3b2861925be14a42ced585169511165d88bd7174a14a48eb88130f7e463c5de41f3888a05943318ea50b3659a4aa782551316520c24081f3074e16fc25a91532aba4aac1018187085218340118081080f3a9c315863f0202155c07141f3888a0954aa7966902ca262c2cd81730b3a101c8a983a303e6454c1d181e90902166c35986f4880f166c2df83bb02e607cc1f484810dea1acc19f81ef167e2dbc33887a306d61e2c3c487792286101cb4247a384b62e241ec8b548deb0fa46198c61165e186416c87690eda1e9c34f84051891101e35881590a7a3a9a0f9c3e909022f545c98b0d174619c419f86b303d62eec1ec8b8903e60dac3c5878d0f121de43d291430652101c35782930de907ce0f581f3056608dc93f8407065249343d1459d888a0954aa7966902ca262c2cd8a010b7e1674aae967a940311141dd954f04aa166c50086690d2220743c88b8510261d9462a4b8587d22e12202c40507b210f45c44b858cd21a4440c87a710261d9416c81ef165a2c8430c8b25064a4bc420283d9087a3bda500cb8514012e261928ef69317166cade85bf2cc2579c2c4858d095615ac0da8190888b166c22285bf03d2166cb34954f2b7a262ca2a8b89175e0cfc30c82d919ca1db49ac8b48975f30f41d78c3297132ebc1d78ba2931751544c58b89067e0b64672876b16922cfc3e28b550a52463a4c5cbaf172614a416c86b30ed611c44c54ddd83e6) (ReplayFast.packedGroup 6 0xbec115456f88ae437a23ec44b097a437a1c7c107033a05820f2c24d03ca182a1b7c573034645b2172c1ad265d074e2cd860c828b189c30641438a6239d206bc2150b9902a6054886a81770d4419040a9a5ae074c0a180bb1116035c2b780a88287134c44540bb81ae02ec170806b06423eea06bd2d701ad036e298848106de144206bc4c9017619ec17081d301b6035c0648025002e13bc279888b0716204c3b28143063e216c16c814505ca14c429c856310e210b40558efe85cb074ca498123071620443e488130fa61d9406d80d700da01a4ac484b50902158c438853f226a201c2bf90eb098a396c84b84510b8a4eaa0a2c3bd10fe07d442541438992222c27984ef017619ec42280a90a62202c23e40a98176050c0a282e503a60e2c40d87e510221f243b788130fa61de43b2883b0cf602a406d80d700be158cab488710d82146c23c913506720b642bd857d100e1314228838f2b720ca47c181cf01ee0a3c021921890171324405484585ca1324445838b10221f244098765017613bc279867b0152036c06b8f3506721b0429e8563098e14c4ac4880b8cca0ef443f952f22ee2142390c0f100f102ee05d80d701b6158c39092d703a615be2b7888a8e4302ec96b80d701b6158c26484ef09e614c4445866d0716212c409847d0eca0b641de81f510fd16b629284bf83ea185490f43d58bfe536a05dc1d307aa14fc05d886110e212fc2b785ff111515be269866d0716524c40981230eca1efca0182d910ca07a4291847312f2463440385ad074e163c2df887e897f074c172885707aa14fc438856f0e4213bc2988525097d1c8642a885b0176218498884e706720db43c5876505b623b429987208adf215c42a885b03a614fc43880bb0ade06f44228533294a12fa390c6610d4e0cd44288ce5109512fe0e980bb10c2222c277866d25aa11f41de861510fd11f6264868b292613bc09193fa87ab02ec17281d300d601a496b888b10ae134c336838b10aa204c408881b103a216c3b287c90fca1e442bf949305b23184454804307aa13bc246812f0e061c2438586e700ee389440f8e0c87ab01b4035949f215a3f4481f880b270a0cf41b542e588fa02a417283d510d61c8426481d3071620448a188130eca1a2c037806d00d613cc19084bf0a8a499470583390c360c5c32d85eb110512fe47789cb05b207d42f889c688fb225417283d510d6074c06d80d70ad22234264838b10221f248a1866d00de01ac2a292651c16186c14c861d097e171c4d08fcd098a06ac23e912501e620ec916489585ca0f5443588950e4112fe037806d00d6429c7d485c3097e1b5244ac3d505c24a8a390c4c903a60e2c408914301b6035c2b488950e42223244ac4c903a6036c06b8569111a0e2c4089143017601bc036806b0a8a499487a9097067253ec186892d0bea2462390c06d0a8a1c84932444385c20c821b7c15906550b961b780db01ae15a40e9806f00da01ac44683d50cd222549f28811228621ac2a29265224e42b47e88f1708860a5425f94fb020a06ac0a382e526750dbe1b7888c8f97148ca8a4721a842425a1b7c36f25ae074c445867309a656321b7d2d70246263c3e5922e81534b5c05487cb1115085ea43923a81530f54054885b042e074cabb81d306de14642988533108a547c432436f8cce074c34888130ef2085c29e86550a2205641b781bd0e42226619d832a8e43074c333869110261de43b288990a8a1c8442b4899923e2264195436f842e074c292836e91330cfc44c47218d0a22f446088ee86df199c0e98691103a1e4440d87e50b020db432a853d10261c84288815906de22949e088c5887e4f121b7c6670d2220743c8836d067214f498786670d2220743c8836d06de03e440987790eca0cfc46082d90eba0cba452c3390a7a4c3c45e85451149230632585332b0a4554489457f903a1e4440d87e5037e15fc07c836e9153041423e84c6842f085c054885b067e20c210bc21710d522663428994842f085c342888c842f2234333868b01521a44408876f063e01bc341885b1106215c10b86b50d720cec4d690e10b8e436210bc06f00da01ac7de90f5212e12fc441954710ad02a6054888d112a085c46a81d307aa21ac43886670ca61a4470588130c361f4c89a84210c1522561ea87cbaaaa074a10bc1d307aa555410b444380da01ac85682e31fa1085e22180d70a62085c32593a88887036c06b80a90ad223540e983d5111a110c343868b00de01b427790ad224e53ec44144438d161a2422185f5129d110e3458689088602ec2fa895288871a2c34485c106ce199c34884730a46204c408881b0f7e450c3e487e50f96410c8c691d5298613142bd857d02560e140d0845901ee070491083de842f0f5434588d501b6035c05485690caa144429885330886008400b813d11da13bc7c240a991aa0f540e9821701521ad433386830d0a1a4440d87e510261fb4292857b112a54b49e580bb113223e446085fb121122660f788e10bf6233244ac92d08d624649e585fb11e623147e28928912714943fb40a987aa074c10b88d50c96195405488930a664f5a449c0a90caa035c0648021002e05a428886a50a6202ac333868511262264a4a891a912754b4a4981e9112607bc1cb88fd02562252054c6670d0a1a4440987d30192005c4c383310666)) (q (ReplayFast.packedGroup 6 0x36f2b30c661064a34ea6a0c2cb1a8152964f7812b139d350626486a10b1a35029bdc0f326f5123e247810c9a83198c7d586611a82123ca54522380360b341659660891f198c3309223091e133c67a81f516c9488e33186610cca132c26994a49a83198c0868d331a8234c42bc9222accf11941f65665899e31e2b30d1612ca5596ea3694690501595e1e18dacaca719841928d149e3b00c400f8f1cac9b4b342788dae9a570f0c69552cd80aa4b32b22c6630cca0f0ab1dc0f31e4248146b65627a4623854b10c01107b957a619f8a1293d727d44f581bd139d579e08e8168aba7301419d8c3eab9b304419d8c4a96575534595526d82b649b2a8dc0ff01094d9607f80829307141478f496d803a00c41e4496192c2133c26c898292c32584269896ca67711cc2678496a33f04ac99d4f2ba27a467c89c487790ee3caa7e9c4e30b193e06048809526c93cb62718f8092cb14a428f896484b309648294f198a4e546a212c4251e313afe75f8fd302f63cb2793c47909f93b060bd8ec09d6f3adc79340d181a6034404d835aab8715a42978514ab7b025c04a8610ab7705dc0e155b7805600641e355a3a47e0f7aa0ec1f5283a49baacdc62729ea0512accc031005e0b5aacbc539217555ee341957aab231a749015589812a025c9a9536b87824daaabfc2812aef03f40555569a8da25fc30655558a4e1fdaa49c6632925551e3329519942e04ac4e955158cc21994278550987f236d26a7cd4f1a9a352c07993aaa9f7185448c4d9181e603c46c852c1a5820b0210fc1cb0466087aa52ccbb03ea2d22a4fcaf503ea2a4aa4ac66f24912d8eabf8b63178d488e9118b4ea92709dc1024baf8876367a247c6630cca32c40fa8b44821b198452e8665148e524c2478baf0bea043452d54938cc62962a46d2732a214b0e30b92c2821b19ac0864d5d899235846ae85730af23702a43c591100951960799204a8c319bc7f2542199164d1463652cd8cc61994966540583f229d215dc28b01e20da415d5401878634629ecc9db0256291a9ebd5912bd229c29e0c687062d4ed62d0860ca75307d495853a3867644e41b582412a314d060528282a67714ac8d653358cca4cbe19a9392a5e70d640a852d786720ca2961c1f912314a96a0091ce85ff197c2f591df05fd4a8e71883fb20e548be00e933485ff0aa417f8226a443056c92751d18bda29ac4fa85f314de4744901c1f5123147462f6861514d547263198fc8a2ff0d1c33791a90dba49ba73fc46708be4eba15dce7f046e0aea8b6c6650a621a9a859c543298540b60be803f01d218640505001820a067cacd416b8a5e14dc0b54feb8d4a09fa46ac53911a92f0e0248bc29f9b01642574f37868e0ca2456c5a111593b1679b8fcd1d89096e12d80eb22fd3f7e08881150a213f7629c84b49fb318949d74f398d461a840ca4f3782fa3b12756c17d02ea3ab2631c6552cad2f96631834717c91b1e22c86c69d9319e410a89ac84b3521c12c4eb59d6a05ec0ba8ec89d6b3ad40be8fdc9e4f3c9c74a4f1b9e363a22797c01f00fd3cae74d8f2b02ee3cf2792cf2502ee3cda793cf3902ee3c9a78dcf1b02ee3cba7e8ce931d123a5422c81cb070a0fcc9014ec59d8a05d47584fcd82f63f627cec1f503de2dfa73fc03b1cfd3c8601d80769d8f08b411482fb23bd071e0e384ab1bf13996b1f81349397076c9da49bf8666065a221d461049907ce22f89be838f03a4732844301322e4c790803f091a15b41b389cb1f9a07cc4ed81c713ca1cac37780a11bf2138c4eb8f9d139d37e629a858c83e70d9c29a856d091a13948e185871d8e39d46fc819d020e07ca7e6c56d06ce03a4790803f01322e4c221853513b6071c396872b24a61bbc720807501423e744f28fa989ca16327cec4d50cda1a347c2d1d12b093c8622185350b1a139404c8b930b1a13244ed8f8313c93c7e22f89b09e2f077497b4f0589ee05aa763c5351d8d0e661cc83c69dff518489b42bba5820aea763c587202a12c2750c3c7005e04d273fc23700e9390601b80768f074fac0e244438a6a19942c684e5088645dc04f8a0e888714d42c684ab09ca162480186651cfe1a9c8bb844302e606d40b68d011c81110e0be817701d2026404483671e4e3ca4790806708960ddc1b88f1f1d8e0a2c0d080c50f06110c1a54e0d8036383273fc17d250539d60dc81549ccb14d4027858d09c60202720c09f1421272e08289ca9c1b00bc1e34bbb806200bcb2649cb833e05f401f81f383e607124e3c19f25e6051a4d0c3352c8126565648ac10a862afa4c7c0f72681263681695a2930f2aac546821515d925e60ee82a3044d25a6422822d023603740ab4953809604ea4a7c45d07360fb2496c00d00264602494ca29037a276a491c97f28d216fa477c45b089e15ea368c45b0c450bae17588ef00c61b4248fc52f0aaa144248dc2ab0459246692486432919244e095852b10dd23f6078946500f123e629f94048db71b6c1c548f38a6a3f7a477c2e705d606ac0a448e188be10b246ad13b095d23369d186290c152306314860c917b1a9425848a5869e0dfa44ac42b0a1d220e296935090ff0cc4961487180b642c2430c6752165216e1448f9c90a306140b546fb80c21bea422d1df0455202e2ef93268b8b00e4083817501de05845dd80768aff3e9c1f695dd0062) (q (ReplayFast.packedGroup 6 0x13047908e9d0dc21bac92987e70f7a59a41498e911d3e1aec9648568ad2700c406783ecad231124225968f9d2e253c74a568d811a067c1478233270a44b489582e1089a113c7478e911d3a3a7cb45c3752651514e2609452a2b311348ac55c383761aec30395c30ad548963db87b50e1a4892b44c4150bbe509c1f356878032025c0638e9700fe3a6420a95091d2959f603480ff01c559ee0d0828b0fcd59a604682910f355986224844f1d2a3a5c74f85d7129d595e1198e8f05f23a22af4ce8f05f23a02a84d5e92a123a32b1ac63f1d3d57a69d0943eaa135424ad2c19f033a3a04aa3d0691d05542678b8067011e112407b87e70f6a542407b86df1d355426757943e9e2f0a141438289051a3a2c7448f171d3d539e1f88e93009e0fbc04054a9819e118474b915b287d36e60d681a91b723a0215ece8d046e03e4146946d057a09447454383870611baa29c1571d0150d62278e9ea7e301f4067841500620f923fdc3e5019e01fa079c0f300f11e4e07c846e8e9f3df474481d501f21e4c3da87fb247e1f7422c806707f211bc1c185c128da517474582a928be3a440d58e810456151e17c8e8e87070fe422c880925b20f843a78e970a8e0e0c74e49278526249a962c6071d3e3a7422d829b05a209a49628e871d12072c14b861f0ff61cf411182e106363a3a9c3c97925c70bcc74752c5a8da17cc1928e8ea57f0234a73529b85c2488e74591b1a8463a0a8a8c2311feb3a1c74c8f7d852e171c22c80f91eea372492d8e9b1d0a1b7c3dd87dd0c3d3dd607c8297046a3ce61fc86c69e67112c74c4f1d851201948c091ff0392074412791371d153b16742810103423dec748415f8002002c0af4dc38e0a3a5a3a1d2e31d010e0e2258dc30ff648fc1ef838300260e143a18e929b870a34225861e8e870a342258f1f0a16141c741929b034e06947438e911d02370c74485c704621d0a6e1c3051b611d3e1c48e97070a3a4c0068383051a03e422580670e0249a43de87fd0e9e187c2e085c71d12370c74e8f1f0a0e4a6c74394291b8f51b47454dc390663a126dec3691d2136e6a128e829b63066c0aa4da9a7e20caa2e7c5d50b9d36962068e089b470cd405281989b3b3de43204d8b9b163dd47354d8b87e20fd473b4d8989ba292a6c3c619141535fe7628f329af70cfc5a54be597ca0cec6124c5f98420cec62f4d55867e0d1c5f14b95867e2f925bacb8316ea0d1c5ca4b83867e0cec5c14d5397ce0cec51a4be7abd2288a4c5cbe71315353e89e8c209a4f35c46b6843b1a4d3536a1a8a529a97281409589d09a9314cc7fa4bafa87e3dc2413c75d1efa10dc74c475d887610bc74b448f81ea1d720b1c03103c256941e540bf817e058c1658baf2ca502fe05f82cb104e19944a9848e9a53119495f85e700620fb2247c6a10cc20c9497f96611b4216342478d68975f35249098eaf11a62ebc6944d498cc20c926a0c19f097a052a413c1630596594a36fc44b0af20fdc237426d889e4dea10fd5091b7d058e0b1826d0c9a58d20b1c2cb1a82058c165824f104e05cc3308665064a04e4b30817d1ab1058e0b186630cc219941f7863f0c02170410f8d2f1b861b7c6c085df1a8f36cc399c3f52cad1b7e07382331e12487437092c4843f19841f786650596100c19291b082c7087c1658d410e66087c0b182691e3a0b2c36f843b11a719844694d418cc20c94694473385961cca469c3251b3120a633083251b391cce33083251b3d1b8e028813c84ef0154331866504ed1b7e331866500b60f2a317c2e110510ea602c813c84ef0e541e541638596058a10fc2cb04ee058e33094a8817f19841658325244602fc0778d58817f0084013821f25d6111c05f810f1a9204446aa81a50116488c3318fab1ad2040c01686a10d46199416282cb02c604e40cb826d1b120d841ad862f05c23694149922c843f037c05f810f022235543318fab1ad2488c01682c502c606ec6d183a9043e36621d4c6630cca1b7a10fd223017e043c0888d551ab203bc6a48103005e1b8c37086e70e16087c1d481771b3634a41f6826d11591b8e9028d9e843f06948b9871b0e5e05249c3816082c7352432586510622365c1138d790466072c8a840bf8042009c01686a10c96194435186610c9e0b3416282cb064a598410f81211a9202fc071816303660c446cb82272a8e0b8c6bc40bf8ca2193c10f812124460b2c33083250cc63eac6b48d411b42367c0798103005e006c0168665058a1b8c1e480be843f198416583250cc63eac6b49661022e355433186651ab23ce40ba88f503ea273a05fc4470cc6198431f86010e6602fc3708f21258a48141fc8d7b0bbe36aa05fc6610cc618042e084470e161e4c10f88d3017e11742ef8d7f085e35ea05fc5c10c9a192caa582e1028e02fc0d681ab0c4220c46a383f928a5351e3318661192a07d459f48d38b8236c46c393ab0bbe36e210fd21d0e1608cc9ce821f1e1248ac1708da92846362a399c5c11aa6352c6a792050bbe1b846a3921d04663c22371d2230076111c081802f003600b43318665058a093c1f7841100ee1b84371870b243a0f2c31f85f504521ccc6a98d4d1a8e171c6a747338e6635f46bd83a9085e361422f8d7e8e671ccc01d80610cca08cc0e581fd1b7a36ac1da83ad11a61b226dec3a901b236c46e3842f08be) (ReplayFast.packedGroup 6 0x25c03983151d1a03fc973863f1d12171c74f43158b8202e492d8e8704623a240418081019a5a5a05cce852b4a02e478b85c11d0a542474b844b0432019c0db8e8b0c0e3a7c2e3946d1d1106de046825123fd066e70a83dc8173496c74340738172372403983ef062a3a5406f80cb11d102e60398e99062a3a5406f840307fe44b474d407da40a3a4a039ce9900e60c54b3040739d32066c74280731d2206dc0d981bb1d0250c474e807d1d3612ec0a4914f0e2501f637b89bc80e73a6410c807d0dee372405c8e8500e63a24032819b052a3e5474081b922b23a727cac0731d12019474c82190172066c14a879b0e7a0b8c111800f245902e674c8219062a3a540398e8901be023c04580b91d2e3a0c1cd81b1036606d47408e911d3a5a4425d83e508263a6a37bce99043201cc74486f7011600040048e83036206cc7408e911f2a4e728bac6eb229f1ef441946f780e63a248a78e9f2d2a453c74f8e99043201f40398e8903361bdc11a9692a29f3a6410c83151d2a01cc74480650336037c14b879b24a6481474990df87264cfa6a0d6351d19086607b8e8480fb170418a8e9500fa372420a83151d2a037c1f5407d80fa3502109d43f1d2d01f60398e89052a08641098e91229e01f26a0c5c1062a3a5406f8d41264e3a4a6a0ce9900e63a24032819b007a481486f86e1042a1c2c3f3808b00123a0c0a381b11d010c5674c80731d1201940cd83151d0206dc0d881b91d223a0c74e8e85052a022c07b8d411b920fe48ac4d419a8245d2906c3f126c1350674c83151d0206c4741808b033601cc74480651d0a03dc0db8e91052a06e474e83ef22b10c5674c844b00e63a240cd8e8501ee0c542608e9d037606d47488e8328620a54171969a937b26f46e443159d323a1422580f7101e372418a8e9b137b032c95d43159d0a3a6407b968d00e63a246a08315137945d60658082a29f483c03d512da7723a4a86fc0731d1201940cd922701163a0c0d881b30e863a424dec2e31d211bfe07a8e84862b066c0db81b303763a04a1883151d3901f60db81b3229e3a02039c07301ba437c747407380fa01ca0a5d2e31d2101f603e82e1137a3a7c74080cb01ba44b474a86ff0b8208a400e8031029601fa896c0dd27e23e462ef8228937b5a94065801d22c201ce7428e811b9201cc07789bd1d3e5a940ea81dd1d0e3a2c01d80750dc21ba43858761225a3e44748512d833606ccb4e9431029126f66e496a3225a00ec4de8e86a25b01cc89680ef033645d403a800928d545d60308073033603bc8969245244e3a0c14c81b31d2123a6474807e80fb032c06e920c80e7032c06e8073241a57a48ba807d00e545d606e8227003a032c8b0807280fb01f42e085d90bbe3a7c74a86ff8196456c74982e11d0a3a6422c838501ee0fc491983df1d221e740d981bb22e650c41728e9c80fb032c06e807d0451052e742841d22b65a2474d8e931d2a3a646a0917508f901ce06e8dc900e651741168e872cae3a0474782f3029501ce6e48061033617042ec85df1d3e3a5422c80731d0206dc0d881b91d223a0c74e8e8505321aac04580ef0dfd01ce2ec8e9f0bbe3a5422c8dc9270e01cc74e81bb02954e1e06e822703aa3a1c74793870be60c729c3cdc91d1e08dc746837502975a8474240739d2a130474f85c103360b840a587130f420f841f18073001a0044916829905264e1c74856a581ba4bda7c8cf912d25437e17c90dead47113c74c43e189820f82896c2e112f23a2c149808d01ba089c0ea8e87003a08b406591611b9244b422c85df1d295a866e480ef1d22066c06e80612d420b847e78979045a3a1c74585df0bb23a5474f84592cd2494c79083f91d315a866e480ef1d22037c69289bd1d0e08dc7468e8f0c7e3a7c9198e950bbe15fa919c19b0532116491984c11d3a06d474194312d37022c91652339c2a48cc046957b801a3a2c1f185c128d926f66e480ef01ba07544de945d1d2a17042ec8e9f08b24eaca178e92a29f453c74145a392f20234745422585c2089a0a0c1dd1d1602340ea8e871d025a6c15484c11d3a06ec0e485c11a4a01c4b4e96a1044a3a5c0a08e98844b033c11281dd03be0aa40dd85a3006250ecabd8364a877141ca1d56a19d0e3a042608e9d039200a4011801d01c6117c74c8e9702825a7e8b08dc882830e24033803b25b21b4c3cc81410d915a762ec81dd1d16075474380310052008cb338e9509823a747bd92c902015a6e0ee8e8b03aa3a1c018802900460a4c74f969b1ef63a742608e950bce599ab4dc2931d3e0a1c74685d925914e1e9c38e8aad331b7c742568d8dbe1ef438950df844e00b40a94fd1853a51a411696571d0d1b3674280f7079e0fbc20e841b1d363a4c7e886df008f011c1c280f70896019c3db87bd247e11f486f83df1d0212e42e08e9d28da06e4745808d039a0a4c366870102065a340ab5697803a08a2b4ac2892d2718fc746545f8b820a8c745808d053a3a341558e9f00c60a14a2f87e70fba1ca431080e101ba1aa43558e9d0ad215b4742836903895a460d5806305c605343cd92510e7a003c111414d8012002c0a6568d833e0684182ce81060a3a42b2ac1192ca94b2674c969101ca03fc6e48e991d0a5a3474480cd25923a54b498228a5933a1407f8dc9033e02340308e9901ca033c06583f9101e)))) (q (q (ReplayFast.packedGroup 6 0x151a08dc11b1d123a3c17c92448237052c066801b023608d48a88dc9102e3a5217ac6ff0b8e3af47fa411bad46019437f83870296045c741808b02360464059802f24d21d8490382f51d2220bc74242f581c20a9474581d101b20bd474a4387822e20b474142f59a4a0bd20a5c11b023200bc692838702963a5417ad16f07d9069e74b85c1129d052e2298e9f05ea009c0108073070e038c07281a71d22052c74481171d0602cc2e384590d6d114e17a8027004201cc1c380e301ca069c748814b1d12019408b8e830116046c08c80b3005e349422992f71d2e178490792c90cbe18141b28e8b05c2459439d873d0f561e6c0ae85cea41f01cc0d393611d21178669280730232046c0d38e9125ee3a5c2e085e1241e3a5297bc60326c2197a907c2f5004e0084039838701c603940d38e9102963a2408b8e830166114435bc6b7105b067474246b7811645f417092d088a7009c0108073070e038c07281a71d22052c7448065022e3a0c045811b023202cc0178d250d6e1aec32f8e9d0352180c74b845309f21c043d685cf8b424bda17ac027004201cc1c380e301ca069c748814b1d12019408b8e830116046c08c80b3005e34942e78e9522e20fbc20684151d263a646e4803d046a3a3c74682f506ea5824742819d0c5e483c3708e9d0fce1aeca1a45cf834e3a440a58e890b9e4cfc74f45cf805e045c08c811b070e009c010807301c634940a58e890b9e4b2407281a71d220194741808b01664d8432f93730d763a740d487010f5a20b43018e96a6e701cc1b282f51d1d4d8635b830906c94cfe8a88e8f26e63a321c3c5e9034e3a441c38e8f05ea36c21c3c44702963a2403281171d06022c05992690e021f743d684551d3e0e1c22e933e870f045c741808b0166111c0a58e8900ca1c043d684551d2e3a7c223808b0166019438087ad24d21f749f7838709f23a74231933f9d2a171c30f4387888e00bc00d842707120e1c74a8e93081a0f1a22ac44708ca119c2308e951d3a20b474b41a782963a2403281171d06022c05981a708aa17a499f844708ca119c23087011d2a3a7474b87ad105b13e4416533f88aa046c08c8d250b9e115408b8e8326c24cfc74b5361805e11549b096671d2a17a408b8e83011602cc0d3814b1d12019408c811b25921c043d6838900e6349421384f7270e197c3028546a70f1ad42b5536188aa17a408b8e83011602cc0d3814b1d12019401792c90e021eb474e93611d2e13e497bc42707124bda9b0ce83267f181c2a352f7acce3a52964d6670da33ccc74a445588aa17a610c8e9888ab3a7c2f481171d06022c05981a702963a24032845524d21f7401792c91d3a1b442e38e95129e0fa474b840d287a3a62368c6ab01661b42964c455005e4d5c74a8e7502963a242e38065022e3a0c04580b3034e49a490382e1125e088c8be8e8b0396454474394431d19115622c84552d1d17a603985e90d0e05522f4c11b023234942d0865e8a8f0c9c745414b8a8e052a2f1c5e30bd2197a922c07302a926ce0168228829700b411340b381660a140168227016626cc74f82990295271e1fc94e71b9126ce0598285005a4bda164c6bb2b8612242b540b39d120a247468073004e0a144e3967d1b920a5474880211d0a038c74c828f1d160a5c74f80c3016600bc0168d25226e0b241ad93e305aa1aec92286331d3a046cb338e8113663a524e3ce891d320a3c74582891d1a0a5474882971d3e02cc142810300e634942338e9d25920d941b082e105aa3a141b383750c0a15d4b2c8309138e3a02964c2970c723a7a922c6b70c0a197a919c1af1b620bd4748520f80c2113410c879b24a648128a7c1511d01407e018894f07d2407c74b512d8346456280fc40d287d18861b186a90c413e5674485d928d9371e0d5806304323e547e886e124a61e5c3858147001200447628e9f1a523a5422588092cd217046e34fd1843234949028e9324ee01dc1f783f91d2a177c1f44f958356018c10c8001000e000c01d81471d0e1c4c38694690f4217044048e950bce3a7c762c44f05321e6a70ace911b9706ac74081a72a8d36f603981508e4308d439040479d2a0fbc6de85c10b8e3a2420e94691d363a1c02388329b7b3a541c2844b07de0f7c91f87b7106501767498e95070a112c033809707de0864039845f0c7e3a7c742805d00d203fcb3e92e725da0a7c7448e8b1d22171c0d095a32cd1017604b845f0c7e3a7c74a8e9300e634946e489bd0b82171c7449469053a4b9c4bf8e8700ba51b47d782291d1600b401892c92876372c74049bd889608649d5426d843209b436f8e9484db0fbc13688331d3909b67498579082a26f46e48e9f007a09b24dec5790432119403782af082a175c9938dc902023a4c90286e70e5e1d7404b8ec51ef636f40e248e988ca01cc150967d0032407a367c21900ca3a1420e8eaf1d260c541f88e9d119e4562317c0ef00ed0f861f0859983463a121f0c3f9043211640338293011a03143f3870122e61b843d0859907c2171c74494691f5e3a1c170803b00f23f4474084c12c420b921f0c08d052611642cc8067043249a490387010f420fe403986cf07c23a047e88e890c5e05522ccc06704321c043d083f900e6170436783e11d0205440aa82d50236595c2cc8fab1d0d1bde1498246862b3a14a848e9708be) (q (ReplayFast.packedGroup 6 0x45f491f873d22a2088c746801303960f7c7438e9907f24bfc6e4402780fa3a5408f8e890b8e186c0a68e9d04da3a0c010802700e6023404788851d163a5c22f850b01c64c04304947e8297047c744814d1d3a09b4741807d1d2a01cc070814b011a023c7458e97054e142c74f856b0c12171ca3f88848297083474680cd023e3a2408d8e8100c602cc00d879b0e7a088474f82a71d16052c8b2422180fa3a5405985c722a20882106c11f1d1201f474a811b1d02018c05982a105363a7c74585c7011a0834497411f829a3a7408f82a31d160234059829d1d1a1bfc08d8e8100c60aa474881ab0e021eb418387e70e5203840398e8506d206ac2b1856d03890c1e1368e8300fa3a5427b850b219a3a5a08fc26d1d06047c017801b0042009c0168d25044e08a42e98e4285cb117c112c50b08590536016814d1d120c541548225029a3a2418a82a902363a040d6807d1d2a13041368e83023e04740598103005a349417287130f4217a4928808d011e00347458e9707c617041178609060e197a18ace9100fa3a54081811b1d020c5417287130f421c340a68e89035a130403180b30bd24944b34957a862b053474485e11d1a1bfc170811b1d0206b4016822b28be089a0a6c11b1d02053417183631d21053603e8e95062a3a7c2e3811b1d0206b426080b3020617a40a6925086c70e1c746807d1d2a0c5474f85c7084e14f403982e11d1e0dd41b1952b0645109e03e8e9502363a04081829b053e3a2c74882e30e1e0b9218ac34b0bd20c521c3c11b1d0206b403e8e95098202cc08186ff070e3a7c1a59230870f1bfc08d8e81035a01f474a84c10166171c8a882c8869702340478e8b0c0e3a5a18ac11b1d0202cc0d6807d1d2a1304081923085934ef449683e284db09b416442f5a4b63722136c2f51d3e09b4744811b1d020694045807d1d2a02cc08185e91d32112c74793d3245a3a7417082e32d163a42164c2f51d3e046c74081a5011601f474a806301663a3437f83150e021e84164846108ce3a5c74e8e99071213044e383dc85933a3437f811b1d020694059808b00c60c5438087df04da3a2416482e31d220b841c382f51d3e01cc9918e9d06ca01f474a811b1d0213040d2802f0d52154427b84f9085a3a5a18ac11b1d0209b474482c905c63a44170838705ea3a7c03e8e9500e6115c9918e9c859301f474a8f331d1a0d2c74886ff05ea3a7c1368e8902363a040d2808b02b201f474a80630166040c010802700e649a49289207098212f474e8e9b08ce3dec1648e9902023a2c20e8315125d0d2e1c386ff05ea3a7c1368e8902363a040d2808b00fa3a5403180b30042009c03984530df249a441583270f561e142608e8b1d3a115407186071d2e0e2421384f726021aa41a583691d09114e03e86d0870f0bd42298e9e85eb09b4744811b1d020694045807d1d2a116417a83870bd201f474a845904da3a2408d8e81034a022c2a382f585ea3a322a3c11b1d0209b474485e31d1e0b8c748807d1d2a11640d280b30116018c93487dd0a8e171c03988d08bc701f474a845902363a040d280b30116040c916454780fa3a5422c811b1d02069404580b302060b842f4922c84db09b415182a91d160c9c748426d936600b413682a925c6089a160c6bb260109b62f485c11d22174c2ec826d00fa3a5474f8459023605645ea8e81034a022c03180b3020600bc00d8021004e00b4692870124a21e8426084bd1d3a3a6c1608e8d2282257c74c82d51c860c446e4913b0d324b642788e97082e0172160c11b1d02170474885d91d3e018c03e8e9508b20694059808b24d20b043ee802d064e3a2c126824f0c4601f474a845902363a040d2808b00c602cc19f82be85830a8c2a3426d85c225e42a340b5823a047c2f1407d82363a0439d811b1d0201f435b8e891d1e0b8c74885e71b9209b405a85c105c202cc039871105823a341ba835a858302cc37f826d016a17042f38dc9046a4afc745811b1d0201f41718e9105c23c74160808b06ce46c2160c6ff1e3a0b0400594d30ebd1c4614f82a51d1a3a2c37f8235257d1ade2ef80b48bcf1054017801b0ff5173e06783e484db02d474c844f0bae3a7a05ac02f07da046c74080b30206111c231845d1d3a3a5c74c81ad011e08649188e990432046c7408063088e118c74e81ad0166117474b808f0fce1b8401784bb07d23a6c20584131d2648146e4407d80fa118c74e811b1d02111c0d68e990432040c059845d1d2e023c916407d805e0f9435b91730dce09b46e4807d1d1202d47468e990dfe48144058e92816b00b42e7829d0bcd01f61368dc90d6e45cc3738711240e0fbc059872100fa3a3405a85ce84db1adc38987bd081e104c7428e991d3609b474685cf11d250d203ec40d00fa3a6203cc81700f11c8611a8721102f001410d46b782363a0435b873b833e3a1235bc11b1d02040c0a345cf82363a0403180b3005e1adc14e829f05363a247488e8b035602342e785e90f351c3e387892e8d6f046c74080b3020600bc010802700e63494071967d01ca3724742819f028e48b48b9808b00021b9c7418077023a047c1f791708bcf5a8c74f85e70451178614e802d0449173e39e9321125d052e11a969e8237052c08d8e9f022e3a0c229c2ad1d220a9c2a3411b822e3a0c0a5811b1d1a0e1e14f8e910536) (ReplayFast.packedGroup 6 0xa8404b80e2823f3a34b1a8e8d0442047c745828f1d3208640238dc900c2057408f8e8b03a23a3c74682210182385414f83750c7e0b4474f824f124d084e08f8e8b051e011c6e48e8f1d32086474680b304420184223846308ca3a7474f815d246606b4740415d811a248208fc0471b92047c74782331d0e3a6410c8e8d016601bc030807325da0894777846308ba11941ba8e931d3a3a5c74f8e851d220ffc04782970342456208fce9904323a34059806f044201cc747815d25da047c223846308ba11947438e9d1d2e3a7c0e5808f1e120a5c903826d230105767478e9904323a34059806f0442011c6e4806100e63a2c046828f24561cf4903821302ba038c223846324d23a74136d23312e23a020aec09702ba239a109ce8b011a08640238dc900c20a8414f8e9f1d223854762415d8ba2175c309411f9d323a34059806f00e64bb4777845d042502ce08f8e95008e37240398e9904da3a5c0598e8b012a4b9c744863f1d3e50fc14b82c91dde08cc74340b39d2a08840238dc91d3209b474b92d90f3e481c14d80b31d120a3c49782750da60b846d88e8081673a5411080471b923a641368e9725b21e643d5811f00e602cc9738e9f01260a4c8668e8302ba1b4a14dc24104da3a5c74a8e99023e01cc14d8e8912fe02cc309429b8442011c6e492d90f3249040e8828f0da618fc74f8e150dee0a7c95e42758896011c6e4821900c23a3c1ba8e911c2a0b8cb34873d125d09b608f8073012e4b9c7448e991d2a011c6e4863f1d3e0a5c16482331d0e09b41659325233109b60238dc90c7e3a7c74c8297059208cc7438d25044a09b4353827503a60812136c0471b920a5c16482331d0e089474583e11d3a08844c189bd1d25089614d947c823f3a5411080471b920894352811f04da18fc74f8e9905ea3a24b2d85f50bda0c1474b845f1d3a0f849628e8a860b011c6e4821925b248fc3db842f1d260f0c25396991d350bd61278447008e372414b82c904663a1c1348e8b03a2249a164c0471b92086479c426d8596047e110863f1d3e011c6e48e9907f20864b2f844700c20b24744826d1d0e3a3c1ba8e851d22047c0d089791d163c8492996688593011c6e483f9088e0a5c74783751d0a3a440d086d31d2e117c74e88330d564b743dd426da59e51a2112cd2504da0894b2f426d849e08842238d250c7e3a7c353826b04ea3a2c74381cd124d08969be8e8e81e70fe407942219d3218fc74f82211d12171c74a85c1044a503c74b842f23de3a4a112c40d1d2617044a7875d1d3107f611981cb007603cc0fe87370dd1088674c85c128da3a2c039863f1d3e0a7447282211d2a011c6e4897f07c23a7422f861084430a741068e9883bb477c114419b851a1e6a023c1dd1d3e011c74a84151c12007c040404783ba3a7c0238e8d1e2e3a6410c8e85004e3a040cf80630896003474d841d2cea496c7498e8707e2066c3cd923f044209b474482310d9d066e04688cf1d1608c47ca400d8896067c1fb84bd03360034b1341dd808e3a3478b8e9904323a140138e81033e018c22782c91d2a077474d86df097a48920eece951d320894744915103b9066e1fb819a859310546e18e992cea50fa02ec4150bbe509c1f540479d0a5a1c02e80471d3d017674c8e8500e623a41648e952a123a5a023d36527423a4c74c8e85082a3a5402395091d3a017474b42c988c20a84b3e42a3a56e3a720cdc19f097a066a136c44b07e24bf2112c41d0896257c041808104423a34066801d0f3e0a3411487dd0b82187a0eece9503ba3a247be85c71d0e3c2439e875f23e20d9c9408e8e83bb10740ee875f247e088622580831d5e02040668e93003a0fc41c282290b820f7a0eece8523e220bc1b38e911d1e0bcc96540799d2a033c74480791d0e077474f8f751b921b3404140798512019c10c8447019e004c0398f7d1d3e11842338e971d3a023c1c489c70b3249a43f3879b240e1b8491f83dd28a612e41708e9b00f24e646e441dd8512118474b84671d3a271c0478219088e52a46e4803b0b321bea0dbce9f08ce3a740338219088e07540ee8e871d160a1c0db8db9035a06bc182420da03e3e420a6cfaf1d32052e747811f85c20be417982fb05de3a046e38e90823708d437f925300f502e674081ab0e8502ce15585d911c901f61c98da4804f36f4009c02f00fa3a541368e830026111c22b8451004e3a72009c0131d09009e1128e968027009c74f834b0bd2004c08d8e810166040c0cf9230804f17a4009807d1d2a046c740801b004e3a3474c8e85101e46146e4402780fa3a5408f8e890b8e17a4009811b1d0202cc8a8873b0591004e2f4811b1d021cec08f8e8900fa3a541068e9100260a7c15282ad1d1a3a2c74f808d03a2171c8a891a28027004c1a580271d3d004e08d8e81023e3a240098e8f05c20834748807d1d2a12f474d814d1d3a018c05980730f361c0492987fd017208840a58e8d2d160dd43108e9e82973af411a814a8443047c744826d1d06046c7408063016600b495f91811d16072c89b94231d0e510c127836724023a3205cc2e10b8e08541ec8e9f00f65a2c6e48e9901723a32009c11b1d0202cc0818012841b046c740811f1d1202cc08182e30027004c74f834b2459052e17a8e868027052c08f8e8900fa3a5408d8e8100c602cc2e380270f36))) (q (ReplayFast.packedGroup 6 0x143a04cc09904a62242223c39f07c9109e154936887c7067c7b643e1a8ce0f841d78b3a87c30ed4a3343cf93c604ac52743998a564c521c3c6271f910e0e19d834718690dbe200836f24aa18ba1b1c98f24164cb21a5c33122d90c561cf83e8860f0cfc5ef43058c3218545df42f58c220b2623089b0857b515c67e422583ea089416f42a385460af470d823320210af611b82311c310a8e8038e17046a401214dc7590b6109d62b081bb0ee909b6315935e844719b4661822184da14d43328ccb044619b43378c070cce1afc1a88c4104420ce43358cc719ca2ecc35385a12b3509b63368c9f1996088c336866f180e199c35f8351188208841ab83390d7a156c2ac897d12f6339413a8bb3025609b213acccb044619b43378c070cce1afc1a88c4106720b6c3b2878b2a460daa136c90d15a9099619a8194844b52242d94223999619b4335862d198d08863368b4c843b14ac55f421b805e007c09a4219998e151467042138d4a0dea0efc1df14de29442658a5c841b06d4aef41df83be57b452541df89b24b6a0dbc6550cba0c420d3d6190c19066e1ec85cc82bf0b2c1bc414d9b160ffc738414ba7de0e6430541418a5604aca9e411f8c32027c2968264818703d48ff40b985d212ec8dd40b7899e02ce23983b50a52125203cc1bb0ad101d632d8653061d01ce0888850808f03d40cd403597ce0d1c6a9402786660df2009c0f72705002e02a90b08013513489b91e50a66368a003c00700123a2414482971a81002600380c3008e37240048e9105163a3474c814b0165002600380c30011001e0038f331d2a004c06796a31d323a7c2248e9707364cf2003c00b000e3a24004d2e3004e3a0400980e5019a011c6e48227045a177c74c8e851d2a05044074007800e004c07280091d1a01cc1b392c1000e004c07280471b9201d401a800100f101ce003800b004e3a04039873b00f300247468007004e3a0400980e5019e011c6e480610fce1e6c91394c70dc21cf4002807b043a0fbc1ec85c107d63a52039c0271d02004c07280471b92023404580b71d163a0c69687408013001c00580271d02004c07280471b923a140cf87411d1e0b841ba8009011a022c9114009804e3a040098e85033e3a6407280cf008e372403087e7244e1b8401e807b266601cc74940078016009c740801301ca033c0238dc900c208d41198e8d1d0e3a3c1ba8e991d0a067c00487e70f361b8491f920500f23a4c0038003245a085440490df1d2900260138e811d0a067c046808b2536002203cc01301ca033c0238dc9240a01dc749840300e70fe474d93b91d29002e0138e810026039406780471b92018474881ab00163a3474c80791d120b8c9c280731d0d01e60058e8d00f23a44059c0471b9247e4743803b002605340138e811d3206ac0728061228225e40ef8e8b0bba59a49298fd0801701e40238dc9001608dc11a811f1d0e0754744400b802603940238dc9004e3a0474881ab001644ac744400b80f2011c6e4800b00763a1c0ea8013019a089a005c0271d023a440d580471b92018400980e5244e01e474880271d02004c066808d0002002c74580b31d0e075c08f80b90dc248740af8fcf1d11057e171821a823f004c06680471b9208d41138e888173004c072804700ea3722059c079004e3a0474880471b9208dc0598e8905c6231a059c5a300f301e47448e99008e004c08080470296372203cc2e1004e3a0474881ab0026039406780471b9201848959385046a3a1c7468e9900e700243f3879b245a1b8439e8003001e481403b82231d260fe42e093271d2900260098e99004e3a0407280471b9202340048e8b028e3bbc8b98e930dce4812009c013006b009c39d8e8080273a6405c80791d2a02cc01a8e890512011c6e482350dfe004c749803d07fe1bec0af808f034d004e05c80791d2a02cc01a8e890512011c6e482350dfe01841c980130f36023c74b80730b82057c08dc3ef0e0901ce03c8e95011e3a5c22e9326802701e474a807307ca01cc05c80791d2a011c6e480b3006a3a2411a86ff08ba3a5c04783e90b82004c78e8e9080e7011c6e480b3006a3a241f7811a802702e405980351d120a240238dc9046a1bfc0098073023e45f205cce99036e3a7405980351d120a2437f80471b9208d401380b91d2201e474a806f089e112474f8e97012e3dea0dbc44d1d3105762eb944480f33a641e780b3006a3a2414480471b9208d437f80731eea01e41fc844b1d3e05747458095054e038c0358e810e7620f40db415d806a3a240238dc9016608d47ba8e9f079e01e4009815d1d220ab4106873b1d024e040498e8303520a8a106c0351d12023422580471b920fe40598289046a1bfc0dbc06123f9057601a8e8903a2023422580471b9202cc14482350dfe018400980731b961e6c39e821b023f0b8c8a74035816600d41559522806b3a6405980471b92057474a844b023e17042ec8e9f051a06dc01a82371d0e1d3c30f40358dfe011c6e480f3006a001c01e803b10123a4c743879f0b7a07543b092fb040d06de22580471b920fe437f86e10dd61e5c3de8382823f057474a80b3055e011c6e4807328ba3a1c01d823701e61ba43b082bd045206dc47240b39d1a02cc74c811f1d120a740aec5df0419047e74c8e8d016601bc0398213023e113c2248e9f1d2e) (q (ReplayFast.packedGroup 6 0x1b9c397883b00de01ac26280c108ae070c7db8ec906d903c607780f12551131603b86e724a61cbc8c3836d071b068c0e1434180de01ac0348e030982394a02fc4c9071620743c888110f9219b441d856d00da01a426284c700be0db41b5819f01ea070c396872924a61c3403b881f1c6e54b489f838d28b1017e41d856d00da01ac034805f067206ac764830d1c6e215c1a09013212603bc22592169d7f15b41f7888b1d7e21aa764c06d00d60ce4171830d10ad3afe03580690cda133c1c58fbb1cb220743c88ebf033e3b1607793eb03853afe036806b00d24aa41b682af067256ba743c48d1192008400b8e871d7e21ac09d84cf1ecd3afe464888a9d0f1324445852910dd252e27890e8928b12acb2549419282417248bc67f0d3523262ff95308b9701b403486ac87ab536c1ea85f512890f561ea806f00da172c48b88c9128f417482089418b8e419a464d4db0bf652ac4644917802e008c74394da8b97251c03583d500da252c19c830d122e186c33594db0bf623244a082152a2216442e5494b8c36189c4a3835f1295251ea6d85ff128d3af6319947e9d73133c8c64eab846e38fa74fce711f810f561ea83249d3b14d47e9471589021c5274dc66b0cde2c7274cc60b0c220a9c2214e97a09e1a6482b4e8f8a7212da36ec33b23521b74a8844259d1e109274ace9502f605dc79d4e95800e05d47664e9395c22b5c2a58af09d23056c9e64e8f9d7e05f40ba8eaa891714bc29a848a81d703ac77d80f91dd903ae07580ed21853a36063807e84a3094476b45cf8726103c2e74ab39566056c6164e8b8112023c75c4e898a0e117c4ab4e878bf60822490c66d12413a162718535096d3a0e89d84b49d0312f425d90d09ce339c426084bb221139c688584bd2221121e2448487006539be35f856a857f0da415f4e69899e13645a74e67889e11ba724c0530411386e29295629c3337cc3614e1787b23ada70ac4f32ad9382630a93cc9b97074414782469b9302547244dc7811649626e1c1b32bcd216e1fc885a8b6716440fa85b29b7b550c67b4db98a8614fc63f4db1a55e1a326d2c4db09b22e726c5c52d0a522aea6aac4670c812f66a2d8bd89aa706440cc85332c1d1e6e04682870f3535068188a428537185c15a81f1053534b625c84bb1f7d2f4630a861917a134960fa941b1c1d33c673f856299c322b47ec826b2b65332e30a81f529c532262c885b498bf0cd44f24c498c4e1af2620c33b236e3b2261ac1b502d9301e30a89e097cf0cfc5524bdfa0c643141189094925746fc1b64541867644f49c68f35102620740d1810524fe1de43c8870d22720cac1b5872d011a0a1c0ba892b01ea37a42a081c297ab4d4c0e98bb388c210b255cd26b05b52ac67b58360954b0db493e926e94972b4c26d8ac8827b00bc00f813c938f090445649bf82b64a324bec97d15720d1c55249bd81ce4d2a4d9c12b14912636528812b13c925fe411924d2d0925f619f833b15611c4e0de923a8da3196c368447f8e264f92148c29505224202155c47f045e0aac0e9497b82ea48ea4b8cd5518bd24be19f898c829f04640a7492d88a61452493c34724c92486337866918212436a2b8cf08f7706743dd47418c2a1d022e2c19d0b890dbe01e836e801b03dc00646df81ee1b7a474c6732a71239e1998c4891cb14ac9ea474b8a6a1d2a3c2c64d0f092346225920c919f09c48de48c781ce39020c9c2cb032515be25c856e871f05d41c747a58d161e920d8c53127c105c60d8817090a301a492348498a563e2a41ec6171fc520b629c94f08fc74ba43f147a58cd21e921cbc331072d20ae37f9614902f14aca8f480f8a4a2122405c393073a12d2404cc751912151464047fd840a08240eb8fea841b142c10647fb80ae47023ddc0e92b750e7e09a813900b24a2a185c02f02a60c0c185839e8f5b018c0d592688f570cd4b3847a980aa0e541e347a186e61a9a0a6c14d1b160fec1fb83f31cd105360a687a108020ff473747a1a22a100c733414d829a445a3cfd4bb21e11e6629a84e50b091e16329865b06290aa6154822c8ec314941da84d925491d7e3d491308ebb19e48d447598596168c1cb474f842a08f233dcfc52a924a4206bc67b07b2035a3a5c4e509611d0e29b858c8e8314a4aa2473d8672541a39dc69929711cde2c8861522d216d2390c665282d1c4e93e923a829b0534891415f8662057a24dc12b09351c463e883a72a22204c986881084b708c412d455d8aba4dd2133c09f0a5a452c133470f8c664eba189c685061e4bcc18947018c32555237fc6ff09aa585a37fca37099e28e237dd5d52bae292a37bc4ab23111ba6046874a8da756641cf46d186220c4c15481dc8d9f14f40a146cd8b22545a35bc3392c651aae0fc8f308c93163c321862ba92e1832310c52328dd184e269838a8c13132c05945e9867e499212ac2550321179e8cc80268b47081495a82088b3310641e1456788ce0ab435d85670376168c2f38333033217a42cc860901264664332811112a60402304c567232e179a2f4c5670bce0ccc0cc92e90bce0ab40dd86bb0ace4eb42d145e7855a06ec98c45e38896203a2f0c19f0385168e4df83608acf14cc29b85668b331aec0dd82ad1ef6024c1b089bf1e2614cc92f45518b2219dc32445478bb2246a22ac66b2491114e0b4816f036a) (ReplayFast.packedGroup 6 0x156c36040bb804e02ec1c04f0983f22bfa777d56509a62e62766c1b303293a9e2ad8e7106f93a0e09589d69ce30b3c3048bcb2bfd390e56384cf1579372633692749b3b03f40574cf9a91216ca64ac563019e597c63a4017802e3a0a646c0171b91121e00b84868ff7005c3fd4bd9802e2f622f3c0170bcd09b600b826c8017005c0054871802e21c263ac0171b3931c600b8e4291ab005c46a42c3802e0b0a637c0171d4d30a600b911e9797005c7bc4b9f802e42c25cbc01719f12e1600b945a9677005cafc482d802e20b247cc01725d921ae00b94328fdf005c97547e9802e3dea304c0172331038e00b80e28067005c0194551802e44ea248c1bd11f10bfe217919280d701ac24882ff002e19f42ae86271fb621aa248c551092231b403582ff18522aec33e884b278e31ac19c87e88aa328fc24882ff00d619f442593c70be60ce42a8860918562af43f4c6151e31182630a8e7f2b61124617f806b092231b429983cd172e17cc63a8c6e89230bfc63d82ff00d612442998b3b170a148c1e685f30c2a2e7c3f487ef0f8218247e283e129a12e7e30a85232b622e625c2c5f30aa331dc2398550967730c433e86610d4e4f1c19a8339167633945cf4645854a4f1a035c2ff00d631b430a8b851b1639c43224b858c2a12445c2864598d631c496a8c6680d73234294806b07860bfc3138e7118fa13ac64a8e870c2a3b243228bcb17462b1c04f8f0a9d9355e40574ebf8e0a17aa64acc95191631e47438b9f1d7318645b84e878c4e4f2a738c52f1ce1323617f806b18f7005c19985330c4e3f6c353864b0aba21ae9e38ea7059e1902304cc8d0c1231ea05bc627261e1af432a86530d0a1444a11814480d701ac2948e870c2a01ac2948e870fd2466c3e0919f10d602dc5634e87992a31e478a91dc8923155442c406b85fe14cc1e1884b170a31f4275806b076a36bc35383351d0e185c3f49477280e1fbc0fc84909d0f2e8c5ce954f173101ae3138c95191631e43368e870c322e7c19a86a70716192c6d7881b0d7a10e4035484b8c4e15544258909261e195434281452846247a73fc52b0a462b022d5c66d08e64f1434688130f7e201c2d5918c9ce315547ff46458fd24f143f786432a2d03c629483b501e2190c32295511161380e3a091ce992707d42c89537218d31d663a8b328aa3323459c8c771c1e1db42a84c759c1e308ea448fc4977b09040a248ffa68a322a469c5a11845087628e821c8ff31c1461147eb802e3da4a5146d9854a07947388efe85ff0bfc36c8c6918da147c30a86272a561f8c120867d278e0ce49a446d985fe1b6433e86270c5a4f1ca9583390fc609043f583b50c2a53442db81f516791faea3187ea8db318b42948c931906189ca9587e304821b6433b8c788db3189ca95853d0cfa4f1c19c84750db20ca42c7877f0c161f5caf847e3a6e21f8c0a2462d802e22ec3ba81bb0c5a1a0c2d08fd9115a39fc2b2943318460b3432046d98ff24e2c3bd8421065210d6120937085ff0bfc31383870c021a0c2d088bb1fb21dd4470856506a600c4aa542ff85fe320c6348c870c2a14a43f487c1016e31d217fc4350c2a147c17f8c710d3e1e04a468c6f0eea1adc45642ff8c4e10d41e183b50db21a0c2d08fd90eea159473888d305fd1b6621a83b50c2a147c3f48bbd0fde5344701443598da30c464a84750a3e189c75c8435192622ec7ec87750a7a108419c84fb11fe1b6221ac51f0cd610d47434eb9acca325221ac62708ea147c8eb88130ef21efc3e98ee3086a13ec29e86bd0ca61a140a294dd17e53a1e3fb88132cca1a32738c65512ae3a249ba4e039932133c63d4de586620e026f0c0b1048a014c6f74d0f899e31fa5e5cc71076a325244ac017090e225401949098a5e155432c86530a1e180c42548eda366318419c853d261d23262cd8144911b14c427287589117005c98b486b957a5414633484b8aaa1af2059d517291e02ca420c20d0c151f8e2d288e08eb315542c345cbacaa054200bc8c9002d04ee29a84f0802f005c4254137824652c2064c6152c2502a60f4911c80db0ccc1c0406b8a7a48d2034c3312989005e00b953080bf10c48c94025a0fe39ec11990ac80474024832857520c100861188d0e802f02a402f806d00d6008419882cb0e42005c5e587e322ee172c03486510c960c84476831710b20ce41a8853d1115005e02f85fb0662032400b853701561d62010c5fb027614d429b8841002e00941e58023040e008409b88ed12123d147a4843b000d01a6036806910d622346f182311bc9223611982371e9904ee09d888d002e008409a80230406017c2fd89091d3a23b4699937d1e85223600b8021027604d401182030bf624244358e9d11d904ee02f80c90042005c74e813b015a2e4a445c88b29b222325e5c05f0662005c01193b10d4d21ae03680691e7e378411a8f408f2b11cc3ca48659bbe02b242bc52f0d4d20ee29893fa903f08cc7d04761ac060c9202fd5310bfe017a386c44b07b91b6e27b842c80bf0c9402f44c586762f2c89c43d5866a09f21a0ce711f8503c630a87608183133c36d852b1d7101be30a948680bf54c402f88651d3a02a202fd53111920f5474380a9024e04b409583ef00da01ac2b68ebf0992222c435866d071611cc40e879100be14f41a080f100de4d647d1406f80ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x333e3358f36843308642a18cce9f171494afe4f7d8a5a2b3a568c52d15a13dee2948cbc9ef356145c74f758a4a14a45fe4f6d86420de2555c52d15553dae296852915a52ad62948ab4955714945554f4d8a5214b45544c7f8a5231fa7a0c1bd25213cde336866f18192b0e56194029e6b15546e186c09e17147c57146af9bea1aba73fc36506f939f60f7952c818744f440e87912c3a116ca6a96050346030a734c4db1499392606e959c9b970cd4a624dbd83a64d4c6c5c639085931dea368c769a1f014cb3f435786ae18c44d44c978a6e465a645c4870a1d320e29794c499030454b254c7f8a5a2a1a63cc0e107d931de114829d04f926fe73489be98db1864587437186e21a9a634c52f0aae1622633c3370e41316e0958c2e98ab18645c341a7a8da069a421c2292c32210a621c9e3037a29b2618c1bd18b530be30c8a96985b14942968aec954318645504bf7853a3b1a5f9c68506b23c2a5cbca6b09b229321dcc3b9172d224e30a8892966b33546799043197106de0db81dc966736f466f4acb83ca183a561c4810a6224b40888514957f147c5654abb8196573a559c6650cbd2a9633284810cbd28ee28786a10cbd26fe5a184d31689265626a89f0924f15a40da851490f709f4724827e90633f34258451b8cd2146c2a191928ff3297c2698a708fbf152ca56475990aa119c7e442678c32099a3a8c52f0eb11b2e29593908d670b64a0f928e8c9311cc095887b092d148ea5395572c090966296851f157d08761a38c5502b6499a0bcca430d66148c0bc8c2f04b208743248a3f09921b2c06d94030ec652f2365ca3b0c2a320a359c52304b22b0c9d48a848c934f9440988110ef2275c1a3832b01b6056c36587f88b570ce443f421d84b230bc291821d17b6249c6c583470cde16aca9f8771106a02e463345aba4f211fe3b29504843b0964617852327ca20448a1847f043a31e42d58e7f0a4e31aa2d5c66f2a0108769f288130ef23cdc120926102b60564408876f0cde0d1c173929d23e6116c79a81ad0a7a450c2b686b3043a14bc28884710c92201a10ec21d18d2554c2d58dcb0a9a1f7c3a846b38eca5414636447f8cde2aec7018ac284b330bc2918b3282f3148c00b838302f22854599847f0d66310c264866f04b22a940de88310a7a26fc3588c81106a500c3b294bc90632a940de866f106249843bd87810ee620e405c8c76906305640ad81431901096656082590ae65362359d3e51062204c408881d0ef2036c3c8832b132a056c6168713190111fe50a8017070611fc26485350d65096612c91b909762af223fd3e5102620443bc80db06562acc9f288130ef20cac40880db08fe056c51d4b33802e325c564866f0c2a2186296927482f3148c0bc8861124e18546c59350924f5994636486182f2005c6878c7282f3148c43080170cde0e0c52293e5106247cc4098811103a116c3bc87bf0ede1e449308f3705d20b9c045810b051e2894a6a928f13ae28dc6f4817902ea4cea430c01717f22fcc5538beb0cd214aca80452390c221a429146cb868e4f944098779223a54bc19481e918fe2e6a291c6cb0a462fdc493942118624ea426c8b32924f1b2c2918bf719164f9440891431862249c9d48b3499174f94408914318f3322c4938c7897ef005c64b8e7d2a5a07d45a045238d96218400b8bf917e62fac5fb8bf127ca148c4098f410672554c43f8b769e83005c7a08bf88d9721843658c95866614dc8ec4c7f8482064a617c01717f232545f94c2b8856182a47fc8090a86152c63b4861942a005c1c188ff185628940b98a3f08fe4cd45018a3903f2218425d95e49857005c52248ff942a005c1c1817318fe1b2c47f8f4d185e57cc6154f4d9e9a31acaf98c669e9b05cc23f84d918634ea459c48ff98da30c447f847e8d9728547a68c7e88ff44f494e961d08fe3cd4409881d08b61de43c88f372d0a4a3c14386ca9e9b14dc41591f7253931fe00b8c9718e61854af78c7e9e832fc4af98bec81b70d1c8a1924d237614f406d4ebf8a860962365c0f50d95320e0ad85211905390e1208648992b4ea45894c839046493493047f9a9ee320a10ec21d0ff22aea5edce4315751fe6295852118d118de31a863701c50e0e3fc838317b5223601d83e28ff30cec19f8bf88f333afc9d7431386320d447e4806b8c7e0dfa00bcf4d19e2005c035867d0cca189c9e3952b0db214c43d08640802f01ac678888d0f323d3433e84810cca14c4a4193c70ff21a9c1ab8eff066e05149b8865b0b4e55b411486990626006c0988e0d002d1e66678888d0f323d3433e86271fb64f1ca958359192922360358cf10cfa22347a08f6a911b33c43cc888c9ed7189c9e3835b1e330a7c320488d8cfa189c9e38f192a551e667a6806b19e219f4332888d0f321b6631386d9278d3d360358cf1266a28fc79f8ef9097e27b27a0c55f262206cc0a14f3f8cfa189c9e3952b03763cee3138fdb0fd53ce623c8c929e6707c48a647f98c4e1a0c2d087f91fb133c67998a4284eb22ec13a8cf08e23164433587109e6728fc30a920313d906060c085008db31b643f14f1d8a6a1d621cfcfdf073d3be62968ef89e3306ecace835a9df314945604437886e3be4219842f1de93be6872843b1df110de77d90f7086e439a78bc287210103461a880d118dd3c56b0791e51e17) (ReplayFast.packedGroup 6 0x171c4f147eb95322a6c8a38a968c67189c04a45f18b361a0c31985f10f3112465838b0315fa2c142488a7e8d731ae435d87ea8e1f16843418633084e1c3c2b285ea8c7b0d4c31e52518cde51c2925c24108424d4a924d4b7197501be1da806ea48f27d426989f08997132c6015245845625e40f08144a46b26fc5b28b5509962d22919c62726e2182c3298644a463189c2cd81d324571014915522d985e18642358a9ca45751042cf824ca44f3bf484a8f67205227ac0be8f6f9ede274a8e0c19923820652792c3d914853c1e1e885be8c8b191475448c1918233aa75ac0df02d93aa63138ea9278d0e961d2803286231a1418892b70d811ad66de839526a5001e75a8f25000d096e12d8f0683631ad40d852259076500c20b84f2a447583c8f281b50d85473e06581688c73007c00e863b0c7209342168610a19f183430785a508593c0e92b8ef19cea1b02772c16d036606d43604ecf8abe35226c5d1cf0c22183400f8d8a9d534da435e4dd99d9e3bc46ec8ee51d52433c78140f3807603ca90ecf1f0c150f4693b83d091c31ad4470860aa43709b430643a5890e0e928fec61523f930aea658b890a2102568238095111630ac019520f8a0a1af2906c6270db2190432996710289221e99d8886a417238421686c301be37ca903c41b095d4816336866b19a9480632194fc884f18cc34188bb084e1afa8e0c05523811b6631386d90d792b0eab68ac2a3fb18645e951f99072512a0f3c59b03ce427a8f8c5292a0503064be8bdd060e03044c551b99ed646e455a51bda81e4c74305422f81c208ba7fed1bd13c92436a078ffd006224328efc1b127ad477651b83b5147d47668428452a38347040cc51d78202038a8e0c0ad01964792486c5a519d50c1eae68347060d086610c890c823f2e8408f8ac4885718548e043a588560e928e7d57f04f9470630c8baa97bb574c19f8bdc9f0f18647c351bf8cb256f42a851bd94de06f451951b986863d328dbd10d1cc60fe48844ffd87ce270ca0780e1159533aeb27860a9887134450d49b9805e14c4215892c9327310c5184975a52e33aa4b0c96112ea26e4265899299df06b47fe4219843233bc29f8cda921b086467d42bda8ae0af4486853f19b946c61d78cb09c7f0fd48394e3d806259c2498ce3d1c7d1d5625592368473204c40c87550e8e08e48d8809f126146c65d0821516ed46a61a389e69d5b3ab46e64f6f842a278a5d7d40f13864fba413c827175e3dba28dc9df13ca277428d89e6a34700bc1e4519f9aa60df28ccc4650d79465e29c83c29d73280c5218a3d1d7228e2469c62511a5461e59f8a8511062d02756c42504663ab28b9d14f22e54616382944527dd2306460842ca2a325e42a381d2a27749b46435089a11238da6a0d13b1a8126564ca89faa27740c48a850a58a6a45da735ce6b1bb210ec73b50578ac2415a41fc83f227538e671d83f31c71427e6f78b9f26a538f68528e3d0802427a852c40307fa38e2850d0a521420fc48545181803e0fa28bec8ad03a618028b9d0f329d63962844d08f07f2424a736c7050bae4fba261ce6d098639ca82bc8092201411e306860f012e222a755c2151d5939367558e4d1c6608d482b4eaba1123aac82351719c6641ec1fc9074a2cb533411983ff20dd38fe8b28e3ea2d341741fc9060a2cb42841ff90a8a147428c71e83f71c75428e1fd8403214538ae7158e3ea17f38fc85283f92151391686090bf07ea39128accccf2789176e2ed84469c5742841fa90a49b734bc45a548ff9c5a38c41f88e2a901323fc4048db9192144fe07781c48f3f1e7c89f94c91cad454653784d114b9453e8a78e5707ee394a8a7c3fb29ad452e9aa94452a5544ee89d90e8a27f52d41f88e50a27b0384925513b9cb20fd48795139a0c2395c898c233212508fe3a2823ea257512471151238a66531288fd3010b15445e292851f0a5a2b8288ac52d1531444626a8a58a217147c1104c478cd619b4623497bad0a25ec16d4c0998124b7a872c21505d543461d39682a19b149493a4f819f021fbc9a080e2936b1a944da459d8b3a2ec2863c92527420a0a48fc91f0cbd430e29695c6a163142c0da921a97db17ec5f650ad93b613544eb501f902640463b28e0ea00f24944518198a00b4ff45134fff9f5e246c3204ff5866a2cba7f1c1e929293e4611a8f909fbf005c6394e8b93c253e4517439d873a12ba078c4d901e1399e198962e990303e473346dd8cd61b720b1c1d502c50e8622f83a08bc703bc2f1491f8cae247a252c4a519010c060458e8a829f0c040a740b98ce602e212dc28904b50bd617a860c801306cc0044fd588ce570a04cc2af01313f4e07a967a8027068c0094163803a058a1d0c3a128751b1e14b86c69b4b591c6d284dd17513f461d791471dc6331279ac5252ae5247e32e8f35123d3f3632f9277094a432a7e2c4d514513f0e26a8a5e9f8313242c681de910f221c6624fbf8a5a2bd27ddc5290a4a2d12785c52d1e1530267dd8c0917f93eee26c84d317f53ede091883a957f14b455f4ad18a522b4255fc529157d3e86336866f18153e5629689e09f230a2447e4f1b877e015c25b4b33a9da2cca604c4cf1811294e52984d92a812f9614b912c972b2e545f24ec18abe06c2756cf1b1d5a3b047ea4f7d8a52147c6554f378a523df2753c6bb1d4d)) (q (ReplayFast.packedGroup 6 0x27fc1eb82d701ae036404a85ed1f5e101c50185ed1f5e0254337868d10261d9416c88190f4e11ac31986631bde0e9c253840926fa44c2203c5ed0cde1a3440c8747055e198c5ce8bc9042a1d3c2cd8def237a01c420343d7ab960b5e06b80d91c3617b474d868d1026206c3b287af0fca0b5c57f8a7f160e11ac16d858102fa37bc1d3863f07ae10849f742d781b2186470d82d6880f42fc84484a726f9035e06c84270bda035c20380c18be21734335866f155603022e6cf850d1d101e06b84070b9a149406b92de8b9b17b406c8a9d025214b49e24407ab96109a094c66b0cde306206bc42701b2188c30c8eef099217b406c84dd153a2df44828bc90b3637bc33794b12a22048c09481251026500c3b295b505b2182c0f5861b01ad0f4e203958481af0854408876f10321fc42e680d707a60baa319c69310321e9c2358def22a24342311c4270c3217b43118b77174245fca398ba48c471a4c21388190f4e204c3b286190c4611ac16c8def22a20e9c2048233210d188e2f680d916fa2f248bf9473179917c62f884dd1df2571c5bb45f1953a430c5be442781b217b474d8e1b084e49d22eacb030e022a22213c0d907a2190430d947318da562c7598b1687a31864583430796722bfc3808a8485af4b7cae38b1909ba2c4a06cc5fb0a6a025403485ed01b20254331853501361a2c3d082ab0b1a58e4923960b2ce10aae8648e7083fb418c72c8237218903666f0868b0bda37bcb3a85350b1a37bca3986630776166cac492a5248e1a24959840518d2110c080921a8183571c60c84dd17e902560fe80d91bde02541ae824f074e16a434582ab063a454437f840d083603048a742aba2a21a2c18e80d903fa37bc04a83bd24c20d74127859b0b5217b48de9675229d07f6345809503fa03646f7835d074e2484155868d10261efc94891b917ba463418342ab81b22484155868b012a07f46f7859b063a17b48de83d109560b5c91243d186ba4374879831f860e0e0c1ec8b9485af1c84345868d1022450c8a8831d1bde02540fe80d92cea0b5ca7a81d285af186c31f86ad0d5d0aae06c8def012a1a2c0fe835d074e166c3318921055657148c582d71e0e0f442ea831d27de030455f94091de6231486d42ab9bde0eec5ea80d905560d74345831f006a4372155c0950d1607f427980951bde0364490868b03fa0c7c346881122861c848a8967504d61ab4320861b0d5d03662fd80d883631a9414140d981b206c43458ad30be1036604a868b01b207f61278def0b520fbc20b841b063a45440fe40d98b36036473684271d79072e147873481b306c46f795c50556166c8de918b0be21aa43458627109618cc18e84eb009e418c84a90f322064a5c0e5845901b20a5c2e3935d0c4507f6831909521f607f472c45f1812a37bc35a824904e7189c489839527dd06c604a8def077a06c42648a991e3a40c20d8c1b1084e17c20d8c0950b362dcc0d885311bde0ef4331868b237a0c748a881450c4e212c35380b704e6083454b41b18a6212042cd8ec103621454af38aa496e702546f78a99877636f412489138c4e482c9f740958bda0252357c6af13f918eeac28a988c532a2c7718a86812b17ec3458663012a18a44898ad32b5a18ec9628da516e607bca4a463b8d1631fc34788130eca18ec9a8918709b62d2a569c84b18f9244e3148def244e167c2cd929b2b6a593a31dd2bf09b6316c16d4629812a319c2fd90308a47189c94d40958d160c742fd8def074e3bf491b863b2b5a1a3440e87910c52025429192c9159a50ac9788ad28a4731fca158db8812b18a43458def063a3bf42cf85fb246e18ecad6868d10261efc8c583a725964b042918095009e13ac94b45239bde0e9c3458efd063a17ec91b863b2b5a1a3440987bf25824b2c40e87911022450c40c87a722a218fc35680710a46244c617922d0811148e5698c550a4618645bc52c18d3a4b02965c6292593198c962c33710ad4b0695f918d09362a2295fc6191601489e31f929a8c53166c77e859f1bde4a6c31489b119d518ee12291510c4e4a6c425863b244d3bf684f8efca57b1a2455252b5a0524a5c4f54efd9bde0eec2cd95890cc63bf4959c65d0cae3a6421680e1019e037c221921a9dfb1a2c9598def063a166c33192a51df94ace6f786272536427e19b916c952f13cc54b463b882e13aa31ccdef0b3657148c592670c7618e4126909e836306c49f752a98a5a549277ec35d1bde091477e90dd16ea027c4be52a5893a58da8a7ce4f2116436c82c914f03f93d062fd816487a31a241e84ad3987e2ec45698f41196d4a762cd96752b8a069c93c84f11c9935ee6bd8b22950714b4541529ba7de1904b2f89b0a52f39648318233046e4254862863f2ad123060b7816d005a037412688c0a52313c44159672a51b18645bf52818cd249fe93a8b098c2a2c2293ec52f0a2149e6b38963896131864584495d92ba4162936c02d0c1a49ae202824ca4d32a4c2908b60a4cf074c9f7824d01c226c2930c30709aa0e0a92fc24b05e93c1e2cd8f06a39f02c4057801b239d483e313920f26e1496690992ff04fd49562d2862724164dc2923c6590b7e12749594ffb842a428a723d24713f52c36548809f161938ee6fd8e3b0462391a54dc6270d0617d43ccc5a10f312a5e84a90291dfa440c8798ffb02ee) (q (ReplayFast.packedGroup 6 0x35c05b868b0e420c941bd89fd1bde0ef41e0808107ae074c30d863f0d5a083c52f8a7b033629121bdc37101ae14d42038def077a0f04040868b016e0c943908535012a56241208249049651b413583d70aa210241bd86410c36563ca508b2686f730ac186906906f61452204d4a11649101e0e9861b23ee4d6a1ebd46d04d61ab206bc0d706e237bc3d283bd07ae218485643d79bde0ef430c91e681af37841b88def016e0cdc95083d722da489c06b966e87af02dc1b88def077a4a8419b87210f4a1a3440d87e5213e489c16484910e7259d435642c98b360b221e8c4f301024ad2164c6110592074a1b8c0b70d1637bc2fd9185064a13c4415967521e64a5c72c94eb13d90d364d989dc85fb03848f142fb9bf638ec71642f78cb21b42175cfc31489071eac981c7192109ce345816484b714e40998198824335542b440c1ac7a4adc18640b7824237bc05b83bd206203020f3cb611d222a4a0e3c4d519a503062f680b7012a1a2c6f78121077a0e1c2cd83bb0782071c8de80c103ce4e84165863f118249b4abb856109e604d443b93d71d7252bc28d41e79bde048404a81c707820eec2cd95890cc6079c92f8de5237e2f6443f41e7812a1a2c6f783870182166c3d281c70c82186cada861128da071c0908def077a02dc345868d222e59d42798813102239348a192df07a231b447485d4838f1a2c6f781210776562404a83c1170a166c5528667016e56349124121824202dc20441218bf6025417b85ed1bde59d434580b709ea57142cd81a70d160bac6f783a724f2393413940b7816e048429a909a824302dc34585fb105502de05b8def012a04843318c97214a37841de85350b3656240f381c70c7e48742c441e78a6a071c31f85890c1631a422f8c28838f2334452837f069a038cb3a8100824302541c38def016e0ef4b3a86630a6a4df42cd83bb192e42946f085ed0f4a1a3440987d302422304ada858d0b12190430887550a7a186c39c935b038e2d845498b5708f2056c93484fc838f3ab44f34121812a166c05b8def078256241dd8b85077a59d4331853506e24df464b90a51bc20b842408aa505f60bf40f3802d19d6071c3aa81210a1616220e3ce4d1bb2443c0e39019201a096c81041e7812a166c05b8def078256241dd8b85154a0bec24086630a6a4df464b892d03ce0dee3038640816f025405b82f78b3637bc331839700aa52e443f952105da0bdc93b430786a20dea16bc4170b1902de3318c971bde0e9c34580b704e731fc34992df10261efc96040b79bde17ec2f6929c812b0b5c1398def077a025405b868b01822cbc7a083350a4644bc3458dcf02464892139cdef07ae1a2c04a83070b3609ca1ebc0950a66372c18342f59622528458f40b78d16025405b83d70b3637bc139c2f5049237bc06082731e810f5e04a80b7025b0cd489140d98a6642ea05bc40701b237bc16b83d7012a1a2c2f682eb0bf6148c29c80b70a7a19bc3478813103620743b287790fca1e4416d82d90246500c2648427098a2ca430c812c884f2c1c8d58afe880f02543458f4085af025434582d706660cd46f78f411096148a1ebc0950d1617b41eb85390bf60594acb9335063a56246f7859b0c4e232491983c10a4610a4240884b016e3b3c10686412cf259f4a278191095640c494b43d7812a1a2c18383350bda167c1158def0b3617ec06090c71e820c7435691232cf209ca183c0950d160bae9188f4085af198c752412d8a4a456206cc0950d16030643483330cc63d042fd947b0c4e4f2c31c4095818203640968f4d0b3e02546f783d716f218649a88407180904b62fd812d01821bfa096c5ed01820364ae0868d10261d9404a8def07ae04b416b852d0c7631fa16bc59b0eca4d442ce922b119104b62f680c101b2570434688130eca02546f783d705b64afc73e8d4a81b3036426784db025a2fb206cc0c1025a3d342f6859f0456025434582d705960e5c780951d01b22a0216bc0c1025a3d342f682d70bf621bc09583af154d0b5e16b88130d1a19ac0a08aae85af1d943df849b1502561454a412d8cde17b4060809505ae1a74a58868f025a04ac093881310221d943df876f05b20c1c6f785fb074e54d48c6849508ee0f5c55092c1042a56140f5889705d50f5e19882cb072e064c12493b7019651cc73f43078cde0b5c34788110ede204c3df87652962049c095812d0d3a03042cf85ed012a198c6f785fb074e101c213918d092a3b8c18384770b024b041eb83311905160616c866f2b0a07ac2c0833110ae45fc57245819542225c872442789b6292c542917f1589102634585fb18f90b5e29482d6880f2324a3982cb2ce10b5e060809505ae17ec97883070cde1a3440987652a0a1efc2038e7d1d0e1faa203ca89228e2a121ebca85075e18a2183c66f0d1a204c3b2950513cd0b5e34584db047217ec5ed42398cde542a094c21503de027c76840c18bf6030208fc0ff0505036619086ac81af198c7258dee81830254060868b04c1030618380d905ae035c15785ed0252137426980c1185e18fc0e98241023e07bc5cc411f8472544408f412981ae17b47d78095059e0c1c16b80d902521a3c40987650182166c6f791bd010a0f5c30c8b7c87af56145ce8ffb17910c1e06c82d70bda3a6c70d868f10260f4426e830687a30f443fb42d787ae) (ReplayFast.packedGroup 6 0x1b4604a80bd13c11b2605e80950da210ac3658bb68c93026c04a80bd145d18ce04a80bd0c9218cc361c13714ed192604a837a875b520c342862704934f1c2ae824786b21fbc32041ed8cda548c8e641e58d0a216a09bc68517e63cea05ec6150e1e480c09b80bd0a5a147c63f8e1b0d0a2a2c092c6650902242448f40bd826e185490186c3012a1a2c32191ad074e0ed41d883ad024633c405e883b1d0a1c4493a92df0cda132425b84b30d4a196413a8d8b15b6331c1208e90817b46b448c81ed03f6093c93a869f25be1e049ed8a87024a0794264866d0ada1d4426f82230f9a056c92086c9279a02f412341378c2a218448c81ed0d86093c124852d0a3e14a44378711026e221c324955f110630b2443cae915ca220ea50833f04820d7c30d93b48c93185438886650a5a146438794830902192444184e31e5a20c4091928315ee168463848838c2a14b404a8ac309921a4c40988110fda450c2d7949f04b3528419f8e42826f14b41d383b1026e557c88b8fb7250504de4418259221604dc742488389024a2c41d90b90992048c7c18abc90df3dac44f88a10cd2528419f8be7239a0a1c12394d906be03d4920845b03461be2124c61524064d4412446c38c2a480c04d83370e1e21bc342885b258618543618643076a2c02437c615258621bc2968a7e90df4b0c9a891f524e9218624d886101362a0c30a93510c864b7c93a83a7099219b494591ad024612dc6238c4b0a6a09d2430c09b156a185432183b51645216e332916d0db11c3e24d870f0a5a273a387c61526a2190c8d683a7076a571c091809b163e2c5441d870f291a2c723f8d2550289190e93a864310091fae29686152a251f4607a90008f5f0374152921a8f4f18645e3475d8762538a3a7c5290a5a276239aca4d075e28fa380c3b123b91bfe027883a8da3186454f46c38a52445235ac4b110623a842574649890226e231cd01523b10aae11a82aa874319641d045e78a6e06520c0c52103011606297858c8a3703dc89644778a5619221cfc3d111290aae225885a852f14c41cf940283cf0ec43e841e5937e4b7a04dc1e7013607947e483510c7e009a0f2c1e701361a2c0f282cb281a239c23b835518e907960f38627052e02540f3809b0d163f6c63d886919520aac19c835506a618b415494730c020dd430483ef199e079435e85810c96048c39f87a1031e179c93f81f50a35179e83390091dae3e6c820906120ca03dc044806317c9146e6678b970d1a204c40887bf0ede146a0f2c7e308be07922c0cc7b06661af43258653241a0514936801d289e354a28dcb97110e2cd43ae8bfe855731ec23b86bf261e194c4708e3d0fc50a5e0f3809b1e260a5c1a8875917e6179a14bc1e701361a2c14b8f1306663a9c42c42979e260a5c1aa833310b215641908b3a8253136ca8e409b8136079c094826186a221fa094c68b04c2026e0f38387013604a404a849b1612386c96195c715f5026e15581290d16079c04a89e903f2026a155c68b012a079c09481f501350a5e36185590ab630a204dc09b0c4e0aac764835506a6146c116947306ea182482090091dae419c2ac8065052e1804074808920ca41841f7912c85574c3c2ad8e7128e504a60f38387012a04a4ab082ab1612571c58d42ab812a5584155866f16fe3e741b9c619243d0aae04a837b2ac249d2094c1e7070e3f6c3138ec9025214d4390864106e60aaa094c51b012a3cdc0948a8f16a24e445a3451b95361ce44564129812a3cdc28992450251144e5568bff2722302a094c0951e6e04a454f8acf15b2133c73e41298a264e445d581291971144e5db812919a90926b16927483cf18e428983310d6a09240f3851b0cca4e4a28dc49b0b01079e12486392abe1ad428981930482146c1a586152406079a28dc49b15262d2c40b8b668493144c345851b2c36193419882cb032621fc03688cd04920d3c7c0451b8c72144c31486b5012a3dac30a851b03ea527c5a5939116ad146ea7184550a360ed42fa8cbe8d6b18e404a8a768d5f14a4a9f463b9a42364c11b8d728c73144c0c9824124de204c3bc85ab065118ce47a92828c531994852406d864201b2311d5292165144e04a86230a2647f49619203161d154690092748a27188c2a880950c5258449d48513160d18a664a96110c2a126c4418a7e8aa3188c04a849b0aa1188e04a8a77012a282c93788130eca02542f8d58513ed175634385cd9fb21c14469459d96c60b622c0cb4b01e22d9a2a8cb0924de204c2a89611160214a43fb4551968e14a4940451b876a0ec47ef45138a4a4a0227ec4dd2355126e30a9202892345fc5bf447786663db2214cb0f29362db2213d5f5106507860f0860c881356447c54407876246c21ebc8f503f2352a1e8c093012e144a1bdc6151b0d0dc6199947a84e718542158619178e205c54f40d7a23e4eda04ac5ed012902de5cf8c8a812b17ec04a80d704e602da0cdc3d91e1d02de04a80b701af1a141b886632b1237bc2cd83c107762e1432f8aa50aa21ad412586d8816f0dc46f787a5077a02dc34580d70336071c410868f1026204440e87650ef2450c3c8837b09a613544bd8ac086f748ec4bd94ad0ae62b5a0cdc0d706e237bc1de82eb24de45141bd40d786e237bc1e083bd016e1a2c06b832507a1035e1b887a50d1a20448a188190fe2)))) (q (q (ReplayFast.packedGroup 6 0x2546f789b1019e11848ad93b70fea0e5c18e898b10e2438484590d91c9e3bcc4ae80ed07f21b1a3facdef09e617e42fd81651362033c9db915b0592025450085ed281e1fd400e802d026a2a4c1908b3f161a2372549cead13c9098e5498ead15ce2a8c0f7826295272a447ac8896940317e42fd8165140200bc0b74a019d6a10b24bccea305c63b824a9cdb113f5226eaec85108dcb03bc03d4555a352274a279c8c90c4e28042cd86270dca17ec9e3867d0eea1a14987845f129e025c2df80951362157c2aa94730c120c742799173148521c68308e57212643c487f82331f251eae7268b0d1bb11b962fd86e50b7e4e8432046e58dca19023ccc199032e04444a945d5aa9a2cac0f78b8e885317fc45142f5883659d212dc539280657ec7478485238105e63b8891881b7036c2fa93350ba9036e03685a10c4a3f6445685a90d1617d44bc8a93063a036c09984ab01021c143cf817881b718942fa88ad12f21e6403685a91fb22a5429c84b51c1a48bc3d48395173e036c4d880e1115a096c670824c81b73f6431286650b4222b44bc87990a7212d4706922f1136199c34688130eca20443418b9f009e21c4345831d12f209043328e150e42377c3d586ad05ea036c21447998caa1e6254ac5a10c4a3f6445685a9099217d44bc8a938a7255b42b285eb0caa20c4257922f10591fd63fa92669517395472d84f91c2125d64ba8b3319b11e9e30a87a6951320e42f44a85877a37ba541ccf91c1d2a0611982311ca64e848604a7f83f24dba525d22f285d27fe2d0860d13fb09a410249d9819a032c1ad49b9807a01dca3280ef202d26ceae881da92eb2ccc4ba499582a6055400d80cb22c1247e86a8e811f6212e47d6481f903e247c4ca82311c7612f46ff49959c5a12f46fe491f9bf608dc11a8f96903f247c25e8f99103e38021a0cd2d068124a64948a5692af37d4598470f82a6576400d802f0e1d24b672f83f71cc124ae00d91a29247484c08f80829243053434b8314853f0a7c8d3491f9c76414248dc9ed13e227e470b89ce92270aa448d91a69213373444b83f91d6d24161f583e9019e3cba473cef71bae0fd477a48e18ebe0fa246ecef71bae0fe477d48d387d243ca462c41d240d2306a028a0e914b2374258489f9eca3d841f88f6291334f8c94a827e851f0ce40af419b967e2dbc5aa8b0d132a066a133cac717460ad413341d183a20a3c3744007800e3adc1f888979d2a3f8474a8ebb1e5122566609619234d222e003887707e63ada261c4c32241221e4c691f31a9909ce2a182728987130c1fc83ff2231220e10d89cc82c7248c0b1822890df1a047e548618cc61a1431393c711921af49f783591dfe117c42dc5070ac52156a20921a9097134430c846b0f111fd630286070fe9135e26b931283ab07540d3480b90724992402c61722cd191ea3b864710090c1e19883068fbf27d44f889f90e9a27b20dbc6810cc206dc18647cd876a27ba3b8c1f903ea27a23afc21b10150c4601682d306211bfe3ac856310a90e9609986fe826320ec099813111160e923a8c52900dd1d361d8875f19111c3e1e384b28d9f11ac5f046c98a4a14a45d446c3a0d641b41fc88fe8d6f1a1436c41678496059a324c0a704b510262048fba8c6b4ed4308863512ad191669c8d051a6a446c69b43b98a5230da1cfc3b911a90db632a865906d9059e2998167073d06960d28cef1f1906960d281a91f7918ce08795da8aa300c49d9406d8d16144c165806d037d144e2d483ad840a026a1b6c64502890ba6190815e84e7151456a41ed8cde561c05e41e58c2a02f40f48550837f02f4092c1e929f502f60df80bd012a0494ab08dc9012a026c05e81bf024a55840f292ef26a2333456c8cd923660ce493a87752409079662292d518ad04960f280bd012a07b479b8f0b04e63efc342812484e702f404a81ed0a5a192456c866d0d1e144c79b41ed812a02f40df8dc914b107960f28095017a14b40df8fa124e9079632481e5012a02f47ca41e5817a02545568ad91f4215b40df921f0676455caf787f7235a010c94f80f50ee2400417441bf812a02f40df836d013628bc31981ed03ca09cc33686cb0d1e204c40d881d0ef21f943c886c314ee1a1404d8357075a4f1c35b87f08d8729dc5cb88ed196109ce05e809519b233343428817037a4f1c6518339075a24ac0ad8cc483cb025404d80bd037e0db4517863304e60cdc0f291fc83db2b6457a86850c4e4f1c19c81ec8c6749bc40891430da22bac2f48ad886db06fc1b68619017a026c04a86330d86319a319c0bd012a1b0c364436d8cd21a3c32480bd012a0db436885139022450c409877915b25a143ef94ad02b21b3c571436d8c6606fe324861906da025405e8fa10d1e204440d881d0ede1f943c881bf0da21c3c6058c17184210d626988ec837f3e84575905f155a5254a6f8f2b067626b40df81cd239a08c43a6436d86da192404a809b017a3e84289869d0d1e204c3bc87d30da210d404a80bd0e1f3e8434788130ef21d9419d889928c214060ba82da886b302c610884b182611e40ad8501065e108421a46d1903a1e4440987790eca25ea289c56d091a025405e8aad0d1e525455c881d00860cec928879128c21f441b5436d8c921b4404a80bd0d3a3e84347881d0f22204c3bc8513067622641b681751571) (ReplayFast.packedGroup 6 0x116638e87bd0dbd0a4607d843f1dc1052e0a58ee10522423421fc43b21250a4621f901301fe420c0a58ee10112424c148908f0896019c03e80e5019e013c20c843321220e5478f82e5078a13dc7f484ab033a3d3c1c784590e36426406286071e2d10fe03e814b0522423c80981c19dc238dc84986ef159a040439682af118e1b8421d908d03820cf63dd84331fd207ce0f9909083830224849844b00ce03942b6857722f610cc21f90910a163fa40bb819d03821f9c19e915682970a44847807d0dde424c07280fb01fa38dc21e908d029603cc03b80391e9e105c55c414ba12601f4148908f087a423422586ef01ca1b8437587bd08de15b402a901301fa420c07d90930896019c37784170a36422c2a6814b21221ea42de80950bf242da0a5c4210295153635d8aba8a370ce41b48fd306fe24ca21ec0fb1c6e423c37780e5007a01dc37592530f7a424c80980fd2106112c03386ef01ca10bc23790910ada08347f4808b033a011c3cd8ae2852301f40678d790822176c9aa407d80fa424c84b8575202501f684b807d211e1e4c77090130112019c84986ef0a361b2484982911c6e03fc84182872102181c569429183461b2430d9093089a033c56687db086610f421f843b212242344d8860709ee0a442a796010a992b363778acc8d934264364908301fe38dc80986ef212620cc3db8acda4a6231a364c08900ce424c22686ef01ca0a3464087b50fce371c0d686c88f2701f484790970f2642448499097085e4234848808f202603f4841806721261bbc5668aa121012b3602a80fd01f6424c56680f304e23b2a079ce370d5a03cc8204acd8dd61ef45664793a126113437780e50f2611ba566c6ef21261134072846e8f27404c07d8e3721261bbc0728af7002501f63c9807d21222b347708af781fa2bda566d0970f2601f48488acd1c6e03fc57bd083051a0a1c571d0990c0e4202566d093089a1bbc072937915992b5e0bb8fe8959b1bbc463407da12601f484180fd158b10cc770407da1260a3484c807d01391e4e8499097089a2b1477080fb01fa420c3c98e372026424c37780e5002701843db87b524a6004c00080768f271bbc3c99092958b404c0449093212e2b140098acd15a710cc8484acd80c238dc20a8704958b1bbc84980e50dc210ec219908d21221c142078e411c6d1bbe84980cf07de1bbc84a83fd07ee423499b908e8ddf1bbc0678ac527724232562d09307fe38dc561c0fb158310ec7704abf8e0a423455ac42f21211bbe1f7909301ca422484780ff01f6019c22583f121063b84809908d011209e43778abf21320a3455a86f8957f03fc8419093202603ec77082790dda49740279093086642441ca8607078e42042de9429208109e6027843321220e5413c83c509563d3a13cc3c704f216f48204abd82e605dc7f481111bed05c62858170957312ac54c4ab5833a067c364cfe920d23e8a204c7b51e190ee620486c91f7607bc3648ab507723eec15a8ab91eea1a043598ce52792569a55cc6c9156a0ee47dd82b526851fd640987f501292ad655a86c9159a146485d92c31f152ad628c8acd06664cc4824485590aa0b62557cfe301291b263648409955e10244094aafa0921a3c33685290a4a3282204c76520920b640f4809508111dde157877706510ee629283b882cf0cd4141827d014e059a364c6c9159a14641e64aab90d63234737432faa0a1d8c8d0924d277e492c1974aa78d3e1e0490f81e922ae0ca4157824107a92a8e06f85591c3116ae2d5832a95430a1c28d4a9f8cc6325a4bec0ef242d24b68db897d12592a6e85490d3046a39da51bce83146d2a662de83c2952f207c726434186823a7a36dc03926f511660bd81070116019c22c828d018a1c6c36d8160952b00749bf4a93811a4db2500ca01152638841fb8e2295270fe41fd903a940340dc70f8403207125f620183fb220d25ee85190be92af13dc2b0419b9c9a066a47ec1e90129239e9a382da8ceb11e42a5938a8bd319d417396432375085e10b85e890ab07a404d47f583d23cc22d8c59105b21da43c386150b611b1e2f780168d130cfc64e459fa2e24a8c20183f71c59118600c8e8c86ef37446ea82311ba5099e13385f9012a17ec52143738f221db43c0897a84cf07a427985f90bf605942f6809706e60b643b6881d06ee07a416c87650f161d8c8a18383193a2cfc6198c99158e099c93d833f0e2619c410081ff02b21ac464784870a7a49f21b9c1e909e617ec2f6845503d217ec2fc84f302ca2b1c296887f06e62e8a22ad2b108aa326a1bbc68f24de0dda1c1cc33190e3274563815b24f50dde3358c9a85a30c943cf4263812e0e8c216859b01c2033c06f921b28820e8c21680cf1bde456c04a82430706166c04b80df2436090423080e109e617e42fd81651bc2198c85a824d0b3e0ddc32082af05a24df4256826286ef1c84ada8377066d0e0e067859b012e037c90d80e1049a00b4ad54243812e1b1c2dd824323da10b407080cf0fe9090e2fc8321049e1b1c2de84f3140217e42fd81650bda503c0af86890dfa4c7c46e8855070625f44ab82431c8a239c11a8e1d02ee384246ec63f04d2074a344c5f909e617b433180cf085a5664344895a90ab435c84590d91c9e42f401e828907ea08d447e47f581be2152363c4f30bf217ec0b285ed281e)) (q (ReplayFast.packedGroup 6 0x3fa40ce898f0e5a1cac92987170c5e000c0b084f7100216f4467820513664d8c43d41c181e607047d1810f0216592c84641c1829e425425d81e3212505ee079930915ae277a03dce37002720cc0d180f70f6e1ee400992530e5e231c03d8f21227e3b8415990412486420a085c14f212a424c000817b212e404c0858fa30ffe38dc0e0836e821703dc1298fe9021607049434253831e061456041e38ae2295a0bdd013074e053c84a9093029603cc0008d790af2078c7d181b90ffe38dc20f946522f2118c37385690e7e1cbc217915f02f642444b08fe90736253c28387bb22de3b840288b8483e700049b341e383c6039471b41e3a126053c84a857901ee5194373872f0bc207060b9818e82f7083455a40478002011c14590990fd2422a0a7d09302f6053a0c7c00108764d9c770417b82f64234079843b1dc206340c7933109dd05ee20b814a829f03cc09c414b829603cc37d9094829713b4079d09301e642540a5817b147a053c84781c10726424c0799095029615c49a690968383424c0a5814f157e423a0bdc00107fa100c8468e3700b201fa0a7c0f3212a424c1fb814b022a28e20a5c0f3212a424c0bd908d2516053c84781150295053e21785652121052e079817b211a0fbc84a9093091a052c84784151c6e053ca32414b82f642341f780f3212a424c24688d102961e720bdc0f3212a424c206908f202615e408a8a5682ab231c373872f02aa12e484b90130af21eec7f4843305ca42420aac8c7029f1b9c0a5c7cf01f6137a08ec44d0ae24dea08ac4b9097a425c95c8fa281f715e480940f389564234849800108763b840289367266a02b2072c001247101ce09c8135022a12ba020c10f128900fe84a803b9d5e4234849843b24263b82004c42f2125000601d8ee101f638dc07e90830012425c80990930dde00fc840800104e21ab48ba86e4807f01840468aa08003000406681e3049900ee849843b211a00ec84980cf086626c4848403ba12600ec01f8fe900823b840bd8f4f00e6016422c4073800200ec01f8fe900823b840bd8f4f022600240a1932a80830024000803f02863fa401d8173202605d47a781130dc500fe01d81730002032caf3403ba026002484b81a3212615d407281c30012425c84986ef084d002600086ef2126039480981030012423401d8e37137200f437086e726161cbc0798fe9007e10eca0981c31dc215b407e917b210613dc1b481612116042c039403f80823b8480980f31fd205d47a780510002044c01f813481e70024846803f0002424c08e908515690106004908d2026424c06580f3156900fe004908d21262b0c01f8fe902e6002484680012026040c377909301ca38dc4dc803d08761b8437394131dc24c2c39780fd0386420c2b6836922f6422c27b814f02c2042c7d1403f8012423400090130206195c32e86ef212603940668d79007638dc03089b90876494c77080fd087a0294841844312a2420484884490f3500ee004829121190026000901302061bbc84980e5001238dc07f80fb009e420c7708089008242548018419211e019c225814b02aa05dc7a7803f00760284376851b0fce422c1468567213105de20c88a282ab404c0048e37009e03ec7708041212a052c20c80ff21060004377909301ca032c0668155029e370c7d18fe90de609e20aad0832026422c1bf92e4829705cc0bb817d1fd23d3c25593088083002471b80fb1dc2404c84980cb008203cc5694041801238dc07d8ee12126052c09f80408297424c8098001020615e40048e3701f63b8407f908300764a2209fc433072a4242081c1a1033e422c039c14f1f45010607d8ee10002195c32e80c71af2010401f90411e9e044c4284009a026424c06780731f46002484a807d21be423a079c17d0a9901f625e85e28013404c0398fa3033e01c4030800121260394801908f0896070407e8055210603cc929879b2102078c004808f011642447f4811d0015002600080712026400c84781c101fa420c03080731f46067c849844b01ca015407992530f3642040f1865d019601f4845804721323f5408e813f001103ce0388001212603cc0ec942c80fb01c48099003211e070407e90832126112c0398fa3033e018437783691fa61b8439480f3227e105c2de856d002e2aea039c00102324ada01dc0010cae19740668d79049e094c2219080801b15e43c140018a9e42340a59095020638dc0f98ee12026424c2bc80fd2106018403e86ef01ca032c0638d790b9e423c225840921320a34640800d26f61ed47d18001007200ec7e987e702aa3d3c820908b033a043c1848fe924ee1fec28480728813424c2e7908f089607cc770814b212a040c71b901301fa420c03e86ef019e176c31780010812422c35d82c10b0201e2204c0611fa610222edd0930b9e423c225814b212a040c71b90130dd61ef478645cf8a9e423406790de8a9f052c84a81031c6e07cc7709013212615e407e908300fa1bbc21e89b90dd61ef4640842f213242441cd85d726ad07ce80981031c6e00dc0a5909500fa1bbc84985790c5e1b9c39787bb1fd210fc846843303e5153655e8f4e8207424c07d8ee10206116621d908c8207040c2e7908e820703ec77090130296425403e9093052242342199091072a3c7c17284f71fd205dc0ce845902c2040c08592b71f45) (q (ReplayFast.packedGroup 6 0xe4c03e8b2f078d004601d811b1dc2423c00889252111004600990910712494c91f909301ee00447a7870d007e376c71b403ba126004c848809d00f6423c1f7811b1dc200248498575034600447a78001081e38dc01d804880f70fbc08d8ee10012424c0d18013212200041c48037211a105c84a84b90e1a1e74397803b131d01460978719071d00fe00484b9007d012601c8ec48013004c84880090892424a01dc173276d0026004909500223d3c849857900761b6c71b403ba126004c848809d0836046c03d4009a12e0024028803b023601ec8444047905e3f4c3ad403b80223d3c84b803b1c6e00e407780770dc21c2c929804900264244004908f08a2019c047811b1dc201540428fa3020a067c0a387e7008e06ec1a2908a810b425c024811b1dc201540488051147200248478013212211441c480111e9e00ec71b803901de01dc370879707be19dc92980670992023c0008d790372011c0ce810303423fa48458117284a1fa4184909924ee170c01981c90d8a042496988a8808f0244009909108a2019c04780010fce0a1402380e32106119c84c8a93289e420203dc9251dc1014620b8049a11a00de00980368013004c848900300124232022c9270ac1004e0088f4f2026004c0428ee08027404c073908d212603dc009845d08be423c84b80f307e2068c2ba81c302e63c0403d40138026424c80980e500223d3c0768045211e1594382895109ee104c7f485c51c6d011600980e51af2011471b8f0117860cd402485830d4d01260228e371786093c78080492126112c0338013202603dc008820d1fd20994045819d0a66158c0dd908b064e4204303944f2132420c14c82be808b424c22580e7211a0e1403380130a7a404c07b80111e9e0114210946527561b843cb930b11a219dc028856d0aee08347f4808b020e06740ba81610d8a44cc23c85952339014684980e7211a5194373872f0896019c009901301ee025c0088f4f00020144071828501f63fa428582e50ad600bc5e5922281f7022c0ce817512f9004e809909301ee039c8469097034615d407981c302e63c0471b83ff002503ce073908d0e5a494ca328e3700760392076c0e7211a0fbc1f88705211d039e0088f4f01ce047477040e781ca105c02a800101564e5c1ca933507890396008813d1dc2045402480e501ce423420780ec81cf052409e8ee1022a012400080aa81cb04f4770811500920004055813f212e425484784b9022a00447a780fb1fd2041c0b980e5211a424c07380f2822b04fc08a9096827f00447a7813f211a117c07d8fe9027a3b8484a814b003e01242168e3709ee10042e29012829704fc846813d1dc20004055814982e6404c0088f4f212a03ec7f48107033a0d8c849413f827a3b840008d79272e260c8aa93b681f704f47708001027e425c07d8173274e421207dd093212a04fc84b845f0a1626c484680111e9e05247d18105265a1c0c3cb847d01f5052609f8171212d04fe84990950ae204fc80981a301ee070c39887bd01ce20ca09fc13d1dc204540b98f00827b00447a7811d810a404a08dc0111e9e02160be8084822b42540088f4f1c6e00e408e9092821714d41e140ed872a381c2b240e787ee046c8474085a12611648498ad301da046c04290952126404c2bc80e71c6e103c38240ed810a4254849908f086642441ca90130866424407685790dbe1ee439781c30f76068c7f482e5212d021684984590216000420c80848217424c07680111e9e38dc21d908d0216231c37086eb08664c2c3de9091022a423c225846f0ada04f484b820d1e3e3fa427b838f202504f64199012822b102c382410ba126422408d8ad281f7159484740e981ea4be2072c56f24124cb203ec433078a0154770405180223d3c0dc81b51f46404c7f481750bc100de55a90928023004401b908d031e424a01bd093006e423c07d811500a242541fb80590022000c2b680e51c6e03a40858ee12122231c1e586e70e5e1f3c2de80bd09c212e484b82e500fa3fa208ac0110279042e0748ac481f7004400080fb072a42449db8ac481f7123484780fb1c6e014484a83f701d2055477040fba11e014484a83f7022a03ce20d8a38806f016400080371c6e103c03f4037a12603a477080370726014484a80030ada10cc848809708ba15949bd8001089a113c84b90990aae18dc1f640e9800200449b3405181d2424c028908d09560144846801100024edc865813f1dc103a6001801109c604e2028c18f002335e400180111dc2000402888648023000c0b9856d087e42340088e372026424c07480e781ce231c07986e7212e1cbc1c640e98a6e163442c9003211100468099093000610fc84680e9000205dc84a81730ada162c07d908f07ee112c00887ff1f4500460cf85e1097a004439440fb881e4d3a074c0e9202501f63dd90128007424c0a7909501f6042c846814f212a424c0a583ef0002404c001840f0ffe423c7d184bd0896067c00887b50dbd00463cb870b07ba00440a44003a026042c8468059000607cc0bd8ee0800738dc849901301ee070484b810b211a053c84a814b07de05cc0798ee1030a3fa40ce898f0e5e1b9c790904100063e8c03e908f23a20e4c9ab40f3918e1b9c397833c8007043c0b98e370382425c085908d029e4254849814b07de03cc6bc8185031a) (ReplayFast.packedGroup 6 0x1aac11f41d58762332a0e9c33905d107264c681bf11e9070e67481f516bd069e0e08a74831b139c0c685fb14ea07040e184e7031a069c2718aef243d070e0c684e70c2a17ec53a41a789ce06342fd8a750c2a4cd40d341c183ea27ea0d3c4e309ce06342fd88c119da29ba0c6c5fb031a13243498813034e07040e189e114b21f4c3b288d914c60d2c0e441c390d2070626484e3031a069c0e08a5903861a4c4098765266a07262f88a0a838728bc349881b0fca55844f08e8b18c24e6c488853d0e7a29da0e0c1c1034e17ec0f68a1c838321a40d384c90d2617ec409881d143a28bc3bc8791292a4cd42628a0a834f0634264819b0d2505e699a837b02f1066e4498812831f036c536418d89c617ec5358615240627d20c2c463233105ee5dd956a8227565c08941778666096a089c177077a05ec264866522ee05dc08984b10caa500c12283bd22be470c2f782f5122616f4781937d11c23b9448d8ead103e276a089c3bd0782199409a8113030a19f42dc8fcc830b0ef40bdc0091a8105de26484b7095e01cc32c891c82e314a49ca948f1911058e968837c805317e47a0401980520064a488202829f5a04346413b85e2054a07dca37079e0f649ec40d7875e0e6204fd2e10c8101a6192843680a719c4a45400ba97e4192004c59b2b12002c4668009013e014c0268069080a31a48eb4069813e002c034965c813f01a400485f9003a002c2fd85ed0b3623341f580950b7e069c0278055078251cc7a0882b09e2066a034c0690012166c9b585f90bf6053a034c00b001208042cd85bf00aa02542fc828318be1a94027801f0bf64dac86586631bbe006c2f688cd07d618e44848068801317ec04080d7001217e400585ed0bf6166ca398f411bc203ec133861128da4aac04a8b3f17462b1c04f81ef06ee3b4411a8ed481f7035c2fc800b28e63d046f086410bf6562409d80fb029f13c42c5413b8bf2002ca398f411bc21904ac480f301f704043f440f38a6a162206bc0090cc6377c00585fb147217e432094730c3601a40f480d701e621fc852833901f60d7c56486cb18e503ee5639221190d03ce06b806903d2002ca3986631bbe17ec2fc85ed08aa0e0a06bc06903fe002ca39859b080a5624331852f10ae121c8bb87491856099a034c00b0c82186ca3986631bbe17ec51c85f90bda025453c8ac7193a01a4297917718660dcc34491f880d314b489d40098bf217ec06b813b0bf2002c2fd85ed0b3623341f586630d4e162400480690662053a034c00b0bda166c0ea85f928e63d0432095891bc204043f4826d0aae098c8a940098bf2002c2c494731e8219042f6859b2b1202542df800900d23784080826d0aae0b24a3686ad13f501a600485f9001617b404a8a790b361624a3984050cc61a9c2fd88cd07d6093c1988b891e8e03cc86090d920ba0aec72940098bf2002c2f6809514f2166c2df80d70b1251cc7a084050bf623341f595890cc613c43aa83bb093a3b1c9bb80691bc204040048909152203ec17d414f8b7a0b4206bc58d001614bc0a780d727de56d42cd85f9001617ec2f688cd07d60c9441f40d78a6a14bc29b86a50bf2002c2fd85ed0b3623341f595890c4e05342c585bd0592035c980856b03720254141946d0fd220ac3d5414f8a5e1a942fc800b0b362334a3a837d029e1904313856b0b15053e1a78320801717ec00582cb0c7e053cb3b81d2829f598c16583a30b36562433185ed0c7e55a40b195210a6a1e842c4826308be155c304400bacc61c142cd800b0bf217b431f956903a6513c0b180950b7e29e41ca83c50a6a1c84135965f0b1a16240a784ab064a142c0c88d7f000227ec07d8a811281058e31f81d311ba4aaa005c01d2cc6166cb3c866302c618fc93c81d304d6002c42b8aa3029d058e2cd85bf11ba49e2005c5ed0bf2006c00e96630b3659e4331800b0782058c31f927903a609ac42b814f01be2264b14824282ab056c197414f8b3610b44d883a311ba16fa0a5d65f1199052633487f50d1d051e06d80bc827f08cc4a0413d9f3a2bec0fc8b1a823b54ec5b681ef17a500fe3b8803e823737b45b181bd0ba9045e9688ef0822b24943cc4109842a0002081c3d914b903ee56e83d9158d03ce7928a5c81cf597c90a88f8813b255472e4085810a039c6584085813a31ac04285f319662d141d88a8281db59ac49140e78bf20212072c6f52c4649ec359833f0c3a1d9c0ce82b903a102762ff8085968a0214658849b196902160428bfd155e32d2042ccb5013a30dc042861b2c4a189c65b4085996a027461b8085196e03946588615196a027461b8085196e03946589203168903960e98241012a07a416c87631352493496b4085810a32c4aca81d2810b2f9c19f94d903460d7c937881d0f220dac4b3808508b625ac14680f5203e47fa04eccb5010a2ea41308cb7012349bc409876510a902161278085168a56143b487870be617e4aac8cb2810b32d49618cb10bda32cc335868f10261d94ac28b4480fb509473a889a80f710348f740498806415201fca0b03de27da01dc537017900de11686831339004eb3395992bb900467a18f5b046e379a004c1b505ca09b49f74001a026000400481a32126046c07b85751dc200dc84693b702e6070c39680112126046c7708037211a00049db8055015a0cd401d80132122))))) (q (q (q (ReplayFast.packedGroup 6 0x8960058591074e05c416d82250ed21e1c2d785a929722c22147d1fb06fd057e9b2815e845f38ac71c840107f6427210cc3e907d600c4117415fa8ea12ba005c5f90d361954008840f02be05c448b800b049e20145b483852b7d057e28c84af0771002e48b800b29722c2a005c01102e2245c8af91c3001630346128c1d18322e040fa82dd0ec6450c1479264801700440b8869b0cce194c48b915f083207d48c882dd106a1d8c926800b19f60d1c19482410c55002e48b915f14f610640fa8171232220d416e876b0f8a0864821840f0022245c34d926511d20ce40af8205175a104c0054219881e004448b915f19b62ee4a748347237608649458533194a1fac56d4419881e00440b8869b122e457c6798cd519fe151420c910122c64a2ca428b348833335467984d10bfe28fa209d28b22c5103e0088171122e0e9ca5c85ff0bf2103c1028413179e2ee45d08b0b03ea134483144138bf20e9c0b88917082652e42fc8205122e05c400883a7081e17fc0f794e5147e418c2688cd4882753945b4440f99e653945e4440b8bfe0f0a001c003042741941198e5a80231a6c32a80110a6a1d0c2ff85f90d690046a5c8743027217e4102869b1fae102c0b88653002218fc2c6858b0c161a9410981bb08be2cea008c01102f1102e2ff936528ea16321c2c6150c3217e45e7417182e2245c2ff85f906f327e452081d514e50dde1548faf06f10cf648b91c3067905c60b88917238605e419ec21500020aa47d7837e82e317e42ff81230d36195448b91c302e21d2c1bb8a1f143228743a6800482e317e48e1817117fe17fc5f5891718022fec3a680850e86102c55441718bf217fc8e183c3143217e42ff8171238628540958385155a1d0c19e8c16870b13341d990e882e31a6c0918655122e457c8e18c11184a17fc2fc8bf918420e140b88c04870b2c7c0fa874b0e9a0e12205d1c30256285a204c12b15590fb666c833f18890f7e3af83e487bb002410243d183de2eda1e2c74301790ef626a8cd8877714fc57442a19796038c78c86be853f0a8414f439f85462a5c494439b94e627847558a1c871b57941a19499046217a21bbc5f9182e0ddc1c243899cee228c0f943858c2a538c2d883b1183217dc5f8437783ea2c62195c50106550dbe268878885d348f416d4279831a0e7a138c35f14b101ce03984b6829300140a482710be628343b88a070b5208142f98279050f4d542c4427987b2163434c905c84e314dc29a852f0762352c5028a0905d21f0c3c38c890be628320a4c14903a314d47d4419d8cc2167c5258920829319846ef8179000a07d42d483c3076204e40a48f611e8a1a64b358f731bd6100c7b841498be600141d88a83079d00160e8819d1486001451f8095033a290c0f4966b02924ac45224149829206741928a4302f228940028a3f0c4e23242f689a927de51b45208339281e000404e866b046a47320a4c1d1033a290c0028a3f070e052452241d182f206740028a3f142a0c842f69151021229020cec279000b07440ce8a030c2e001451281f9243e146499883330a5a275a0e8c19d140616a400b8a452c22290a0cec5a9002e29140ce8a43275205e20cec005144a0cc49988519097e05e2002c3670b52005c522827106be16a400b8a45049e218c42f833f0d660b64b11927b0ece1da43b18241050e067407a8747228622b4520867128961ac430e8dc723fe1ba40e886e1000a01dc11d435f83ea05e21a9c3b111e90d1635681788407016410d81352ad616e4b1f4179828e05e41bb89f70a4a27d42f9834513f107960f28178828f05e40a381e58a5227ba0a3c37713ee05e434e89fb028e1c444fc414783ca27bc4fd81790d3a0ddc4fb891903d2051a0f2c52902f3080c0bc89ef06a627ec26789f082f30ddc4fb835313f605e44fd837703ca27da101c9f106ee27dc30a820313de1f34323420386be0e14330820302460ddc4fb838913f20dbcafd86550cba4cd42ff8315007e0814ac189ec871317cc1c2435f86be0e164fd837713ee185490f81e9017a00fc99a89ef0f9a50aa1a9c37713ee17cc1a989f886bf0ddc4fb835f0be627e2101c377040627da1c1c617243d0dde00485f91c8e27ec1bb89fb11fa254a1bbc66d13e10dbe27284e70fbd0d8e01f921e868b16a428c85290a5a147c4f789cf13e61204272874b2516048c1d383cd13d200fc43a834486bf273c29683538e6e17fc4f640e9834203a21a2c61714fd0cf61d786ce865f0cd432442bb8ca60aea069c0d30f5d0c2619a962e860f1864954413b9a023c5208cc11902750bde28e938885d3147424c42e5841e4592168c55b0d710afe199919e8577193417b40b787a202da15cc3351f010ace9b2802684f317e451f4167967e0acc0f48095147e3c2459f82b303d2025451f8615002e2d0405e8279164249bc408881d102a450c3c894ad251e584c29e82af02ce2cda159cb3f29f628fc16c92b10ec62d04148d24d047d09e659f809b03d20b643b6881d256252543478b41162619ac8e48b3c84e3280c2228a2484cf1e348e54129877204a4042426585520002131c4a70785096e18c830684a745a47144245812a13cc1a9944084870c74084423f8c4e23249f7824125ae13ca101c615235908066d18e67024605646d441ff83d202f20f9cf650d323dfa0f1c1f5056a) (ReplayFast.packedGroup 6 0x409200cc13f0139004e26c8cac80230a9c320400d9a761a9a001c5f30bfe470c0019213001a02ac1b39675010259ac48186fb000a007411590a100220e5c2fc803f20de10ec76e4011a6ca484c03883891e2241ec869903b02fa4652001c5f9001a102c2ff80030d2e470c3308005029a1b4c1f4400d801a0ccc461400d801a0044909966b009a4bfc2fe87fd05ea01ca008c00d0022016c2de85510bfe0f1a008c5ff0006001400686610bf22094259865d0be62482006c019052e02ac0bc801123860d9c009802527ae045c9388429001a17e409a400d9f3e41fc838900f1c6a03bc0cf803d0802003483e4117852e4f5c25986592bb216fc08b813583ea287453589e114c6087453b41179f3e41fc83884bd20ee159483c842f20f900de20a8902804b000c3308037004a12b49be402585ea470c01b811702f200941df95770022006414b80130be617f405581351d5a05649eb83a7222e05ac3ea81630ed21e1c7938a630b6629920b5d19b02c7561470782cb141504d64f089dd13c63ce44e941199d2615141dd40258be6470c01b811705ea004c00c829723de02ac0bc8011238600949eb8005045e134453683d9042a429a08bcfaf228217bc2fb922e806f0bd4009800300320a5c08b80370d2e17cc8e180030022046405581790cc2211411682a9094a033406e834102da4edc9eb891f0aaa373411b8424823319842ef8376806f045c17a801300320a5c05581790022393401b8a97081a4f5c0028e35080641f208bd1c32bb249c445e8162806f000c17a81790d2e393400c80ab0022470c151803703ea17fc08b8a9723de17bc5354117abb249c408c870f0b722aca01bc4d10ae615e400281f50bee17f45398a1d042a42aa009c01902f2004400191c30cc219f4988952b022e0dd42a38013152e0bd4001801926220dd400891c30cfa045c0bc952b0a8e198400982971dca17fc54b9213114612cc32c85bf002e222c0b54013830a175c00940198156470c33081350a621584724801902e2244c2ef8037044e17dc36384a1003a02040a64019815604d4298800322f61584a59931b263e07a4352837d00320ce4637846305b21d8c926832904823fac10285fd0b7a103a0b8c003026a02ac298917b0ac2458c28c86a5238639d40bc8203109e3b9419e92132472020c0b885f70bfa00fc1cd842507062742101c0ab026a14c400194b30ac104d6001866126fa04d20b5c1d513c104d60558135090239242b084832386080c7e7822702d62a5425b4203815604d4240856122f6120c242821929d2080a10cc0110432470c73a817902d62a5c91c84b684330ba49a6416b8022470c73a817905ea05ac54b89130bde17dc31e922f044d080e10292c70b7a12da0b5c40d269904d6001816b0022470c73a8179095e20c4258821b026a2a54101851529d2117c9dd82190582089435a933722a22a5a160c5f705d208ac4628a96843319849be4203896212bc055866122c617fc101416ba02a20c4a7084b0815737e43a191c3015639d42c540ab8be604e42ff81790022470c0b589030e0a0fac10c91ef07d2033c00f80ab0582001449882152a32209a160cad1079e001452783af099a54f20b5c5ff02f200448e1816b24260b04207c14d00090b0690995c5276e08ac07e8a99152d05ae09c85ff02f2470c160918b2cea5714115800512f62a647b7858d1d5a05ac2c542c18bfe00140a6858d01064d94352852f0b160df4160864082d706d40b54377845a03842bf433d82f200441be8a97030a31ba012c17927ae0092174c5f726ad0b9609c82b3a4261e62117cc43000905ee5e591a6802305e42f98010822741d483783f120f500462ff91c3147205ec50c8679042a0cf41748113002224148f789308023470c50c817b0cf2085419e82e9022628e4008822f11460aca089ca1912260dda008c0112386286419e82db0ed21e1c0bd8679042a0ba41d385b314b2454400196752386286451c82e50226378c1fd8f52822704e4256811306ef0d1c52f42e58cc20b947ab433d82f6470c50c82150022276c51c81230256291c19e837707a30fa48f789cc86ef470c50c8a3912f6244c1548a5f068e24b219ed675124a020c48284b301961c5400342e58d2e080a159cf551eae0ff47a84225acea228c25b4011802217cc2ff817b947217e40ea8cd482ef07d41e840118bfe00420b8d21326360a0a008c01102e2004400f808123861704018822b005628e49aa83eb288a47bc81780cf11aa4f2c49885f90df602b410282e51cd505c6001801f0102470c51c866102e242ec1e6814d078605dc34b817a82e3007c0408539029a057e2fc83c28023057c2e08a3907d2004429c85370df60ccc8e193652cea249407682b3010259ac154801d2142085489b8eeb16f5057e2fc85c114720fa400891970299004619990bb200e0f340a683c32ad605da005c283009a1ff2001c2250d36195448b915f238617fc2fc81790016004437d84b3095e4a2c0af8ec3104a086c352856107d20ddc00191731011002e005817903ea17e42ff822502e21a6c32a915f067a1d0ca0a94b9027208147a5433d83ea0cf482b8f6720c64a2c1c2cfab28710cf67b388a327cd002e0bc85f92386287419e800a85bb185ca0d42258bf208942ff8a3f122e47bc00594b914b208141ec803f20b9)) (q (ReplayFast.packedGroup 6 0x18749ad401180ea00449f688130d1e19b4045808d11ae02244c4407580224fb44098074811307d48d740758bda5444442406b827219947324011802201d44294011815e17e400881f903de238a008c0af01b217cc03a8205015e023c044808d110a00447698edb28da3b443038edf0b8e3b642ff940e802301d4102806b0022023c04686d7026a039c825946d208a21340698e2e81cf01d403586d701cd04d62ff80ae81cf1ea4a07813510c503662fc80ae80eb01ac047816900ea036445588b3114e4f7c89a40d980ea05a400880e71336036449d40e7802221740738075015e21e4290808b011e4f0c0de871f0e4a46843c793d109fd01d60b4806b00ea06040c188ab0a3a22820c1c5210a56258a0c0c0af00ea146427285870a7a05a4057808b011e4f6c9f9877f02461f5c3a584710a0621ca03ac0af02d2022c04780750a6a13942c3853d27ba1f6427f887280eb4f3c035884700ea219a073c88f0302060c0b4808b1336023c07391131301039e05781810306039c0b4899b0a421f5c40685f90c2a26ba0c1c00902d20044045808d030624ec4cf832d0ef6466c70788da8307039c0cf818313121484045861512fd067e045808f27be444a0c1c0111271039e0b4806b1156039c045808f2226229a0c0c16900d6022c0478181117e22ac88280e78fb21e040734181802205a4045808f0112060c4d3894d037a060423c8996830703642938169015e0044045808f127644143eb880d0c2a17e44a1416980d6211c0b480af0306067c0f889bb27ea50420f8cd0110f1067e0c1808b0112067c680821d0109067e0b4808b011208744bb418381b2060a0b4c16900d6060c0cf80e7114e1e04544419f811602349e1871f249a0cb20c1c01110b905a6057806b0022022c0448169113a24f49ed877f0e4a239449a9411024614b40c1416981160234196877b233605a4004887882d3220470788df049e02bc2ff814881cf01ac008808b011a0cb444e40af80d622e40088949015e26dc06cd3cf278502be00489c100d622e4045808d0a5a3822035c06b20161d4a035c06b01b2243c05780111292022400489c1084623aa06cc06b132201ac9ed877b0f82493406c89730a52451c41189590c2a17ec4e040d980d602bc0b98c5f0e4102be03589b7015e268c9ef808b25322642057c53300d605cc057890f18be26dc045808d0a4a4f3430a94c5138102be035808b011a46bc0f788ea80d7004403580ae81a703f407340af82d2034c057808b011a0364196833f0ef21e2c1b5884d056a214a06cc08b011a036448a4169815e23dc045808d235e07bc46540d99f1223c2069c0d30c4e54aa069c67d278e034c05780d902d21aec046808b1fe61834045808d0b42169c442894f1fde171c6608fe682d356a433e86610c0e469c0dd885b1dfd0366069867d015e198406c86072a56469c4d28efe81b3034c0b4820d0cfa1984044808d262254ac8f581b306b6381477382ed0c06197a069c0af0cc2034c06c818b015e022c047808d1fe20a943138aca831719f49e341698cc203660c4818b0d4d034e33e8661011e02240468ee90602034c98891a7134a181474c40d38cfa0224047808d1dd20c043308eff054a06cc4d286271be502c629c83cc815f067c05793350772022c0468e08815f022c04785f9133e4f6c3bf93350fae4efc4b740878f02202a035c9a10112023442993db0efa1d5c41e800911010046008806b010e004403580b1015e000c26488530662198442b8847206621ca058c01100d6000c2728866815f000c27280af016200244b740b1811602340fc91ae815f089c42380878666590203ac08b01122392035c06b121e0044044808d27b61df43ab883d015d01ae008862912e601ac3bf93da80d701ac45c808b01121c94472406b80ea0044b0d864d00d60ce429b8333010e0b2c46693f30402048c0698ecd01c502be00489c080eb23ac4878011153e27040f8808b011a46ba035d3db0ef6466c43f890f2b0a23aa008c01110f2022c439886d27be4a62008c20301b2086433080030d321a541b8808b011201d405780b100223ac432c92630a1a01ac305401188860b1c00840b18112023477340af9b3a0a3c057407586e2022c044808d00ea3b9c8e78fec80eb0dc439c807501ba0d3c631844280eb1ce4058807518c6101422140b18116022477f9137091200740b480b11d61086639d800281b303644e0808f011202349ed877d0eae1ec441e890f069625cc1dc93fe81b3086406c88b8843326dc293808b011208bc487824b0d3e203442487270f6625cc0c182191f6d092e30c890e845f089c1a58972844f022c044821da79e2392101c08b011221e410193db0efa1dfc3d8872518f622e429388e5030625cc091883b043219942989177121d08661d3808f060d080e1018089011a4f6c3be8757107a17e444042038cc20dc442382030a6253a442942038a4e022c04487230256219a0cfc5330799063e2428481090605641978032830b061450c86150cde43340c2861524062d3a0c2c61516e206140df8711031d061630a83b92b8e30220b8c35502db0b2c63a416b82b208220b1d1730009056601885a70496047a09fd55b041104d636188ff07fe38fa08fc60d1766184208bc925023e01fa055c79f0009027600d802d2509009686090d906d2) (q (ReplayFast.packedGroup 6 0x559c8d541d385b21dac3f281d315f2327461884d119b9074e33886f52c46186c120917c838f17b40c081e92c6107062fc8165030216ec0f485ed00120b643b1876d249a207411f956f14f2316467e96510ce21bd4120901a833f091c4d441818bf206020b2c5fb2972067c18c81650111067e2fc832082cb067c3458165036702f40f48182834f4cd40a5419f84c2052a0cecc39170e185c0ce8c3b1e662c8a0cec5f3187a067c0048c39126e2c8c0ce8b87034e4ea461f41a78eea0b4445d419d8be6067461e419f8bda30e40d385f3187a059c4098765033e0b620d3c5ed187206142f98c3c833b4b0c0ce419f83ea2c8a0cec5ed187103a62658c0e818b068414580e90e5e03120c9c35701c631d43ac965e83074abc0b34181812a02220a5c14b0bf24c1446482450111052e91880090296218429188c9260a13cca1182a526d2050a0a5d231260a0e8c464859b0b7e052c955955d085905eeb3596750b7d05a6939816782ce05a4004868f0cda49bc66c849b16ad059e0b481670d2505a60b4868f0cd619b4349926f070e071c2fa8cda82d31a4c0b490310d1e199c9e383390cd619b42fd85f516a64814623947303ea484413341698d2649bc3fc41678012132409b82050789011e10280bc8023004402340c38022030a0adc011242d04b600887ac81cf004490c40e5802237a200ac0110029031600880c481b3004437c40d180221f9a063c01123fd021e19a853328f64e9432688410d7901260438328800f16a407382050be655c402486a9000e039cb1592152cbe030433e80c701a20a8407f825281a319f434c82a101fe167a063c6a901820fbc8a5404981ce1aa4ab880490182031c2d482050be6001c1f7914b13e628ac52a82b507b24142063c0e7141101262f9800701ce1aa406085a918a22f040fc820516ba078c15a80491d2d001e0038355011f469c31f815a800f039c04786ff018e0344af08661000e03643d085f30cfa55c4ad485a9040a000c096886901c904b635480c11dca367429d812d09521092003c0d9000e0e02063c0d9019e031c59d80078cfa0ccc77286a90be6023c07395710b52081406083ef2296059c49282f51146001c09641678d52094c060408f8be619f40738f69011e034406382cf02b60364a3a8c290d7616220adc0030d320dfa068c0d1041605ea0aacf470d32280209ac1b3036a4c42081c6990f3d039e35480e70182093c1f7814881cf086408195eb01ce0c6c17685f30d5203041f785a9229604d40fa94730d324d940ce41038cfa08640814135969a2d643a68b5c825b2b54572874d15c1002e492800a81cf19f4073810381ba4f1c1ac8ea881cf457c35485f301820fbc33086271fb651cca9587ef059a4d543f195a904d6039435384a701061e7a072c6a901820fbc2d483c30be6452c3cf8925086d036634c8002811f0c641a8808e81a7139400140c194d2004c06080170bfe0222060c5fb0bf2321a009c68b0026030406985ed190a19ac06c81672a2220443b7826117de08540e982e681b303042f68c850cd61a2c5cd868f1f0a059a069c0130bf6030606980c10135034e0368a628183098410240138026034c00b4013818203640098009044218b4313947319ce0abc5ad8c41239a3f1c60940138182036407281e9012a02f466f85250c5a339c335868f24ea204c40e83050ef21e4499a83352746304c342801281cb0b643b6881d01ca088c34740e585b21db440e8763249a0304309823f1989036662780d3812a07a406982d88183036430a80c12aea17d493a866b18a1036606081850d0a0d5c9e387f1067209043bb94728183088434788130eca0b640f480bd28e655c405f8dde813307d45934013a78e51cc19c82af239a384c3358012811f19f43608311112a0302046c8910132095c827408ba4260cc49b2966b0505022604785fb011602bc537800501b2022451980e7011a29f40b289e502060cc4165827f048203948d741038a4a283c4258a5c81cf001406c80af011228cc046816513ca378416c8763249a16ac072c15b14ce0d2c5288c7d01ad02362e080891466189c1c3808d144103660448a3303d2069c2cd8def0bda17ec0a391bd05ea29e400281ef141e0b2c0c9946d02060bea057c009011f29d430a814703ea0b643b487872a1a29e42fa875d000902360a38321021251b40f0822a811717b453c408981125834046808b14e902360448a67011a29440aa89e5011e07a46f7859b06ce00242f680290bf60b24537832528da59d48de8627000a11ac438408f811258341b3888905b2487c3b18619249a283c2f68159047e29e44218147064a29f433880e500010236044960d06ce023404781e9243e18647fa8a0e811f37bc01493350a4502362cd808914ce0d9c4f2815b011a07a46f78a85000a00242f68ffd064a59d48de8f46811b49ec8d78bbd14f902260468a75011229f404780af02460b6c069c2910ec5023e0448a7d1a0229bc528808f2a662972057cd012449023e4c6808914fa34041dc808d14ea023c50786190d3e1e0411f408f811a04b453a408d811229f46808a6f0a4a022e30a81c1243d02264fd80890c2a29d40048a6f0d520d9c7a08ffd042e2972044c33f19ca283c045852901121994528408b867e1a7c553837313c90226292852d14de317c42b40758a92) (ReplayFast.packedGroup 6 0x17ac0e38d0d11822e9c0e4c4f11a41071e3318205001a198407f951b124a01fc00f83e51a4e597c1d688c0838b00342ef93650cc601a400680050cca347c68d83f1280101a600681c70e0a198c3308665017e08140e283c31a4e230404d8068838f003400286630cca071c1e1949c838f003400286630cca0fe439941a18cc6093c102800d26ca093c0d081c7001a198c330863f0c0219343258d031a1a23040e485eb053a0eb495341c99a3e003438292cd1a3a10bc68c41c7801a00143318665038a34bc1ff8d2a838b003433186610c0219940e28d71038e177c9668d811b5a08cc1f041c7801a001433186651a8d071600680050cc219941fc83ff080607142788db4838b003433086652c9906860d0824f001a1a8433186610cca16341dc8c7d1ae6097c96f88c083430034a8a403d972e4922006c6a10d46199400682b3001a00f40b983ef055e192c3288661038a0c94190836706ea071c6ab8d0d1ad606840f19413041e00e418b82011a65071e00686610cc607fc01e8661038a026c19241c58cc635a405f803e807b1a84351866529261e8a006c03d038e199409c86630c9619443308077001a0c941ba831720d207244c681c51a16345c6848175064e34440e98d0d017e37b20e4c6a10cc2199468280ff25763f046a141c78cc2022403b820f055e059c40c8747047a05e2006c66502721a843518661001a34544c681c5a5fe02f203bc6610642071a01ec66502720fbc35086a30cc202240e4856d05ae080c698800d1a7e03bc01e8077064a1b9c1b383750e5e07140d08d3c84071994009866311ea3534b0880bf1a95072633286610272198c27781df0392350a100c6a10d461994834863283ff02fc46041e18cc619840f08d9683c702240bc929302cd071e35086630d4619843328139038d07864c5818512e1074e33189fc8397230469941c7839200320cdd1fd0fed05b601a8d9682d31a7469240a58d32416a00bc13920b60d4c7a14013802e021c05280bb002606640b68169010a289c5678cb9037a19ac9e48fe482d3066405d80a502da021c00b816903362ab45798ab70dba2a3a0cdc8170256543c679416d810e06fa094c12915d5005e2f6801702d3059c4098765010e053a00bc087014a06fc00b8bff182e10243e54017810e02942fa801701d207fca96414f83fe0b62043c0bb010e004c31393c70d7a06eca1b9472810f004c052814f02d24f1c1ac8fdb0c4e0d5c299855d010e0c24071416980264f1c19c835702ce204c3bc80bb2c661fc20a7c0a5077205a4052819900264f1c1ac83390c4e1af41ab842b0c4e2b2c22f80bb0332158c28587a709b251cc15792a71c26064430a81232a663112074c4db1b1102ce0cd8166814b02cc009814f02ce204c074835717e6004c7b480090a6e0cd415c8ddf1e4602fc0718d0f014a168a0a7cf691a0202ec31393c70d7a433c2ad89d9155503a668080e912ca3e1c3fb40e986ae2fcc0098f69016614dc68080e328e61adc07e86a302d902ce05e83dd00264f1c7ed862705a21af2037c9ad098a072c7954013838e02cc0098d010d0a1a0c35480e9029e136c26780c114b614740e9806f099e2edc60586192b8d074e0e380b3029e133c07480130d0a192c6ef81bf15b208e4605414f838e004c333864b03a6377c0a780bc83a703a40e380b30cce14a41bd93c4838f19f404440e98012004a059c0130012004c680867d0d0a1a0c0598a79195e300c65d8c93169102ce0098d010cce192c0748691102620543b281c719560b640599612838f199c07486911026004c341864b037e071c29b9155002e10ac35581e7175903a6009864b01d206fc29b9155038e4b0c5d341c7802606fc29b864b22aa10ac68086670d520fbc45b80c081d31a140098d010c963df45ff94952b8e02ce0f4842b0076455405e401381d202cc05d80130d0a289c0c2819917fe194c0e340138d0a02cc0c280e90772004c0cc80bb08e61a14a7f8c0b188a078ca964013877203a40598685030a074c33381e10d22204c3b287bf0332004c0f182d880273f4400941e383d202f43428653028a090433386911026192ca3d83351e564a343fb41e18d0a02ecad080bb0c961d943df8497025606646278ab70a6645542ea82d883a7066423a86850176199c329869110261efc3e98495092e074c0f1847503c1078e622853f05fe44d20f0c6850ca6189c305842109f644d42a08c0a83a702ec60b8c57038f05141208f2a816702cc0ccc181029502ce1dc80b30cfa06644608bd1243d066633e86850d062dac60f8a79248a3a1c12140b3833219f45a48b5501d219f43418a790b2202ca0ccc67d0d0629e40cbc6151a4903a633e8c7d0d0a03a40c285fb172d03a633e92350d0a065c074868314f24914084831d038e16b492441978cfa31f40cb85fb19e9065e042867d19a211cc3428c1b0d0629e46498b6482cb171c000408d912202341288eec817702ec0b281d2817702ec1aa887f075902ee05d83ac82db065c4858198817707840f180bb019e05b20f8cfab0135078e1998f2281770b0c0f0868b01750786743804681770ccc05d41d3875a071e0b2814a82330464749827315bd07060ae8640830306040e088c904d251ca0e0c1c10bf205940c081e90bf617b40048029038e29e416c876b0fca074c6198c651042)))) (q (q (ReplayFast.packedGroup 6 0x88c074869109aa330a074c0c50da22b82068cae107de17ec06080b70da2059a062c0d103d20b643b2878b018a0b643b2878b0eda20743b1914302ce02dc0cc8a69223a48ec2b994ac81a302f406882d90eca1e2c062cae7037a1c4c3b38a6906720cec06293c681a302f40e18ae701a2066453440d1837a085c66440c58d0a3052031c063011202f40f480bb256229a205fd3a9160902e66f3803705ea227a05bc1bf03da304a031c00300d213940318005099202dc56a8c9f0bf205041d98cc4816f000c0348063099202dc4ee85f908ee298c0fc8148816f000c03484e51491027e534800700ef17e4531406994c205e42fc85ad14c5018e00184e709d22954530834d2a66292201ec3470ef61e0440a877310724f9405c8cc480430cac7f2400d835e008433186a3001a013410293b103ae4962006c07700421074034800d024600f403186610cca26340ef80210cc2484c5c98324801b00f4010800d0cc61a8c3308d731182484c141406980421a84351866505ca00343518069050600f43318661039501de01e8021001a1a8433186a30cc21994b358925022a0a0c4c680bf039500f633280130c3600f429e809f26b601dc6a6409f813e008435086a30cca59ac08a80bc813f027c03b80bf1a8600f429e86650026186c350935b0b1a294a04fc41d004100f601e80778cca008435086a3056501a69098020807b01dc330866509de02fc04f80770cca004c30d800d00d200f405b8d931abe37146df80f9089a3584042812b115e2bc406291f2816f19942498d5d010900f605f86650026198c3308d43137e00f4a0e8a5280d3199405b8d5d010a03440348d3e81a3106c01040b78042106c6d7409f80ee199400980210d42198c00280e91ab637146df809f1ac236bc042804f12560f241d480311a8602dc0958118813f199407486631b7e358404283b3025101de350858880c7018c03b80210cc2199420e81df1b4101de03b815d1b3501de6cf80052c8a0fc46cc406380421a840d6841d00c6366c2eb828680c700840d6841d000a367c331866507e216646cc406187fa0012010c02100c60034350864f0c8201dc28a80610d7606ec970406180ee003433086a306fa06ac4149653064a01846cf8d8d1b2e00046ac8449046a004203bc00d01a2027c3208063012e119c03b855f0c62038c68081a10cc21994080827709de107a04fc097001a190430d80210356018c35086630d4619843328607013e0ce415681bb0fd20d9455882e106ce3f04090827d1cce209432286610cca221a090c6630cc20eb4044409f813e018c00681ab0c961944351866102420df40dc8317063a078204fc1ab01a20034350864b0ca21a8c1be8761061e05b203bc09700c6003432080210c9a192c0d586510d46199404f93010ac24b8430381b90fd20c5c08f80772982179a04fc00d28e5008603180210a1606d40069473013d00860e081ab004205e20e0c1c100c606d49568063001a19040808c8c8383193430841af801a19020d5c1a101a20fbc031853d001a198c35186650c8217d4981861b2c323ffca36827d003a00c40d78d0d1ae2359c6b794511aca35a4030844b05f20bcc6a28d6b03561e6c92983cb2c7506be33186610cca2304009935b02390686068800d081a10442fa86410cc6198433281e31a52253c2a88021034248d40d6c6a10b1906866d78dbf085e36ea068c0d10342346c00296451a320fc468f40d181a2068600681c081a3001406883ff07ea36ca068c0050cc619941e181ac817f199409c4063801a03446c8806100c6068435086630c96198432781c51b2636842c28dbf1b8a354492b832105f211348348da70d82360c28881af05160af44ba8235017d071635086610cca162427740d1801a071c1f78063034219843328d131a3e348c6838d21038a11342088d1b00ce13bc8348d150ada342492b846f0352345c3da828b01a1071e0d0800d0c821984332815d03920014330866509e2087a0d6cdab1b5a0fe468c40638342003432086630cc2071c0f49479040a3eac2a89303049e078c03181ad03a6189430083ef0402189c0ff42018cc2198c66b8665194e07a40068f8f15ba04ac1cc8d051a7234d41db8f9083ff0034320864d0c96194435186610c9e216415e8d49147609b4303961e83a7198c332801303a6447466c41d38c2a45343128a5a835b19840d0800d0cc619946e08d231b2a36dc6c2823505562d445aa8b430b92380a031c00d0c82198c0e3855103c60814127930300c6348c6ca8d85046a05e2031c063035a13040e941e388ca4cf20e9c00d1b66363c68d8d7d038a11341448235018d071e0d0800d0c82186c33186a30cc219940e3817900421764a368d2904fa074c4608013023a382c2608d8f046e346a0e9cd75098235ba0e3c00d0c82189433081a10cc619940e38b5116aa2d0c00987a51c05071e00686610cc6180403181a10c821a8c010946d1a5209f40e3841703a634346b88d751ace35946b78d6d1b2206b4226879b247e23420e9c66302ed071e006863a838b00346c880f91a25068635084c90b0a198433281de821b10245ff40bfa586031a034c4cf0219008603480211a1a08d46b14021846e0082034c00d1a26359c1198d76801b18fc00686630cc2180403481a1001a198c326864b0cc2199405f8205038a) (q (ReplayFast.packedGroup 6 0x2dcab5410b821616320bdc3b10131003600686d282db00348aa4161801a07720adc00d0d6d053e00683708297003436c4141801a256a095c00d062904a6006916e8243003442b4119801a51ea08ac00d0b95043e0068dde8203003418540f9801a1e8207ac00d088d02d600680b481e3003463840e9801a2fda06cc00d1395035e0068ec68193003477f40c3801a110a060c00d12d102fe006963e816f003493b40b1801a45da057c00d03b502a600686a6812b003432f407dab92452203bd0470c1a043c19282ba80df0c5c9148151090a12d2021c00f0086025454c800f0bda02542cd8043030247b45d7868b00120014275817b064220fa021c00f0d160014021814b0bda166c04a91ed175e01bc48e88032556076495e811e80df16f48f6859b1076047c955804d06421e7a021c181001f00f4002800f0d1601f41e1804309b60ecc0374043801a00f403e8185037e010c6ef80a8808700f403b926f10221dbc4098765008606142b681bf02e60d0c33482d905b607ec9fb91cd0fa23f9203bc07d007a004c02181bf05d61a4c409881d0ef21e443a08c05258653ec5d881e900ed02a60098c052c222de203ec005007a02a403e926f10261fb44089143008609642da40a9807a185401e81851a02001c00283b10a3e190a03ec2eb007a1a4c40a807d013f0324003407d801a003c01e81bf030a0d743458323008614dc2b682eb0d2601f44098765013e244470990dd055e02a415a8ddf142102a67d981730152416492d8e4f07c600e416d40a982e607a44468e4f124a0e94b368a11066a045a04fc00d030a06fc3558ddf170501be191894a808700f4002800f00de3f14acf804280df003401e81bf1bbe0612021c68d0c2a204c3f683b12a9a16da01ec00f145e00340028043007a302c26a838b10261d940378ddf029d01be60584d50716204c3b2813d05b100f604f8005007a010c0378c1709ba04f4a2a406f982e13747d08691266a20743c8881b0fca305c26e88ed1559010e04f81ed00864cd45054043800a4444a96866f0d2220743c888130ef2131201ec005015200f40578bd3077a19bc036952d271e204c408881d008607bc3bc876f0f2201ba057c03d0152282c1a18ce502f100f6054800518422dfc01e827a8153001405481ed155a3084368803d27c902a699a809f801e001473480130152027c127806d103a1e44408876f2286204c3b28a1d10fa25c4517905305b256e4b0282890462030a04fc013015219a403688130eca027c0b9881d0f2220448a18a1d10fa25c45268a0b145e414c16c836b23e64e340d1825d056e0ac422d862102b502a60098a76813f23d416d406da7ca353a01ec4d518150086610811d2929003e1d6806d000a008400780bd03d200f426e8063a92a305a01ec0bd03d202ec036803d2a5a308201ec0a90179003e036800f017629da007c02100da1a2c19094ef266a4f9440891430d1600141e184f521d2003c2034021804200ee006961a80430034198806d0176001431486a710ae00ec00381e9007a19a401091db159d008600683310d4e00ec0f4862900da00140108051a92a2ffa01ecaf5197a008626d80d6801f003419982cb0c4651ec003c0511456008400780030992018c0028a6102f200f4531800703ea4f5c79887e123550086006800f0006018c010800509ca29240bc8a55228e1f1c3b695852c362822043c3e900f60e72031c5ff001d0146007809f00a2018c50481f921da05e2031c021001e02c40078021134229842928a4900a20ed403181f503c901de19a93a280a3298c01ec5f9001f0084044800f14d2021c0d38a63007a003c06080890cd61a3c40987ed191100f6010800f14d202240439335007a036c9618bc0807b00f4010800f14d202240439335034e01dc6278c13177e339c0b387751026207419c87650ef21e4441b403d807a0144010800f14d20224043933501b65604a4a40518042003c5348089010e4cd406081a7007a0c140f3403d8042003c5348089010e01dc3379335091a069c0b98c4f177e525419d9251296207dc8f08fe5020a0142007c08900421aa400780af1e82304c01e8ce722fe2d6a01ec089015e01dc00780210d523d046098c4f068622b4120803d065102be0068089001e00840c28ddf017e4b0c044400f8112059c40e87911022450c409877900ee00840b980af016e2e2c4808be7251e5894a5681a3051a03d422d965101b21ba438b800f02c25a1205bc08902ce02bc01086a91e825844409876500ee2efc6279585018a0b62057c00d015e4cbc01040af830202240b3881d0f22204c3bc8765004202bc94782af2ca209049fc83d4815f0034010808900ee313c5138ddf01e23132048d26f103a1e44408914310261de4b4294a117ce52b4947962503520a4c07a845b0dd101de04480bb012229a2031c61522d5008605b8021015e01dc05b8021015e05e40318a2b13ba17fc2f9814914ca22d42c8867b02fe0a6a068c3b30009031640e879110261de491d928f091e594205bc021001206cc05b406990261d940a7402180d2008204cc5ff000900860318021189a314c0628c4f016e059c409876501320b62062c1990bf629a404a800503d2137488e4021818a338c1118ae101a229a40cc8627016e059c4d4881306721d943bc802081a3031467180d1000a) (ReplayFast.packedGroup 6 0x1a462e893f25624a0c1a48ddd00ea07ac01483ec80d30cfc9f440638042043c01e405f8042093c00789ab18ae528495881cd012101460108047000e003c009803d002a33fc3359511021e147c409881b19ee52c493a87d30fca048c4ba80070a3e004c007801519fe19ac01e84fd000a014429c8cbd09b2017c17b40518026003c4e48007004200f4028810b1979014601e8021066a11d403e4047807a036c01040298a4a134c4549193086210e423680e708f6164c1ed83908043010c0148013001e00840238043002a03f4007805100c60d1c67283ad18b9018e02383d301f901460218029027a4ac2023c0430052004c00a80fd001e2f4c2488bce80871a2c01e80131e8100a6009803d0052004c0b3881300860eb4028876501fa011c08c4051801e3dec0cd404782ce20743c888130eca03f400790af120e0272021c03d0d16004c7a080430d1600543004043807a1a2c0098f4102ce204c3b28e9d0b3a14941bd87f6802700f400a868b0176004c023804300a21a1429c81990c4e0d5c624860115963a2445280c300ed01460218685008e00f40098539002a1a2c00e81330332189c1ab8c490c02229412683a11595010e0098043017600f429c801506da229409191d300a1011e01e9335002500f601e8181008d01460b38ccf0d1d00f60d9803d00a202ec0f68015001e2f8c6058aad183a305ca88881b103a1f943c88434807b01440098047001e340429a8063007a138c05e8f1b02d5018e023813700a3003c0d9805103da302a028c00f036600549028063017a07a403484cf00a101a605e81e9001e54b408694f280c706cc0388047001e18a405e81e900d2134c0314069801e06cc034806c80e306cc038409d85b207ac0484071801e07b45f18aad18421b4400a800f2a223072023c04701fa01c40f785fb0306010a038c009017a07a400a81992ade204c3b282df1a9607a400a81992ade204c3b282df024647b434585fb175e01c4abe940280e317ec002819923da166c08f813b0ac24aac1e0804d0985005600a85ed001e17d401e4015802a0b4c2d0807124d622b2038c5ed002a22b407b8fd90c4a059c40c87470d0e03f4054809d041e0bbc05c82af13fe08f405e80710a6617d42b28005232e1e7a05cc6250c8102767ec86250b4217ac2fa8704802b005434385f50b99005600a85a10d0e025405c863501ee043c7ec80a9017a050404e848a817302e445640f784de0cd405e40b9821e048413780bc802b17b4007812507722e5c07b8015138e02e200ac5a10d0e0254238816710261efc3b288110bda170407e800f025a19a42a28ca3130a125c24a8ddd0daa049c95883ab039e0052096c0130bda003c3df87650b8203f44e28cbd19b2125c24a8ddd0cda049c16c83ab100e07ac00ac597002903de2f681670b421a1c04a8471024a004c1dc800f172e206c3f288130f7e17044568625048202e42bd93cb25be03dc65e8439092903de40d87e50afa15ec07b88110f92450c00786692986475414c88ef0c3e0fb43ee812d098d02e6007801302ce204c3bc87650d1633dc16c96510172315a092c5a10d0e0254238816710261f4c0078aa5000e3cd47ec8275084225d427d4119801e3de207ec68b028d027e41d8006801f003c04f8185021e06fa04fc12501fa059c40a809e81fb003c05e80db866a0462007c513001d031628780068167050c003400f837e003c7ed80da801f03f496180b3001e059c062819c81b7003c0ce87ed0026189c342835702b6036c2408acb0186253c0a2858f0b4e04c41d388b081fb003c0b3819d031e1aac0ac80c58eca16a416c8e0f018a47f407e871101b62f5a0c7cd0102b503f68fe80fd0fed05660ac819c801f06742d4800f030a17d429b818f2b5a1aac5ba956f1022450c2c4853d0d6228420cec5a9102620d40b3800f030a17d429b818f2b5a067426485852a2214f453d8b950d6106760b39606831f004c680923306da23cc22f89b12171056630a85a925861abc0ce80db0e222e42059c185258602cc5c6413b800e2f142a195f6821714e40c6818f02b220c413c40fd8a522ec2071c4e9000502e60f4809b011102662668004806f174c2ee8094805707540024017813213a4002810b006e040c04c80b909d24d3400f803126aa005c01b8f3f0d3217bc2ef82070689005e01b810b0172026427480050206005c015934c802f0a7c05c855b0ab2038c07e803702160264274800509ca040c9a6802f298204ec0c8809909ca02e4274810b006e0014081934d29824d5479f86990bde511c1028016806f02e42ac855b013213a42308037053e59f201bc09909d2249408580b90ab600142728f3f1a021a6492d8037034e020c451808d019a227c0d48def002d06a649290b50321069e04c8699013213a4492810b000a139479f80811146227c00d8d4b0276064205cc09909d213940af85f9013254ac274800509ca3cfc102869902ba1e7c03888a30172216400bc3d7002d042e04c84e909ca057a04cc5ff013217e408540998bfe02642f9914b0345026601b8098827719f409d40998b1a14dc2c58d0101323cfc5e185ff114630d40d440999e7e02642fc8dec8133069c08980988353222c04c4113822606a483683f320e506a61fb83fd20d5069e79f93388347053420f80048343038c43595e282ff))) (q (ReplayFast.packedGroup 6 0xc27385f900e1022e00a800309ce034c0458015022e000c069925b09ce228c4da4117802a000c069895f0d320e02069c01500061a64a5c8119002a000c34c94b901a6045c04f800f12ae17e401f805520c9046699c8014822f005400184e70be621a410d83e90d3202aa086c3e9015503b605f964a81d347bc86b80db21b5015602a87f314e101562a58054815f25b405540999c9e416411b90bc80eb057c00a405b802a17cc1f540558a86295a01ec0150bfe00542fc803c809741dc83f80f920f900f601e851906f60d8a01ec03d002a002c251804b0d4a03b40d1404b8be60f4201ec4a1245e012c104803d1c1a56dc250804b245e00cc1c986a5022e058a01ec0151c1a56dc250804b245e00cc1c98539013214d4352869700ea03b42f98c7702f20154abb803c80ab0054001839e801700542598ec3001617fc00a869b0cfe228c02d400b802a002c259869703020362005c01500d212bc35284b31d86012c02a86530cfe16fc02d915d0015016e0d1821b07d1015603484b31146068c02a812902550156259804b1d86196c035404b802a17fc00a801f00aa12cc02581190be60fa202ac0150be6005402d883100aa06c4027801b0782046c34d80e90079026e892912901ca39e201ec00f095a14e429a8519015e41a404d89e713be301c01e89da815f0054001869b063614e429a808f001e255c25683a7023a0bb4057809b021a279c49789d4823b005434d84ad000614e429a831b001e1a941408241074e0c5c19c94cf013604344f3804913b5046e00a867f0d2e47bc0b1411980b2068a04cc015078e38340a9868101320bc434d41138bf20052086ca8d15d62a0c576409383a20052031c09300c5037630a80dc82171c14062403d808600f207bc95721f903760289486818b004c062408d81ba4712045c0030d32034c909808b1146020c17a895f2cd602041bf80cb019e0e04a3a801d003621a49cf84b5226e35fc009808d153a37b42f2802281c744ac71080f91c3d00ee01d8a8b01ce43d47fb84f921dd02de05b8e5101ce438a05bc00501b6394a010c0211ec102b6ab584ae814b17545b1811d027a046c75f40a3817a394a04dc8771b9a02f444b4099816e220a04bc0990f29018e04b80a68077042c87b402780ae1cd2010cde701ee3d8a004c027021a00ec0318027021a0024010800307ae081447a802107860144052403b81c60082013c33302462e4c42c809b0702009c789803b01461fa48d2403b8666048c5c9803b10b2026c1c08027015a003c8fd83190029026e29b8333032a06d4789860901360b3c01d8b93015a006c058410d81a60052085d0fd09f23fe2062c08f0189040e009808f096100161f8800481fb11a400240f987ee001207bc3f50009039e1fc800481cb0fec00240db87fe0012064c4010009030e1f98004817b100c00240bb87b2001205cc4d1000902c627b91e4815f13dc0b740078a22001a053c515000d027628b80068137154c00340918a66001a047c531000d0226297800680fb19cc33a40758b7a292a031c2190029017e2fc805e80af16a438040299d2e41747a18f9b2012419422b810509820392007c02906ce003c02b835700c6549ca394063801e00542fc82050bfe0014023890d007e018a007c0150bfe003c99a85f907860cd4023801701da452c27681a280c7167c34c825280530054014806304b6015a031c00f00524cd42ff800500c60ec451383cd0a32011c03a918f145101d63e187c70f0e1db416c81f50d9a2cb2031c5f9145d00a62ff80050cfa17e40238017040a015c1ab83130baa018c0c5833906b2189c7ed8c49159624340c9807d18ae0b643b1876b249a1f141948241074205840148947074e1a648bd956d09ae01d203ec0570626018c2fc85d500fa2bf416e82d880fb015c18980630bf2005c03e859d18462e3203ec5ff00ae0d5c18980630c4e2b2c210880f0009018e2fc80470baa31745c8861702f6538a014c9470d32044a007c057001e0d5c3428627070e31245658337015214140a5400f80ae003c054807d18923f6c3139473033e09ac22f9370801f015c03e8fdb0c4e092402b838700fa31249e381bb0c4e3f6c023801722f6158c63a84632ad2018c014800f064a40ac0b2902480c701f462487e300ae3f6c9e381bb002e45ec63a94430ac6118c1c381810bfe00149b2806302aa098c4f58e8b03ea167a03ec68500ad01de8128699207101d61dc8a4d231a296202fc5ff245d015e03a805f002a19f400b805680eb005433e820b00be005c03a808f06aa158c6244071840a001417a807080eb000c34c80470bfe452c00285f9019e578495d8171040a01c601f825280db02bc09f40698bfe0052031c1030299017e00a867d0aba189c7ed8c49278e157c02f81450c16068415285051d12276405880c280bf005433e8c490abe4f1c7ed855d0cb2017c0d080c913b20b3400186991bc9017e00a867d1892157c9e3920f28e603e4a1b40579d523924624405187620012023c5f30029005e00b8014808711ac002403d86de0012007c00f1ff900a60078a788043003c4c64015801e0222009c481000d003e021803d0042003c165814f013607c40b580a700ae0afa007c047000e0144031805f0a86003c79a86690026005407e956f27d249d49ad88131032204414c87650f92) (q (ReplayFast.packedGroup 6 0x9409c8141002e00cc08e8de7023e005c00880f7004a00cc09c8141023a013e069803880673534a8c834302b100b686b800521b100960088141002e00944928eaf114621640c890b1086d009601c8025008e005c0568011028247bc0168e5302d6393a016c017015a00440a080e7006a4362012c011028200e405b813b001a4d3442c4011808e044c01c806901460044027802d00ce00cc05c8025029604f40a683431bf20f841e190d721d244f407c83eb21c500ce0348011007201a402780a3005a019c05c8025022604f40a6817700be0e32016c6fd290247b49dd804d005a00ca033d06301f2018482e91ef20b5017e29e854b0111013e034804e80b700044ae801902a5013e023804f0072017c06280ff2a3603e4030805a80bf044c033805f0021019e37e804d005a082202fc92503621632012c06900be009408381350189017e01c8047004a018407c80a301fe546c02dc07f2302438a012c025026a041a012c069029600940838653026e233402d80ad02a6017c01c402582f2009403380e1019a05e4089806900b6041c09b822b1f4a48bc00e807f014a07f2033c067045a02e609b810680cf05e4012c001042a052c0348107002204dc6088105017619040ae858b028a0092008c0110072019c07c8061020e04dc0a590e300b644f4061406785ea013e02380b88023011c0a5811300d2041c09b80c5218a19040ae8547007243cc22580a300ce0014874915b009e00b48fd8209205243745ef8010818b01a401c80a301fe546c03f90e9003e001446940b9814600e2018c22b045a00c463c40a3818a02e403d80a321e503160628061017a3942062d0e901b63962061c0f921c6119423190eb209a15c402840b981f2039c72c40a5814a394c06490e2814b030c0728e5080bf436407c90dc8097017c02580bd01f2397a02fce61220e0394886404b9cc6039c884402d803a020402380cf00620f9c016811312da068a016c03d0b1a00f40678031008e0f9c065802d003a003c089805f0ad2028403980b10612044c102800f00aa00fc025401581c602f407380148137026c04ac0951ce603e473d4095817a039c893406b8a7e152c028405da0f60394839403785de00da02cc04700d201740bd8059114602940d1405980ba00e4034813f0226016432d817e80b301a401c813f02e205ec02e80ed010e044c007803d094a03640458059012a01ac1698fa705e220b40b6816f02920114062803f00aa02e20b7c06900ba228c0b7817882f7048401c417180720484034805d008e00e46fc817082df2a6c54b82fb02ee05ba0b8c13f114603b40d18139298214dc220858481db46242dc80ec81b316f406c416f81ca38c2052c08729820fa203bc039024241ea001c0030149005603b801480bf017c00a40e381c60052014c029002905ae001831e82cf000c17e416590de00520b1c0031251057e001897082b706dc00a4159800640120aacfb50029054e0018b94806b000c01a414f800627aa0a6c0030ba9052e8af80148293000cb2f4147800648520a2c0032651050e00191c6828313a400a413f8d2e005209dc695002904de3408014826b19fc00a41338006289a098c00306c104be0018a2e825b000c5164129800628d2093c003146104960018a1282431a6400a41078d360052082c00317d103de272801480bb00542ff801503e6017407b8f7701ca0bd46f840f780ba011c8f7405d802a00e40f986991ee203240618df11eee01747aa80f71eba17e42f9808707c208c47a4804d0aa200540f98f71019237c403f80cf01860f947bb40f7802a3dc40f980c926ca37c2077c085150d02fe0018a28815b000c1ae40a1807a004c0568102811302242c24039802a17fc01c90fb017e028487840bf808e02fc4828e56817f011c01c90fb019247bc87340a181ca030c72b967521cd00e600a85f90142439c01c8026814300540af8039802a02fc7b284e5008e04948788039013e02ac07b89251df6409c0be81211fba064409a8254807300540018047024a43c42729027007205cc49480bb132500e600a82f51cae409c05f8f650072139424680a11ff2041c097870326160e3c00780f6814300542728047024a43c48138121017e123425382f51cae02840c480a88143409c0778f6500723bec0be8121032241a47dc8105200204bc38387090a4a1bc437380a1205a56fc4de4121800624a405d89e281ef015407b40bf802a02fc87381210bf2009a090c01502f204844518695093e04942f785df01b244e2092c0150e0a13949aa914b23be43f2090c0bf114602aa05fc9450dee005434a85b9017d042e9a7810a8087010c8da4051802a17e467b805116ce00542fc8cf7150617cc67d4087807a021a08bd6751146027a039c03d00e5022e001831a810b005404580850e9e17fc00a85f9149a22d40a440b9802a012c34c90648117000c5238a270ada06f403480b9027213b479e800f042e3532004cd7b000700540018699002a022c00181170012266208bc08b022e04e40238069023a379c7b280d3023f01ec7b080db1ec90476b3a808301023d847b280cf003e00141f38f628237416c71480db20c104664ab817900aa084a08bc01500d20ccc04580032c8213b2069cde701ce3d8a045c01500061a6406980150006022c25394e881a700542f9808b00f6) (ReplayFast.packedGroup 6 0xd2044c0238379000e044c007800b0012000c4f08a77021e01a40008a6b0772293497a80050a86009c021400b8016003c089800314ed002e0008173010a11fc0058671106a5922004c0030012003c0898a76801305e4089800700060cfc0058053056a282a003c113025e000e00087510266000c338800b000e07d437a400780021d44001800b0ce21aa40778615000e5064002851f001247a2003c0010266002c33886f480071d440cb8001001e2d2a000c00f00d2000404980510006045c009808f001a12bc08580070286012c19f812c800f023c009800d1062040c05994e1030e02a2001c09300aa024c001801512ae40f40039035001a018406d803d044a388a003c093000600544ab903d2cea389400680bd207d000e00181370a72001c0068225095e068c32e808701ea177c06f816700dd001e04980030002014400b8957026e59d40068007010e174499b83930bbe035406f8167002204541088c2701e1005e29c80bf169e0cfc672816d176900564ab8163002a59d40b18957001a00f4003804711c100560018137001a00f41128073000e12bc47083df003619742ef80df02ce23ea000c00d0001004683480b1016a0b549e04001807a089400c8003000200f41128013020612bc091810b00b200542ba809b08be029c00b80a88003007401e8225026e15b40098063020612bc41881230216016400a8575012a01e4046804525720e545c283170002004200ec03d044a0066023856d12ae021c02a809a802f04440c384528017170430d800b003a01a40898017040a24340bc803f003e0064716820f017608ec3a2901114b1007e102800d017a017200ec069001600342e0861b0226005c01f82051c6600744869074803b039c03b400b8c36002a00bc06926ca1902005c06902f2044c00680170c1a183c32c858f0b4a007452c8a83074e03440058a46803b1084338801d003e1464296816d13c1007e03e80a1149a009c04b401d95060e9c0058056802f005c1208113017e09c4b11401782f201a4089801d002e04ba00ec241067e588c473804906be29ac087809311e9006671385c71c59005e0b480dc800300dc000401181ae0002006c1210001001e079806b0135000e0458001801e000c0088007028205940898047002e00340008019004204e41c2810f007e046a006c0070022050402383eb07d21e1400e8101003d00060bc8003000e00440a08047002e04dc012801900020c0c09580aa8003000400c800700220504023801702261ab42a8800c8033001c00180110282059403a4001804a001c00180110282011c00b811302ca00040a3890d00460542000c003000e00940088141008e005c0898165026e043c16283cf00020c0c114812b015d000600380390c7e00440a08047002e000405b83eb0f0a007a000c0030002001c0088141008e005c089816500f6502c00c4025803a000c0038165008e00440a0801700ea02aa00ec00700220504023801d07d5007e001813701be059c00f4007808e001a00fc1150619007600180e102ce056a003c069000e00ac0bc40178006020c04080cd0196007400d822902a204c41864007822601a45398a5914ee29ac05d854502f2001c87a870500f643e4875842f0071001e00884ed000604dc4ab808d26aa004c047811702c201b472993070001000e0348003008e005c0018011132a00e4a128e752bb2011c08980b7008204ec0608001002a001c00f87a91afe098c2c48f6f029d001e01c80b7232e064400387a90075008e49580aa803f00ec04e401787d20fac01780df02ad0016048816c8007011c00b8003024a05e4093802d042a1aa401a85e8800705e40018011031a007c0118005149d008e008818d142d007e0118a5b14320016002801f0049008e00b8023071a0092011c01108e6132408991f11439005e00b8005004600a409681791436007c536402982f200a450d4023800a008c0128178805b04a409392450211009600280250053003c53d810905523ebc7d28035013100960078a228047151405f8a5b02f2286400fc215068600cc000400d8156270c32040038006044c006919702da2434038400d800a004409d80ab001a0fa2002c0030046044c00780110072484c7579183003a007c11580692576033406580cf23f60ae41f3804f027a4174002905a8047044c909804d040a4bfc19a85a28007005c0088025031a011c0148903124a228c9b280831d5e59ac040811701d6033406580cf003600e478285e5001e044c1168d7f034a47ec0008987005a019407e901d00460a541188003049e031a014c047002200940c68029043612ac0864029801e011c0bc802900023dbc01881e9006a02b49278f5f02ea408a018c011004a00a4000801702f2003c023818d0d5a046431f809f021602b402d40298022005c0bc8113001e011c264803105523ebc1168fa501320a14046815f03ea00a2027c001002200b4171897908760552012c069002e0092019c2a91f5e3e9404c402589da004200bc047006600440a08017004a24141f5913d01d2393a012c01101ee00940279519079e00cc0a080fb21b2099410a94a4809f004407b80250272050408e801101ee009409c80331ebe005c0a0913d07d6013a019c01101ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38123 : (runProg 6 (evenMask 217) (s38123,get4 s38123 0) p38123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h29 h30 h38 h64 h76 h80 h84 h90 h93 h102 h104 h107 h116 h117 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38123 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,Z7367,(R u1 Z4 1)⟩,⟨Z909,(R (R Z4771 u12 12) u76 76),Z909,Z909⟩,⟨Z1833,Z5468,Z1833,Z1833⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6753,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4027 u12 12) u76 76),(R Z7568 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1127 u118 118),(R Z4906 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2115 121),Z5680,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),Z6884,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4221,(R Z7763 u28 28),(R (R Z386 u80 80) u104 104)⟩,⟨Z1379,(R Z5063 u84 84),Z1379,Z1379⟩,⟨(R Z2320 u61 61),Z5868,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3390,Z7001,Z3390,Z3390⟩⟩,⟨⟨(R Z676 u30 30),(R Z4595 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5217,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2480 u64 64),(R Z6430 u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3596,(R Z7164 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3868,(R Z7440 u80 80),(R u65 Z25 65)⟩,⟨Z942,(R (R Z4811 u12 12) u76 76),Z942,Z942⟩,⟨Z1871,Z5498,Z1871,Z1871⟩,⟨(R Z2850 u56 56),(R (R Z6788 u80 80) u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z268,Z4083,Z7608,Z268⟩,⟨(R u71 Z1165 71),Z4932,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2167,(R Z5754 u107 107),Z2167,Z2167⟩,⟨(R u126 Z3205 126),Z6901,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z436,(R Z4336 u107 107),(R Z7809 u104 104),Z436⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5115 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2358 62),Z6014,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3452,(R Z7058 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z713 7),Z4630,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z5253,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6554 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3651,Z7216,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3947,(R Z7491 u28 28),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z4844 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u38 Z1945 38),(R Z5617 u107 107),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6815,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4122 u84 84),(R Z7690 u28 28),(R u7 Z315 7)⟩,⟨(R Z1207 u56 56),Z4995,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2207,Z5788,Z2207,Z2207⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6933 u80 80),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z506,Z4446,Z506,Z506⟩,⟨Z1558,(R Z5137 u84 84),Z1558,Z1558⟩,⟨Z2403,(R Z6150 u104 104),Z2403,Z2403⟩,⟨Z3505,Z7084,Z3505,Z3505⟩⟩,⟨⟨(R Z779 u12 12),Z4687,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1758,Z5287,Z1758,Z1758⟩,⟨Z2613,(R Z6678 u104 104),Z2613,Z2613⟩,⟨Z3710,Z7261,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4002 u12 12) u76 76),(R (R Z7526 u28 28) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1097 u30 30),(R (R Z4876 u12 12) u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2019 71),Z5645,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6851 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4166 u84 84),(R Z7740 u28 28),(R u71 Z332 71)⟩,⟨Z1341,Z5029,Z1341,Z1341⟩,⟨(R Z2267 u12 12),Z5818,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3351,(R Z6961 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z621,(R Z4556 u107 107),Z621,Z621⟩,⟨(R Z1603 u93 93),(R Z5171 u84 84),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2448 u107 107),(R Z6338 u80 80),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3550,(R Z7129 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4745 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,Z5435,Z1790,Z1790⟩,⟨Z2651,Z6734,Z2651,Z2651⟩,⟨Z3759,(R (R Z7302 u80 80) u104 104),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R (R Z7401 u28 28) u80 80),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4776 u12 12) u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1844 u52 52),(R Z5474 u107 107),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u117 Z2764 117),(R Z6759 u104 104),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4041 u12 12) u76 76),Z7584,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z4912 u84 84) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z5686,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3069 u107 107),Z6888,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u1 Z396 1),Z4230,Z7778,(R u1 Z396 1)⟩,⟨Z1386,(R Z5067 u84 84),Z1386,Z1386⟩,⟨Z2334,Z5966,Z2334,Z2334⟩,⟨Z3417,(R Z7011 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z686,(R Z4599 u107 107),Z686,Z686⟩,⟨(R u1 Z1672 1),(R Z5238 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6454 u28 28),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3614,Z7174,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R (R Z7449 u28 28) u80 80),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4829 u12 12) u76 76) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1911 117),Z5588,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6796 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨Z294,Z4090,(R Z7623 u104 104),Z294⟩,⟨(R u71 Z1172 71),Z4956,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2175,Z5761,Z2175,Z2175⟩,⟨Z3211,Z6913,Z3211,Z3211⟩⟩,⟨⟨(R u26 Z457 26),Z4346,(R Z7843 u104 104),(R u26 Z457 26)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z5120 u84 84),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6062 u28 28),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3469,(R Z7063 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z720 7),Z4648,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u38 Z1713 38),Z5270,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2560,Z6598,Z2560,Z2560⟩,⟨Z3658,Z7224,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3976 u12 12) u76 76),(R Z7502 u28 28),(R u65 Z62 65)⟩,⟨(R u117 Z1053 117),(R (R Z4860 u12 12) u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1981 7),(R Z5623 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6833,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4138 u84 84),Z7701,(R u71 Z319 71)⟩,⟨Z1222,Z5001,Z1222,Z1222⟩,⟨Z2242,(R Z5794 u107 107),Z2242,Z2242⟩,⟨Z3319,(R Z6938 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z515 u12 12),Z4463,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u29 Z1569 29),(R Z5155 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2409,(R Z6194 u28 28),Z2409,Z2409⟩,⟨Z3517,(R Z7090 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z811,Z4692,Z811,Z811⟩,⟨Z1762,Z5293,Z1762,Z1762⟩,⟨Z2633,Z6713,Z2633,Z2633⟩,⟨Z3716,(R Z7273 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4012 u12 12) u76 76),Z7532,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R (R Z4882 u12 12) u76 76),Z1103,Z1103⟩,⟨Z2035,Z5664,Z2035,Z2035⟩,⟨(R u57 Z3019 57),(R Z6858 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4182 u84 84),(R Z7744 u28 28),(R u7 Z336 7)⟩,⟨(R (R Z1364 u25 25) u28 28),Z5035,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2285,Z5826,Z2285,Z2285⟩,⟨Z3357,Z6976,Z3357,Z3357⟩⟩,⟨⟨(R Z646 u93 93),Z4562,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1614,(R Z5178 u84 84),Z1614,Z1614⟩,⟨(R Z2452 u107 107),(R Z6362 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3568,(R Z7140 u104 104),Z3568,Z3568⟩⟩,⟨⟨Z864,(R (R (R Z4751 u12 12) u76 76) u84 84),Z864,Z864⟩,⟨(R Z1815 u107 107),Z5442,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2659,Z6739,Z2659,Z2659⟩,⟨Z3774,(R Z7322 u28 28),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R Z7412 u80 80),(R u1 Z16 1)⟩,⟨Z922,(R (R Z4783 u12 12) u76 76),Z922,Z922⟩,⟨(R u116 Z1852 116),(R Z5480 u107 107),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6769 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4048 u12 12) u76 76),(R Z7591 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R Z4919 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2145,Z5692,Z2145,Z2145⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6892,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4248,Z7791,(R u65 Z418 65)⟩,⟨Z1390,(R Z5089 u84 84),Z1390,Z1390⟩,⟨(R Z2344 u125 125),Z5982,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3428,(R Z7027 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R Z699 u80 80),(R Z4615 u107 107),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1680,Z5242,Z1680,Z1680⟩,⟨(R u57 Z2509 57),(R Z6514 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,(R Z7183 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R Z7458 u80 80),(R u65 Z33 65)⟩,⟨Z971,(R (R Z4833 u12 12) u76 76),Z971,Z971⟩,⟨(R u38 Z1927 38),Z5592,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u120 Z2860 120),(R Z6801 u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4094,Z7639,(R Z298 u102 102)⟩,⟨Z1184,Z4965,Z1184,Z1184⟩,⟨Z2185,Z5768,Z2185,Z2185⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6922 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z473,Z4422,Z473,Z473⟩,⟨(R u126 Z1541 126),(R Z5126 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),(R Z6110 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3475,(R Z7070 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z742 71),Z4652,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u38 Z1724 38),Z5276,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6626,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3675,Z7245,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3982 u12 12) u76 76),Z7515,(R u65 Z66 65)⟩,⟨Z1077,(R (R Z4866 u12 12) u76 76),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z5627,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),(R Z6840 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4150 u84 84),Z7715,(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),Z5016,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2247,(R Z5800 u107 107),Z2247,Z2247⟩,⟨Z3323,Z6946,Z3323,Z3323⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4476,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1586,(R (R Z5159 u84 84) u107 107),Z1586,Z1586⟩,⟨Z2427,Z6218,Z2427,Z2427⟩,⟨Z3525,Z7099,Z3525,Z3525⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4734 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1767,Z5301,Z1767,Z1767⟩,⟨(R u116 Z2642 116),Z6717,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3733,Z7287,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4018 u12 12) u76 76),Z7543,Z141⟩,⟨Z1108,(R (R Z4888 u12 12) u76 76),Z1108,Z1108⟩,⟨Z2083,Z5670,Z2083,Z2083⟩,⟨(R u57 Z3029 57),Z6865,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4187 u84 84),(R (R Z7749 u28 28) u104 104),(R u7 Z340 7)⟩,⟨Z1370,Z5041,Z1370,Z1370⟩,⟨(R (R Z2292 u76 76) u107 107),Z5837,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3375,Z6988,Z3375,Z3375⟩⟩,⟨⟨(R Z651 u93 93),Z4568,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1633,(R Z5186 u84 84),Z1633,Z1633⟩,⟨Z2459,(R Z6382 u104 104),Z2459,Z2459⟩,⟨Z3574,(R Z7147 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z877,(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),Z877,Z877⟩,⟨Z1819,Z5447,Z1819,Z1819⟩,⟨(R u116 Z2695 116),(R Z6743 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3780,Z7337,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R Z7419 u80 80),(R u65 Z20 65)⟩,⟨Z935,(R (R (R Z4804 u12 12) u76 76) u107 107),Z935,Z935⟩,⟨Z1859,Z5489,Z1859,Z1859⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6780 u80 80),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨Z247,Z4062,(R Z7596 u28 28),Z247⟩,⟨(R u7 Z1149 7),Z4927,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2161 u58 58),Z5700,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u116 Z3117 116),(R Z6896 u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4322,Z7800,(R u65 Z427 65)⟩,⟨Z1427,(R Z5095 u84 84),Z1427,Z1427⟩,⟨Z2348,Z5998,Z2348,Z2348⟩,⟨Z3445,Z7054,Z3445,Z3445⟩⟩,⟨⟨(R Z704 u80 80),(R Z4620 u107 107),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1695 65),(R Z5249 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),(R Z6538 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,Z7204,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R Z7470 u80 80),(R u1 Z37 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z4840 u12 12) u76 76) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u38 Z1936 38),Z5611,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u117 Z2865 117),Z6810,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z309 7),Z4115,(R Z7668 u104 104),(R u7 Z309 7)⟩,⟨Z1199,Z4990,Z1199,Z1199⟩,⟨Z2194,Z5774,Z2194,Z2194⟩,⟨Z3256,Z6926,Z3256,Z3256⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4435 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1553,(R Z5131 u84 84),Z1553,Z1553⟩,⟨(R u126 Z2393 126),Z6126,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3498,(R Z7075 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z749 71),Z4668,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,(R Z5280 u107 107),Z1740,Z1740⟩,⟨(R u116 Z2589 116),Z6650,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3692,(R (R Z7252 u28 28) u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3992 u12 12) u76 76),(R Z7522 u28 28),(R u65 Z70 65)⟩,⟨Z1086,(R (R (R Z4870 u12 12) u76 76) u107 107),Z1086,Z1086⟩,⟨(R u7 Z1996 7),Z5636,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),(R Z6844 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4158 u84 84),(R Z7734 u28 28),(R u71 Z328 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5023 u107 107),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2254,(R Z5806 u107 107),Z2254,Z2254⟩,⟨Z3333,Z6952,Z3333,Z3333⟩⟩,⟨⟨Z599,Z4507,Z599,Z599⟩,⟨Z1598,(R Z5165 u84 84),Z1598,Z1598⟩,⟨Z2435,(R (R Z6310 u28 28) u80 80),Z2435,Z2435⟩,⟨Z3534,(R Z7108 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4741 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,Z5312,Z1773,Z1773⟩,⟨(R u116 Z2646 116),Z6727,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3741,(R (R Z7297 u28 28) u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4023 u12 12) u76 76),Z7554,Z164⟩,⟨Z1116,(R (R Z4896 u12 12) u76 76),Z1116,Z1116⟩,⟨(R u57 Z2095 57),(R Z5674 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),(R Z6875 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4206,(R Z7756 u28 28),(R u7 Z344 7)⟩,⟨Z1375,Z5056,Z1375,Z1375⟩,⟨Z2310,Z5845,Z2310,Z2310⟩,⟨Z3384,(R Z6995 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z656,Z4588,Z656,Z656⟩,⟨(R Z1654 u128 128),Z5212,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2472,(R Z6410 u28 28),Z2472,Z2472⟩,⟨Z3591,Z7154,Z3591,Z3591⟩⟩,⟨⟨(R u26 Z882 26),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1825,Z5453,Z1825,Z1825⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6748,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3818,(R (R Z7357 u28 28) u104 104),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R Z7378 u104 104),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4772 u12 12) u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1836,Z5471,Z1836,Z1836⟩,⟨(R u117 Z2757 117),(R Z6754 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4030 u12 12) u76 76),(R Z7578 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1128 u118 118),(R Z4908 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2117 121),Z5681,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3055 121),Z6885,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z387,Z4226,(R Z7765 u28 28),Z387⟩,⟨Z1381,(R (R Z5064 u84 84) u107 107),Z1381,Z1381⟩,⟨(R Z2321 u61 61),Z5954,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3412,Z7005,Z3412,Z3412⟩⟩,⟨⟨(R Z677 u30 30),(R Z4596 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1659,Z5221,Z1659,Z1659⟩,⟨Z2481,Z6434,Z2481,Z2481⟩,⟨Z3610,(R Z7166 u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,(R (R Z7444 u28 28) u80 80),(R u65 Z26 65)⟩,⟨Z943,(R (R Z4812 u12 12) u76 76),Z943,Z943⟩,⟨(R u38 Z1873 38),Z5501,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2851 u53 53),(R Z6789 u80 80),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z284,Z4084,(R Z7613 u104 104),Z284⟩,⟨(R u71 Z1167 71),Z4935,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2169,(R Z5755 u107 107),Z2169,Z2169⟩,⟨(R u126 Z3206 126),(R Z6907 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z440,Z4338,(R Z7823 u104 104),Z440⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5117 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2360 62),Z6018,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3454,Z7059,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z714 7),Z4643,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z5256,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),(R Z6558 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3652,(R Z7217 u28 28),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3966,Z7494,(R u1 Z43 1)⟩,⟨(R u29 Z1025 29),(R (R Z4847 u12 12) u76 76),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u38 Z1946 38),(R Z5618 u107 107),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u57 Z2939 57),(R Z6819 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4124 u84 84),(R (R Z7692 u28 28) u104 104),(R u7 Z316 7)⟩,⟨Z1210,Z4996,Z1210,Z1210⟩,⟨Z2209,(R Z5789 u107 107),Z2209,Z2209⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6934 u80 80),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z509,Z4447,Z509,Z509⟩,⟨Z1560,(R (R Z5148 u84 84) u107 107),Z1560,Z1560⟩,⟨Z2404,Z6154,Z2404,Z2404⟩,⟨Z3506,(R Z7085 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z780 u12 12),Z4688,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1759 u102 102),Z5290,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2625,(R Z6686 u104 104),Z2625,Z2625⟩,⟨Z3712,Z7262,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4003 u12 12) u76 76),(R Z7527 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z4877 u12 12) u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2021 71),Z5646,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6852,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4167 u84 84),(R Z7741 u28 28),(R u71 Z333 71)⟩,⟨Z1358,Z5030,Z1358,Z1358⟩,⟨Z2279,Z5821,Z2279,Z2279⟩,⟨Z3352,Z6964,Z3352,Z3352⟩⟩,⟨⟨Z626,Z4559,Z626,Z626⟩,⟨Z1604,(R Z5172 u84 84),Z1604,Z1604⟩,⟨(R Z2449 u107 107),Z6350,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3563,(R Z7130 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4746 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,Z5437,Z1791,Z1791⟩,⟨Z2655,Z6735,Z2655,Z2655⟩,⟨Z3760,(R Z7303 u80 80),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3840,(R Z7404 u80 80),(R u1 Z13 1)⟩,⟨(R Z915 u90 90),(R (R Z4778 u12 12) u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1846,(R Z5475 u107 107),Z1846,Z1846⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6760,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4042 u12 12) u76 76),(R Z7588 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z4913 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2131 u107 107),Z5687,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3071,Z6889,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z398 1),Z4232,Z7779,(R u1 Z398 1)⟩,⟨Z1387,(R Z5068 u84 84),Z1387,Z1387⟩,⟨Z2336,(R Z5970 u80 80),Z2336,Z2336⟩,⟨Z3422,Z7012,Z3422,Z3422⟩⟩,⟨⟨Z687,(R Z4600 u107 107),Z687,Z687⟩,⟨(R u1 Z1674 1),Z5239,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6490,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3615,Z7175,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R (R Z7452 u28 28) u80 80),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R (R Z4830 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1914 117),(R Z5589 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6798,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R Z295 u102 102),Z4091,(R Z7624 u104 104),(R Z295 u102 102)⟩,⟨(R u71 Z1174 71),Z4959,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,Z5762,Z2177,Z2177⟩,⟨Z3231,Z6918,Z3231,Z3231⟩⟩,⟨⟨(R u26 Z459 26),Z4348,(R Z7845 u104 104),(R u26 Z459 26)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5121 u84 84),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 Z2367 62),Z6070,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3470,Z7064,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z722 7),Z4649,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u38 Z1717 38),Z5271,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨Z2566,Z6602,Z2566,Z2566⟩,⟨Z3663,Z7231,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z3978 u12 12) u76 76) u84 84),Z7506,(R u65 Z63 65)⟩,⟨(R u117 Z1056 117),(R (R Z4861 u12 12) u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1984 7),(R Z5624 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),(R Z6834 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4139 u84 84),Z7705,(R u71 Z320 71)⟩,⟨(R u120 Z1223 120),Z5013,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2243,(R Z5795 u107 107),Z2243,Z2243⟩,⟨Z3320,(R Z6939 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z518 u12 12),Z4466,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1578,(R Z5156 u84 84),Z1578,Z1578⟩,⟨Z2413,Z6202,Z2413,Z2413⟩,⟨Z3519,Z7091,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),Z4706,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u102 102),Z5296,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2635 u52 52),Z6714,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3722,Z7274,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4014 u12 12) u76 76) u107 107),Z7539,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1104,(R (R Z4883 u12 12) u76 76),Z1104,Z1104⟩,⟨(R u38 Z2041 38),Z5665,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u57 Z3020 57),Z6859,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4183 u84 84),(R Z7745 u28 28),(R u7 Z337 7)⟩,⟨(R (R Z1365 u25 25) u28 28),Z5036,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R Z2289 u107 107),Z5827,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3359,Z6978,Z3359,Z3359⟩⟩,⟨⟨Z647,Z4563,Z647,Z647⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5181 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2453 u107 107),Z6366,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3569,Z7141,Z3569,Z3569⟩⟩,⟨⟨(R u26 Z866 26),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1816 u107 107),Z5444,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2665,Z6740,Z2665,Z2665⟩,⟨Z3775,Z7329,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R (R Z7413 u28 28) u80 80),(R u1 Z17 1)⟩,⟨Z924,(R (R Z4800 u12 12) u76 76),Z924,Z924⟩,⟨Z1853,Z5482,Z1853,Z1853⟩,⟨(R (R u117 Z2771 117) u125 125),Z6772,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4050 u84 84),(R (R Z7592 u28 28) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R Z4920 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z5693,Z2151,Z2151⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6893,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4250,Z7797,(R u65 Z421 65)⟩,⟨Z1391,(R Z5090 u84 84),Z1391,Z1391⟩,⟨(R Z2345 u125 125),Z5986,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3430,Z7037,Z3430,Z3430⟩⟩,⟨⟨(R Z700 u80 80),(R Z4616 u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1689 65),Z5245,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2521 57),Z6518,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3620,(R Z7195 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R Z7461 u80 80),(R u65 Z34 65)⟩,⟨Z973,(R (R Z4836 u12 12) u76 76),Z973,Z973⟩,⟨(R u38 Z1928 38),Z5596,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u117 Z2862 117),Z6802,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z305 7),Z4095,(R Z7643 u28 28),(R u7 Z305 7)⟩,⟨Z1187,Z4979,Z1187,Z1187⟩,⟨Z2186,Z5769,Z2186,Z2186⟩,⟨(R (R Z3235 u61 61) u64 64),Z6923,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z484,Z4423,Z484,Z484⟩,⟨(R u126 Z1542 126),(R Z5128 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2384 126),Z6114,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3489,(R (R Z7072 u28 28) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z745 71),Z4654,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,(R Z5277 u107 107),Z1726,Z1726⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6634 u104 104),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3677,(R Z7248 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3983 u12 12) u76 76),Z7516,(R u65 Z67 65)⟩,⟨Z1079,(R (R Z4867 u12 12) u76 76),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z5630,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),(R Z6841 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4151 u84 84),(R Z7723 u104 104),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),Z5020,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,(R Z5801 u107 107),Z2248,Z2248⟩,⟨Z3326,Z6947,Z3326,Z3326⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4478 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1588,(R (R Z5160 u84 84) u107 107),Z1588,Z1588⟩,⟨Z2429,Z6230,Z2429,Z2429⟩,⟨Z3527,Z7100,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4736 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1768,Z5302,Z1768,Z1768⟩,⟨(R u116 Z2643 116),Z6718,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3735,(R Z7293 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4019 u12 12) u76 76),(R Z7547 u104 104),Z160⟩,⟨Z1110,(R (R Z4889 u12 12) u76 76),Z1110,Z1110⟩,⟨(R u57 Z2086 57),Z5671,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3030 57),Z6866,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4194,(R Z7750 u28 28),(R u7 Z341 7)⟩,⟨Z1372,Z5042,Z1372,Z1372⟩,⟨(R (R Z2293 u76 76) u107 107),Z5838,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3376,(R Z6992 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z652,Z4583,Z652,Z652⟩,⟨Z1634,(R Z5192 u84 84),Z1634,Z1634⟩,⟨Z2461,Z6386,Z2461,Z2461⟩,⟨Z3575,Z7148,Z3575,Z3575⟩⟩,⟨⟨(R u26 Z878 26),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1820,Z5448,Z1820,Z1820⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6744,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3782,Z7342,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R (R Z7424 u28 28) u80 80),(R u65 Z21 65)⟩,⟨Z938,(R (R Z4806 u12 12) u76 76),Z938,Z938⟩,⟨(R u116 Z1860 116),Z5492,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2825,(R Z6782 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u38 Z263 38),Z4064,Z7601,(R u38 Z263 38)⟩,⟨(R u71 Z1158 71),(R Z4928 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2162 u58 58),Z5701,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3120 u128 128),Z6897,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4330,Z7802,(R u65 Z428 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5096 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2351 62),Z6002,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3446,Z7055,Z3446,Z3446⟩⟩,⟨⟨Z705,Z4623,Z705,Z705⟩,⟨(R u65 Z1698 65),Z5250,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6542 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3645,(R Z7205 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3895 u12 12) u76 76),(R (R Z7479 u80 80) u104 104),(R u1 Z38 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4841 u12 12) u76 76),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u38 Z1937 38),Z5612,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u117 Z2866 117),Z6811,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z310 7),Z4116,Z7682,(R u7 Z310 7)⟩,⟨Z1203,Z4992,Z1203,Z1203⟩,⟨Z2196,Z5777,Z2196,Z2196⟩,⟨Z3257,(R Z6927 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4439,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u29 Z1554 29),(R Z5132 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2396 u102 102),(R Z6130 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3500,(R (R Z7077 u80 80) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z751 71),Z4671,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,(R Z5283 u107 107),Z1746,Z1746⟩,⟨(R u116 Z2590 116),Z6658,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3694,(R Z7253 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3998 u12 12) u76 76),(R Z7523 u28 28),(R u65 Z71 65)⟩,⟨Z1088,(R (R (R Z4871 u12 12) u76 76) u107 107),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z5637,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),(R Z6845 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4159 u84 84),(R (R Z7736 u28 28) u104 104),(R u71 Z329 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5024 u107 107),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2256,(R Z5810 u107 107),Z2256,Z2256⟩,⟨Z3337,Z6953,Z3337,Z3337⟩⟩,⟨⟨(R u29 Z609 29),Z4508,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R Z1600 u93 93),(R Z5166 u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2437,(R Z6322 u80 80),Z2437,Z2437⟩,⟨Z3545,(R Z7118 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,Z5431,Z1779,Z1779⟩,⟨(R u116 Z2647 116),Z6731,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3753,(R Z7298 u80 80),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4024 u12 12) u76 76),(R Z7557 u104 104),(R Z166 u12 12)⟩,⟨Z1119,(R (R Z4897 u12 12) u76 76),Z1119,Z1119⟩,⟨(R u57 Z2097 57),(R Z5675 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3034 57),Z6878,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4208,(R (R Z7759 u28 28) u104 104),(R u71 Z361 71)⟩,⟨Z1376,(R Z5058 u84 84),Z1376,Z1376⟩,⟨(R Z2316 u61 61),Z5846,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3385,(R (R Z6996 u28 28) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z657,(R Z4590 u107 107),Z657,Z657⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5213 u107 107),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2475 u64 64),Z6418,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3593,Z7155,Z3593,Z3593⟩⟩,⟨⟨(R u26 Z884 26),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1827,(R Z5464 u107 107),Z1827,Z1827⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6749 u80 80),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3821,(R Z7358 u28 28),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R Z7398 u80 80),(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4774 u12 12) u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1839 u52 52),Z5472,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u117 Z2758 117),Z6756,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4031 u12 12) u76 76),Z7581,(R (R Z193 u76 76) u84 84)⟩,⟨Z1129,(R Z4909 u84 84),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z5682,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3057 121),(R Z6886 u80 80),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4227,Z7769,(R u1 Z389 1)⟩,⟨Z1384,(R Z5065 u84 84),Z1384,Z1384⟩,⟨Z2323,Z5958,Z2323,Z2323⟩,⟨Z3413,Z7006,Z3413,Z3413⟩⟩,⟨⟨Z683,(R Z4597 u107 107),Z683,Z683⟩,⟨(R u1 Z1663 1),Z5235,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6438,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3611,Z7167,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R (R Z7446 u28 28) u80 80),(R u65 Z27 65)⟩,⟨Z958,(R (R Z4826 u12 12) u76 76),Z958,Z958⟩,⟨(R u38 Z1876 38),Z5502,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6790 u80 80),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨Z287,(R Z4086 u107 107),Z7614,Z287⟩,⟨(R u71 Z1169 71),Z4953,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,(R Z5756 u107 107),Z2171,Z2171⟩,⟨(R u126 Z3209 126),Z6910,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u26 Z446 26),Z4340,(R Z7824 u104 104),(R u26 Z446 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5118 u84 84) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6030,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3456,Z7060,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z716 7),Z4644,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,Z5257,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6566 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3654,Z7220,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3974 u12 12) u76 76),Z7495,(R u1 Z44 1)⟩,⟨(R u29 Z1028 29),(R (R Z4848 u12 12) u76 76),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨(R u38 Z1949 38),(R Z5619 u107 107),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u57 Z2940 57),(R Z6829 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4130 u84 84),(R Z7693 u28 28),(R u7 Z317 7)⟩,⟨(R u120 Z1212 120),Z4997,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2210,(R Z5790 u107 107),Z2210,Z2210⟩,⟨Z3317,(R (R Z6936 u28 28) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z512,Z4450,Z512,Z512⟩,⟨(R u29 Z1564 29),(R Z5150 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2407,Z6178,Z2407,Z2407⟩,⟨Z3509,Z7087,Z3509,Z3509⟩⟩,⟨⟨(R Z783 u12 12),Z4689,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1760 u102 102),Z5291,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2629,Z6690,Z2629,Z2629⟩,⟨Z3713,Z7265,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4010 u12 12) u76 76),(R Z7528 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z4878 u12 12) u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2022 71),Z5652,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6853,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z334,(R Z4168 u84 84),(R Z7742 u28 28),Z334⟩,⟨Z1361,Z5031,Z1361,Z1361⟩,⟨Z2280,Z5822,Z2280,Z2280⟩,⟨Z3353,Z6967,Z3353,Z3353⟩⟩,⟨⟨Z629,Z4560,Z629,Z629⟩,⟨(R Z1605 u93 93),(R Z5176 u84 84),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2450 u107 107),Z6354,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3564,(R (R Z7132 u28 28) u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4749 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u107 107),Z5438,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2656,Z6737,Z2656,Z2656⟩,⟨Z3762,(R Z7310 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3841,(R Z7407 u80 80),(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4779 u12 12) u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 Z1847 116),(R Z5476 u107 107),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6761,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4046 u12 12) u76 76),(R Z7589 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z4914 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z5688,Z2136,Z2136⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6890,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4236,(R Z7787 u104 104),(R u1 Z402 1)⟩,⟨Z1388,(R Z5071 u84 84),Z1388,Z1388⟩,⟨Z2339,Z5974,Z2339,Z2339⟩,⟨Z3425,(R Z7017 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z695,(R Z4602 u107 107),Z695,Z695⟩,⟨(R u1 Z1675 1),Z5240,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6494 u28 28),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3616,(R Z7178 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R (R Z7456 u80 80) u104 104),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R (R Z4831 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1919 u102 102),Z5590,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2856 120),Z6799,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z296 u102 102),Z4092,Z7627,(R Z296 u102 102)⟩,⟨(R u71 Z1175 71),Z4960,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2180,Z5763,Z2180,Z2180⟩,⟨(R (R Z3232 u61 61) u64 64),Z6919,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u26 Z460 26),Z4350,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5122 u84 84),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6074,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3471,(R Z7068 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z723 7),Z4650,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u38 Z1718 38),Z5272,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2579,(R Z6610 u104 104),Z2579,Z2579⟩,⟨Z3670,Z7241,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z3979 u12 12) u76 76) u84 84),Z7508,(R u65 Z64 65)⟩,⟨(R Z1070 u93 93),(R (R Z4862 u12 12) u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1986 7),Z5625,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6835,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4142 u84 84),(R Z7713 u104 104),(R u71 Z321 71)⟩,⟨(R u120 Z1224 120),Z5014,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2244,(R Z5796 u107 107),Z2244,Z2244⟩,⟨Z3321,(R (R Z6941 u80 80) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z519,Z4467,Z519,Z519⟩,⟨Z1584,(R (R Z5157 u84 84) u107 107),Z1584,Z1584⟩,⟨Z2423,Z6206,Z2423,Z2423⟩,⟨Z3521,Z7096,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),Z4732,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u102 102),Z5297,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2638 u52 52),Z6715,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3726,Z7275,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4015 u12 12) u76 76) u107 107),(R Z7541 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R (R Z4884 u12 12) u76 76),Z1105,Z1105⟩,⟨(R u38 Z2045 38),Z5666,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u57 Z3021 57),Z6860,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4184 u84 84),(R Z7747 u28 28),(R u7 Z338 7)⟩,⟨Z1368,Z5037,Z1368,Z1368⟩,⟨(R (R Z2290 u76 76) u107 107),Z5830,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3372,(R Z6982 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z649 u93 93),Z4564,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5182 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z6370,Z2454,Z2454⟩,⟨Z3570,Z7145,Z3570,Z3570⟩⟩,⟨⟨(R u26 Z873 26),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1817 u107 107),(R Z5445 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6741,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3776,(R Z7333 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R Z7416 u80 80),(R u1 Z18 1)⟩,⟨Z926,(R (R Z4801 u12 12) u76 76),Z926,Z926⟩,⟨(R u116 Z1854 116),Z5486,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6774 u104 104),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4054,(R Z7593 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),Z4922,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2157 u58 58),Z5696,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u116 Z3105 116),Z6894,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4251,(R Z7798 u104 104),(R u65 Z422 65)⟩,⟨Z1392,(R Z5092 u84 84),Z1392,Z1392⟩,⟨(R Z2346 u125 125),(R Z5990 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3441,(R Z7048 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R Z701 u80 80),(R Z4618 u107 107),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1692 65),Z5246,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2522 57),Z6522,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3627,(R (R Z7197 u80 80) u104 104),Z3627,Z3627⟩⟩⟩,⟨⟨⟨Z35,Z3882,(R Z7465 u80 80),Z35⟩,⟨Z976,(R (R Z4837 u12 12) u76 76),Z976,Z976⟩,⟨(R u38 Z1930 38),Z5597,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u117 Z2863 117),Z6803,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z306 7),Z4096,(R Z7648 u28 28),(R u7 Z306 7)⟩,⟨Z1193,Z4981,Z1193,Z1193⟩,⟨Z2187,Z5772,Z2187,Z2187⟩,⟨Z3254,Z6924,Z3254,Z3254⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4431,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),(R (R Z5129 u84 84) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2386 126),Z6118,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3491,(R Z7073 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z746 71),Z4666,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u38 Z1729 38),(R Z5278 u107 107),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2585 u58 58),Z6638,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3689,(R Z7249 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3984 u12 12) u76 76),(R Z7517 u104 104),(R u65 Z68 65)⟩,⟨Z1080,(R (R (R Z4868 u12 12) u76 76) u107 107),Z1080,Z1080⟩,⟨(R u7 Z1993 7),Z5631,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),(R Z6842 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4154 u84 84) u107 107),Z7727,(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),(R Z5021 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,(R Z5802 u107 107),Z2250,Z2250⟩,⟨Z3327,Z6948,Z3327,Z3327⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4486,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1589,(R (R Z5163 u84 84) u107 107),Z1589,Z1589⟩,⟨Z2430,(R Z6254 u28 28),Z2430,Z2430⟩,⟨Z3528,(R Z7102 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4738 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,Z5305,Z1770,Z1770⟩,⟨(R u116 Z2644 116),Z6720,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3737,(R Z7294 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4020 u12 12) u76 76),Z7548,(R Z162 u12 12)⟩,⟨Z1113,(R (R Z4892 u12 12) u76 76),Z1113,Z1113⟩,⟨(R u57 Z2089 57),(R Z5672 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3031 57),(R Z6869 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4196,(R Z7751 u28 28),(R u7 Z342 7)⟩,⟨Z1373,Z5046,Z1373,Z1373⟩,⟨(R Z2294 u76 76),Z5841,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3378,(R Z6993 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z653,Z4584,Z653,Z653⟩,⟨Z1637,Z5209,Z1637,Z1637⟩,⟨Z2463,Z6390,Z2463,Z2463⟩,⟨Z3579,Z7149,Z3579,Z3579⟩⟩,⟨⟨(R u26 Z879 26),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1822,Z5449,Z1822,Z1822⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6745,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3783,(R Z7343 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R (R Z7434 u28 28) u80 80),(R u65 Z22 65)⟩,⟨Z940,(R (R Z4807 u12 12) u76 76),Z940,Z940⟩,⟨(R u116 Z1864 116),Z5494,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2842,(R (R Z6783 u28 28) u80 80),Z2842,Z2842⟩⟩,⟨⟨(R u38 Z266 38),Z4071,Z7605,(R u38 Z266 38)⟩,⟨(R u71 Z1161 71),Z4930,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,Z5707,Z2164,Z2164⟩,⟨(R u62 Z3191 62),Z6898,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4332,Z7804,(R u65 Z430 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5097 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2354 62),Z6006,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3449,Z7056,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z707 7),Z4624,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),Z5251,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),(R Z6546 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,(R Z7210 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3903 u84 84),(R (R Z7480 u80 80) u104 104),(R u1 Z39 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z4842 u12 12) u76 76),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u38 Z1939 38),Z5615,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2869,(R Z6813 u104 104),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z312 7),Z4118,(R Z7688 u28 28),(R u7 Z312 7)⟩,⟨(R Z1205 u56 56),(R Z4993 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2198,Z5778,Z2198,Z2198⟩,⟨(R (R Z3258 u125 125) u128 128),Z6928,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),Z4443,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u29 Z1555 29),(R Z5133 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2401,Z6134,Z2401,Z2401⟩,⟨Z3501,(R Z7078 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z774,Z4672,Z774,Z774⟩,⟨Z1752,(R Z5284 u107 107),Z1752,Z1752⟩,⟨(R u116 Z2602 116),Z6670,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3696,(R Z7254 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3999 u12 12) u76 76),(R Z7524 u28 28),Z87⟩,⟨Z1089,(R (R (R Z4874 u12 12) u76 76) u107 107),Z1089,Z1089⟩,⟨(R u71 Z2016 71),Z5638,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),(R Z6847 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4162 u84 84),(R Z7737 u28 28),(R u71 Z330 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5027 u107 107),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2259,(R Z5816 u107 107),Z2259,Z2259⟩,⟨Z3339,Z6955,Z3339,Z3339⟩⟩,⟨⟨(R u29 Z615 29),Z4510,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R Z1601 u93 93),(R Z5167 u84 84),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2441,(R (R Z6330 u80 80) u104 104),Z2441,Z2441⟩,⟨Z3546,(R Z7123 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4743 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z5433,Z1787,Z1787⟩,⟨(R u116 Z2648 116),Z6732,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3756,(R Z7299 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4025 u12 12) u76 76),(R Z7558 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1124 u118 118),(R (R Z4903 u12 12) u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2099 57),(R Z5678 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3045 121),Z6880,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4214,(R (R Z7760 u28 28) u104 104),(R u71 Z363 71)⟩,⟨Z1377,(R Z5060 u84 84),Z1377,Z1377⟩,⟨(R Z2318 u61 61),Z5852,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3386,(R Z6997 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z663,(R Z4592 u107 107),Z663,Z663⟩,⟨(R (R Z1656 u80 80) u128 128),Z5215,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2477 u64 64),Z6422,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3594,(R Z7158 u104 104),Z3594,Z3594⟩⟩,⟨⟨Z887,(R (R (R Z4767 u12 12) u76 76) u84 84),Z887,Z887⟩,⟨Z1829,Z5466,Z1829,Z1829⟩,⟨(R u116 Z2706 116),Z6750,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3823,(R Z7359 u28 28),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R Z7400 u80 80),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),(R (R (R Z4775 u12 12) u76 76) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1842 u52 52),(R Z5473 u107 107),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u117 Z2761 117),Z6757,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z194,(R (R Z4032 u12 12) u76 76),(R Z7583 u104 104),Z194⟩,⟨(R u7 Z1132 7),(R Z4911 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z5685,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z6887,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4229,(R Z7777 u104 104),(R u1 Z392 1)⟩,⟨Z1385,(R Z5066 u84 84),Z1385,Z1385⟩,⟨Z2332,Z5962,Z2332,Z2332⟩,⟨Z3415,Z7009,Z3415,Z3415⟩⟩,⟨⟨Z684,(R Z4598 u107 107),Z684,Z684⟩,⟨(R u1 Z1666 1),Z5237,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6446,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3613,(R Z7173 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R (R (R Z7448 u28 28) u80 80) u104 104),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R (R Z4828 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1897 u53 53),Z5508,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6793,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨Z290,(R Z4087 u107 107),Z7615,Z290⟩,⟨(R u71 Z1171 71),Z4954,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2173,(R Z5759 u107 107),Z2173,Z2173⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z6912 u104 104),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u26 Z450 26),Z4344,Z7827,(R u26 Z450 26)⟩,⟨(R u29 Z1461 29),(R Z5119 u84 84),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u62 Z2364 62),Z6046,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3458,Z7061,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z719 7),Z4647,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z5268 u107 107),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6586,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3656,(R Z7222 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3975 u12 12) u76 76),Z7497,(R u1 Z45 1)⟩,⟨(R Z1046 u53 53),(R (R (R Z4859 u12 12) u76 76) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1977,(R Z5620 u107 107),Z1977,Z1977⟩,⟨(R u57 Z2945 57),Z6832,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4131 u84 84),(R Z7694 u28 28),(R u71 Z318 71)⟩,⟨(R u120 Z1217 120),Z5000,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2212,(R Z5791 u107 107),Z2212,Z2212⟩,⟨Z3318,(R Z6937 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z514 u12 12),Z4462,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u29 Z1566 29),(R Z5151 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2408,Z6182,Z2408,Z2408⟩,⟨Z3512,Z7088,Z3512,Z3512⟩⟩,⟨⟨(R Z784 u12 12),Z4690,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1761 u102 102),Z5292,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2632,Z6706,Z2632,Z2632⟩,⟨Z3715,(R Z7267 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4011 u12 12) u76 76),(R Z7530 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1102 u30 30),(R (R Z4881 u12 12) u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5663 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,Z6856,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z335 7),(R Z4172 u84 84),(R (R Z7743 u28 28) u104 104),(R u7 Z335 7)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5034,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2282,Z5823,Z2282,Z2282⟩,⟨Z3355,(R Z6972 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z632,Z4561,Z632,Z632⟩,⟨Z1606,(R Z5177 u84 84),Z1606,Z1606⟩,⟨Z2451,Z6358,Z2451,Z2451⟩,⟨Z3566,(R Z7133 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z859,(R (R Z4750 u12 12) u76 76),Z859,Z859⟩,⟨Z1814,Z5441,Z1814,Z1814⟩,⟨Z2658,(R Z6738 u28 28),Z2658,Z2658⟩,⟨Z3763,Z7320,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R Z7408 u80 80),(R u1 Z15 1)⟩,⟨Z917,(R (R Z4782 u12 12) u76 76),Z917,Z917⟩,⟨Z1848,(R Z5479 u107 107),Z1848,Z1848⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6764 u80 80),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4047 u12 12) u76 76),(R Z7590 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z4915 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2140,Z5691,Z2140,Z2140⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6891 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4247,(R Z7788 u104 104),(R u65 Z415 65)⟩,⟨Z1389,(R Z5072 u84 84),Z1389,Z1389⟩,⟨(R Z2342 u125 125),Z5978,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3427,Z7018,Z3427,Z3427⟩⟩,⟨⟨Z696,(R Z4614 u107 107),Z696,Z696⟩,⟨(R u1 Z1678 1),Z5241,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2507,Z6506,Z2507,Z2507⟩,⟨Z3618,Z7181,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R Z7457 u80 80),(R u65 Z32 65)⟩,⟨Z969,(R (R Z4832 u12 12) u76 76),Z969,Z969⟩,⟨(R u38 Z1925 38),Z5591,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u120 Z2859 120),Z6800,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z297 u102 102),Z4093,(R Z7633 u28 28),(R Z297 u102 102)⟩,⟨Z1182,Z4961,Z1182,Z1182⟩,⟨Z2183,Z5766,Z2183,Z2183⟩,⟨(R (R Z3233 u61 61) u64 64),Z6920,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4364,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z5125 u84 84),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u126 Z2377 126),(R Z6082 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,(R Z7069 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z725 7),Z4651,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u38 Z1723 38),Z5275,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6614,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3672,(R Z7243 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7512 u28 28),(R u65 Z65 65)⟩,⟨Z1076,(R (R Z4863 u12 12) u76 76),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z5626,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),(R Z6839 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4143 u84 84),Z7714,(R u71 Z322 71)⟩,⟨(R u120 Z1228 120),Z5015,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2245,(R Z5797 u107 107),Z2245,Z2245⟩,⟨Z3322,(R Z6942 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R Z540 u76 76),Z4474,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1585,(R (R Z5158 u84 84) u107 107),Z1585,Z1585⟩,⟨Z2425,(R Z6214 u104 104),Z2425,Z2425⟩,⟨Z3524,(R Z7097 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1765,Z5298,Z1765,Z1765⟩,⟨(R u116 Z2640 116),(R Z6716 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3729,(R Z7283 u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4016 u12 12) u76 76) u107 107),Z7542,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1107,(R (R Z4887 u12 12) u76 76),Z1107,Z1107⟩,⟨(R Z2055 u56 56),Z5667,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3022 57),(R Z6864 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4186 u84 84),(R Z7748 u28 28),(R u7 Z339 7)⟩,⟨Z1369,Z5040,Z1369,Z1369⟩,⟨(R (R Z2291 u76 76) u107 107),Z5831,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3373,Z6985,Z3373,Z3373⟩⟩,⟨⟨(R Z650 u93 93),Z4567,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5185 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2458,Z6374,Z2458,Z2458⟩,⟨Z3572,Z7146,Z3572,Z3572⟩⟩,⟨⟨(R u26 Z875 26),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1818,Z5446,Z1818,Z1818⟩,⟨(R u116 Z2694 116),Z6742,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3778,Z7336,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R (R Z7418 u80 80) u104 104),(R u65 Z19 65)⟩,⟨Z928,(R (R Z4803 u12 12) u76 76),Z928,Z928⟩,⟨(R u116 Z1858 116),Z5488,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u62 Z2790 62),(R Z6779 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4055,(R Z7594 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z4925,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2159 u58 58),Z5697,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u116 Z3106 116),Z6895,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4318,Z7799,(R u65 Z424 65)⟩,⟨Z1393,(R (R Z5093 u84 84) u107 107),Z1393,Z1393⟩,⟨(R Z2347 u125 125),Z5994,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3443,Z7050,Z3443,Z3443⟩⟩,⟨⟨(R Z702 u80 80),(R Z4619 u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1694 65),Z5248,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2530 u53 53),(R Z6534 u28 28),(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3642,Z7202,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R (R Z7469 u80 80) u104 104),(R u1 Z36 1)⟩,⟨Z982,(R (R Z4839 u12 12) u76 76),Z982,Z982⟩,⟨(R u38 Z1931 38),Z5610,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u117 Z2864 117),(R Z6808 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z308 7),Z4100,Z7656,(R u7 Z308 7)⟩,⟨Z1196,Z4985,Z1196,Z1196⟩,⟨Z2188,Z5773,Z2188,Z2188⟩,⟨Z3255,Z6925,Z3255,Z3255⟩⟩,⟨⟨(R Z488 u76 76),Z4432,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5130 u84 84),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u126 Z2390 126),Z6122,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3495,(R Z7074 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z748 71),Z4667,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1732,(R Z5279 u107 107),Z1732,Z1732⟩,⟨(R (R Z2586 u52 52) u58 58),Z6642,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3691,(R Z7250 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3990 u12 12) u76 76),Z7518,(R u65 Z69 65)⟩,⟨Z1082,(R (R (R Z4869 u12 12) u76 76) u107 107),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z5632,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4155 u84 84) u107 107),(R Z7733 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5022 u107 107),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2253,(R Z5805 u107 107),Z2253,Z2253⟩,⟨Z3328,(R Z6949 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z545 u107 107),Z4506,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1597,(R (R Z5164 u84 84) u107 107),Z1597,Z1597⟩,⟨Z2431,(R Z6294 u80 80),Z2431,Z2431⟩,⟨Z3531,Z7103,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4739 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,Z5306,Z1771,Z1771⟩,⟨(R u116 Z2645 116),(R Z6721 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3739,(R Z7295 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4022 u12 12) u76 76),Z7549,(R Z163 u12 12)⟩,⟨Z1114,(R (R Z4893 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u57 Z2091 57),(R Z5673 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3032 57),(R Z6874 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4203,(R (R Z7754 u28 28) u104 104),(R u7 Z343 7)⟩,⟨Z1374,Z5050,Z1374,Z1374⟩,⟨Z2295,Z5842,Z2295,Z2295⟩,⟨Z3382,(R Z6994 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z654,Z4587,Z654,Z654⟩,⟨Z1643,Z5210,Z1643,Z1643⟩,⟨Z2469,Z6406,Z2469,Z2469⟩,⟨Z3589,(R Z7153 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u26 Z881 26),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1823,Z5452,Z1823,Z1823⟩,⟨(R u116 Z2700 116),Z6747,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3789,(R Z7355 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R Z7437 u80 80),(R u65 Z23 65)⟩,⟨Z941,(R (R Z4808 u12 12) u76 76),Z941,Z941⟩,⟨(R Z1866 u104 104),Z5497,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6786 u80 80),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u38 Z267 38),Z4081,(R Z7607 u104 104),(R u38 Z267 38)⟩,⟨(R u71 Z1163 71),Z4931,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2166,(R Z5753 u107 107),Z2166,Z2166⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6900,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4334 u107 107),(R Z7808 u104 104),(R u65 Z431 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5101 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6010 u104 104),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3451,Z7057,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z710 7),Z4627,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z5252,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),(R (R Z6550 u28 28) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,Z7212,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3939 u107 107),(R Z7483 u80 80),(R u1 Z40 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4843 u12 12) u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u38 Z1940 38),Z5616,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6814,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4119,(R Z7689 u28 28),(R u7 Z314 7)⟩,⟨(R Z1206 u56 56),Z4994,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2204,Z5782,Z2204,Z2204⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6932 u80 80),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4445,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u29 Z1557 29),(R Z5136 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2402,Z6138,Z2402,Z2402⟩,⟨Z3503,Z7082,Z3503,Z3503⟩⟩,⟨⟨Z778,Z4686,Z778,Z778⟩,⟨Z1753,Z5286,Z1753,Z1753⟩,⟨(R Z2611 u118 118),(R Z6674 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3708,Z7258,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4001 u12 12) u76 76),(R Z7525 u28 28),Z88⟩,⟨Z1095,(R (R (R Z4875 u12 12) u76 76) u107 107),Z1095,Z1095⟩,⟨(R u71 Z2018 71),Z5642,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6849,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4163 u84 84),(R Z7738 u28 28),(R u71 Z331 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5028 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2264 u12 12),Z5817,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3341,Z6958,Z3341,Z3341⟩⟩,⟨⟨(R u29 Z618 29),(R Z4554 u107 107),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R Z1602 u93 93),(R Z5170 u84 84),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2443,(R Z6334 u80 80),Z2443,Z2443⟩,⟨Z3547,(R Z7128 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4744 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R Z5434 u107 107),Z1788,Z1788⟩,⟨(R u116 Z2649 116),(R Z6733 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3757,(R Z7300 u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4026 u12 12) u76 76),Z7561,(R Z190 u84 84)⟩,⟨(R Z1126 u118 118),(R Z4904 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2100 57),(R Z5679 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3046 121),Z6882,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4216,(R (R Z7762 u28 28) u104 104),(R u71 Z366 71)⟩,⟨Z1378,(R Z5061 u84 84),Z1378,Z1378⟩,⟨(R Z2319 u61 61),Z5856,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3388,(R Z6998 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z667,(R Z4594 u107 107),Z667,Z667⟩,⟨(R (R Z1657 u80 80) u128 128),Z5216,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2479 u64 64),Z6426,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3595,(R Z7163 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z897,(R (R Z4769 u12 12) u76 76),Z897,Z897⟩,⟨Z1831,Z5467,Z1831,Z1831⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6751,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3824,Z7366,Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38123 ok38123)
