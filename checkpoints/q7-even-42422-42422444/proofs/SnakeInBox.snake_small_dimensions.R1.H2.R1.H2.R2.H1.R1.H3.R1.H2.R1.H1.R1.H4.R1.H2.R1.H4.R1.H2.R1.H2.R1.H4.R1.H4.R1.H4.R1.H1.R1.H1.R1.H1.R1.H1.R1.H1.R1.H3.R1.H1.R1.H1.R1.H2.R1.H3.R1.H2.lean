import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s28669 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154631229516) (lf 90117) (lf 90117)) (node (lf 3288637449) (lf 109963645616186) (lf 3288637449) (lf 3288637449)) (node (lf 14027448523) (lf 6493992579054663139336) (lf 14027448523) (lf 14027448523)) (node (lf 141303956185273) (lf 7674611236765148987428) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 80999653353768227677749252) (lf 837755301054070812) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 9150611991234194735176) (lf 12819243183) (lf 12819243183)) (node (lf 14967005339) (lf 828747003226963980) (lf 14967005339) (lf 14967005339)) (node (lf 3227927) (lf 1071950177185234986) (lf 3227927) (lf 3227927))) (node (node (lf 12013756563) (lf 900814491930394668) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 1103464381204840456) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304034852) (lf 747678907909849108) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3195211) (lf 1044949469739286608) (lf 3195211) (lf 3195211))) (node (node (lf 2214846487) (lf 15435874356) (lf 2214846487) (lf 2214846487)) (node (lf 8412670170696942895236) (lf 1103512762401538096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693613) (lf 1071939182068957206) (lf 7315693613) (lf 7315693613)) (lf 3219847))) (node (node (node (lf 1204363) (lf 15033171979) (lf 1204363) (lf 1204363)) (node (lf 783720904639398026) (lf 1008908579568877626) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912791167120) (lf 8560054936911655288840) (lf 114912791167120) (lf 114912791167120)) (node (lf 2105533) (lf 7674701308757696561188) (lf 2105533) (lf 2105533))) (node (node (lf 647199) (lf 85770363306012) (lf 647199) (lf 647199)) (node (lf 97318457409680) (lf 123153758814284) (lf 97318457409680) (lf 97318457409680)) (node (lf 1843421) (lf 6494001588452941152268) (lf 1843421) (lf 1843421)) (node (lf 3293473) (lf 8191291214212866113584) (lf 3293473) (lf 3293473))) (node (node (lf 3691241495) (lf 1026915280154820652) (lf 3691241495) (lf 3691241495)) (node (lf 105565935485086) (lf 1103478675124649996) (lf 105565935485086) (lf 105565935485086)) (node (lf 7449927779) (lf 7674755343157132083220) (lf 7449927779) (lf 7449927779)) (lf 3490133)) (node (node (lf 53328528777233) (lf 900825483422728246) (lf 53328528777233) (lf 53328528777233)) (node (lf 7047028745) (lf 1103509466014089296) (lf 7047028745) (lf 7047028745)) (node (lf 958563) (lf 792718202718519322) (lf 958563) (lf 958563)) (lf 85770967105564))) (node (node (node (lf 4630683653) (lf 1106046) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 105560230428736) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 8560145008904202862600) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303889002688) (lf 792724799788285990) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1695919) (lf 85770363551772) (lf 1695919) (lf 1695919)) (node (lf 1387172460461588500) (lf 1026937270387376212) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332690018337) (lf 882806691430170636) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424565) (lf 1071964475802632260) (lf 3424565) (lf 3424565))) (node (node (lf 102815008792731) (lf 12482723892) (lf 102815008792731) (lf 102815008792731)) (node (lf 1153027620231119024) (lf 16443179040) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1908841) (lf 1044917583901622294) (lf 1908841) (lf 1908841)) (lf 3375461)) (node (node (lf 12013854883) (lf 126450682921014) (lf 12013854883) (lf 12013854883)) (node (lf 127557309112516) (lf 5682272789415183171592) (lf 127557309112516) (lf 127557309112516)) (node (lf 2023651) (lf 792724797103849504) (lf 2023651) (lf 2023651)) (lf 94566456066059))) (node (node (node (lf 4899020805) (lf 1008892084880834588) (lf 4899020805) (lf 4899020805)) (node (lf 8707709976289488486540) (lf 136352327729216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 679959) (lf 6124985642184786214924) (lf 679959) (lf 679959)) (node (lf 3326217) (lf 8560226090190170095654) (lf 3326217) (lf 3326217))) (node (node (lf 11879456905) (lf 94563100704812) (lf 11879456905) (lf 11879456905)) (node (lf 105015911276715) (lf 123153758896224) (lf 105015911276715) (lf 105015911276715)) (node (lf 6913040483) (lf 6125012668180596998164) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 909831584239665214) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875818004) (lf 8456339508) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 55531042054213) (lf 101166210785318) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355080093924) (lf 999900282413105174) (lf 136355080093924) (lf 136355080093924)) (lf 3482023)) (node (node (lf 1026915284114751620) (lf 1117019159478976566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928820162573) (lf 7010456377123196321800) (lf 59928820162573) (lf 59928820162573)) (node (lf 8523817079) (lf 999903577189629984) (lf 8523817079) (lf 8523817079)) (lf 9329000502)))) (node (node (node (node (lf 155659) (lf 622603) (lf 155659) (lf 155659)) (node (lf 1333122667527847972) (lf 1026922976333365306) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 16040714443) (lf 738665111585325064) (lf 16040714443) (lf 16040714443)) (node (lf 1121531563521933496) (lf 7010555471708161441828) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 95118293082253) (lf 8265006121918684200988) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 136352864600136) (lf 16040452267) (lf 16040452267)) (node (lf 122060556353690) (lf 8781343810401557757964) (lf 122060556353690) (lf 122060556353690)) (node (lf 3244315) (lf 101166881636400) (lf 3244315) (lf 3244315))) (node (node (lf 29139004465157) (lf 11543347244) (lf 29139004465157) (lf 29139004465157)) (node (lf 35738356211759) (lf 1103478674856214536) (lf 35738356211759) (lf 35738356211759)) (node (lf 130307766132901) (lf 7674638249566820237332) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391821) (lf 8781695136252470034526) (lf 3391821) (lf 3391821))) (node (node (lf 4228112411) (lf 8456585268) (lf 4228112411) (lf 4228112411)) (node (lf 843849) (lf 16443179096) (lf 843849) (lf 843849)) (node (lf 1957999) (lf 101165404782618) (lf 1957999) (lf 1957999)) (lf 3441021))) (node (node (node (lf 1597587) (lf 15301640203) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 126456320278586) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 792708307113869320) (lf 1728595) (lf 1728595)) (node (lf 1941725) (lf 7453367401470543560740) (lf 1941725) (lf 1941725))) (node (node (lf 1187975) (lf 116558702215196) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 125352782102604) (lf 3691421747) (lf 3691421747)) (node (lf 15101304989) (lf 747674509863337996) (lf 15101304989) (lf 15101304989)) (node (lf 3195179) (lf 8781695110963702595632) (lf 3195179) (lf 3195179))) (node (node (lf 12416376981) (lf 126455380754476) (lf 12416376981) (lf 12416376981)) (node (lf 175926223028272) (lf 134700107235348) (lf 175926223028272) (lf 175926223028272)) (node (lf 108203214782563847118798886) (lf 8781587009179482718228) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490135)) (node (node (lf 10625756967207516225564) (lf 1026926274868150326) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 57730333745221) (lf 1103512766159634536) (lf 57730333745221) (lf 57730333745221)) (node (lf 974899) (lf 7674701303260138422298) (lf 974899) (lf 974899)) (lf 1008892087766876188))) (node (node (node (lf 11074084997) (lf 774704902915325980) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059277) (lf 954868681233039424) (lf 103915460059277) (lf 103915460059277)) (node (lf 117112149942421) (lf 8560172030501967134728) (lf 117112149942421) (lf 117112149942421)) (node (lf 3285391) (lf 909828290939273254) (lf 3285391) (lf 3285391))) (node (node (lf 2214731789) (lf 864785690750517292) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 126458065109076) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12986944728738600517712) (lf 855760900920426508) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359031) (lf 1071967774337515594) (lf 3359031) (lf 3359031))) (node (node (lf 102815008776339) (lf 1035933474257109044) (lf 102815008776339) (lf 102815008776339)) (node (lf 5033730115) (lf 1103473179177041956) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755017) (lf 738672808166719510) (lf 66527500755017) (lf 66527500755017)) (lf 3506533)) (node (node (lf 8338730055520019054755) (lf 1008922871206674486) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127557309112456) (lf 828744803935240200) (lf 127557309112456) (lf 127557309112456)) (node (lf 1859763) (lf 1044926379994693664) (lf 1859763) (lf 1859763)) (lf 105557411659787))) (node (node (node (lf 900799099506311300) (lf 837755296490635292) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719403) (lf 13422395464) (lf 3288719403) (lf 3288719403)) (node (lf 5973385289) (lf 7010429357724455305228) (lf 5973385289) (lf 5973385289)) (node (lf 3260685) (lf 8560289140584953397286) (lf 3260685) (lf 3260685))) (node (node (lf 1204243) (lf 11543167020) (lf 1204243) (lf 1204243)) (node (lf 855787295844221098) (lf 15301689444) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15369789635) (lf 693635712381304852) (lf 15369789635) (lf 15369789635)) (node (lf 3473729) (lf 1044939574134636606) (lf 3473729) (lf 3473729))) (node (node (lf 86322065875085) (lf 14227767348) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 134701315194918) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136355080077512) (lf 855766398478565398) (lf 136355080077512) (lf 136355080077512)) (lf 3473779)) (node (node (lf 6912663591) (lf 16643981366) (lf 6912663591) (lf 6912663591)) (node (lf 100344827939109294114947084) (lf 693629115311538184) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1040503) (lf 1044942872669356064) (lf 1040503) (lf 1040503)) (lf 136348502523958)))) (node (node (node (node (lf 1138821) (lf 1035944471588290644) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 8265096210403906191418) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750395921) (lf 828753600028393480) (lf 53331750395921) (lf 53331750395921)) (node (lf 1007675) (lf 8560081973902582349860) (lf 1007675) (lf 1007675))) (node (node (lf 774698310208405636) (lf 900805692481929244) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 1035944469373550668) (lf 1450033) (lf 1450033)) (node (lf 1810525) (lf 882782497342226444) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 855780692129726512) (lf 3440925) (lf 3440925))) (node (node (lf 10537312403) (lf 954857686116761644) (lf 10537312403) (lf 10537312403)) (node (lf 96111964126363120197550110) (lf 134699301928968) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9003074085041039229092) (lf 936849887495585812) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178833)) (node (node (lf 6375858207) (lf 900822184887795766) (lf 6375858207) (lf 6375858207)) (node (lf 5973286981) (lf 134702925807678) (lf 5973286981) (lf 5973286981)) (node (lf 13503516619794991923246) (lf 6493992588950267789338) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3359103))) (node (node (node (lf 872488965) (lf 15435874315) (lf 872488965) (lf 872488965)) (node (lf 59926672416805) (lf 136351925076026) (lf 59926672416805) (lf 59926672416805)) (node (lf 1745107) (lf 882806691161735176) (lf 1745107) (lf 1745107)) (node (lf 69826438225983) (lf 8191291207615796346916) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302667) (lf 123155772080156) (lf 1302667) (lf 1302667)) (node (lf 3691405347) (lf 16643981388) (lf 3691405347) (lf 3691405347)) (node (lf 69825498701903) (lf 7453250294686092181516) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440941) (lf 104465953390654) (lf 3440941) (lf 3440941))) (node (node (lf 12349259924) (lf 136350985551916) (lf 12349259924) (lf 12349259924)) (node (lf 106115691389105) (lf 1103478675795738646) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407277777063) (lf 6493947550754970746902) (lf 131407277777063) (lf 131407277777063)) (lf 3178845)) (node (node (lf 2617548835) (lf 105561572507702) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 6272523563778688778248) (lf 48933703852041) (lf 48933703852041)) (node (lf 811091) (lf 1044919782925336602) (lf 811091) (lf 811091)) (lf 94567328546860))) (node (node (node (lf 13221601413) (lf 774704904928591900) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 123158187999296) (lf 130304007577765) (lf 130304007577765)) (node (lf 1098995421161226388) (lf 8560226073697495678984) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3449251) (lf 1044936279760633894) (lf 3449251) (lf 3449251))) (node (node (lf 3288473609) (lf 1008900880973856812) (lf 3288473609) (lf 3288473609)) (node (lf 34638576050203) (lf 136353669906516) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345490641) (lf 8560199054298754662412) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359035) (lf 122058139484248) (lf 3359035) (lf 3359035))) (node (node (lf 1286173) (lf 1008916274136809524) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 101166076616740) (lf 14161584323) (lf 14161584323)) (node (lf 8121032805) (lf 7674593214670058078230) (lf 8121032805) (lf 8121032805)) (lf 3457383)) (node (node (lf 3557138469) (lf 116556688949302) (lf 3557138469) (lf 3557138469)) (node (lf 13893198019) (lf 675614716802023432) (lf 13893198019) (lf 13893198019)) (node (lf 991349) (lf 882802288551657504) (lf 991349) (lf 991349)) (lf 425995))) (node (node (node (lf 352267) (lf 1008892084880850972) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 8486457146985404858440) (lf 3154468903) (lf 3154468903)) (node (lf 8120901705) (lf 666609716570521612) (lf 8120901705) (lf 8120901705)) (node (lf 3211535) (lf 8560081977201117233194) (lf 3211535) (lf 3211535))) (node (node (lf 1812127763) (lf 102266124582956) (lf 1812127763) (lf 1812127763)) (node (lf 855786745484361882) (lf 15301853284) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876069) (lf 855765297221861396) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 936856480538820676) (lf 3227973) (lf 3227973))) (node (node (lf 846763051944411276) (lf 123152416636980) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125908377182403) (lf 1103492970789290026) (lf 125908377182403) (lf 125908377182403)) (node (lf 109412288176133265261609002) (lf 909809594007109654) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375481)) (node (node (lf 126455515504774) (lf 864793388137316410) (lf 126455515504774) (lf 126455515504774)) (node (lf 663631) (lf 747672307484590088) (lf 663631) (lf 663631)) (node (lf 974903) (lf 130849266401312) (lf 974903) (lf 974903)) (lf 1026922976333217803)))) (node (node (node (node (lf 1138823) (lf 14228217940) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 954865384040333370) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085573321) (lf 8781397851398063046664) (lf 123709085573321) (lf 123709085573321)) (node (lf 1711434936395595868) (lf 101166076330020) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 253969) (lf 1008892084881031196) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 1026943867054456908) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241820749) (lf 7453223273088327909388) (lf 6241820749) (lf 6241820749)) (node (lf 3178785) (lf 8560172052492199690288) (lf 3178785) (lf 3178785))) (node (node (lf 14295474325) (lf 8412724198492798189612) (lf 14295474325) (lf 14295474325)) (node (lf 864796144299262110) (lf 666609718516678668) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1892455) (lf 1071957876316946452) (lf 1892455) (lf 1892455)) (lf 3293521)) (node (node (lf 12819095703) (lf 1035930175722176566) (lf 12819095703) (lf 12819095703)) (node (lf 7047094345) (lf 114357061746768) (lf 7047094345) (lf 7047094345)) (node (lf 131407076245678) (lf 8560036932408750424090) (lf 131407076245678) (lf 131407076245678)) (lf 3473791))) (node (node (node (lf 1409392645) (lf 9329164394) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786292748) (lf 109964048269376) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728659) (lf 1071957875511640072) (lf 1728659) (lf 1728659)) (node (lf 115457101795695841518534718) (lf 828755801064947750) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1433735) (lf 1026906485403975708) (lf 1433735) (lf 1433735)) (node (lf 102266595197074) (lf 1008922871877861460) (lf 102266595197074) (lf 102266595197074)) (node (lf 15101321375) (lf 792710506137124876) (lf 15101321375) (lf 15101321375)) (node (lf 3260721) (lf 936856486981271620) (lf 3260721) (lf 3260721))) (node (node (lf 85231410240267290920763402) (lf 116553870131252) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 869299194305118384) (lf 1103509462121775126) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1071984270166999206) (lf 8559982887014198624278) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3408225)) (node (node (lf 11476967587) (lf 109959619084342) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035269) (lf 630578720528236552) (lf 128107132035269) (lf 128107132035269)) (node (lf 2023669) (lf 855774093314916384) (lf 2023669) (lf 2023669)) (lf 954857688062918700))) (node (node (node (lf 1122439) (lf 864776894657495068) (lf 1122439) (lf 1122439)) (node (lf 130303739076749) (lf 1026926276613275712) (lf 130303739076749) (lf 130303739076749)) (node (lf 778329) (lf 5534689831825006821388) (lf 778329) (lf 778329)) (node (lf 3178761) (lf 8560145025396877279270) (lf 3178761) (lf 3178761))) (node (node (lf 5436219409) (lf 94566456131628) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957843482) (lf 9150612004428334268512) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1153045214564942032) (lf 5682272796012252938260) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506491) (lf 1071978769453793374) (lf 3506491) (lf 3506491))) (node (node (lf 15944730714125) (lf 125351037075508) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 1103503965503078436) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 792716003695263766) (lf 136904835916005) (lf 136904835916005)) (lf 3457387)) (node (node (lf 125905692565667) (lf 125351439925302) (lf 125905692565667) (lf 125905692565667)) (node (lf 51132458688581) (lf 6125012661583527231496) (lf 51132458688581) (lf 51132458688581)) (node (lf 2040053) (lf 12348751904) (lf 2040053) (lf 2040053)) (lf 5100716043))) (node (node (node (lf 1400971) (lf 85770363125788) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 123158724870216) (lf 7449468967) (lf 7449468967)) (node (lf 12691900407449987481672) (lf 5682272791614206427148) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3326223) (lf 7453367404769078444074) (lf 3326223) (lf 3326223))) (node (node (lf 14161191059) (lf 105564659515436) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 16643981418) (lf 12953559213) (lf 12953559213)) (node (lf 107598678076773038304280644) (lf 738671708655091732) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293511) (lf 999910174259609674) (lf 3293511) (lf 3293511))) (node (node (lf 8117414155484147122316) (lf 125351439925300) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377182341) (lf 1103489672657010736) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315742821) (lf 8560226081394077073430) (lf 7315742821) (lf 7315742821)) (lf 3473785)) (node (node (lf 7046750245) (lf 8486367067296275890234) (lf 7046750245) (lf 7046750245)) (node (lf 7449731147) (lf 74772696530952) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264583272) (lf 7674593222366639472676) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 12885426187))))) (node (node (node (node (node (lf 155653) (lf 7114162187) (lf 155653) (lf 155653)) (node (lf 7046832165) (lf 900822188511789114) (lf 7046832165) (lf 7046832165)) (node (lf 14966989007) (lf 828752500516749320) (lf 14966989007) (lf 14966989007)) (node (lf 1153058410315284712) (lf 765702102512386084) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 81000833945388945089052676) (lf 7379562406379015110684) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 126457259802696) (lf 16040468655) (lf 16040468655)) (node (lf 14966939803) (lf 7010456379322219577356) (lf 14966939803) (lf 14966939803)) (node (lf 3277079) (lf 855785096081817648) (lf 3277079) (lf 3277079))) (node (node (lf 7748434236364146507923) (lf 954857684640301100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244535) (lf 134699301470216) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108474425541) (lf 8560036929110215540756) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244363) (lf 1071971067906162768) (lf 3244363) (lf 3244363))) (node (node (lf 4228128799) (lf 126452293746740) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276495052932) (lf 104465953628222) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315497005) (lf 8781695096670051434518) (lf 7315497005) (lf 7315497005)) (lf 3375485))) (node (node (node (lf 1335435) (lf 15033524320) (lf 1335435) (lf 1335435)) (node (lf 837765199679471754) (lf 1026922976736215098) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123159329751184) (lf 828759097586614280) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007277) (lf 855774095059959844) (lf 2007277) (lf 2007277))) (node (node (lf 647215) (lf 8265096193911231774748) (lf 647215) (lf 647215)) (node (lf 105564995960976) (lf 125351439925324) (lf 105564995960976) (lf 105564995960976)) (node (lf 1810645) (lf 828753600296828940) (lf 1810645) (lf 1810645)) (node (lf 3326241) (lf 8781587024572645507120) (lf 3326241) (lf 3326241))) (node (node (lf 1252030385236402194) (lf 125355869110316) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 105015844126878) (lf 1103472078591655956) (lf 105015844126878) (lf 105015844126878)) (node (lf 6913024039) (lf 936830092259754004) (lf 6913024039) (lf 6913024039)) (lf 3539285)) (node (node (lf 53330676293661) (lf 105558217064502) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852101) (lf 1103512764549021776) (lf 48933703852101) (lf 48933703852101)) (node (lf 1007735) (lf 855785094605422618) (lf 1007735) (lf 1007735)) (lf 85771235541020))) (node (node (node (lf 4630814725) (lf 1032203) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577771) (lf 12885524544) (lf 130304007577771) (lf 130304007577771)) (node (lf 102762974726248130400632900) (lf 7453367386077380771848) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3162371) (lf 8560081975002093977638) (lf 3162371) (lf 3162371))) (node (node (lf 7600842271574581133446) (lf 136349911810076) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638307680279) (lf 125358553464916) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332689952801) (lf 909828289194442764) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 936859785516154954) (lf 3473717) (lf 3473717))) (node (node (lf 102814874558611) (lf 102263037575220) (lf 102814874558611) (lf 102814874558611)) (node (lf 1153027620096901296) (lf 134704133701664) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 66527500755045) (lf 6125057705276382412822) (lf 66527500755045) (lf 66527500755045)) (lf 3391845)) (node (node (lf 15235080355) (lf 7114162230) (lf 15235080355) (lf 15235080355)) (node (lf 114362699776136) (lf 6051207670890045292552) (lf 114362699776136) (lf 114362699776136)) (node (lf 2023635) (lf 101166210138144) (lf 2023635) (lf 2023635)) (lf 9060139060))) (node (node (node (lf 1188989885118226436) (lf 1026906483658752028) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 8707709974640019669132) (lf 12885934144) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 778263) (lf 6272559594774731063308) (lf 778263) (lf 778263)) (node (lf 3178765) (lf 999890383050309670) (lf 3178765) (lf 3178765))) (node (node (lf 14026940553) (lf 1008900880973873196) (lf 14026940553) (lf 14026940553)) (node (lf 105015911276699) (lf 136354475212896) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181475939) (lf 6272586620770541846548) (lf 7181475939) (lf 7181475939)) (node (lf 3375425) (lf 936853182003937342) (lf 3375425) (lf 3375425))) (node (node (lf 10478164982626875817996) (lf 1008922871206674484) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 55531042086981) (lf 134702523793446) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108541542600) (lf 1044936278686892054) (lf 128108541542600) (lf 128108541542600)) (lf 3359091)) (node (node (lf 125355399856260) (lf 126452293746742) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132458639373) (lf 7231817306008113594376) (lf 51132458639373) (lf 51132458639373)) (node (lf 991351) (lf 1044939574134423584) (lf 991351) (lf 991351)) (lf 1105974)))) (node (node (node (node (lf 286739) (lf 136348502523980) (lf 286739) (lf 286739)) (node (lf 1333122666856742920) (lf 102261695545402) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 16040845519) (lf 8560027915313891016712) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410180968632) (lf 7674638258362913259556) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 95118293049477) (lf 864776897476165660) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 13422805064) (lf 12819226791) (lf 12819226791)) (node (lf 122060556288154) (lf 765688905285763084) (lf 122060556288154) (lf 122060556288154)) (node (lf 3277083) (lf 999900284157935664) (lf 3277083) (lf 3277083))) (node (node (lf 46732801187861) (lf 1116987273641558060) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356211743) (lf 134702523547656) (lf 35738356211743) (lf 35738356211743)) (node (lf 128108474179749) (lf 792714904183635988) (lf 128108474179749) (lf 128108474179749)) (lf 3457357)) (node (node (lf 6375596059) (lf 16643981364) (lf 6375596059) (lf 6375596059)) (node (lf 1468229558850879554) (lf 12349038680) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 69826438324327) (lf 855768595756744730) (lf 69826438324327) (lf 69826438324327)) (lf 3473789))) (node (node (node (lf 1597603) (lf 15301959780) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 1035930177333149754) (lf 24741897609229) (lf 24741897609229)) (node (lf 696403) (lf 8560081958509419560968) (lf 696403) (lf 696403)) (node (lf 1941693) (lf 7674728330355460833316) (lf 1941693) (lf 1941693))) (node (node (lf 1302673) (lf 9150539909450900865052) (lf 1302673) (lf 1302673)) (node (lf 3959857203) (lf 15435874380) (lf 3959857203) (lf 3959857203)) (node (lf 14832803997) (lf 8560036924712169029644) (lf 14832803997) (lf 14832803997)) (node (lf 3244331) (lf 882809992917844030) (lf 3244331) (lf 3244331))) (node (node (lf 12416376969) (lf 11543593004) (lf 12416376969) (lf 12416376969)) (node (lf 175926223028256) (lf 1103509461987557396) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777123) (lf 1044916484390453268) (lf 131407277777123) (lf 131407277777123)) (lf 3211609)) (node (node (lf 10625756967207516225552) (lf 1035933474257109046) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933166948361) (lf 5460866824533992112136) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007715) (lf 855768597501820954) (lf 1007715) (lf 1007715)) (lf 10469212171))) (node (node (node (lf 13221568645) (lf 7822194192156302082076) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 116561118134336) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510330671253) (lf 909801897425715208) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 936849888703545382) (lf 3318163) (lf 3318163))) (node (node (lf 3288473613) (lf 900814488306352172) (lf 3288473613) (lf 3288473613)) (node (lf 16711688377) (lf 1035944470984310868) (lf 16711688377) (lf 16711688377)) (node (lf 12986944728738600517664) (lf 7453367388276404027404) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3408183) (lf 114361558040656) (lf 3408183) (lf 3408183))) (node (node (lf 12550660251) (lf 12885426228) (lf 12550660251) (lf 12550660251)) (node (lf 5570601027) (lf 747687706351681572) (lf 5570601027) (lf 5570601027)) (node (lf 8121032807) (lf 6494001593950499291158) (lf 8121032807) (lf 8121032807)) (lf 3539301)) (node (node (lf 1351717) (lf 1026937269984591926) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 7010438362724686807048) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 101166478606368) (lf 1728691) (lf 1728691)) (lf 116557292929076))) (node (node (node (lf 1138699) (lf 864776894657511452) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 1117002666804346952) (lf 3288719399) (lf 3288719399)) (node (lf 8120901717) (lf 7231790286609372577804) (lf 8120901717) (lf 8120901717)) (node (lf 3293453) (lf 8781650069469870669862) (lf 3293453) (lf 3293453))) (node (node (lf 1543675923) (lf 94566456148012) (lf 1543675923) (lf 1543675923)) (node (lf 855787295844221082) (lf 1117018059967381604) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15369789603) (lf 8559982885914686996500) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 1071961172301512766) (lf 3522881) (lf 3522881))) (node (node (lf 103914386186389) (lf 1117009263874179124) (lf 103914386186389) (lf 103914386186389)) (node (lf 97926681115941660810297348) (lf 1103509463195516966) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930564976683) (lf 8191210135125922136086) (lf 59930564976683) (lf 59930564976683)) (lf 3506547)) (node (node (lf 95668720124038) (lf 1032246) (lf 95668720124038) (lf 95668720124038)) (node (lf 100344827939109294114897932) (lf 8559982879317617229832) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523800631) (lf 111056580591648) (lf 8523800631) (lf 8523800631)) (lf 900822184887795723)))) (node (node (node (node (lf 1204357) (lf 116557561544788) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 954865382698156090) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553310987325458780586000) (lf 7010510420318724866056) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007725) (lf 8781442902787499622436) (lf 1007725) (lf 1007725))) (node (node (lf 774704907479523466) (lf 8265042150715703230492) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4362477613) (lf 116555346772044) (lf 4362477613) (lf 4362477613)) (node (lf 6510321749) (lf 909804095509102604) (lf 6510321749) (lf 6510321749)) (node (lf 3473693) (lf 8560145030894435418160) (lf 3473693) (lf 3473693))) (node (node (lf 14295408787) (lf 116559775957036) (lf 14295408787) (lf 14295408787)) (node (lf 96114251527134608856825886) (lf 1103503963624030216) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9003056068993060733092) (lf 101165002588180) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211601)) (node (node (lf 10671579287) (lf 102259682132022) (lf 10671579287) (lf 10671579287)) (node (lf 7047028805) (lf 1103496271069052996) (lf 7047028805) (lf 7047028805)) (node (lf 13503584176538181550126) (lf 7231862351899992031258) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3383707))) (node (node (node (lf 1409359877) (lf 15436177510) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 12483280954) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916739) (lf 936849886690279432) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529118) (lf 8560226089090658467876) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1433739) (lf 1008892086894460956) (lf 1433739) (lf 1433739)) (node (lf 3691405331) (lf 1032268) (lf 3691405331) (lf 3691405331)) (node (lf 8523604047) (lf 765688908372852748) (lf 8523604047) (lf 8523604047)) (node (lf 3457325) (lf 999903583229689918) (lf 3457325) (lf 3457325))) (node (node (lf 12349259912) (lf 11543756844) (lf 12349259912) (lf 12349259912)) (node (lf 141300197744817) (lf 134702523662358) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805324288167) (lf 828747003898052630) (lf 135805324288167) (lf 135805324288167)) (lf 3162463)) (node (node (lf 2885984291) (lf 1008916274136809526) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 6493884492663606050824) (lf 57729796874249) (lf 57729796874249)) (node (lf 811059) (lf 747687700647411744) (lf 811059) (lf 811059)) (lf 94561624227851))) (node (node (node (lf 11074183301) (lf 94568469331996) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511117) (lf 1008911878103760960) (lf 103915728511117) (lf 103915728511117)) (node (lf 9003002017000365523092) (lf 999873890375893000) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 1071957877524906022) (lf 3514795) (lf 3514795))) (node (node (lf 5435957257) (lf 94565113954348) (lf 5435957257) (lf 5435957257)) (node (lf 32439015923739) (lf 14228111444) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564942032) (lf 936825694213242892) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391803) (lf 127555697705048) (lf 3391803) (lf 3391803))) (node (node (lf 18143888236565) (lf 13422362676) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 1103489671851704356) (lf 15235326147) (lf 15235326147)) (node (lf 7047258185) (lf 8560054944608236683286) (lf 7047258185) (lf 7047258185)) (lf 3228009)) (node (node (lf 6778363941) (lf 1026943867054456886) (lf 6778363941) (lf 6778363941)) (node (lf 113263322349706) (lf 8191029983444245594120) (lf 113263322349706) (lf 113263322349706)) (node (lf 958565) (lf 936845484885409824) (lf 958565) (lf 958565)) (lf 1138740))) (node (node (node (lf 614411) (lf 1026906483658768412) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 116561655005256) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 8191020978444014092300) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 936849888971980842) (lf 3244303) (lf 3244303))) (node (node (lf 10134659219) (lf 837764097147093036) (lf 10134659219) (lf 10134659219)) (node (lf 12953559227) (lf 15435907174) (lf 12953559227) (lf 12953559227)) (node (lf 57731139264581) (lf 936830091722489876) (lf 57731139264581) (lf 57731139264581)) (node (lf 3342661) (lf 8560226106682844512324) (lf 3342661) (lf 3342661))) (node (node (lf 990878240020267148) (lf 15033172020) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377215173) (lf 1103503965905731626) (lf 125908377215173) (lf 125908377215173)) (node (lf 109412288167125515646877738) (lf 8560199059796312801302) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408249)) (node (node (lf 1035923583015338118) (lf 7822284280641524072506) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 792708304429383688) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 6494001601647080685604) (lf 16712130791) (lf 16712130791)) (lf 12482723851)))) (node (node (node (node (lf 1204359) (lf 1117009264881107028) (lf 1204359) (lf 1204359)) (node (lf 102815948431523) (lf 1008908578226700346) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085524113) (lf 6494019600652427411464) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105589) (lf 999900283352629284) (lf 2105589) (lf 2105589))) (node (node (lf 647185) (lf 1026906483658948636) (lf 647185) (lf 647185)) (node (lf 106114751766673) (lf 1035951066443415628) (lf 106114751766673) (lf 106114751766673)) (node (lf 6241820701) (lf 7674584201973245181964) (lf 6241820701) (lf 6241820701)) (node (lf 3211553) (lf 7674755358550294872112) (lf 3211553) (lf 3211553))) (node (node (lf 14295408773) (lf 1008900881645305900) (lf 14295408773) (lf 14295408773)) (node (lf 105565935583406) (lf 1103463281961631756) (lf 105565935583406) (lf 105565935583406)) (node (lf 7449944167) (lf 7674701299961603538964) (lf 7449944167) (lf 7449944167)) (lf 3342673)) (node (node (lf 14966579351) (lf 12482723894) (lf 14966579351) (lf 14966579351)) (node (lf 5436416009) (lf 134704133767248) (lf 5436416009) (lf 5436416009)) (node (lf 16040706222) (lf 7453250302382673575962) (lf 16040706222) (lf 16040706222)) (lf 3506559))) (node (node (node (lf 2483134469) (lf 16644104312) (lf 2483134469) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 900825487046672448) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1744981) (lf 7231979435594699227144) (lf 1744981) (lf 1744981)) (node (lf 17249018081) (lf 8560054953404329705510) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695879) (lf 126454307012636) (lf 1695879) (lf 1695879)) (node (lf 1387172460461703204) (lf 123159530176596) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123160269275294) (lf 8560081960708442816524) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309873) (lf 107764488273988) (lf 3309873) (lf 3309873))) (node (node (lf 10404098780955983101962) (lf 125351036895284) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9445602264933595545776) (lf 765696606900404250) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108013067185963174) (lf 747680004065984534) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3440993)) (node (node (lf 12013838499) (lf 116553870311478) (lf 12013838499) (lf 12013838499)) (node (lf 114912455598217) (lf 8559919828922833928200) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007267) (lf 882795691481792544) (lf 2007267) (lf 2007267)) (lf 11543085067))) (node (node (node (lf 1237127) (lf 900805692213329948) (lf 1237127) (lf 1237127)) (node (lf 6936768500368374268044) (lf 126456722931776) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6376071191) (lf 5682263784414951669772) (lf 6376071191) (lf 6376071191)) (node (lf 3211529) (lf 8781505954281794551846) (lf 3211529) (lf 3211529))) (node (node (lf 9731940489) (lf 837764092583657516) (lf 9731940489) (lf 9731940489)) (node (lf 11585104749883086422042) (lf 1035951066711900256) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140752589668560) (lf 6051207677487115059220) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522875) (lf 1071984267011932264) (lf 3522875) (lf 3522875))) (node (node (lf 18143888187405) (lf 7114162228) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021443) (lf 1103509463061299236) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608659657) (lf 8781442895090918227990) (lf 128108608659657) (lf 128108608659657)) (lf 3285391)) (node (node (lf 125905692565637) (lf 15301640246) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 6272586614173472079880) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007269) (lf 127555697704992) (lf 2007269) (lf 2007269)) (lf 116557292929078))) (node (node (node (lf 1663115) (lf 7084387479601361141788) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 9150593976835685220424) (lf 7449600047) (lf 7449600047)) (node (lf 14967087307) (lf 675616915825278988) (lf 14967087307) (lf 14967087307)) (node (lf 3195157) (lf 909820589123387434) (lf 3195157) (lf 3195157))) (node (node (lf 10403111059) (lf 864785694911365164) (lf 10403111059) (lf 10403111059)) (node (lf 12953559197) (lf 1032298) (lf 12953559197) (lf 12953559197)) (node (lf 107598678076773038304280612) (lf 8560027921910960783380) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342663) (lf 1044946171204403274) (lf 3342663) (lf 3342663))) (node (node (lf 990895282651824268) (lf 15301640244) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1026937276696404162) (lf 1103496269726875696) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315742797) (lf 8781587010278994346006) (lf 7315742797) (lf 7315742797)) (lf 3506553)) (node (node (lf 3288653833) (lf 105565599039546) (lf 3288653833) (lf 3288653833)) (node (lf 778319) (lf 1044909887320227848) (lf 778319) (lf 778319)) (node (lf 1693419988264583256) (lf 747687704002871332) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1008916276754251848))))) (node (node (node (node (node (lf 286725) (lf 9329000524) (lf 286725) (lf 286725)) (node (lf 7046733833) (lf 954865381221695546) (lf 7046733833) (lf 7046733833)) (node (lf 16040730831) (lf 7010501413119470108680) (lf 16040730831) (lf 16040730831)) (node (lf 9445854497302812360888) (lf 8560054952304818077732) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 81000834017446539126980612) (lf 864776895462899740) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 1035937873914544200) (lf 11745452199) (lf 11745452199)) (node (lf 14161633435) (lf 7453178237092054122508) (lf 14161633435) (lf 14161633435)) (node (lf 3162395) (lf 909828291610361904) (lf 3162395) (lf 3162395))) (node (node (lf 1220629) (lf 1026915279751970860) (lf 1220629) (lf 1220629)) (node (lf 35738356244527) (lf 1103472077786349576) (lf 35738356244527) (lf 35738356244527)) (node (lf 125909316706469) (lf 7453250299084138692628) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260747) (lf 1044957166320730200) (lf 3260747) (lf 3260747))) (node (node (lf 6375612447) (lf 868404) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276696404100) (lf 134703329247300) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906676909) (lf 747682203089240090) (lf 15906676909) (lf 15906676909)) (lf 3391869))) (node (node (node (lf 1597579) (lf 1117015861950873696) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 125356808634426) (lf 1417261) (lf 1417261)) (node (lf 1008921229322158224) (lf 7010555456314998652936) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007261) (lf 8191210142822503530532) (lf 2007261) (lf 2007261))) (node (node (lf 9961593105864873607178) (lf 8412670146501176623132) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 105564995944592) (lf 15301640268) (lf 105564995944592) (lf 105564995944592)) (node (lf 1810589) (lf 7453232280287582666764) (lf 1810589) (lf 1810589)) (node (lf 3457321) (lf 999895880608448560) (lf 3457321) (lf 3457321))) (node (node (lf 86871553228934) (lf 9150611975841031946284) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 1103478675661520916) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 8191291198819703324692) (lf 7449927719) (lf 7449927719)) (lf 3359063)) (node (node (lf 10625612834976808796176) (lf 954868679756480566) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729796874309) (lf 134705073340504) (lf 57729796874309) (lf 57729796874309)) (node (lf 974947) (lf 936849887898239002) (lf 974947) (lf 974947)) (lf 85767007469579))) (node (node (node (lf 9463472261) (lf 774704901304713244) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 105561572606016) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632852) (lf 7674728314962298044424) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3227907) (lf 855785095410728998) (lf 3227907) (lf 3227907))) (node (node (lf 1187857) (lf 10470015004) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 9150611997831264501844) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332555735073) (lf 936849886958714892) (lf 53332555735073) (lf 53332555735073)) (node (lf 3506485) (lf 111063023157322) (lf 3506485) (lf 3506485))) (node (node (lf 10537361555) (lf 105558217064500) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 16442392608) (lf 1597507) (lf 1597507)) (node (lf 57731273498697) (lf 6493992586751244533782) (lf 57731273498697) (lf 57731273498697)) (lf 3424613)) (node (node (lf 12013887651) (lf 622646) (lf 12013887651) (lf 12013887651)) (node (lf 1044949476249731208) (lf 6124994647185017716744) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2023603) (lf 936839987327189024) (lf 2023603) (lf 2023603)) (lf 3624304651))) (node (node (node (lf 13490004101) (lf 10469408796) (lf 13490004101) (lf 13490004101)) (node (lf 8707709976289488437388) (lf 1116998269160849472) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12618104422856315781142) (lf 6493920523659648335884) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3195149) (lf 1044926379995103270) (lf 3195149) (lf 3195149))) (node (node (lf 14027202705) (lf 1026915279751790636) (lf 14027202705) (lf 14027202705)) (node (lf 105015911211163) (lf 15033417824) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181492323) (lf 828747003763834900) (lf 7181492323) (lf 7181492323)) (node (lf 3408193) (lf 8191291221909447508030) (lf 3408193) (lf 3408193))) (node (node (lf 10478164980977407000588) (lf 1026937269984591924) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 55531042021381) (lf 1103489671985922086) (lf 55531042021381) (lf 55531042021381)) (node (lf 1117020816129425608) (lf 1071957876451164182) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391859)) (node (node (lf 125355869642884) (lf 868406) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939109294114947140) (lf 7453178234893030866952) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121147447) (lf 936856480001851424) (lf 8121147447) (lf 8121147447)) (lf 442379)))) (node (node (node (node (lf 9518817198302440800260) (lf 1008922873824018516) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1333122667527831560) (lf 12482871354) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1712209) (lf 8781388844198808289288) (lf 1712209) (lf 1712209)) (node (lf 1040507) (lf 792723700276658212) (lf 1040507) (lf 1040507))) (node (node (lf 6346382602072256233604) (lf 105563585773596) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 1008922871206674508) (lf 16040452263) (lf 16040452263)) (node (lf 120960373571738) (lf 101164465258508) (lf 120960373571738) (lf 120960373571738)) (node (lf 3326235) (lf 1044936280431722544) (lf 3326235) (lf 3326235))) (node (node (lf 10182836931262867980292) (lf 94566456328236) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 69823350956087) (lf 1103486371437723656) (lf 69823350956087) (lf 69823350956087)) (node (lf 130307497435301) (lf 8560081965106489327636) (lf 130307497435301) (lf 130307497435301)) (lf 3490125)) (node (node (lf 4228112407) (lf 1032244) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 134705745166440) (lf 1646665) (lf 1646665)) (node (lf 69826438291535) (lf 1044919782924877850) (lf 69826438291535) (lf 69826438291535)) (lf 3506557))) (node (node (node (lf 7158066364012550996100) (lf 1117018060974129252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 12483117114) (lf 59926403964965) (lf 59926403964965)) (node (lf 680003) (lf 8781442887394336833544) (lf 680003) (lf 680003)) (node (lf 1810621) (lf 8560172045895129923620) (lf 1810621) (lf 1810621))) (node (node (lf 1433745) (lf 8412724189696705167388) (lf 1433745) (lf 1433745)) (node (lf 3557187603) (lf 868428) (lf 3557187603) (lf 3557187603)) (node (lf 1826911) (lf 8781397853597086302220) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 909831590682116158) (lf 3309867) (lf 3309867))) (node (node (lf 12416360585) (lf 1116987273641803820) (lf 12416360585) (lf 12416360585)) (node (lf 175926222913568) (lf 1103472078725873686) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608643239) (lf 693636808134836246) (lf 128108608643239) (lf 128108608643239)) (lf 3227993)) (node (node (lf 10625756967207516209168) (lf 12885426230) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 57729259970569) (lf 6051162634893771505672) (lf 57729259970569) (lf 57729259970569)) (node (lf 1007699) (lf 7674755346455666966554) (lf 1007699) (lf 1007699)) (lf 10470121500))) (node (node (node (lf 10000375941) (lf 8412490002516081475612) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511141) (lf 954868682575216704) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098999269653364932) (lf 8560199052099731406856) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3326211) (lf 101166210547750) (lf 3326211) (lf 3326211))) (node (node (lf 5435957261) (lf 94563100688428) (lf 5435957261) (lf 5435957261)) (node (lf 16644571321) (lf 14227947604) (lf 16644571321) (lf 16644571321)) (node (lf 12986944727638820388896) (lf 882782498684698636) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3424567) (lf 1044949475108126800) (lf 3424567) (lf 3424567))) (node (node (lf 12550627475) (lf 105561572507700) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 1103478676735262756) (lf 614467) (lf 614467)) (node (lf 7047274569) (lf 828753600967917590) (lf 7047274569) (lf 7047274569)) (lf 3359079)) (node (node (lf 3557072931) (lf 1035944469373550646) (lf 3557072931) (lf 3557072931)) (node (lf 12175202411205714526218) (lf 7231799291609604079624) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1108019663920054450) (lf 909820588183601184) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 9329000500))) (node (node (node (lf 106507) (lf 85767007682588) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 109959619117128) (lf 4228259887) (lf 4228259887)) (node (lf 6510288969) (lf 7453151215494289850380) (lf 6510288969) (lf 6510288969)) (node (lf 3326221) (lf 8781695105466144456742) (lf 3326221) (lf 3326221))) (node (node (lf 1812111379) (lf 7084387488397454164012) (lf 1812111379) (lf 1812111379)) (node (lf 855787295844155546) (lf 125352782151780) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15504007363) (lf 765693303332274196) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 8560289153779092930622) (lf 3547567) (lf 3547567))) (node (node (lf 103914386186381) (lf 116556688949300) (lf 103914386186381) (lf 103914386186381)) (node (lf 117111478853827) (lf 1103512761730449446) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076604459) (lf 8560145016600784257046) (lf 61030076604459) (lf 61030076604459)) (lf 3539315)) (node (node (lf 1035923583015338118) (lf 136347898544182) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 8781343808202534502408) (lf 1695823) (lf 1695823)) (node (lf 974951) (lf 114355115524128) (lf 974951) (lf 974951)) (lf 102259682131979)))) (node (node (node (node (lf 1335429) (lf 14228185172) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 116560715481146) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396576851988690042896) (lf 747672310840082440) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007709) (lf 855785095276511268) (lf 1007709) (lf 1007709))) (node (node (lf 774704907278172292) (lf 109961632350236) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362477585) (lf 14227767372) (lf 4362477585) (lf 4362477585)) (node (lf 6510321741) (lf 1044912086343483404) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 8781505959779352690736) (lf 3490077) (lf 3490077))) (node (node (lf 117108525670547) (lf 9150539918246993887276) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691405487) (lf 1103509461182251016) (lf 106115691405487) (lf 106115691405487)) (node (lf 9003074083391570215076) (lf 999900282278887444) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244369)) (node (node (lf 12819095707) (lf 1008908577555300406) (lf 12819095707) (lf 12819095707)) (node (lf 4899512329) (lf 134703328460868) (lf 4899512329) (lf 4899512329)) (node (lf 16040902862) (lf 738675007189975066) (lf 16040902862) (lf 16040902862)) (lf 3408255))) (node (node (node (lf 2483101701) (lf 868363) (lf 2483101701) (lf 2483101701)) (node (lf 11068262641749675245580) (lf 1116994970625966138) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916691) (lf 101164197281800) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902529086) (lf 999889283538681892) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1695883) (lf 1026906484061798428) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 8412724220483030745172) (lf 12550824099) (lf 12550824099)) (node (lf 12913288357932668928030) (lf 8560054939110678544396) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3506477) (lf 1071961177267748926) (lf 3506477) (lf 3506477))) (node (node (lf 12349243528) (lf 105557411676212) (lf 12349243528) (lf 12349243528)) (node (lf 106115557171377) (lf 134700241453078) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108016365787996386) (lf 7010456384819777716246) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3277151)) (node (node (lf 2886000675) (lf 1035937872303685686) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 7453115184498247565320) (lf 57730333745161) (lf 57730333745161)) (node (lf 679987) (lf 792723697592205344) (lf 679987) (lf 679987)) (lf 837764092583575563))) (node (node (node (lf 13221666949) (lf 9150359765465805717532) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 1026926275271098432) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098999269653250196) (lf 1044909887320686600) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3547567) (lf 7674701309857208188966) (lf 3547567) (lf 3547567))) (node (node (lf 3288604689) (lf 11543150636) (lf 3288604689) (lf 3288604689)) (node (lf 11585104751532957909034) (lf 1026943867457142880) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709958095056) (lf 999876089399148556) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440955) (lf 130854232637528) (lf 3440955) (lf 3440955))) (node (node (lf 18143888236557) (lf 116553870311476) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 1103492970386636836) (lf 14161633475) (lf 14161633475)) (node (lf 8121032777) (lf 828759098526138390) (lf 8121032777) (lf 8121032777)) (lf 3391851)) (node (node (lf 6778429477) (lf 15033172022) (lf 6778429477) (lf 6778429477)) (node (lf 44535388921925) (lf 8559964864919107715080) (lf 44535388921925) (lf 44535388921925)) (node (lf 958549) (lf 96762929217568) (lf 958549) (lf 958549)) (lf 136348502523956))) (node (node (node (lf 1155211) (lf 85769020948508) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 9150539933640156676168) (lf 7449468971) (lf 7449468971)) (node (lf 66526426865737) (lf 8559955859918876213260) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 101166478983210) (lf 3260687) (lf 3260687))) (node (node (lf 10403094675) (lf 8412580083304722071596) (lf 10403094675) (lf 10403094675)) (node (lf 12685107373) (lf 136354877866086) (lf 12685107373) (lf 12685107373)) (node (lf 59930162520133) (lf 1044916484389994516) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162439) (lf 999906875724726340) (lf 3162439) (lf 3162439))) (node (node (lf 990895282651873428) (lf 1117015860944044084) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111478853765) (lf 1103512761998884906) (lf 117111478853765) (lf 117111478853765)) (node (lf 109412288176132714901618730) (lf 936831191771381782) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3424633)) (node (node (lf 3288653861) (lf 8265006138411358617658) (lf 3288653861) (lf 3288653861)) (node (lf 7449747535) (lf 882780298318970888) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 828753601907441700) (lf 2039929) (lf 2039929)) (lf 12483387450)))) (node (node (node (node (lf 1335431) (lf 123154631311456) (lf 1335431) (lf 1335431)) (node (lf 102816082649251) (lf 123157785346106) (lf 102816082649251) (lf 102816082649251)) (node (lf 123159329751240) (lf 7453250292487068925960) (lf 123159329751240) (lf 123159329751240)) (node (lf 2105581) (lf 1044936279626416164) (lf 2105581) (lf 2105581))) (node (node (lf 253963) (lf 85769021128732) (lf 253963) (lf 253963)) (node (lf 864788446912544912) (lf 123152416637004) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241755165) (lf 738667310608580620) (lf 6241755165) (lf 6241755165)) (node (lf 3244321) (lf 8781560002974881234992) (lf 3244321) (lf 3244321))) (node (node (lf 954848892909928580) (lf 123156845821996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565935583390) (lf 666609718919331852) (lf 105565935583390) (lf 105565935583390)) (node (lf 61029942616103) (lf 7674728321559367811092) (lf 61029942616103) (lf 61029942616103)) (lf 3391829)) (node (node (lf 14966841503) (lf 1116994970222805046) (lf 14966841503) (lf 14966841503)) (node (lf 7047159881) (lf 114357464399952) (lf 7047159881) (lf 7047159881)) (node (lf 131407076245678) (lf 7674611231267590848538) (lf 131407076245678) (lf 131407076245678)) (lf 3539327))) (node (node (node (lf 4630618117) (lf 16643981323) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786243596) (lf 954868679756578880) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 51132995625029) (lf 7674701293364533772296) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018049) (lf 828759099599880230) (lf 17249018049) (lf 17249018049))) (node (node (lf 1433759) (lf 1035913684658733084) (lf 1433759) (lf 1433759)) (node (lf 1387172460461703188) (lf 9150593983432754987092) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1843297) (lf 8781442889593360089100) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 999906881764573252) (lf 3375413) (lf 3375413))) (node (node (lf 10404224882845128286218) (lf 442420) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1153027620231151800) (lf 134701180551200) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108016365787996326) (lf 792716001010778134) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3490145)) (node (node (lf 15235063971) (lf 123151745384502) (lf 15235063971) (lf 15235063971)) (node (lf 128106595131529) (lf 5682263782215928414216) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007251) (lf 999889283538255904) (lf 2007251) (lf 2007251)) (lf 11543863340))) (node (node (node (lf 1368199) (lf 85767007666204) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486564) (lf 1035933475868033088) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 729111) (lf 666609712812425228) (lf 729111) (lf 729111)) (node (lf 3227913) (lf 7674728331454972461094) (lf 3227913) (lf 3227913))) (node (node (lf 11879456909) (lf 864785690750533676) (lf 11879456909) (lf 11879456909)) (node (lf 105016045559979) (lf 126458870415456) (lf 105016045559979) (lf 105016045559979)) (node (lf 140752589652176) (lf 7674521155976508391444) (lf 140752589652176) (lf 140752589652176)) (node (lf 3244351) (lf 7674728344649111994430) (lf 3244351) (lf 3244351))) (node (node (lf 51129505521685) (lf 622644) (lf 51129505521685) (lf 51129505521685)) (node (lf 46734412161093) (lf 1103512761596231716) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835915977) (lf 855785094336987158) (lf 136904835915977) (lf 136904835915977)) (lf 3309935)) (node (node (lf 94569074278532) (lf 125352782102582) (lf 94569074278532) (lf 94569074278532)) (node (lf 59928820162629) (lf 6493947543058389352456) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007253) (lf 936853181466918944) (lf 2007253) (lf 2007253)) (lf 116553870131211))) (node (node (node (lf 1155085) (lf 8412553052910864777244) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 8486529204579442917448) (lf 11879702699) (lf 11879702699)) (node (lf 14967087259) (lf 6125012663782550487052) (lf 14967087259) (lf 14967087259)) (node (lf 3227925) (lf 936842186887659562) (lf 3227925) (lf 3227925))) (node (node (lf 12013723795) (lf 109962706092076) (lf 12013723795) (lf 12013723795)) (node (lf 12684992669) (lf 136347898544234) (lf 12684992669) (lf 12684992669)) (node (lf 107598678058756990325784612) (lf 828753600833699860) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3457353) (lf 1071967769371279434) (lf 3457353) (lf 3457353))) (node (node (lf 1302559) (lf 1117018059967332404) (lf 1302559) (lf 1302559)) (node (lf 954873085387358340) (lf 134701986283568) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315742765) (lf 999881586957287446) (lf 7315742765) (lf 7315742765)) (lf 3539321)) (node (node (lf 7046832167) (lf 9150449853951027707962) (lf 7046832167) (lf 7046832167)) (node (lf 909391) (lf 6125057697579801018376) (lf 909391) (lf 909391)) (node (lf 1693419988130267224) (lf 8560036937906308562980) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 13422878792))))) (node (node (node (node (node (lf 548869) (lf 1105996) (lf 548869) (lf 548869)) (node (lf 7046832137) (lf 1008908577555447866) (lf 7046832137) (lf 7046832137)) (node (lf 14966972619) (lf 7231862342004387381256) (lf 14966972619) (lf 14966972619)) (node (lf 1153058410315284664) (lf 828759099465662500) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 81000834017453136398098442) (lf 7822284264148849655836) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226795) (lf 13422641224) (lf 12819226795) (lf 12819226795)) (node (lf 122060556353738) (lf 8559982881516640485388) (lf 122060556353738) (lf 122060556353738)) (node (lf 3195163) (lf 936849889374634032) (lf 3195163) (lf 3195163))) (node (node (lf 29139004465171) (lf 94565114150956) (lf 29139004465171) (lf 29139004465171)) (node (lf 69823350956091) (lf 1103473177297993736) (lf 69823350956091) (lf 69823350956091)) (node (lf 130307766132933) (lf 7674611227969055965204) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342667) (lf 1071984262045827160) (lf 3342667) (lf 3342667))) (node (node (lf 2080595991) (lf 136347495776308) (lf 2080595991) (lf 2080595991)) (node (lf 647241) (lf 134704134553680) (lf 647241) (lf 647241)) (node (lf 15906668716) (lf 765696601867157530) (lf 15906668716) (lf 15906668716)) (lf 3416479))) (node (node (node (lf 1335443) (lf 15301927012) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 1026922978078392378) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159329702032) (lf 7231916385199915925512) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007229) (lf 8560145024297365651492) (lf 2007229) (lf 2007229))) (node (node (lf 1187979) (lf 954848890023739420) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 1117018059967332428) (lf 1466419) (lf 1466419)) (node (lf 15101305045) (lf 7674593209172499939340) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 1044931877553242160) (lf 3162411) (lf 3162411))) (node (node (lf 10134659209) (lf 1026915281496997932) (lf 10134659209) (lf 10134659209)) (node (lf 35738356162593) (lf 134702523645972) (lf 35738356162593) (lf 35738356162593)) (node (lf 7986798631) (lf 8560226080294565445652) (lf 7986798631) (lf 7986798631)) (lf 3424599)) (node (node (lf 10625756950164884652048) (lf 1008911876090232886) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535120437257) (lf 134705744511064) (lf 44535120437257) (lf 44535120437257)) (node (lf 974931) (lf 101165405241370) (lf 974931) (lf 974931)) (lf 954848892238331932))) (node (node (node (lf 10000343173) (lf 774704901438930972) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 8265096213702441074752) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726246480931749908) (lf 882780299661443080) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3260675) (lf 882806693175001126) (lf 3260675) (lf 3260675))) (node (node (lf 1140957193) (lf 94561624293420) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 1026937271729553492) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287299617) (lf 1044936278015803404) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522869) (lf 1044946176573243466) (lf 3522869) (lf 3522869))) (node (node (lf 12550643867) (lf 1026926274868150324) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 134705073340448) (lf 565315) (lf 565315)) (node (lf 7047274597) (lf 828752501456273430) (lf 7047274597) (lf 7047274597)) (lf 3457381)) (node (node (lf 15235113123) (lf 8456339510) (lf 15235113123) (lf 15235113123)) (node (lf 127556839309448) (lf 6493929528659879837704) (lf 127556839309448) (lf 127556839309448)) (node (lf 1859795) (lf 91265370996768) (lf 1859795) (lf 1859795)) (lf 102258474123275))) (node (node (node (lf 13490069641) (lf 85770363109404) (lf 13490069641) (lf 13490069641)) (node (lf 1433647) (lf 1008916274136842312) (lf 1433647) (lf 1433647)) (node (lf 6510288981) (lf 828743704692031500) (lf 6510288981) (lf 6510288981)) (node (lf 3244301) (lf 1071947978161979430) (lf 3244301) (lf 3244301))) (node (node (lf 936845489248239752) (lf 94565113970732) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 102816351084699) (lf 126459138850916) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504023779) (lf 7010456383720266088468) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 999903577189843006) (lf 3440961) (lf 3440961))) (node (node (lf 10478164982626875768844) (lf 116555346772020) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 97926090784102505085681668) (lf 1103496269055787046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136355080093896) (lf 7674701301061115166742) (lf 136355080093896) (lf 136355080093896)) (lf 3424627)) (node (node (lf 1368103) (lf 136347495776310) (lf 1368103) (lf 1368103)) (node (lf 100344237589254090412032012) (lf 7674539163777948139528) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523800679) (lf 107758045659168) (lf 8523800679) (lf 8523800679)) (lf 1138742)))) (node (node (node (node (lf 1106053) (lf 1026937272333533268) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 102263037722682) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 6494001586253917896712) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007723) (lf 8191147092427720228900) (lf 1007723) (lf 1007723))) (node (node (lf 702640716170477700) (lf 864776898818342940) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040583343) (lf 1026937269984591948) (lf 16040583343) (lf 16040583343)) (node (lf 122059885199514) (lf 855760899175350284) (lf 122059885199514) (lf 122059885199514)) (node (lf 3391773) (lf 1071957878195994672) (lf 3391773) (lf 3391773))) (node (node (lf 10182981046450943836164) (lf 8412670155297269645356) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 69823216705591) (lf 1103489669972656136) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074085041039229124) (lf 855785094202769428) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3539277)) (node (node (lf 6375596055) (lf 136347898544180) (lf 6375596055) (lf 6375596055)) (node (lf 5436416069) (lf 134706147819630) (lf 5436416069) (lf 5436416069)) (node (lf 69826438291503) (lf 6125057707475405668378) (lf 69826438291503) (lf 69826438291503)) (lf 3539325))) (node (node (node (lf 1089541) (lf 15436144742) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 102263037968442) (lf 26941055082509) (lf 26941055082509)) (node (lf 679955) (lf 855785093397463048) (lf 679955) (lf 679955)) (node (lf 1153055660864929980) (lf 936838888352776228) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1695889) (lf 1008892085552283676) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 136347495776332) (lf 3959873587) (lf 3959873587)) (node (lf 8523620447) (lf 828755799320117260) (lf 8523620447) (lf 8523620447)) (node (lf 3391789) (lf 936853188446388286) (lf 3391789) (lf 3391789))) (node (node (lf 10067542152) (lf 94566456573996) (lf 10067542152) (lf 10067542152)) (node (lf 106115691421881) (lf 1103473178237517846) (lf 106115691421881) (lf 106115691421881)) (node (lf 135805726957799) (lf 6272586621870053474326) (lf 135805726957799) (lf 135805726957799)) (lf 3277145)) (node (node (lf 1335331) (lf 1116998268757737526) (lf 1335331) (lf 1335331)) (node (lf 57730333810761) (lf 6124949611188743929864) (lf 57730333810761) (lf 57730333810761)) (node (lf 1007667) (lf 936833390794637338) (lf 1007667) (lf 1007667)) (lf 1116978478555529244))) (node (node (node (lf 11074117765) (lf 8486276978811053899804) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 1008911876761583680) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098999269653364884) (lf 936823495189987336) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3350935) (lf 999900283486847014) (lf 3350935) (lf 3350935))) (node (node (lf 2214731785) (lf 954857684640104492) (lf 2214731785) (lf 2214731785)) (node (lf 1531963) (lf 116556689129556) (lf 1531963) (lf 1531963)) (node (lf 123710025212113) (lf 8560172032700990390284) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522871) (lf 1071971072872398928) (lf 3522871) (lf 3522871))) (node (node (lf 6862900449933387776138) (lf 109956263641140) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624713411) (lf 134702523777060) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738633) (lf 7010510428015306260502) (lf 66527500738633) (lf 66527500738633)) (lf 3424615)) (node (node (lf 55528894275619) (lf 14227767350) (lf 55528894275619) (lf 55528894275619)) (node (lf 12175328513094792527882) (lf 7674521149379438624776) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007157) (lf 101166881308704) (lf 2007157) (lf 2007157)) (lf 1105972))) (node (node (node (lf 221195) (lf 954848888547098652) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 8265096218100487585864) (lf 7449485359) (lf 7449485359)) (node (lf 8120967257) (lf 7674512144379207122956) (lf 8120967257) (lf 8120967257)) (node (lf 3162383) (lf 792726998811541546) (lf 3162383) (lf 3162383))) (node (node (lf 5570207763) (lf 837764095804915756) (lf 5570207763) (lf 5570207763)) (node (lf 846779546229620890) (lf 136354743648356) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15504007331) (lf 101165002129428) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 8781695118660283990078) (lf 3178821) (lf 3178821))) (node (node (lf 103914386137229) (lf 1026943867054456884) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907571876035) (lf 1103489672254357546) (lf 125907571876035) (lf 125907571876035)) (node (lf 109412288176133265261609034) (lf 8560172038198548529174) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3252619)) (node (node (lf 126455045701766) (lf 7379562422871689527354) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465227) (lf 738665108095631368) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 127550328864800) (lf 7986798647) (lf 7986798647)) (lf 954865381221548043)))) (node (node (node (node (lf 1597573) (lf 14227767307) (lf 1597573) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 9150539925943575281722) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396644407632502259728) (lf 8560036922513145774088) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 893021) (lf 936849888569327652) (lf 893021) (lf 893021))) (node (node (lf 139275) (lf 954848888547278876) (lf 139275) (lf 139275)) (node (lf 11215908654132681342992) (lf 1117009263874179148) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510321693) (lf 6493992581253686394892) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 882802289893998640) (lf 3522845) (lf 3522845))) (node (node (lf 10537312389) (lf 954857687458938924) (lf 10537312389) (lf 10537312389)) (node (lf 106115691405471) (lf 1103512759717183496) (lf 106115691405471) (lf 106115691405471)) (node (lf 9003074085041038983332) (lf 1044936278552674324) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3260753)) (node (node (lf 14966579355) (lf 1026922976333217846) (lf 14966579355) (lf 14966579355)) (node (lf 5973352521) (lf 1103509465208782916) (lf 5973352521) (lf 5973352521)) (node (lf 16040902830) (lf 828753601236353050) (lf 16040902830) (lf 16040902830)) (lf 3441023))) (node (node (node (lf 4630585349) (lf 1138794) (lf 4630585349) (lf 4630585349)) (node (lf 11068532859376786292772) (lf 900825485704495168) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728707) (lf 1044936277747367944) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902398014) (lf 8781695104366632828964) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302663) (lf 125354795368476) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 8486511196778003169364) (lf 12550824083) (lf 12550824083)) (node (lf 15101321423) (lf 7453277316283856453644) (lf 15101321423) (lf 15101321423)) (node (lf 3522861) (lf 909834889216999492) (lf 3522861) (lf 3522861))) (node (node (lf 1269787) (lf 5100716084) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 1103503964563554326) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266394278) (lf 693636811892932630) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3318163)) (node (node (lf 11208532131) (lf 13422362678) (lf 11208532131) (lf 11208532131)) (node (lf 99135754527527676485861384) (lf 7674476113383164837896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 111830139851395718072385586) (lf 101166075904032) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 864785690750451723))) (node (node (node (lf 13221798021) (lf 774704906270769180) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 125357211287616) (lf 103915460010125) (lf 103915460010125)) (node (lf 729171) (lf 8781695088973470040072) (lf 729171) (lf 729171)) (node (lf 3383707) (lf 855775194571587622) (lf 3383707) (lf 3383707))) (node (node (lf 5436088337) (lf 1116987273641361452) (lf 5436088337) (lf 5436088337)) (node (lf 11585104751532957909018) (lf 125359358771296) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140752589668572) (lf 1044912086343942156) (lf 140752589668572) (lf 140752589668572)) (node (lf 3473723) (lf 1044957171689521246) (lf 3473723) (lf 3473723))) (node (node (lf 51129505521691) (lf 123151745384500) (lf 51129505521691) (lf 51129505521691)) (node (lf 15235375299) (lf 134701180977188) (lf 15235375299) (lf 15235375299)) (node (lf 13282196222757368004680) (lf 7674638250666331865110) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3441003)) (node (node (lf 55528894341157) (lf 123153758814262) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 6051225685288554807304) (lf 44535388921869) (lf 44535388921869)) (node (lf 958517) (lf 1044931877552914464) (lf 958517) (lf 958517)) (lf 8456142859))) (node (node (node (lf 1269899) (lf 10469425180) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 1008916274808094792) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769417) (lf 8781316788803793485836) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293455) (lf 855777393594843178) (lf 3293455) (lf 3293455))) (node (node (lf 12013707411) (lf 864785693569187884) (lf 12013707411) (lf 12013707411)) (node (lf 12685107357) (lf 15436071014) (lf 12685107357) (lf 12685107357)) (node (lf 57731139018789) (lf 7674584206371291693076) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 1044942872669519940) (lf 3227975) (lf 3227975))) (node (node (lf 990895282651873420) (lf 123153758814260) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125907571875973) (lf 134702523875376) (lf 125907571875973) (lf 125907571875973)) (node (lf 1941613) (lf 8191291199919214952470) (lf 1941613) (lf 1941613)) (lf 3449251)) (node (node (lf 2617548809) (lf 8412580091001303466042) (lf 2617548809) (lf 2617548809)) (node (lf 647243) (lf 936823494652723208) (lf 647243) (lf 647243)) (node (lf 13872496543863466164312) (lf 7010510435711887654948) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 12886007872)))) (node (node (node (node (lf 1597575) (lf 15033491552) (lf 1597575) (lf 1597575)) (node (lf 6862972516324592599178) (lf 9150593969139103825978) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1008921229322158224) (lf 765686709349597192) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105565) (lf 1071957877390688292) (lf 2105565) (lf 2105565))) (node (node (lf 385035) (lf 10469605404) (lf 385035) (lf 385035)) (node (lf 105564995961004) (lf 15033172044) (lf 105564995961004) (lf 105564995961004)) (node (lf 12839366271999003951132) (lf 8560027917512914272268) (lf 12839366271999003951132) (lf 12839366271999003951132)) (node (lf 3277089) (lf 936845485422542896) (lf 3277089) (lf 3277089))) (node (node (lf 1237015) (lf 1008900882987483180) (lf 1237015) (lf 1237015)) (node (lf 864796144299262110) (lf 1103472078054785036) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7047274535) (lf 882786896731209748) (lf 7047274535) (lf 7047274535)) (lf 3424597)) (node (node (lf 35736342749213) (lf 102263037575222) (lf 35736342749213) (lf 35736342749213)) (node (lf 5973286921) (lf 1103503968455868496) (lf 5973286921) (lf 5973286921)) (node (lf 131407076245678) (lf 765696604954247194) (lf 131407076245678) (lf 131407076245678)) (lf 85771235524636))) (node (node (node (lf 2483200005) (lf 16644137080) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 1008911876090331200) (lf 97318390292645) (lf 97318390292645)) (node (lf 51133264076869) (lf 855758701897170952) (lf 51133264076869) (lf 51133264076869)) (node (lf 17248821441) (lf 7010555472807673069606) (lf 17248821441) (lf 17248821441))) (node (node (lf 1695903) (lf 10469851164) (lf 1695903) (lf 1695903)) (node (lf 11363716796102272647188) (lf 1008922873220038740) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690018385) (lf 855785093665898508) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391797) (lf 1044942878038360132) (lf 3391797) (lf 3391797))) (node (node (lf 10404224882845061103626) (lf 8456159284) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1153027620231151792) (lf 134701985955872) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1108016365720846502) (lf 82469277925398) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3514795)) (node (node (lf 11476983971) (lf 125351037075510) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035209) (lf 7674512142180183867400) (lf 128107132035209) (lf 128107132035209)) (node (lf 2007219) (lf 1044925280483049504) (lf 2007219) (lf 2007219)) (lf 1116987274648551468))) (node (node (node (lf 1122313) (lf 954848888547082268) (lf 1122313) (lf 1122313)) (node (lf 8707655931444491223180) (lf 12885770304) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 778323) (lf 6051198665889813790732) (lf 778323) (lf 778323)) (node (lf 3260681) (lf 936839987864404006) (lf 3260681) (lf 3260681))) (node (node (lf 14026940557) (lf 900814488306368556) (lf 14026940557) (lf 14026940557)) (node (lf 105016045559963) (lf 15033253984) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859683) (lf 675621313871790100) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 882809986475393086) (lf 3309887) (lf 3309887))) (node (node (lf 51129505521677) (lf 136347495530548) (lf 51129505521677) (lf 51129505521677)) (node (lf 55530505183301) (lf 1103478676869480486) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835899593) (lf 936849887629803542) (lf 136904835899593) (lf 136904835899593)) (lf 3342703)) (node (node (lf 125355869642914) (lf 15435874358) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388872717) (lf 828747002958528520) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 104459510726688) (lf 2023543) (lf 2023543)) (lf 116557561364534))) (node (node (node (lf 42334217805837) (lf 102265050841116) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 125357748158536) (lf 11879702695) (lf 11879702695)) (node (lf 14967005387) (lf 6272586616372495335436) (lf 14967005387) (lf 14967005387)) (node (lf 3277077) (lf 1044928579018358826) (lf 3277077) (lf 3277077))) (node (node (lf 14161207443) (lf 9150485875051465343020) (lf 14161207443) (lf 14161207443)) (node (lf 864795044787617948) (lf 16644030584) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 107598678076771388835266596) (lf 7674593213570546450452) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162443) (lf 999913472794493008) (lf 3162443) (lf 3162443))) (node (node (lf 2214846491) (lf 125352782102580) (lf 2214846491) (lf 2214846491)) (node (lf 1026930679425286276) (lf 1103509463866605616) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693645) (lf 1044917583902081046) (lf 7315693645) (lf 7315693645)) (lf 3187075)) (node (node (lf 7046750217) (lf 8486403096093294919738) (lf 7046750217) (lf 7046750217)) (node (lf 7449862223) (lf 6272631650169745866760) (lf 7449862223) (lf 7449862223)) (node (lf 136905775456441) (lf 8781397866791225835556) (lf 136905775456441) (lf 136905775456441)) (lf 1117002667811340360))))))
set_option maxRecDepth 524288 in
private def p28669 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18623c2c78d0c311db63c286188ed71e2c30c47698f1218622dbc76d0b6d1d8e3b585b68e631da42db464d8ec616da24fc731093d0036326800c8c8f191c00646458c8a0032321c64300191b7e0bf86de9fa301747e84fc18bae3f0231bc60d0c6d40de2f98f828c1717643054f3b8bb23cea79ec5d91e79025603a8094812301d404845118bb614421e9c07b07a507be02e81ee83db01740f641f180ba07c2111c0790445087e03c821e844301e41104f2780f23c9a301c5d90c05113e2ee844e824b016c092409380ea024a287c5db0a1d145e2ed85168a27176c28945158bb6145222ac5dd08a911462ee8450889b177422644538bba114a034c05900d118162ec86048c13176430446078bb2181a0a7c077029d3cd60248f349f47038c7d141f380ba07ca81ac28f1f6d1b7e03780ed02a604e2359c6c302e71d84359417182e618b40b846dd84da0a5a340c6810db90d0639b86de86730d0431083388e0f1b8438346858efe1a12819c06d019608bc01d808083d7017401381eaa063098c817c0dd054540b60148382a05707547924f8780ba3e1a814c1b7051a1a2a813c02b070540960db81e2a04706dc0f0502187ee0e2a7d2c3991f49407e144859ea03b016402480688ceb162c4f240a58cea029280dc0e50806030a7d3c027003a049243dcfa7010921a6434830d10f519fe3ad867ea0330c9c0d24123858a048a80bc6f50cb1405605684209fef0d347fb5013893a3ca23c0c0e520211c063c08700a02301e413e80c2a01f0374806c05d04fe030a805c0af01820a82441c327110540267fd838aa00f00c40425005815e0a8a801c65d0d5540061cd838a9fff10242cd4ffd8512166a7fdc00700c519e633c80a49ff302ac05e82a09fef15b41e7466f8cde02923b2c7870eca16da7fac0bf017a166a7f9c4c3082d1ab639b86ac9fe3130c1f98f308de31dbc3784fef8372098237dc6e10df53e9e7d380a49fdb06e40ee46718ce20292798c0a5082e3cc43374feb80a63ec27f4c0c70102018c7f3c65d0ccd084e16882129f9301747e44fe585020c7a7edc0bd1fb53f8e03882129f8f17447e34fe185260cb27efc30706513f763ca86d38f0e1b4a7edc0ab05453f6638d86e10cd93f5e35687370cd53f5613f82a29fa71dd43734fd184fe07aa7e7c5f91f9b18643b987870f093f2e36186a58ec21a92329c6530e413f2613f8f869f8f17842fc4fc58bca17e416381fd06511dd63bb87748cef19dc052471d8f0e1c727e1c5d705560af231bc5e9095e18da7e0c2ab05753efe0ca83229f7b0abc18782d69f7710142cd47918f261e447c0467b8cf61e0432d4fb98816166a7dbc4050185023606d808c9f6b0a3c2cd4fb1836e07727ccc5d705563ec2354c215014a3e6435446a78efe1a9a7d9c69d0cbb1dbc32e4fb185763db416b46d18f261b427d7c5d705763dfc2fc46658f021992794c5b70c323ca43b146578cae18da7d6c5d10cae3e027c7c5b71f1e1d027d5c7810d513ea60bf8155014a020c7d3c66f0efe198a046c075008a0232327c6fb014a193c33c46738ce602927d2c0a5071619cc37bc76f0ded3e8e0248f389f4301ec20080c28c93192405246818ede1a02324c6490ce91aee0528677052e192e32586ba9f3f075446a4f8d814a3e3432c4f9d85161a2e02e81ea8d071d6c34546498c921a0c091408f80ea023a7cdc55b03c51a1e3c086868deb1dfc37a4f998f0219c27cbc699034d3e560d280a51f1a1a627c9c69b1f231e0433d4f8f8f261d8a3aac79503cb1e1c3aa41df83be00540f24f8d8efe19ba7c5c0ab015a0c8a7c4c05d05163e1e0db81ea9e5b005c01581dc9e3b012c79647838c6a195e3c886570d9f1e0c30c431d8bc23c7218dc31d017a0c6a32ac6550d9d3db67b686d09f0b07040e185cc9f0717642ae86028ca7194c3bd4f818bc23dc27bfc7730d7f1e1c35f46518eea194437383289efb030425d4f7b9e8200b27bcc5eb0c6d3dde19582c91eeb1b8c364c7930d913dce0d1832a9ee3183431b46c18d820cac32886e69edf1e447b6c7930d793dae15e8f438c323d0c36045fb8ba217ea7b4c2a903d20b1a3b3c7670b6d1c7e3bb871e9ecf194436682c88e4b1e4c3924f6585d60bb415a82209ec71ddc3604f6185f618ba7afc5c10b7618ec3014f5d8992109e3ba87770e75107620e80af084d3d6e2ed850f0c5211327acc5eb061a0b1a7abc5d508d210ac2214f55802600a41be4f53837606e41774f5185d60bbc03c81b9050e08827a7cf4f0732313a305c63b0c153d3e1cb839d18a13d3617a82ee9e970be43174f49833604927a3c0b5017600b27a2c5d30a021d1630c87451e871ddc3c44f41837606f42e64f3f8816030a79ec63d0c153cee2f986088e671dfc3994f3980b20efc0344f378bb2182a79ac05901c201a2799c059077a01a2798c77f0e213cbe141859c9e5b016407183bb00d13cae30c83290f0a1e1c3724f298f261e0a793c1bf043d3c962e885f909f63c8e3b987438f0e1d0a11bc2371e43186435987610f153c7e20c841b01853c762fc86351e371dc478cc7930f213c5e2e385c30a7614d414681ea9e2b11bc789c46b15753c462e8855508ee17f2787c5d10bca17ea21ac433086a00b2786c611055e0c0c16a41f3837e0a140f949b388de11c44d94f0b83d208222fbc5d10bed) (ReplayFast.packedGroup 6 0x1d1c27c4ce380ea01e403b8c7f1b0e056c671514b8fc20c3c41c513584c23d9e05980a70545339e008802303c51f3685185708f631ec42be87cc991f01d403b8c8f19cd33c62f2914a991f44d46788159191d362e7b3879699cf339c6c551378d8e44da8a5c2c90bf6452632a877ca28f3cd41a151458042004408e51438afa1f828a0c2ab1ed533266d58ddf02aa332240ec81308e6207289fc07500ee12a40bb513d8ea61e5a89dc0b3014e0a8285cd0b90ed144e68678442a26f1df42fc4ce799ce056c641513582a60554634513384fe44aa898c051012144be2eb86bf0e7e08cc16041c7838a071c2e6512d80e209a433b512b836e07b2894cf4f05fa023a893c4bb224b02ac211512381ca108a890c0dd0482024288fc19505ca053a88ec5e70c69446e66380391a2d44662a78a82a22f15242a18a7e8f231e443b851159e4617e2889c4e309fd44467e68f0e9faf08a40408fd71fc504e60c380f10271443e39e87849f7b01047de510d80f20a1c061467b87561104031867b021d442e02b91098a16078a883c0af015a166a882c2690366089c10a510387fa146c1c541938326423e07d812482cb127403f83eb211e0592880c571054b0c0410782e8853f0a94056829ea1ff3d8c37350fd931643ee2a8897aa1f343e41a150d5894e435287cd05309b943de8778301067943d627084faa1e710ac2338444a1e31d343a050ef885643ba3cdc73d0f3543be2338637088a43b638f8796a1d712a426b50e98c7a18ba873c4a70899439607a814ea1c71134870c5c70a1d437e1438320a1bb10c422650db8816167286cc0df0845435e31e82cb0c0d435626e84d70686414c19e43858bae1daa1bdc37b002e0e12869c6030b821442868c2a90d8e0aea867c7210f0943362518431089d432e2bc9098a1931c743a184f90b62110a863c30705b1431623985faa1870dcc22a50c185520c3416450bf8ed61d642b946d58daa3d8c7e150bb88d642ec22250bd894a051c2444f5b86e63d6a85dc7210ef617ea85cc71f088942de2f085faa16b0a1c18f50b38ee617ea858c4eb09d200b284ac497212942be2188486a15b0bd431750ab9fa60caa854c119089d429e0858164a14b11ac84b50a38eb21daa850c6190b4617ea84fcfcd0bed427615582daa13706e4110509980e601c484850979f9a17ea348d0930d214256037806d02c7068c0b150938eea17ea848c4e30ae53efe14382e51f7d423e3858692a11b01cc1fc866ea117004c0ee504b834a412c040508980a2023a843c05303c542160ad8080a107176c0f15081895205ea83fc037072a0e2c80b80628b330a0c26dc4050b31135626d861f09a941f6040904b034d41ee0708f3380963cca091c18d024541e6066803d07be021283bc2a120eb0304210507381ca0a82838c403097541be06084229f5303747d4506d81ca0a8a835c3f30cdd41a602d819901850cd619a862ea0cf00c41d383df00c63f9e7f38082a0cb1c6c20b4fa9849e3ea2831cf75065141860268090a0bf0664140833106314176141829ca0b70394210505984ea19ca82bc2810545415618b80c2a0a70a040ce901aa0a3067479f504f898e104a826c0f3024940d60cc805b2069412e332869aa093126430c504788163fa279fc28f1e7d411633e8666a0870aac16a50419f823db416a503f87be020a79cc0e31e71334628f8cd0a07b0dfc01581e2a0770aec35f90398dca0ca2803c4c7034d096612c82570c5d400636886ce9fef00ac1bf4ff38ec204327cbc66f1f2d3fa6147859c9f7b11040874f539ea6077233fc10f0c8f19fc3234fad868e0e2a12fc045011d096e12f862b04b53ea602780909f331d1427f4f7981be023a334c0f102fe198c33486850d3e04e40d282cf064a0c627a7c0df01210d4e1a983510b993d26147832090f705440474793858e1b2435e478f8f0a1cf4264478d80da21ea32bc60d0cad1e2e0648fa8842701c4109478987e63fca3c3c0731fed1dfe3068fac8eef01b47f4431d8c1a0c723b7c5411e9d1db61f890008ecf01b480347618c223e623afc6111f791d763068f788eb7016c7a445758c1e15d22b9c60f0ae515c630785708adf183c2b744fd8ba613f227fc5d309fd04e60378138810b01b4042421580e2085209dc06f027504fe037813e810301b4040413d80de04f21e6c0730799020e0368082810f01b404342bf8bae0afa15ec5d705790b062eb82c0888f175422344458baa111215dc5d705750f3e03983ce8bf317442fc46338c1a18ca16ac61105a90b6e30882da85b3184416c42d78c220b5a2fec5d10bf9110e2ea84428c6b183431a46398c1a18e210bc071042d14062e9850089f3174c27c44fb8ba613ea3a9c7770ecd1d3e3bb874e8e4f1ddc39346cd8eee1b3239fc7870ed91c263c387088d5f1e1c357468f8f0e1a3a322c76f0c891cb63b787528dff1dbc396467d8ede19f2337c77f0cdd190e3bf86428ddb1dfc37f46eb8dda1baa36dc6ed0db51b1e37686c68d6f1bb435b46978dda1a5a39ec73f0e791ca639f87288e431cfc390470d8e7e1c3234ac73f0d291d663b087588ea31d843a8470b8ec21c2a37ec7610df91d1e3b087468c9b1e4c326474d8f261d32370c6e10ebd1c6e370871a8de71b8437947378e6e1d7239ac75b0e691cbe3ad872e8d3f1d6c34f46198f1e)) (q (ReplayFast.packedGroup 6 0x453474f4effa2de3bfa8cec05d07360e7c0fd8e6309a2397a8cdcf0519de465402c876f071a00748cd8c4f18aa0e3c623918d2306302426e805d00b2305431f914d03ea30a28cdc05900b60e5c22e8bcea3331e447e35197872e30ca8cac38d2189464e1c88c48a32344dc8ac518f8456306a8c6c01f001e112c1be518b817202a41504f059e0a207a8c4c7730d7e4562862c0bb01521082782c4bd08da3c12105c6c30d4a082a782d0c500b202ec054838d1e0a1094627518789c615e427d518589ce1442615cc2b182d46062b4856709ce14523c5c06f0f1543161cf839523024314782838d017602a402e801d084a397c778918303ee38ba8c1c50b210d46061cf83a11e0a0e3405d80a9084a3c02862cf05071a02ec05490c507421094693453d8d7e0b0229cc53d0b8214e2862cf05071a0e548628d1d23021fec2b4518180ba33fc28581f719ed45fe02d80590265043e0ad810ea2fb1784319431f85ee0c7a8bdc34d079945e63b991758d7e0aea8b8c1d51f8141160eb85810a01043e0419045021d455e38e87390926132a784c2f722ad3c1620788068f5316043d44e6b8b0a18ba3fdce6b0ff535de21584428ff71fec02e8059001e00746298e6303ee07fc71a8f0522ea078a3fdc05b0ff60b2c7358f088ff735dc20680590ff645e41e4855d22e140ee154903aa2f335dc1cb87fca2eb15648b8507f868e41fa3fdcd77081a02e4054805d00b60164007801d0ff60f242af81e3054645d48bbc45d178945d602e805b22ea350e22e8d42a2eb017402d82011a7711746a547fb9aee0e5c3fd84c700ba016c22e8d3a9aef39ac6bb517383aa37ca8b8c7e303d220ba8b5c1f503ee30a2408d15b05751f6e40881e90fb535de8b582cb1aee01747318eff17a602e40fd916fa0da3a926bbc05b08ba35dc05d80a908452f4e02d805918a611745e9516d8abe078a8b5ce6b1da2016c784c45d1ac139ae05d80b7097539a67848e690a3639aa784c51f0a4a3c228b4c0bb017201742f9859b0a79459e179833ca2cb0c343ae916386524586375879c985707d46155157894a051c0ba514f97e207f45f9514d817202a4151514b83fe081c6e0514585e60cfa8a1c4a50c5d44be0fd81f71c0d443e273853aa1df003c00e81e2a18b02ec0548424a107189c84150ab802a1a2a7bbc18703123dda830c2f505d540b623788ac9b93375c0fd8dc88b3f02bc056859ea0033e143454fd784d23f5a7a5c0a9014e0d3c02a802c9e5303fc0924dcb81b601a2696d0ab0bf933e63b587590add13ce2e986bd0d8e19343be84f30bed33be02d8059025d336e67c845d19b53396179862e99c718fc7a54ce18b660afa657c4e309f1323e2d385a91a5920e6315861d067d20de24990ee904718ac314817720c205d23d8c4e70f6120662c1807f0ed61c2c1f5481386de0ddc0164805802640b2400c30d06551fd602880948fc3175c8ab47d39c7239242b68e528f7b1da47b182ba8e4b0dcc1e3421184221fd216dc72508c9084616d82110fa618fc250807b00ee12342e186068423084441f47b18ab6143a3d6c5ef09ca3ca216dc21105b620fa3d4c1d30a011e9e03d8077094a122a247c0230d150b6e3e9863d0c0e08ce05a80b100f601dc2e184bb091d08b688784ca84231f9c6c287bd045a1f4c11987ad0f4e2064108857d055e01d403c849b05b632bc0aa8dca8f4f204c3de822d04661e9c3d6807b00ee126c4028583091620e48a58c8e8f4f1ef4116823309421f4c3d4880100fe01d403c8caf04221f823b1c7630f471c84221479f8932425a119d13f104508b63de87b11b0a45343e987a30bca1744308807500f21e9c24984730f3e17ec3b986bf0e7e3f04119822d195d1e8e03a80770f460bec80047df85f601d403b84ab02ed1ec63d888371b0a1f7a647c4ad0efd20de3de85e5092e1744308883719171cfc3b9846f0bf520de2c1914e8f631ef43e9849708e620dc390843b02a2184403a802100221ec4085811d088a169c2fd8c67225e1dca3d8c473092e174430887e71e1e1dcc3d8873e906f1744308877b0f0a3c3c8a1482b99de33940aa8c668fa73384165883f19c61fd43e987bc903b0af4363877d0bf51f4e8b080b300461a2c198833705f201d403c87e70bca2074415858504c6072c3e98fc1106e176c31786c70f5a12ac254877d10324314411483782a24512415c331103a0be403a8079004620ac843883704c5207603a807702e21eb46458c8f05a2207241bc5e50aee20dc8b181d50fa5458e27185511e49458617c915f80ea01e4130825b0b0a339a8aec4fb22b71d1c361515985520af2671cce30fe944fe17d913e967704140bc431d8ba20c3c18e481d80ea01dc59d8c8e8fc3124430885d10fc2179425184a1103a20142c19096a2af3d0c7e05155816a02c403d807722a712ec24551518ee61afc7e04ce3a29a1eb48a68ce3228b36148a24ced89c613ea671cc8b042202cc05883232296323a645c07919c6322c0aa815919d9322e671807500f2318c0a98c8aa29f15f4402514d85f601d403b9001894a05da6c2c07b00ee128c63c4d2d888a0af466cc6c70e4531e6218848c96772cec1628cd91a5a056c63c4ce181620084092452b8a56173259dc07500ee3614670815b18f90b6e308807900ee0b6c59d9000a107420c1314d878ed6) (ReplayFast.packedGroup 6 0x68c40052b3a566255c24e8860a567125424b885ca563256424e8862a55f128c21892ad80ae014c22952ab8bae4342954c30d1e551d561498f2a8adf162c2b7875522394a9e2eb873e8ca319442fc503b861a40ea88ac579222a32ba94ec56f0eaa4a72952c5810e7d1e8e3d18748a5471d1465746f98e6e1be2950c5c50d1614fa94bc6c7252d4a7e2bf836322714a762c585e70c6542ce154876521654a6e1b190c8a533074c79252978b520aea913c1a3244d4a562dc85bb0a694a4e314861d09ad4a4600a8fd0a51f12bc319528d855217bc326528b88de2ad2944d15b05814a1e25786568e471c8c8795229a452456289cc5d522714a16271860f0baa0aa42f5927d0d861af43a3864d087a444a8bcd1791e1d49de17b814724ed4a0e3068618a503013c04a527f83ae49f615482baa3bb129417b91dca2df45bc30c4cad83d232b2938c57924e115be272858b0add49ee2be857b119947868f082f724f3051c0bb5277891216f431750d1a1a2186293ac6c7057d49ce93985810afe241a939c9210b062a8a938c57d0af62412937cf210475228e2398899821648b244bc899151a225c24a88a2951b125c24e8a8c91331264249849b113149b6027808e910f28f424e8886a4d71d243a586c70e42498c15f526985220972933c40109a548b6647922ca4cb11cc30785d5212d489e1869226a4c716d422352618af615e45534f7f9efe17da92fc6c9058d49760e582baa4b710041e945ad8d8a1b1c39086190b5a111a92cc5d7212d455e257915721e5495e2338ad8845b12bc11652558782012c1e4525381820c82928c5790e7d493e34786e4a49b183c271857924971d1427d5179855245e267cc60f09c615e467c52498be614fa923cfc3057a0aa44cb52458f361322921c0bf0641424e2f090928fff13443ff5241895e207a8c0d1810a2d48fe2f18c8aa47b038c034523b85520afa91cc5d90c7618ba91bc5c70a6942462bc9090a46b17ac1868634828305040bb51418c22175c8a052338e421d22905d20b0f2d48c623a8a78a45f3dbc31a522d8bf647c63b986bf0e3a47c2915c5b5088948a666c8444a44f1b048ac52018c1a4802912c55909ce487a911c10b117548868678446a43f17cc29a521d8d7a0aea6e7ce871b9e130c745521b8b162a0a90cc58b15b9485e2c58ac8a22f162c4c0453d8a7a1dca3b7c76f222d48561809198a42712bc8b2502b8aa240aa7e9c32d1fa617e285dc42b2175484600b81e2a41f16e4317520da38a04ca874c29b04c942762ec90e89edb42747b68fc08f231e442fd457589ca162c2ba50bb821642ea8c4c55d0a6d42ee2f190ba9a33462478747238e461b1c8ac4d1583b61452687cd0f1a3218c468a520b8eea3f1a904c8c302162b42903cf63057948162e885d512d5480e7b19158a4031cfc3b98fc68ec30c1c3b051ff8ee617da8fec5d3217d05860d18160a3f706fc1428222a3f314fc2b051ed81ea04725a3d1ed097e131c5a351f78af22b0a8fac301067d42fe3078579217d47ce4c0858b131947c622285b5057942fe27190be9f9b3f342fe51ef8bc2179449f51ed968a130c5d251eb8c1a183c4c451e992f646962bc89849033127440c507d819241f28a5c0d52349420e31190829faf032c7eb4dc9a29637228f3c0cf034d449e201912682cb160c0b24f3f80ea3cfa8cac03b232944660c5813e8a87150c88c503f819a40fa842c0392109419e0669066842709cc109478981ae1e223c3c3f70f0d1dde0188776a3bf12948ef51d1894647428f2c1c103dd46b61f791aca34300e48d051138af2444a8f1c30d0eb93d260ce8f48a1e7124c879512981be44a23b3c0c70ecd372e0228dca9e4f0a1479351e1a3ae024400a8017044203041e951df828e122a8eec14723b712242e582eea3b301bc038909ca3af02b4057822100560f4a84cc83521321f42851c40b0512030a84cc5d72132183c2bb87bb0ed601b4038817303a208ea84cc60f0aee161441490a321314756306876aa3a7075c11d51d1828e46d28e7c5c30c0547362a381d30b0243d28e5c27f03e14726013801303c5471e0db81ee9f6301247d851c5a09a04d2049c0df0125470e204901ea383014c08e51bfa37a2ba42bf8aaca37b15ec2bc8aa4a377129c2274ef581ca13523b7cef50edd46e607082a29ea30bbc11f8f50a22f3bd4628839718a929f6540911714f93cfe02c80db1e7d46de02283bf1b95097e06d825e83c306e40f051b5886212228d9c19721c946c62e68353235f13bc01651ad86920f541e651ab86460c8417982ee8b2f165c42281d51099165e0e881d310c516562ca80c10b2d46a62bf84f8901b11ac237880ca34b056c8d2512d8c663c6c2fd46ad9fc61ab489651a782b6412e064904a89a313440828ceea34b08bc04051a384de42328d0c15b0192020a8cfd0cd06f9043e01c80c9021d46561178084866b0cdc19a516f8d8e0b02618c39f072230c2782c5e30bf51346268805b00b24654782845922dd46762fc8f7f0579466e1cd8ecaa31b0e541d0839f1ded3bd61cf8ef4a2df118c5e84f0580b60e6c1cf84631ae93bd61cd83a11e0113461c68cef1e0a466c1cd8395073e13448c68ef5099e3bc2268cf0509a2466a8a6c58103ae0b0477fd15b0a011346268919509b913468ce863f01720e6c1cf8eff09a2))) (q (q (ReplayFast.packedGroup 6 0x254a815c193025d3bfe77f82ba9f07075c96d4ced828e123259dc0ad01560c822a2c54515e9262625691e292f30a0419049678c1a183c56747ad86c61eb2490c5f30c763e0a3d6c36114d51c7e38f93370e3e259c3d6898915d611bc3d689670e3e2624575892113b225e44c7c1d122f1262699c89890e3e1eb499387ad0e3e263c237860f05ee051c1758301249a4b2c2f085d1250d25c6154897095c3174491f49e7895642a24b8c971089d1c7e99c871e92e304147b5492fa5ae13ea38fc9890e3d1ef627691ae8e3f24bc38f89711236075c2c087bd15c217842a892da89e7179427949718f7a178c2718579205624be38f89710e3e23444f38b3b0bc224ba59dc71f12ed279e38f896712e924be2718579125d1e462f087908e3f26244c7871f05ee051c175846f060218dc849879685b70b6c3b848119022444a4c7c7bd131310c498649878af233b2497c55125311d8e190828f051614e238fc7bd0ba21eb4569849308e61c7c49792d10ec6262238fc7bd15a611cc24982f7028e0bbc10784a50ba2183c2bc8769217e1c7c1e5848d0852437a3dec9670f5a1ef4577492da50a4aaa3dec96715c6259c49891db130e0a9c2498967125a174c57e87bd131d261e8ed8967130d263e4b3898a930f124c49685d315fa0bdc0a384a505d60bbc180820f131e4c744c389e703ae2cea98ec2f7028e0bbc10782eb06021294249892d0ba6262c39f932b217e1e542d483cb263a3dc24c7c98f265e27b299cc5cb261924b62c085791259476e4b38ad0967712940a385eb05520bdc59d8657041e12b48ed53378f5a2b5a99ac0d908291d8e0eb90968d5b09a435644f38ba60aa4326876309e61dc415d84f70bed42ce2f290b29e470fe41e649578932255a4afc36312bd33b62fb8f2319d94cce66c8446a6630d8c1b08a68a4334864572532f83ae0aa459d496792ce1eb42ec863d094a161c672532d83aa2362995c1d716754ca68f18f6f9ede49f28f0c30d127915c627185709ecb162c4944967828e0bdc98685cb05de47847b28966a3c312940a391e109154c36252814705ee42f42468f6526194c9e2498ac2a547183c951504583ae411411d86b70e954c8693e915b19d94b860eb9273902233b2938c1e90a511ef60eb87bc98f312ac0a38c78a49b49c4939509d8ba64932645c28d20011eb617b8147094a4b847b28c8b25c21eb425282f7213a051c9904f1b8bf63c6c31a441f817e107a79ec2cb1e794c962078a38a5cf4b9447e52cd80a205e2902c1d125554446409850ea1bf4b9c2224c8b92ce172c986848c92cf0bbc86f82ea8f5b1eb44c591d10f5a481455692cd2646259c23989850c1e44424b3c9671272183c6455323892a124c4aa53219eca208c05784baa59b47443d689710c1e258c4ab8499240a2ab485249c38e7e1e5431947ada3a20bdc0a392cd1386242c9908ad10926175c57c8ab113d2183c154846708561da43d691391ec62bd41ac835d24fa2a240e5855b0a252bf6306860f15f94c864e18ae2a40f101c1e949c3a3a22ab44e19321092611cc90353219e2a2ab498d920693872ab48e889c3153e126478a92069eaf0d747ab5207828e129417b92e7240d4c7e24c8a9ea5c3051c25292e109154c7625691dea637125454a5111a22224f298cc6cf1e3245f298bc2a91ed54c5630e8516a4f7139c28950a58bc642927aec2a90ed23d8c97749c3a3a22aea473c9c30b0615ec47349c3938615f4470495b9eba17ea469d27b12b6234a989c01500560df284bd0a10d8e0aec2d785a9212d4bb69768a9d0b06246a988c2a90bca0b1a966c5c909d64b32918c29306513d960588f64957b01dc00c930694df29bc233846f262129ee98182e8843b00740e4821d018529be537923114f529be55e847114dd29ee2348a7aa62311b453a51d1a5ea12ac21891d1028e123420392fea61f178c963530d880e12ea985c55512a54c262a589809f9b17447e6495b8b06256a983c2eb05da01e49814ee580ee01e417647fd89a21ff26f0d3071dca131c6f05307898212fc6ee53059bbe3b8c2618ee6a6070ad415b802ca60305ec06d812e9ed7175c7b550a18efa428297fc34f07a54bf657d857d12654bee0e5923a955b2ab42bd857d12114406272858b22024472485d2fb0af615f448552fb925a160c55752f98ab2182297bc57d11d14bd625592d2a5e704640bd52f1854e0aea8b1d1630c694bbe0e882baa5db15f448e4f65817a06747b252eb8b360a3429d52e9a46a0c348b14c8b8bca322a960c20f25812cee2eb87690ed63d8c0b982bf047601f459d52e7820a05d2972c1d124f94b8e2f29258a2af119c8ab52e1894a47848ee52df805a0ad48d84aad955a160c49552dd892e125444e5207a40e168c2d7881ca5b73f1c96ccf250ee616cc8ba52d78b52204296ac53d0bf94b4e08c8454a5a324bc2c08aeca59f456c87a4161892e0582966c2ef05d60a1c11052078ba2481a965c5d122222772964c2a910394b1e2e89096a58b103c26452c39c9607ec619509f8ba2427a960c30105d93f4e0d18fd2a57f3c8c2fb52bd894610c422690cd25770d3c95cc05506fd481e92c87690b52481a95bd289222522ce4598495092e226a444d2b7147e127444452b7892a125c44248b39532127445648a191422a8424e88b29143125424b88a0a56b) (ReplayFast.packedGroup 6 0x19749d093a306e6106c9d38331201a117461f8c4b182a0fdc13b866ea74f03d403b862b00fa0cfc82a911f003a4e96843825b0b0d4e8e253863f09ae120c315840300da1084072833f223e11746148c4b183e0fdc134866ea6fb18ac2bb8585120210843bf80e523e9369e08f815508ba4df25f0c19b20990cd631f84a701924e440aa939f09ae05442ee8ce5236618bc19284bd066a4e8432f869f035605f40c1818117c241340994d3582a2369a5f0c32f17b704a469a43358c7e129c064939102aa4e7c26b81510bba33948d98ce30c5e015419284bd17c2060c0d586a10c964e8c19a8bdd045208bc5ed8fed17ad0cd62ee8334a0430d3481053a3a7460cd619a8bdea7470c9436e8bdc97c32f841978bdea74300c4031537d81922fa469b803103024df40d5539fa7224e6a9cec0ab017e10829cdc63f094e135c097844f2733066c7944a6b88024bfa47fc8ff00fe29aa9cbc63f14db129c26e4901920201fc536539380264e4a16bc2af05ad4e56038806f18fd4e4e014837e93e700ac01489f2a72318fc253938f9e3a13729abc04903c60774982c5850a1d4b6631d84dca00f035c80352679bc24c12930c4e70ab21442142c1bf050a1a2a7eac0e11fa9490614190051e5d413e1cb904e8df31be42c8522d87fe0fd426451b5851a07c289ec4b724ce121a859c2f309121234203834f20aa4c1a6d3c15b02aa344c8d98da6925f42cc2d2892ea1674b642fc4d8b8216126c91646538ca63c126bec5d7216533561f7841497a7171c244848d06ae481a575d13d1ee12abe3a887989083174424e9200903b18ec301480d88d64dcc85b480b8bd6362c3ae47ffa4c22bac2bf8aae8fd33e140f747c3806603b40a980cf02764d5c03147af80f20a1406147a181da05fc09d47918802023c00b83d28cf700cc33d4691868e0e4422083668d03128c8da44d183aa1402230c3730b0a1ec2188c5e91b1618da05dc0bb19dd0b6e2318d58817702ec4204123828e172c17540bb817602dc25d881f00ba006c007801d024604740a884af17a61fec4068e6309a207ec0fb8ea51c6a0774112824f0eee3352091c81f017602dc25d805d00b649043fd85e902461f542378e631afa118416d87c282471fec218936f103e048c3d7881f092e1fec30681050ffe0dcc405882d0afe3dac15487e8824717a421884a3091204dc08280b700ba016c00d846f1cc635f423082db0f420544348814f059e20743c882ad04ee0634091868106211e8621889e70f411a463488160a71b016c02c82cd02651ebe4f387aea717125439f4eb58a4a3ad29c4c147270f0bdc1755385821645629c1c2ab05ad4e0615782c685b71e4416282db1e094dfe06781a526fb3ecc031537b816e0164165920c8e8b1d148d45379a46a4b2c7ac537788c6393a9bac2af06060b1a9b9c773232b1c746bb482586e64dba406c80d1036119c412514b8072452a676c4a519d915c62bc8570957b004455e4a8d89362a32657c579195d3cfe0ce8f3e8197032c8ca53718c7643aa842c0c921090516252814494cb16145324a2f8c1a28ba9b7c4a321b93f162e88fc49eef05fc7bb50d58c7e43529b6c3a7006e018a9b5c0491ef54a962e992a48f3713243cd8f7085370a6c14c80c29eaf12647ab437d80aa0df29b4c21905d94d9e0d1849709954d9657c857b156143a604490e8a6c701dc03d848ca6c34634623839318a94d7e15583070d81040e2e185c502054d7617b80b101660c8455e535b81b602429acc4e906e2143a9abc6870cb54d5617d9080a6a715ec9a8c49515c142d685a819502ed299627581d90a2127b64f68a64a69f00b40a193068f1f12bc3c7534d8232135c0b88481089d48be183922f1f814d2e25684d6a69301a4097534585564d129a3c119219928be308860f145d4d061b8843308a5410e2c1857d14813b063188e149d7b083c8214e6f80ee01e41774e039d563af43188ec0997301ec9a04cb3833a0baa64ecc9d1cde32e41158e0c993b3274113822f1965327664e82291c05236e186830711b54d1618382d6a68741c424551af860624fa0a2c145235d107e055841ea07f00f481f508b804e422a9a0c34f005908562b682148d831b0415d533f986a3a240fd8e4ca67b0a2c0f6533b8976121a99ccc551d4e07ec73250c18bd643024f6ca35060627b299bc30706553d1e2528f46a5b73ac476886311da93d1e21c81451e8e4a1e903848c9e8f1294943848907a605147a352d7881e0faa4d7d2d7135d26461838990a25f160c11e4c03a5b6300c8978df4a65f0744104532b83a23f0298ec0511e9d4b6e98e92daa25b3a4c62081fb1cb13c6e2f08f1a9fbb178489649fd892a3f724d7c9fd061e26ba7eec40f09990b661838f711fba0b6298ec20103ea304261bcc371d1a07ec728530d822205c208ac4ab086a00b408a844e9bb33ac474483271bb14b6e71e912f184527ce15c8352934b27cc18789a4a5af0c34183899ca5a32a2c2078ab2a5971b343cb5299895248e207cc0f701f217328bed17d1c7a07fc6115287894a121a942d1511f8d3dbe7b79234a47f07a47ac520b93d60c0c51951db811205da8d7c439091145f60fe820718211e7e2e8846b0f3d437e0ce8320a17f25742078952a153482c8be5055862a4152269c4ad09a5007e007801f00b20e0c1e3509388e2)) (q (ReplayFast.packedGroup 6 0xb9c2e64107855a041c15e5269892e1cfa820c5db2081468e1b18caea31f2c541cd8ba092bf257c4b551758b7e189c311807900ea39bc1308210a2c345d42d984fca29315fc497513781a603445bd500da01a14da88fc1d51589432610c82e8a18b179489b927ca0cb018c8328660a0d325bc0e988d0a0b707540e88918a083093c0ef503d8b660aea80ac0631f6606b27fbc33f05993e3e2ed85d90ad13e0e2ed804903c606e40ef86270c46372c79a82609e7b176c2ee8ab503aa258a6c4c5811b1113e67c784f8973f19948d04b43968e2d0c26084c7173d3c36069936c9df715e49514e8d81be036c1e4469180821a42721c5eb0c1a0c3c3c14e1d83aa4a126e9c5ef24e136c67e5932e8e9b0aa42f781e925de14a43a686bc9b570c0c7868329041e49a26d3c49b1ed536863088f2a9b2b0aac8204d8d850a14fa6c4c1d7125d353e86491fe9a6f34dc29f4d4984363d3269cc0151fed34de14590009a6b07544974d338b0a1442698c30f0bca152c61591491f8d32ce0cb8cb2985707a49c04c0b99ea30ac6054cf599ea07ec0fb8e1099eb37f41008e4299d7034c0678dd299d3034413480a4995718a43158176991b00ac011801d002a0bdc53d4c81836e421a625c5e10b023e0a60fc6290c5a09825e5c04526b5297602a844c85ab0c3c15782d493f3102c7da497d93f225f45e549f982b62f2a4d5ca5d13f20c3c4d54bed8306035c33c4be58512088a5f0c5ef03d24dd25edcbdb1c3a3a340fa8e5097b72f6c10181f91c792f6e70381fd1be920068b0880097a3175424d873e979732340a98c80978b066c1e98029024925f60ac8d88920333d463a815519d520e648088389277056c0ac8d8c91cb07440e9897c918f231c49d81d111c9231e0ea81d3118d24062a5855115cd20e6577854715e91bfe2a98aee891f123c06146a183f632aa05bc4a7016e177431f939f178a20e426b8ce517c10cd626e80e509ae04e62018420816f20e45e88bcb178a0c9425e80b7019206b434d86650d0e1bfc31f84a7273e137426b8403272218ac82d8343067e2f94167831508422fb45ed9033183e04e419a82e50d42240260fcd59073e2f1a5edc055059e1a1c5ed8fbf066a04e46a4839f17852fb602a850d20792f6e03e825b17da0dfc2838bdb10a52fb603e825b06e2161a5f5c02506fd2f96253863f09ae2f8622491b309192f7e018808097b701f464e839d073e302a41cc4a70c7e4e7c26b807d0682177426e8bcb08060bec0cb905b0c5e20e42248bc519da100c80a832297a302dc5e5939f023222525e5c325097a02dc06481ad0d3a197437f863f094e4e7c26e9391071a0dcc1dc93a11796046479e88b70aa2230a5e5cbd508ba31525e2c4a70c7e29ac26e4bc19e82421a5dec0f102751bfe9cf93910252129c37f4901807640cc8c780808dff18fc48084d686830bec0bb432f838e087a05bd39f06824e440a88155016e0e349cb863f064a129c25e85dd00aa135c201905b065e0b3c1798ce5062a0d0c8628129066a01dc07a911f05c6415424186a10dfe11741ce8bd50a0e0dfc1a985ff0ad11bfe0648bd1189630a460f818107ee08a435681af036a1a2c60a46a182520e34064807d0dfe06ac0c086a10a0e0e7c6ac82071afd1bfe03e869b0e020e3488386a10a0e0e7c1d08efb1cfe1e1c78346a180aa0dfc2c3802b210e096a19ac129019212f419a818103561a64350840317ba29ac2cd8be523462fb2197c4a70c7e02dc9c8815102aa0d0426b91b30dfe0cbc5ef839f1a691bfe253863f09ae05448d985dd272e02dc1c6939102aa100c82d862f068604a419a86a108ba2fa2350c055071a1a841cf85070dfe0dfc015918286834e4431f84a70682135c55ec1331203066c8e248ff880210821a0c63f094e0d0426b452d8a5a17321a0c0b702b605549c884a70682113c2408bbd073e33a21a0c63f272e02dc1c681510806416c19f82f323664e5c05b838d27220554201905b064a12f409483408dff2fa46d082011b291a86350839f073a2faa350cbe9074236c21a0c0c900da0cd40c081ab0d3e11741c38dab1b4209b4052433597820e7c69b40b7866a18ac9cb84a70c7e4e7c26b844902be05540649391097a10ec6d380b7068604a41a08bc11a6234dc9d0865f0e5e11e435083b9040e34e2350c403095a4df495e848c868318fc19a862b016e0d0c9cf833f094e135c0ce830100aa4e5c2bb84ad02be054403e807701ea439488f831505960d0478f86a10b0a40f412d46a192021dfc47f434180fa00748628373274902de25e832501924e449cf80551b4e4e5c19a862b0aee129c31f84d70806057c0aa815100da0394210836d077202dc9d0865f0d3e06ac0be81830d4201dc806834102520cc46b681ff1a9d1a86192869f0356060c350833117b51a865f08d3286830cf4099828120d102de253863f09ae100c07284bd087602dc140833117be01dc189d069026502de192833d068202dc8d98129178102de1678abd062602dc0cb9306868304a45e5431381ca100c806818303561a74350869f0dfe0d04189826704ee406c02d8bc4862712b4052831307ee0ff430693a308f2174498c53a397d2120c6254da7a72e0cd4253863f273e135c201815101924e440368325097a047c0c08da700ee065c07a90e5090604cc0d5869d0d32) (ReplayFast.packedGroup 6 0x12f425d409b8136027c63b828318ca0a3463081fb27cd027e07f80fb18b6028c037809f07fa19c436a81a081ff03ec62d809b01fe31941408c6904fa318c16880a301d21a1c09f40ff9456318436a8bab004e03f407f8b1b040e31d40f785330a59028e07d8dbc813731740c48c6d044203ec62d817f01f6316c037809f0042006c9ef80a3018603140528683013631a407493e1064506260c58c7707f20f2c010801b27be028c06180c5013631a407d8c5b01fe027c0748189275e31ca0c5c0a30b350626037818b014a1a0c19182cf2231028e04d8c6903d6318407d8c5b00de03f404f80e900422c6458e80af07da06c40518c6304e231dc81a840b081231bc6398c6d03160d3405286730cf21a0c37b8707223204ec0c483cf079a0b4c2918527044509c65158c6518ce417c1988f4d0539088e22f856b202506c662c81a1a7ca2eaa051c9f507da02bc04d8c6903d6318407d8c5b00de027c0528683014631dc5158c65278e0a8a0c4c3ed27960e2a051c0e9004e102c63980a32231026e07d8c5b01fa03a401383010136062434181b1081631cc88c82d1034106c604d81eb18c203fc07e8021163606c42958c7527be07f40ff8c6527aa2eaa0d8c59d0135062604d81b101f6316c0c4806f013e02941f8809b01f6316c0c4806f013e07ac63081b1014a008400d93df07da030c1fd8c7318de406c0718c6503f62eaa0d8c01b00424f7c06293e901861014637409b81f6316c0c4830101fa03a400d8021004e4f7c63b8223018a4fa40618c6f080610046398c6d0c62026c3828787034306c4631409ba7d231bc2018c7301361a0c39a813b096a068462e422398ee0ff463381eb18c2149407d8c5b00de027c0c486730cba1bdc09589f720122eaa110c02907da0f4a0d8c22320c20882051c2cf0445027e13380270d16099c630827918ee166c630827718d2099c9ef832304f231dc2048c6d069a102c639801b0f0231bc1388c6304d6319413b8c690146027c074802900260084167930305ca0b7462d91190d121a3437b8707235a31ac7a88c5f0362191401a8bab20f64f2c9e4478184f231dc9ef84050f013fc60c28ff09f6f0a0c7db53eb81a2018a638c0cf00c5085613a821498b331c4633812b18b14fa606b8c5c98b3117462c53e78daa2eaa9f2c0cf18b94f8e0e38222a7c30b3c09f53dfa7ba066c639845918e14f7662c845d18e14f6e0cc8124a7b30d341c553d7864e06aa9eac05901c2030a9e9c18304da19ba9e8c07104e619ca3c0c26b04e231943c08c62a79f063432753cd85ee42029e5c39718e14f261c5851f18e94f1e1988c66a707036420b5291a52201a2515c1fd03ea07ec63a8c5f175628ac7d18c6e945714941fe80d918e2317432483970e2a1bdc1c58345069a116451552ef877e10826decc5b030e27d462c4a2b98da481c63949f782562eac1cf8c7093eb31740bf819318b51b560958c668a5f1b549c1452b8a5e14aa4f6d23121fe4bba4d5c44f13ce43924d4c9a9188e0e6c77849a9871e0e546274999898e12fc6de49979b6a131c705497d8b0215fc486482b92fa20aa47dc9ab14560c0c4f148f393ba29641818a2691db23b44d4830f13ed23b61868307132d23764d5830d060e266246dc8db11ba23b418788fa91b7236c475830311e526be4d789ec934f269c18789f4975f0bd45d753c5a78a34841ed8c6ea78b0f7c1ea8c6ca78703341eb83ef082a02028becb5708ba2cb28a7c3472205447e2ed90248c930fc42638397082d03ae0758648a0cb2ea42928b6a9ff73fec3b6502780ae0e0a79ec04d0239335602a811c99430f5466a4bbb8bb6177400a90269767034c1d8906495b317642ee8ad91766119c237896a97672b642ec8bb31e792b662ed85d917763cf423581d515b12eee2ed85d90bba119c237911e966f117422c8b3696db147c28d8b6c976711ac4ba44159fb210525d7cf4d032a0ba2350c6a117762ecc0fe8bae977707fc1038ca08d4332ec3508bba986f45f461b4dc99b92453c5fd53c183f207fc6064995860e0c344ca4c0fa2aa030a605c101029d2ff66058c0f091e2ff46058c0f091e30024c8c30d132128664e88a1906062932607cc0b040608140fc8c0e97fb07f45fe53bf81c24ef60258068a4c7005401583809ed7042c9318f6a8467126c24e8a908033150400c82330a9620ca3cfc5e30f3d4eee24a860f15c14ee624c9258a76f10ac2358444a76b01ec03c807705da0bc431685cb0919369e0858da6a1c30dcc87090e6a767129c86148019002478a9d8c07500f2187431082629cdf0bcc7374cf98ba633e28a9c5c50b9214d25d8c07f07d5123e0ff8207040a37ca058cbb101622eb41138bb2816308a41158c008033029c00c80b1016a02cc247859b0a7108ce41f8541016a02c403d807704662074301861f22a508ce03d80770b864eb411953af89764eb6250848ca7570c3c32b53a982aa069a7d2c0cd1f494e9e37b838aa74b1bec5f653a3816a02c425d539180f201dc5ff4c1b80f201dc17a82ec97ff0bcc1764bb197622ffc1178c1aa7030a8c12d420b84160afa29ec55103aa14f47e3537d89ce36329bac60f0af6127439f5253a4a612ea95fd2bf195d4db630b8d358aa234d29adc2f52632086c53d5319805a05349834d158b0a0de468a52a384c649c606e808e855b)))) (q (q (q (ReplayFast.packedGroup 6 0x78c11282571026358c6638d171d8e446c07d893b278535ce024805903ba078c1b7850d102609847a3825e9a83471c28c81b70d16099c7c483f1025635046b98d6d1cff01cc9d293d89bb706dc34580c125fd1aee35d845d1bdd1aee6ed80d7030206dc1428fc90d163e24056826727ea117473f8ee907e201c419386bb044a08a48988cd69bb73c7422e8f009aa7376c78e838d036e0a143458f89024e099c146812d27ee360c6bc8d6d27c6354c1fa80d7030601c479853f788ba3b4a9fac45d1d4d4fce22e8ee89bb704b46ed53f19026078a93ac04903c5109683680c1084947068e08cd50a2916de2eb81d524ea16da9f7c04f03c528d6306861114694fb678a8ae308ce2b429f4cad7095e2bc29f3c0af015612ea9b5c5d70936042c8b750a3a4322b7a700d36b113e125c54f488188120f4a435c07921450b8e0ca82e3181521a6434886b1101326e7008c9b0452382a27ec4e103aa13f28a8d1510bed4f9617982e8a7c735fc2638d788447088c034532d83a64cb276dcedb0a4a39429f0c46b12d93d4624e8f50a7bf0ff483f53dd80e209a4339442581ca10929e5c6292793187426e4cb5996a2bfa7e5cfcb041946ce24091b308fa113a967c5c50b9214da8b8c1d522e2151c96744fd8a8e13f2631cc630655418e181906317c13bee2e98efaa78f04bc03480e101c63a7a501c9911405321e49d8c9502a6321a5f5c01117d5156e2ad9184a7832b342bd8a94a75f386474481f51c994ea61668130a74f45644c4c6bd09ae3c644c453a184be096a9cac57b12b946be516857b1419444601480170239223e532911090f317d4166486990d221ae43c886b111d3d567aa8cd490d70c3c4354943a35e250a9b5c495093a22c29aec30305ad21e6183830310f121862498860a69f0aac88cc1d522314d3612d81f317f921fe50a887f0216250299acafb0af22bc2990c9db25c315e44f2427384ee09cc71c4cd982a64cda479ccd9057d226645b897b1586226457748ed91da23ca962c5c50b7e172c9f1529b81fa4f6a948cb1b09194a3e187875ca4ef044c08d802ca06b05fc81a4dc189463702735c57f1cd51f0e0bf87c28c93035c3244e1d8bd24a3a67ac5511c39123e2478cf499d301c4674479181be1e4289ec4a1227949ce1fa93349e8f009c7a350e985f643a2853c49b214d058e24b8162a2f70fdc8bd526f81ca31da91bc63f1b6943ae31f90ea831301ec0c4505d81ca4172807c075201d33ae0688ceaa463031c9d050d98802436282fc4091ff91e860a987a08f5f01743d74025804a417a857c4a3215d48060369394a3a7037c844515b894e1152496c60d1259453e02c936aa14b1754852421d856a0872892c2f7269d44662bc9272a12f175c84b50a18ba242822d6c5d50b593d1e0098f46a1f312a49a650b98afa4b8284fc579264141162c09044a0d716048e9505f80224d72451c49b114541362529276983f077c0f181b9183d3dee0298f7aa06b03249d44bdf84522f7a144c2892135407e1c9914e935326a41cf83970722311280dc28b03e1353e24a836308e6353a3cdc4af0f35404e8e789e6a0131b341634fcf895e20027dbc4f10ac13eb636786d105ad30ae2f78c2a83db07b489984eb0a213e4e25793aa9eeb17cc912910f20524612188c30f055e0c42400c1a310013d462e986569e87129c790cf29209a113a359c63f09520bec87c86b29e0b0db42264eff89521372735c499253538162e892009bff0d643d84dc1a6de29ac8574dbd8bb639aa6dac4a709ad36ce0f48e5299cb12644064ce18aba3cea65dc4dd1e3a04ba65acaf50b162be263bc405084931d603f849d1e4208f2639c1d103a625ea637c58324d11aa603886a898db12747a14c6b850a07c414582e898d34a2487a42d19c720b447224c678a0e158a632c5d52171318e7ba82c698c3179462fc5d11f9d31760ea84fa8ed71d3c6e944fb8bae1dac30c87470d8e13ea62dc58103ae1d0c35f84fba07a13ea62cc5c3246d2fce2378f0488bf119c22f4bf1a66229cc1af8a9497df126432b4323892a4b1218fc28f033a129418f819d051e051c19143418302069a18fc17706820c7a2dbc4e10bda16da5d5c2ab1dfd2c7629891b49637053c0cb8486963318fc6724a3b86060c3c51d4a7da00e3e4c7de467b81da19ea515c0bf224901360bb804d02e905e6029804f02f127de80f8fe905d115260268f788a8b0134047429d853a15142a7854915cd15162a28aee879f07541e782c093eb11cc84f47878f0e27d45f981f71b8127d610081f517e11e1e6da8bef03f636ca3c0c7430d7e338427d47358bae3caa383c7071cda38dc0fb8c568e0f4f0460c82051bfd1c162d58f248dab0bf40ba43cfa2b613f2113c3cf1976327c1138cb48d6718fc17d833c8d07160c03f849d24dd15ae11a86b30575150e2c285148a670bf40a182ef048a05c2296c2c908b61d72293c30d2461148e235845f88560d8c24c844287f7067425d43f987e6064433741a181aa06821f6c2fb067d0f3e1e78e71045638421e7c22f04523812169c0d720d50a7653e8543151109c60288cb88137026c9ee4223815a1a2a04dc09b27be0492110c2851f92098a0d8c34d274d0686137867283170384948418988120a0c9ea413f87e20e3c7d640ff81ca3eda051c11f025d026e04d93dc813f) (ReplayFast.packedGroup 6 0xa6e007829a98cb003c8594c53801e44925a5c00f19712a060079054822b003c08a4a75801e4c0a43cc00f260d20ee00792de905f003c8d84813801e204a416c00f2021209e007910c903f003c86a481b801e414240ac00f20a5030e00780c2901f003c78f402d801e00b221ac00f08691ff62c087fc900f15e454347fd83ae4daa3fbc57b0f3d127e157935d060633c47bb832b01e2055c09d8685093d169e89c85a7258d1e8e24c83631a9e16942d387a323511f8e73591fe8fb7075427082a9251a48723eac5e318bd1f3e06f842082470bdc0918cec8f97183454547ad94ea1eb4540401d801e477485e821b0205003e00e937b001d1efe2158c648e4b18fc19e4723895a485227cce4d0a4a3b520d6c4ad21d5003e00787fc83530fc483f40bb9c6a314c0fb8e628133042c391405983ea2c1a007c0bb001e1f8a00dc1ad013206a2007ccef020a003c41d801b0ee61afc8ac87ce803717942fc85410aa20164413400f801e1dcc41d85e50bf611ac40a400f803a33bc007801b023a12a417d81050c7e1afc27c87d505520afc97281d50f7e36f441644f98e3a33bc0828815100e12649db40fb8946115205cc1f71a9502a640e85c323750246048817080b73bbc28f8e5a803f05d48948170803b1ff400e8815003e45fc02d8058803f43bc00f405d81f635aa02cc0590e49007e05c80a90546007c02e805917f9007e00f917f00b7157c166401f817202a402e8059054613e400f8d7100b61ee61ac936e80b7209c8bf805b00b204bc08282cd0fee1f3c41782db89c20f3a00fc2db003a017400f918b271a1fdc40f87cb0f721f6c0e88df2803f21e416d801d017202a402e881f0f96206c00f87f70546203c3ed9172903f016c02c8d5a85b745fc166801d102a12ac08c90c30fee0b6c41347f78aba45a216dc291003a1f8c02e805905b613e62a08bfc85b7174c02e88150f9e20bc40392f513ce07540f482a90bde13842bf835908522d2c27c401f8ff602ea00ec2db05221f8c3fb805d00b60164007801d003e4e342ae855f025e078c08287cf105e0aa48ac87870bde07a435e832724bd007e16d82911af610ec02e8059001e00749c680bb003e1fec0ee8bfc8ff70bf42c2929885b71f8c8bf80b90152017402d82a3059a0b6c49087fb105e07a469d47fb80ba0164007801d185239040fb81ff1c1a45b475342db80b6207c3fd846705b535ee21d8d7180b6016400d800f023a04ba6a7c57f1a9d194e2358653093635c243cc87922fd1d162bf84e10e8935e62f986069ae737d42928e1e9ae311ac6bb4d6988c636026b3c2011829358e07d8d689ab704640974d5380aa4b32197c5cd05ce0cba645c5c90b8a172c29d8c8b22a5350614392c49a7f28042078a0c8b5b16b415e85af0b6a488269ec55f06e6180c30e861f21c5345e2af93150abe144e30185c10a2533962558454998f17042e18f5a997b011c0344cbba0b641a2642cb8d0dff1bfc39bc5510aaa29fa37fc6ff15111cb677b838f1e01027e0db8049013e088a0c6c181031a377238cc06d00e6321235dc46b15a519de499829314c5193e17a82e88b270a4c498408587de0f5c2098fd90109155e038806d00e632c223ec30f13f5105e45884af118903ee231845d1dcd027e8e380fb013d0dae93b845081f703ec8e34297888201041b5425781ae3fc207dc04901f5040e21c8102833f12a436a4103886e00b204fc09f036e01240f184e726ad03ee0db8f9a813f027c8e340d9917e15ec44f409f836e49d407d81b7077a016478b868b051a099c06080bd1f123f24142851904ae00641c6850510264bfc29a8103013e4bfc1f883bd0a0a14d42ef922506e60dbc2788f1d0a320e3406c8f4704be4fb425e84d5095a1284246814d052e105c74e8e95033e32f220bd3830e2a1cb42ab85d108d622a44e78a9527822b4c50a849d1c850a5e25e829727061c5438c872d0e6e155c2c985d108d622a44e78a952782285424e93aa852f117469e41b188ba35520cfcd5b00e60d340c68fa481b34bfc1f8922506e60dbc2788f1d0a320e3426393ed09aa4eb407a8f4708fa32ec31f8cc701ae105c38a87110e5a155c23588171152067c337409f813e37c46f58ddf1baa34fc1fa807327b203649e7409f852e0fd404f8d711cfe35a204fc3f50302035c04f8e911dc239dc0d893dc813f027c73f8e7a813f060406b807127a23fc45f686f70e364f6420b809f1df10a5e06b8eeb1d023bf40c1807107e2193c9ec410381f6040c09686ba82070ef414b810281f70ef40db804900b23e2409580fb0cee3f2434591c71e2e0ce4060902506e64bfc6638dd9275a4fb2663c35906e629845218a4b19ca298a33bcf3b238d0a5e0db804903c60dcc28682971f6203ec78e86768d773c7435ccd5f08ba3b2a33bcded1f123f248e38f7527520be419f863f27d90a5e7d880fb1e3a06dc02c8fc90d163e248e38f17017a0304133828d198e19dc14b86ba8cef35ec22e8f02852f0c9c0c180d5044a0a5c35c864b0d3e06ac25e867705f20cfc30f92ff267519de3fc83fd0ced331e6ab845d1d3d24ee52b855114c11aee6b3845d1dc503ee12b8019036e012402c80fa84af3c7435d8257127635e207dc0fb27e124ee78e812b1d99095e7e48ddb071a354c35d81b7050a1a2c0598d411ae60e34024805903ba)) (q (ReplayFast.packedGroup 6 0x4dac564423388c215042fa883914ca07bc1668115003208cc1ac837706de3c746778805185e07fc722423388c24c242fa88390b0a41542a0851703962694517854b117608cc43f49a58a8217d4230883914ca161428784e90032145c0ed82f519d9201643486530ec7285450c83071349118608a880508c21d8a44dc5c70b863ff451d4763900a17d41668115003215043b184a709de226c18d8f5d0832106c28c8ec3011e32fc75683bb21ce170c7554ead871a29146178ead2462405c810489b8832106c8644763900a17d42ee82cd0a82449c3b1831b1eba3acc2a893e88ec73e947dd8f05113614e43b182850c9d201608a85f5059a00642a0880509ce1614447850f1e3a03ce09a80f302653aae9758534900b3aac4028cd51e3a47fa755d0531f4246fc4d085f521fa04548ee841908360b342e890c906363d7443f87691d563d8c27b8ac30882491a864c541175e43247fa889aa1930bd400c85410ec6432406151ff8bea0b3409a51dd8a823e9444b8f151f763e848d8ca650d1614e28b9c2a91335454e8df85e3134238049635053a1f22a5424e88a89f43178c8df89a1258d230630688c09e0b172c2e29001259d322e21a8abf889e3c1469d496788d62afa47dc57f15252306307916912ce47ac9c288c082930bd4014801314f621e410c81490185237646e88fa975f16fc645489ba2a614e41428bae90eb226c43a4eeb88d64a2a547d3271dd62a62522ca6b078d21d654788a490db21b42bd8874941f046409a4963921a125448f4957a646255c4b149d1938e12644e849c9948a0c0c50749bb937626f424c89c89377125424989ba910f275c23989d090e321c424b849d13792216443849b0932221244dc49b0932226a7aec55111d9377e1798dde90e321b424a8870915f4b744574d4b86c629125a8d2e503a21b1c5a8861894df11ac4b249a18aa22bb208ac1151f41232e3e592e284c3098412e47378bea29ba08ac8cb0aaa45cc2fa80190a821cdc25589a10b0a29946a5935902291cde8b9854111961cdc532801909ce345421a858526b215547ad88910aaa232c39b854109ce34cc0e587cb0ba24c2c4db927d0d8e414c30c48cb91964d1c8b948cb8aaa351c2aa911b22e646c4465855512a615543e585d122363d728dec6c725c946c62aa89b6a3533b848665195938a127443b518ba6a227128b9c55514e61cdc8b98541261615542738d33039626dc2359178a2e745cc2aa8a72a2e711ac8b9517f8c564f2c98e9080a2e74c2c2aa89b7131e23f22d3c5a7212d45b60e5916c8b4f072c2d3916d86b249ea8b4c60f13c944962f292e32592183c08588bea2372a1c2be88fca21b12644e250f98936126444f50ef8d7a1b247ac50e38bca183c55291bd27714356308860f11dd42ee17e8dbc90ff17443b487e11ec621fc16050b3a612396e2a58ac91cb622ea858d39513094286027805302f541be82a8f7b1522425c85086eb04060ca2834c60f21492186430885f092e258a82dc54b14b541562a59050a0a72a1c2bd8a68a0a32bcc2bd8aaaa063290c2c188f89ec312a431f8f60a04b16146715011a0224c6c55d501189264c7a7f8c60d0c1e2bea7efc4351eb53f664f7833d09ae205426e4fb18052005c7968585156d3e96056906e9f4315542a58a829f372bec2bd8ab29eb734ec8dd4d4b80260de47ad854126b2176c00c850f0b8e17046a54ab7803215044098cb90a1d2a6e1b992f495232a6c2a58a9095372adc24c854b15350dae1b9836a9ef711ac2378ab78a962ada508c46f14213dde04f910e957f11bc55f4261a4da09821b5c54126b2006428785c709d60daa7adc0190a82145c288837919713cc6307879e9523124c24a8a90812b02540734f1f892a4b1a78bc57f27153c0e250862e951f12745474a238c22288a77ec2fb25e53be634084071dc13bae24c8ab49dcf04c4099804724793b8621884a3252203d42464ec780a205ea761c06506ea0f1a75bd1950f293a5624386250b9913be2778e949d3b12ec0cb848c9d2b171c2768d3b089d3a0612e93ef04c1297652e844e9a97352c2294e7f879642ba430c49b10c139de0ce80c29cd715fc24e925898eb160c63a4e5b893642ea721cfc121fe3f7a3c1c60d0f052bb6306860f15d9288e3078a2291e710ac08588f3088937ce257846f1fb9268637f89b713421dcc35f8a7f12a637ae15481d50575377e5408a7a9bbb04148ac89849bb74d2c32b42d7861e3c64368875d095a0b5c6eac1370d01361e31f83ec94770a1429b4a03821646724f7c63f068526e624c8e048d6744fc35990ea835b06b48cc49a18bf23f1c2f289b8932326444d08991147627ba4c8ca03060626444dc4d558ba6361a465c4a30f96232c21889709a8f225424e8a68912710d422748919122127424b8a669123224c24a8890998702b483a4cc19a8e330c1eb83d51981330e75b83df1985351e6628ec307b63ae25e4cd551a8e08045e44c79a57a31e26c0c46f12a135ee818825c9ae3171c29f4d6b895643e44f3811919ca137426b80510902007a435d36d18b9003e007886a8207003c081436b801e0daa6a5c00f1ef534ee0079276911f003c44746b3801e1aca3dec00f0f7933c60078fa084e3003c13840ff801e03fa677c00f26b533b600793189973003c8584c0f801e303a53dc00f14f5) (ReplayFast.packedGroup 6 0x183c2e884e3219644540e7876501de0d2c3238fbc8ca3007c32892e5111d23ee47d8ac08ca3179493e865103ea4c423f1c9690fc6257272dc1fb1d0537fe24b8fcc919307540e988c89b8304dc36a4da7923627f44834d718af6290a21ec5791e1e1dc430785e5055210f492c4d4190c64dd44ac49558af627120a4d39512a9008601081488f4f175c9ba401d8f4e00723d1c4730f45346617c91da97bf031c5ef47058b461c124d0c0d7134133be31f8efe99db12a496c4cc78abe331a65fc0291e8d1c66037871885c30b846a0452d8bd214b23e6c60f0f9931969b18c6495d71834575492d8af224b24fac49313e90876011821c983715647ba41ed84fe07b2299c2b70a651c163098704978b03549e942d3830a0b4a4d5c43113552a460ce925294f74ed46764a45880e2f1250cc5d7251926861f8904e8fc318443f048ef983633ba457cee514f5223e18188ee90e70aa485c48058b8635c2341cee107a602fc8728ef886a70d4c02a838286fb17341a9844906f9193600f8c5e887b17442719115087a193230acac317a222da2d3d2dd115e127454e454b8d064bd2230c11909561b52119cae91586438c4bd41d7916a1274551401f84663ab411989e50c1e007c4ea81150a8211844e284950af6075c54d89cf10ba169c49e42338a96007c119860f237e18549a888048a9721cc08a854b09ce075c00f80190a822684517871f14ca16144478d331f623d1a439c1150a96075c54d801f0a8215dc4399185039645e485849a1803e04540eb8a9b2022174439f87731e1e007c08a81d715363c522a5c11503ae2a6c00f854b0c1e179482a8a911ef64b1a00fc01f1d5a075c00f89e5022a26844e7860f0fee27124d0c1192765229e30e862104b90246386935500fa0faa00fc1150bea075c254809125ea04641ba86832752064c790801f03361352341c1190c7e3bfc78e939a8123024445386828123075c08a8a9b0bea26840eb84a9022a0b3444d82a90122041468c82bd0d7a1b1c35f86c90efa1b9423582a914963f141868ad281234ea409a819300ca019c36a80909343075c2f181150a8218fc3598eff134204140968119148a226c1548d19057a1af478c86c908d62b4c296830f0602048c50a489b913625a24d0c2fb09524d540ba8193025e36f45e54955930a25cc9dd895c927747cc4c248a78466183c8df879f1009226e4c293951e6225722a5c54b15e520162a88aa48d07154456140f3826603cc9ed46158aa22b5a119c55115d1075e119880503ae04542fa854121fa18541198819130a25a49ca906884671a0c1198115104a2862341c5f503ae201408a8233094e194c2a0861512763ab41548ff10ba246fc2a8873f0d961b943b98fc5061a2bc230ac4a727924382119ce5b20a61854273854104661a0c7f8846b0ba24f0430c86c724fa4b940e58d3312251a0e08a86830c2908ce30a85d10a82273c43b89e5138a183c2bd90cf0465194e31f84dc8c2b226c75682a90c2e1854329489b9d5a154456188b702164e143628721276d13ce235842b09e5201665f8805104a0452402c80512e638044c29395127a1794932896890e74f042398adf0af62a7a42ec9d508e6273a402cf152166380465f81150d0717442f1868322f217ec0e587730ab615dc402873e8d07273c43b89c513ca042c2bd860f0f7d08ce9b5916d1ed5075e0eb81150d0608ca40cc81910be126442e4819893612744aa477f8efe229c24c889c8eff126c24e8a928467414c08a81d704661a0e1b984311b82439c893423384663fc455685d10f0a1a0c3bf90a512d11dfe55685d11fe2186436392e30efe11ac454477fa70a4b9448946838e4224f44e7887702164eda1b5c9bf093a21ca0ebc1150bea0dac44d90fd03ae380420c877e83af226c2f182331342493420685d10d9e1e1478c870d03ae23544c2895d12f621944c6881900fe13dc34141d7846649342e889a11136178c0eb931716a3041486641d7a49a1e1438686cf1e32103447489db10ee27144f289eb03ae01fc341c68307d215b431984ad1b81226e4d0889a86d70dac50cc5511d862a921b5c9a10bea43f444d8ead0466077c166924d081a174430c93170dd61b1c082927d0b2e28645a8836a943317448ad855106b22a9440c892291373ab42fa90fd055208cc92686538aa225c21b5c85311f224cc95a891c8467045444d836b0a82161487082330c7e0be42f18eab1b4e045450c896910ca4c246ff86529d5712446de4a199fe2045450c88a9118a20342a583590f6222ea50cc1150ba24b1c3c2861914321c8436387b10ab60d640e58f6b24fa273a6d3c1150c2e41549e08f9b0f620d6440649719586369c45b489b86d63aac08a8419046617d487e877f8bea20e44d084a70a823ab42a8877f095a48da3bfd1bf154a22dc578849d0efe25c4180830f0b96226c9f28a249d87127445b4ead8aa2276a755d1bf13423aac2a889a49d57414c987436b822a32fc2c2836b197e15047d28fbb236242ca65fd1530aa228ee2378ad69433152c2358ac8934b11ac561487f92e611cc4b448058c1e27945669125130911862a589de8467118408a85f5046620e42c2836a846711842fa81150032150441c905b261229942c2823306020c6c83788050396145c288881314d6171c0a693ac900b41542a588bb1fe2))) (q (q (ReplayFast.packedGroup 6 0x10444c285e5003e17e4154919d020a1dcc38486bf0e3e03ec3bd873d18c24b9448d885111462444251890721860c2207dc8f7149e222c451849714922904821807f094603ec861835925ae28da208c5e50822007c2fc87730d7e0434006898505524674082842f093e22d49c290cd1581127e154801f0bca467408285f90ee61afc6c48851270a10fe8668910885f10bc154801f0bca467421ec1051e1110be2f2801f0bf21dcc35f87710d921942208c00d082110b603c8075226910464c28a550bca007c2fc877306cb1afc6f542b3895a1352086c5e5003e17e43b986bf021a00344c282b30efe0d949c293c10bca007c2fc87730d7e23046304365801a043445f42b38bca007c2fc87730d7e0034159435b9b960992184c1a306110c2e1b985150b8e1142184c46f13fa1f2a159cd711309067e2d88446821b0c242f2801f0bf21dcc369810d001a1afc6ee819f026e4d740a38a2c8293179400f85f90ee6003435f8ddd148d043600685e5003e17e43b986bf1bba0c2c0868149153a124c21682b282930434185800d093205243098adf056716142f2801f0bf21dcc38e8473130a43140e5842b056635da0a4c30b093204342c285e50612007c2fc87710d921dcc38e800d02923d5c2358d7714ee0d643d8898515b643145f081cb14361454252814717a5052624c800d0bea11cc4c292e3059a2e2a086c30b0bca007c2fc87730e3a054400685d10822200c54e8aa308d6124c2158d7706ca0d6c217861309ea13cc08681490ec910be2f2801f0bf21dcc38e8a9d21e604144c28a9d09264b8c216c6111e12282a208c30b0bca007c2fc87730e3a00342168d4f21e6041420891bf0f3d10b62918ad488233c24511430b861200341858acd0b0a179400f85f90efa1bac3b986d305fa04644c290c5039636ac7848a2c861700349a38ab9152623ec24a89850bca007c2fc87730d7e456457081050c223c245094309801a297a164c4111f290ace6be835909be1452158c4e50b16374a119c2a91405079624a8c5e820f041c0ba414985660ac43234107979640aa006c149020e00342f2801f03ca08cc2358968846717e43b985d1147a2094119937508e2216a119c471129d079600f860f10fe11c46c08a9b256607920a4c1490bca007c2fc87730d7e3b94119857b27824e1444f4233803e183c8298c6082bb11c42378a668293179400f85f90ee61afc8ac8105020e17d451f801f1dc23c52083c15d003e183c0838149103207969ca8c608293041c0ae85e520a60792083c15d1136041c00f85f50bca17e43b986bf22b2041451f410782ba179408388970292079630792590af64f046c5889e820f05742f2801f0c1e041c556901118bd041e0ae800d0bca1fdc00f860f020e255c9ca8c5e821b1c742f285d108564edc3b282b30219041e17e85850bca007c2fc877d0dd61dcc36990c5039636ac8088106839f372c83d826482bb003400f8ee502ba28f42f285f90ee61744432937512b905767728148820f179400f85f90ee61afc8ac81050c1e49642bd8f091419003600f82c9020e003453785e50c1e15e488a8969087e317a006c5e50bf21dcc35f85f5001a45647758105147e11ac2f285f90ee6183c8fb8614820f0b242f287f7003e17e43b9860f085e08cc083815d10c625948f48bd082bb17942fc87730c1e15e44b48bd110c9041e25e801f0bea041c0ae861711310576307801f097a041c1548970820f17942fc87730d7e4564862803f0efa1bac0f286d30c1e15e427190cb061621cc0e7843d24b235f4735810702ba10b424f8d2d0c8a0c2435587031fc615c47919090846708cc4bd82330592007c2f287e284670544164801f061608ca217c2c9003e183c217867f10c22164431896f23d237fa33fc2c9003e08cc2f285f90ee60c2c5468ce4885f0b242f2801f0c1e10bc33f91e912de27d44b2467fa37e10bc16485e50c1e49649938ab50f3e2a62217c1510592179400f860f0af20c2c4ab8c5e861717944c392bf008617e43b981e52196138c35f860f22b2073c6be843d085a10bc33f42c98bca007c2fc87730ba20b24444830b14763b946a04ef9a37e317a51dc01f0bca3aaa185c5f50615222600f88890bca007c08c84ab08aa0d6488a8a3a85930b244bd8ee5803e3b862f28ec38bf21dcc35f8d7196a24562185c119147d0b262f2801f0f724afa090c30b02420b22444c5e50bf21dcc444800d25662162444c5d1205a35043d3846f15312166307857918c11fde3fb801f1ae222243fb801f0bca17e43b985d1086221624a2c49d18c1216635f91bb128a04149ba915910b125168dd810522b22512755c7b9222935c64a585e50bf21dcc35f888d270a292a444c7f7003e179430788891ae2317a672c60f0ba249423fbc7f7003e17942fa8a3f0bf204143b986bf22b2252a51eca3d0c4235aa523c5f5147f12a49d4819302ea05c431084d709ba066c8948013024928f62548119218605d4672819306f24c049a447f7a68e28f45238a3f0c1e1fda51ec01f0bca4d1c3078a3d1ae227d251ec60f26a628f2447c8130a851bce21892870d010d2e4e5936d127103be2f2860f18bd00362f285f90ee61afc8ac90c5007e0aa40f2860f0ba215e427190cb222a073c0778bd10eca041c3d3834b001a1bcc238836681df00fc2fc877303ca) (ReplayFast.packedGroup 6 0x178c07785f70ee61afc38e89e081df11ac4e740d9807e414c00f80d9159a4f0407740d98bca007c0ae85f90ee61afc06c9385216105760ae803f20a627f20aec03f20a6057400f816682bb057445f41678bca08ca0aec01f01dd04260859333270900fe4128167007e26cc01f816702ba007c2f285f90ee600fc501816708de0f9a01fc03f138a00fc448800d0212007c2fe87730ee23c64369858505f217d48c083790fb2083c1b88ab305aa283410d8637060229ea084c03f02ce2a7a01fc01f112216142fa918106b2059c01f887113aa01844de85fd0ef61cf43b98709081e0c8c1f284ad1cfd01864aa89e4807f007c2fa88910b0a46041ac8a03001a08940b38325007e282424a88cb092a17f43bd873d0ef21bf43b987090212103c19183b707d6061403088e3209528260b38a03003e17f43b983e791621e9c56f403f803e17f43b987090d7e22442c2800d05f217d48c083790fb20a141ac8167083a280c11283250c2e15ec8ac927d15be0f9c9388a87007e17f43bd873d0ef21bf4084840f06460edc0c281f7234e329a1f3c35905f2099403e908927ce2a1c2078e7f07cd280e0b392b3216227f600f8e051319238e2f285f90ef61cf43b986bf22b226f40ad89fc91bf17947bf92e49123059c00f8aad1406282444889951365224647184770f96224463088de91c73b844714a09883a17f43b986bf1412380448e88fd12123f342078b9c940725445014a0983a24b9443890969407174400f85fd0ee6280c95991eb1f99280e309897310ca2354637895c82cf2094253800d0c7e059c17c8dbc82cf00340b3842f272d059e9b7801f001a18fc2538093272e48dc201842101c64e6c25685db06e21a0c0b382f316320cfc283830105ca4664113893293e3386461a82011d1127868ac82bd2456273a4a8c46f12a1272e6e5907b04b5270e316826492a311c44a849bd8f9622447e649a79c2a39140fa8e82932b0744862499384361f624c8ca2914660ac451648e18c7e3c0a18ec7f7063a285216bc57f0b022382118cfc70ee217843068231249a317a118c23110ea0b5c1b5498783fe39024bec0df04b525c603c8075014e02cc9c0494f817e0f4a49bcfa520d9024e04984dc8b27164c530491b943e119c50b43eda3960fb21d3c3a7184124460fa82c6920f0a64481c80f09b923ee92b8ac48e8b0d8c3a245ed8be217b44f048f7824a04ba460c0bf029d1eb61fd8dd88f3f1e7c3d648b58ba63e6224fc49f156122ae1ac90e68a93152426e48a395ae15fc54f488992fa222244fc3bd089922762358ace8b4b16943c6452989c214a244dc46b142122664e58499137d225e5068499142912c691684b11fb9222e2bf861886070c0c4ca89a691132aa42c1892690fb1e7488e4873860e0c344cd486d89324a7a431c2e906420ba40ca82ee90c311a4455485d8b02247242dc3b909b9216642c830f061a27c242cc993060e268a428c99107122372401c0c124851fde569921715990c0e5108a530606275a31ac5eb0c6a40243cb472d8c1a270a1ccc399073a0e441cb8ef287331cb41c983991de11f8e2bf8ab08fb34a8c12e479f8f3e2b141ae8361154d1e7e1af8361152d1e362e9924a893f0d8c56843af84fe40021d4c07f225d0e9e73881fb1c750e8e1d183a7076a0ea41d78c4487674d841ce849e87470e9c1d983ab074631421d9cc4907623bca014c02907010eb622686290a290e9e1d983ad074a0e9c62a43ad989e0eb4780477f9c4e39640fb8c408c2b12749524427884e18521fcc3f9150d1a3e31e8d788cff129c671432d98620cb2328c51f0a36394a323c51f0a36306230ad19b18690ece77b8ef10766311a2b8cfd11f3a0cfa291c52322d630240fd8e0c8a4739046b38dfa89eb01541c0422b9bea328c1158e3881e703cc19e44f39f923e2419d44cd806600c404d41ab819e06aa24fd18d232510fe20184d6816f372405b86a0885f039483b4427873e465a208caaf0c690cb61968eba87f3486c545434b881e2ac2196c39518690c2e2528dbc8613212c24e89028463282424e887c82cf10c4379834f0919058e9a28cd91f8505262bf8e04821311dc4fe84271e210036006810913c904362c589de82130524006910d001a273c086800d021228f48ca8149801a007c2f1860f12aa317a086c00d13b60434006801f029244341a541498bc63aaa084c00d0212275430b860f231504260848149001a21720a4c01f001a183c1184109803e0034307810925ee1f52084c01f001a04240a4846f13790526307857b0fa90426112801f001a0524184860f1f9a17f42bd886d0ee61dec3be89a3137a1f6449b868f0e7a1bac0d193671ee60cb426684ad07e60644136829507f2198c0b381090f1a37540b141678bfa1dcc34792d50196059a184c60f153626cc118c9551f990526006810d13764d1c438410d801a183c07d801f0fa903ee2bc857b137d00360068985003e43140e8800d130a0aa400f85e5021a467408280fb10a2042c21f40fb829203ec006810d130a179400f85f90ee61afc3b886c90ca24b9447b40fb801a043438f85a7001a043420889850bca007c2fc82a9233a04143b987090d7e49f40e5871f01f61dec39e83090616160c118801f25da3f4c44e430b8aee246c42888a303462444185911b08ee369a184c00d021a)) (q (ReplayFast.packedGroup 6 0x119c4b5434b95c60d2c544479b933238c23c0d11713091dee10d8c8c8703012c1c0414382860bba37ec01f0206072c37e8103039646948f78f2509c626123afc02b24211cf61dc844c8e6f077c08147098a4a39620f2c4f10aa2079426581cb0dfb431426581cb25c224ba0f2c95d0dfa1cdc384849d0afe132c0e585d11d5a079430690d08e6f43ec3844723855645ca384c6fd093a15fc26581cb020d1bf62a888650996072c8a4452d9e321b2429646f386ea115230ac363088d132e081800c8963097c84483c286130c2424c849b109111ce0718420887f128c379443d998e34f21eec5e91f250b261de8f768467126c47942318bae1f6a08bc5e90f35036623a80d88207007c08b8103046234d40a4c57f1565045e081803f15e1040e08b823102921d7c08182330e11040e11881170292040c67a8a1c8293052408b8fc70ee61afc118803f144a2d447e14149822e040c2f0860d04620b243af81490c2a27d43d14149a6da0522164c103007e2a3c56b8aa50bc22b0c2398e0527d2256c1ee880c822f1bf48e8803f0dfa040c1188117237e3f1c3b981d5087a1e0208bc03f154a00fc5478325158605447e3877b0e7a178456b882927d211cc8cc90a90996256c258827b03060b22081c6fd0a963f1c3b987430c1a08c40818117087e1c8c39b443f99ea07548c38a12822f00fc8df8aa51c0a1264561410382061bf489f84a90c7e10fc78481471956045c68c8255003a361c25b8a808f4733d4503472389321c8a3afc57f0e111cde67a81d5230e282a391c57f254d1c2667a8a0c8dfb1bf4118803f237e34d237ec5e1046200fc37e836b1d8621d237ec5e10c1a3be230accf5140916967df8caa846308c44c642d7996612ea118c03f0bea43f41188fc70ee61d0c4ae82d7130a1ee465742d79f8e1dcc3a182d7130913ee49e830f12810b5e8d18968846300fc4bd41078e0a169462f4103807e040c08381e58aa22bc2083c1670aa20b5c0f284ab05f6046408381ac83cb07942f0860d151e3bac11892c685af079430685d1116608c430c86c715c21852118c58312b226fc54c846f131d07962fa924d21fa07942a581d11d5a26948bc41e58bea43f430685d11d5a22dc5528c6d25c9059e2a88922820700fc11881670206222499681e51b1226320f2c70512c613ec46c4103807e08c408181e502ce3f1c3b987430f520d64625860d25ea4acc95241e5807e08c40b38fc70ee61afc16b860d03ca21ac46641e5807e08c40b38fc70ee61afc16b85e10c1a079465d892f11a1059e4268fc70ee61afc0b388911209059e7e387730d7e178430681670b06079430accbb12de49f44e94167923212544654103846200fc081884d0c2a210437e8aa1138e059c4b046fd86c61e8c3d4897713ae46f43a54615923e24343d18916820700fc11887091f8e1dcc35f87371f8e1dcc35f87091246040c448423184622264996875f007e1bf442b88450e0a1c8c62d861510cd1c8e3b9872290af1bf499687051112215c475894512192266118803f109b25fc4ee8995124d1d7e118803f15e224cc3af87a910820d8c422cd8912c121066c4896c8ebf1d1c3bc87238bf236248f7423191321bf43af8fc70ee61d0c01f82310f721ea2118c72304611d7e37e8fc70ee61afc01f884105ae2112391d2370e461d7a420c905249a1bf4420884c913300fc7e387730e86233c44c8c4b0f5225a41b1895c91333f1c3b986bf1122160c7028891093222649728964919f3f1c3b986bf11be0b5c46748e386c61402467cd351c0a233c24c88cc91bf243c482849911974934702489192b24b944df48879e3a04b422a48459a6a3814422849d11991d7e91b93970806129c31f82f327220cfc19a80e51ff220b41748431056a2afa37ec1190d661bf49cd473785ae381221fc147209a10fc25685bf23320c049c34709951e4db44ab42d78b020b5c2bf8deb11991bf65e5812d26a91aee80d8bfc887f0bec8a143e783a2381a042c0cd01090f9608b8ec6876f10fc26e43238a2a0ef4288431d88d64f02185d1a9219a4dbc1a78682835b12ac77e40ef81f2470201fc0ef007e06b40308a3d22d227149a889d48467125470241ad81de01840d689bb003e38148b488871f9906b6077803f001a0bec2ed88e10aee007c4e789c5137227aa0aec37706de314a081c5831c0903be0818ee501dd040e0d68585007e179400f85f50bf21de43a88233001a040c0ae801f0e6e259c2ad831d132211cc6988adc82bb03bc01f81ad094a08cc00685f50206404400f85e50bf21dcc3698a2f0bca464497181050daa04dc8d7875f1f35040e252858521d20bf418593b1028e05748c093131aa6040c6324233807e12942c285db19c600320d6c0ef003e06b41198f1511bd08ce0d68233155a179400f90d5122627d448e41ad81de007c0d692e511be1b1c3be8fc70d7506b601f800d0466007c4788933061e06b2119c03f001a176c38f8f610e3e12a417d8147195601347a78cee82cf11cc46f40ef81de00fc0b3823315362542119c95d0bca03bc0b38985272a26143078f1f12e5059e51e803e82bb129465f9155028e2f4c2a1837706de204c00e88ef14ea086c0ce8315235503be00f8985272a183c2f2895d12d2126462f40d98216323c8f885f6807f00fc00f905301b2273c49e88770216) (ReplayFast.packedGroup 6 0xf7c3b6478985a60a2472583f3140203141a2871508260f5c1ef8e490edb391c1a78880868b28041a242d39ca60b4c71e80e11822370c50082891c961e2438a83458cba48c2169c06d0512392c500826f04ae370a124ce4f0492393c72480731b86037471e82891c9628041698e3904d2095a169c0dd01b602b460182452135092606e8e3d0512392c1f98a012706370c06d8c110512392c50080c50e2a1bdc16980dd1c7a036c60882891c9602bc13782691ca638e41e991d700560d141248be50eda14644fb471182aa365a169c7150e221974169800100c5280e50082892706392a500c28913fb392c4ebc3971c9926f64fa8e488a570b8423f852b0b3d0a2606280e501be038c6518c1100620a24031839f267d0a260718c1105120e7c72642899c9a196c33289bd1ca6038c60880df194600c46e180e51c7a03144eb84591c9e27d40409033051127d60aa89e18906365a4ebce491c9a196437a89bd1ca6037c651806d1b86039471e83f720422f1422c85191c8a411c727428997be37d411282891c7126f60728e3d04de038c60880df194600c40368dc3018a0ff4726839f18e2196433781811a9a038c05591c493772cac31749b9917229942af9312936f066c83849b383be0a7c70849998be6180a4cad2091315255e08285ad8baa16b215fc2bf24d61b1427f819f8e42067a4a9c5830bae1da2492c60d255123fe47f8d3906f64e4c7a590cc91fb3b642318d648e93033c80a40918e92041404848e58a160dea46bc531051a44aa05cc0b90a45017602e8d62912b15a46424857895e491470e484d880639da422c5d310ad202e0389058863f3cfc18f480793d21bf44ed47cb81fe102c26c479d908a235a371c1df16b60fe61fc88e503aa235a302c9a9039d0fe6472892487b30674413433b8c76181a0e7c1cf12a50a9630c929718bd073e0e78a890996072c15281cf003e2a22152d0c5136d073e54582a514f2073c08f8a7f0f9618dc3ca884d14d10a964db84a1151617ac152863b039e047c53f85d314d2351c2bf8dda86230b2c35942a5854a28044db82af023e29fc534857f0c76073c2e98a8b0f9635ac5398bf1093210ac367852d22710a9608f8c79151617a408f8a7f14d215fc0e78a7312ae12b49b841cf839e26dc08f8a7f12a637ac36385d30f96201c6a38618839f2a2c4db830d14720c041878a0114d2073c0a38bfe839f047c53f857f136e254c6f586c30eb21d1c36381d50ba61f2c1078a87222642441ec8618823f254c19d8a01039e28e418d8a8b136e0c3c157879d1d6214b435e86e322b24cdc0828131023e064c188880b1b4629e4256815326e222520e7ca8b136e0cec500879d0c7a254c3028a8321ae3cdc2e082a50d961afc93e91592656072c08288fd026a161417c81ce867726dc3ce83f9067613ce2f992f886772a2c148833b14720c344a985d70bd62a0c2798999132a0bd414988fc93332a2c31d84af14f126562568a8b0bb212bc53c937109423c0c6a385771bb513ce545830d055213ca19dc95305521e74545863d05e60cec4f78605060229e454184af09e707a43ae43f9936e254c3ce89990c7a0bcc30284f307f22652279c9b712a613cc47e879d133218f43028a8303a207a470391cb1be9265631e89b70f3a2a2c0e5927d0d7a3c6470e8a7913de3cd407944f38f3a26dc4cc863d0c0a0bcc4d984f307f216544ca46058be618124cac9b70f3a48944ca8e52936716144db879d24c22a0c1fc85951d1e472c6d9499992a62a2c2f58a39061a40ec8b1832903961b9435f92e70b0a49841fc499583d22a0a3aec5eb058e4b2c3ae479d932a2a0c54589b712a60aa41658a39247e0c3432a879d07f244724cac9b70be6156430189531516187431e863b24c228e453c81cb095e4ca24c8c1e925ca0a4c6d8498f8396040a152c30f1855073e0e78542846f0a9411b4977803e43124bacb3b20ad25be22c84631afd23464688a5682c71bac36386db02c525b60ed81d900590bc653a82f091eb44b4464c8c9040e07fc71f48c9984a07f46094369861e045a09fc3df071e199c37886f7068e04fc1b485191f6d1ec6464894703a223d2131c26304ca09f48dc42c985921ec24b5c6210c3a0a7c7ed882d04c525962ac8d3292c7295c45b81a315ad258637e800c92b3007c2f08c5e92af17545f743e38ba6160c3a186af0e7e1ea41f1823c92ab175c8b74951847e077a4a2c9e70b86182248fc03700c63c340678dc4817302e448f894503ea45da4a2c45d1785247e10081fb1a85246671a8ea503ea398a05cc45d1a8a02e45e3405d88b2017248bc9171c4e3a4c1008c40922f245c61282051c11245e10182071809243e83680e520e924360609004909f07a4427490583fa30a2479c2852396096a014c013005123be2a6855315cd23ae21a845091bf17ac6ed48d9881614fa302c5590c0923461498922919f0a4c63a48cd889a0dc469d48cb8b0a076c1bc91809173161427581d90a2922662e38d15086922462538fdf086a0dc42264889894e240a3e6c4e50f9921ae45c886b12fd21d62ea85d712d121ae0858ac690af17542eb896490ab0a7c37f85691c2121362e98f1690931e7431b4845922a042c42a484185262352406c1d31f3d1f6e571849515611d162e984990e891e3e306878e8f733adc70e47a392ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x213440a822502a2394c3e982671c7a08544058217220a002c0bf8ff2810b39340658cfd1c96131c0428c1100662eca042ce4d1c96014472480cb19fa021472383d504520712042ce4d1c960014727803d194601d440d8e5313ae0144724834d035639441de8084838b0f5434841ab8356440a042c03d010906ae37b87150c9102166e58ca2807b032c67e815b0079014604280cb19fa08ac72381c51b2e06ac6518e4d00a2011460883ab0f86370a028c22b1c8e06ac6518005011e05446e180cb19fa39340e28d9701da3ef433e817f14fa392c10f819b00a108ae0e281ab1946032c002913108f61b5484442298de21c544d041c5810607120d5c0831c9e27846e180831c9e032c67e815b007a3934028819b043e19f40d5421f8d3a087a03ec2251bea08bc71e807d045609f400282a0807b392c726803d1b85033620781ce807b0fc40658cfd00720e5c01e83d71c92033426386490e2e1a7c0d39035030a365c0e2c4831c9d06ae0658cfd02a603b472681ab1f7a30440e28e46843f00146788401019633f434486df043e38f4416828105a1087e0bf800519e2087c729817f00de0ff40d0421f85060a3c71e81911c8907161a7804b0776467a0d5c0cb19fa0e7c3e1419181aa406209ec0cb19fa066c0cb8d4d1b86365c0a9834081ef00dc63840cb9c9a03dc06541019e3a304207bc2571c99039e91880c71fcd037643f87a28197116455e8e4e810f0aa48779158810b393c041c4591c99014622e8d4c807b033420a8082800b014401e8d97000a328c0aa8dc2800b0014043803d0d02365c02881511b86054c67e80f71e7900f602881510512392c0028e4f07e6021c055810105c6053c72282e7032238e401e8ca301b603746088e3d1b8633a426183270d3e06aa01ec08700a205441718e45020202ac0a782e71c72001472781910512392c1f980c5007a38f40708c11068a4f4201ec08700a205441718e45000a393c0c882891c9603146e184c3007a4f5a028cdc3010e0144722929b1a9a00149bb4051800a393c0c282891c96130c06281a7007b001472781850512392c26183f30d321ccc25a8631220e394a002c08714020a247258dc301ce0014723803d1822247c01b86590cb61a1433280851b2e014481f937f0196328a028c051194600141248e46810b00147238a01051200f4608891f0cb21bb4725848305a501460028e4714020a2401e8c11123e19643768dc31c9627d4169403d807a00146e1808701b6328c028815502b6365c67e8101008e4dbc08e4051800a391c1448e4b01b6328c01e80871b86039c81f86630d0a014494d82e31a9a2ef46cb405181c200f4500806700a100f60028e471b8628041448e4b02a202146cb813d01c2036c71e8ca3007a0f7c81f866d0e3649cc729831f1c8a09b41f8878a827b02146cb8151000a391c0438dc301ce28041448e4b1822247c01b90670cb24dfc65186850197037471e83271c8a4a6c09d80f11a9902160a880051c8e0a2472580851822419c1248ca2810b05440028e471b8628041448e4b018a038406d8e3d19460f7c81f82690cd619b4325871b24e6394c18f8e45064e1b72002c0051c99014671e8dc31c8a0ce4441400580a2304406d8ca301c238f40438dc301ce28041448e4b018a02ac26380cb02a205544fa8d971c9209a460583ef010a0b3c17380050d5a38e2065c0511822036c65180871b86039c1448e4b200e1a8c38d813d01960d3c72483d7134104f61448e4b1b86021c07390070d36199426380511822036c65180e11c7a031483e8083043e0f5c1a78e4881cf060c0c08e4525363532065c0db1946021c2e285cb014e2d8c01d80391bea33f407b914e80a3370c1148d4d0302017c04382891c9603141f880e701ba014471e813d0cba4f7471c81c5019601cc0378e491b2e040413840cb810e017c6e180e701ba38f41148d4d03020a2472583f1018a014409e865d27ba38e406582e11c8904f602f8087180604f40dd91088197017c6e180e701ba38f41448e4b07e208a46a68181064e2f1434c80cb035508a604380ab01fa049210fc087015a029c112822f045237d471c81bb00ae29d410f4269810e17242e285cb015a2d8c112822904d10b4e8d68e4884d30cbc71c413d982228049188ca301ba30da043ce4d010e02ac22e91c51a99021e06d8ca31b86393404382891c9609a41eb8e490906365c0aa817f05a61e8409d8cfd01e204f2169c68d0e361922134c2891c96370c06d8ca31c9a26843898665234233f412bc45d027b049c6a640e79946304401882891c960fc450080c5068a039c33386890d3a1c0c38a82912462196409e8413206a0f5c6cb84831c9104f603682891c960fc40628b61098a095c1eb83e11c92120c6cb815502fe069409e866f060a368212bc0c5010645ec4de424981b6304450080c5006e092403186590cc2197438d82891c96370c06e8e3d07e228040628b63194239242418d9700de05fc5e281a127ba3914729852b1c71092606d8359051228041e281ce819712f49f340878512392c72780870986370a043ce4f0492328c6e1806d0512392c500825705a60a2472583f30f1230440708e3d04da09a47228e3914061c4c3808665010e39241a683d70799021e1448e4b018a02b43b680cb1bea06e484d8be5044a0b9438880868edb) (ReplayFast.packedGroup 6 0xc7608081d7001a0c741798d85103d0c7608081d7001a0c2e2a5830a82030c74080801f08d6040400f8e05113911ae30787d483af2584237846b15aa183c2f181d702021932235c03f039611bc4ea897712e5075e237801f12e6275486281cb007e228a080c46b03ae25a408081d726da2692080c1d7003e00fc0e5810127c243144e84101807e072c08081d7003e3f1c3b986bf01fe0b047e081051e12225a0ebd3470203040423881ce8203007c2f1905326de0d641b981d702024ac426581cb218a0daa0ebc4cb0396007c4c281d70c2e24ba274cfc3143901f603e8bdd03ea2f6205ac0b50f7a2362262c5150ac5130e149891c896b0aa4994830d22ca07d43ae447b8c3222d420ac6c72079104e7e08a1c87eb11b43c743f3a4322b6a1f7c2a90f2645621f3c4e11bd607542a3915c87c7126c0cfc10b03aa0b041e7819f0d890f862eb87350fc2186414881cb0db63af412e43df8afe125462e43db8e8607548b043d7895242ea138c63b04e106460c1819082ff39bc0bf42c98592156a1ead1c711e50f3624c8614865f127419743ab8bba19fa1b3c4e712c9061e0c38bbc86bb178c2f6434d81fe262a19bc337120d0d262a591a8868b04b48a34341877a272a084c49b02110cbe2c18bb0824317c4090431f8c764d2a182c63b05c3182c96c84d7157a0efc79c8ee700261d6a169c4a7272e48dc52e8f3915790ab623482ac85a30d740e742ad8abe073a13dc2cb04f50a962e882a4852f3f04144c1cb007d036680880d9157509f62a391cd21e20ac213dc63d067909d624082ac84e73f2c7e042718c7a0c0a134c395172d095e2ac899884930a147c4825c84834fcc6b6423d804600448af81dc845b042c2d6422b8b160ac455792348453179c8b1421f89d2145210bcec11c3508362c18768838b396c61741ab8ca23b6a0d2d32d124e07444bf417f95024f920b3c2f31f15057e2f484af0856119c30685d5045a1efc3c787850e5a195c0c180d70e520fd413d80eb08c9054e3e78176827b07a449e41398bb6409207fc9850c1e42c400f80ff12d2257424c87d4821f0bcc10c831505d903fe4c6860d12ba03fc4b984952162256207fc4a701fe25ec2f181e525a60d644c28101803e445207fc0ff104a424a07fc98d01fe00fc25385dd001a0404083cb190a1a4dba080c0ff001a18fc49e8431094e25041879347104a43343299237236644f4432854908423e2c66440ff92f64d1c0f240f78dfa25ea073c1e90009033e9ed8130819730e40fd8e8e810b032c04280cf124625ec0e890c513b5033e0658085101a033c46a90c511d1033e04280cb101a1c140ef8581019e252c420810710aa0e3407391ef0bf1039e2c087730ef21df43a186af07c61a9437587a9047a08347f0803702be039a067c0851b12032e04281df02ce43f41668551053e23441f34085853e164c0ef83f9059a381a041d37317e501f65eb8d8f03f63642028c05100fa315c1008e3680fb081c1018c0c80a33aa461682051c2500f660a890518a900ce0568283201900166e180830009003e019800b98e23ecc8f3400580a239241fb800513fa3934002839f1822002c78e8e46801739341c880058016394c0428e450306393472780511c9201cc0658cfd000a01f46088033019e31c40bf865b0cbe09b413986650d3e38f4007803d027a065c65184c71b2e090472581530cf64c74723407d8016394c0428e451c9e032c00280ff00fa09cc07b800e81ff393c06580d7019203547258ca31c7a01d407f80f7833604c203ec00b1ca6021472281831c9a01447248073000a19c433786650d3200f4651804510f6060c0288e4900e619c4332866f0d3200f465186730de23e5c0c89007097a38f4725926f236e0eec728810f1c8d00f60c180cb19fa056c01e9085032206941128e3d064a4172005c0851c8a060c0288e4900e6032c67e827b0016391c07b8ca30072032401e807d02fe040203ece4d00fa0e7c608407d81ee328c01e80cb19fa03240428e4504f6060c72680511c9201cc1ce86711ca219947d1807d210903de727800501ee0e344eb81391c9503de0428e4504f6060c0288e4900e6032c67e80f7182200cc067817f9f1a31c207bc00b1c8e0214722827b1c9a393c00280f71c96100c1dd842081ef060c0288e4900e6001406b84c71f2e0544844400b80a239240398e4d010a39140c1827b01ee30440658cfd001605fc65180c907b62e7c338417f871a372a005c0511c9201cc72680851c8a060c13d80f71822002c06b80c901aa392c6518e3d236e394408786ef0dea407a087c0511c920d240658cfd052e13dc7d48df4801701447248073030609ec07b8c110692032c67e8441008219cc338908d0cfa1bc47d5869906ce0f6c651804504be2f2c0a8822503223ef471e800b2242085471c40f78756033c7c680f6810b032c09a80cb19fa39340bf8e470882393c0288e49000a02147298f3f1036328c03b83db021e03b46cb408582fe393c0ce8005010a100c413800525de38e413a80511c9215b47238e51203e146c37c417f810a0404726839f019e032c67e80331c9e067400280850806209c71c8c710cb619940bf8ca302b602045ef82251c7a0a04839417f8cb63e4432c86a70cba033c0658cfd006606740028403104e38e418080511c9201d498e91d31036)) (q (ReplayFast.packedGroup 6 0x3e2e9888a800300043d54009906a002431c800f00d601bc03887c7218e1f22035c00f001247643f9400f801201cc03886d70eb2432c2ba88310fa21fcc414883d00de01c42c2926103963db2004c009106a0bd40078809107a01ac000807300e21eac410849d094247f46de882880d718ec410400f8002185430686050f5601cc03890950d261a5c3ac806a801318e43fc4001907a18e4000800f00121c7a035c5730b42186200ec5f32311003e0378071001e210c3fc87f30bd20b62007c821095e210a004c00905fa129493c84a500120bf4037806d00e21fe404b8c7f216a320c42183070fe5002e1c781ce8013025c41087f91012210c00481cf081e002c18687e48013208442187f900de01c40078097094a210c404808b00d601cc00e8cbf106a12b42d6857b253a10dc418848d0aba0022005c4a5013a0224045806f00e601c46d68d9d1b520a1c005801d080e0674607409da1b228ac9a14097904201bc03881470ff2210c007c7f3218e0c1c36d884880171254037807300da01c43fc8843106a1fcc2bd90c707d21c3436c4009a1b20d3c1e0400182a2025c004809d00de01cc03884bd0c7612a400082fd253205ac125816d1b3605a46828dcd001639ec26e838d001e069c60e869d077619f47de8e7882db0bf494c824b00de01c465f9371090612e40928d2f00e201bc22e8d9e82d705b4900816b0aad05b631d84a909ae01b4039816d05fa4a641238c99048632dc31d8719032e01b403984a903ea32941db84dd0f5e08040718bb482db0bf4254817702d7120c9b840018c720002005c4a90c764b641db87ce800333b40b58239083612a431d84bd02a2135c411816d02d200041df812d1e6d00061c6848300020274039806d1926002c5da416d8836208c315908117963d3c00984a90c76135c0cb88f682d708e44908831095218ec039806d00e24a6417b8ced09ae05bc0b5816d032e423c09783bf090632c48fd863082df12a431d84d705ee24841c4816f17963d3c009875b025d0e26418806f00da01c463f87191e4e470c63e8525191108e63e883892532426411c91d10c7908e61c49299213218ec6b59371095a192c32491d90dae05cc2bb807100da08e4835864d019e20c2326c25711a119263f784990fd90e2631d806d00e20bdc6b59371095a192c32487ef0fd60e242f982570c061fc42a083612089192e03780710f6e1ed43d985f105b21f021c4c2f70fd60e24418464980de01c40e88f6c8c7b205c24c88088c73011c41e463180e601b46688ca48c2b125c24a87a48c0b15ec40444e989d225ca2f6cadd03d227522dbcfef04c916b60168a751a91169695681e28b0720344914413882625ca295c1f71c5514263bd871e89fb015c02483c288d72c9c317442788aa012c44942cb8c7e222209fc13f20f1011e165804687db06dc9f743b38ede073a1d6c41d0c090ce6260879a865b2a0417540518e0e472c028431d8766073a185c28523960972169c1d103aa248a15fc1d50a8e31a209ec13d13010ab62bf89da84fb07cc8f2901b0c9d09ee2848562846712640ea857f06c60afa0ccd01b07d9047e13285a504b502361328049183d011e04680470c7a3cdc2a086070bbe1a3c49e898d130a1e0408f897b056209f43a888d50f320be470e897303321c9425683010c71047e023863d1e6e157c067c389039d0236023868f04f618f408f89cf085627ac3068047019e3cdc04682fb05e60be443b872311d216dc0e889db055a08ca0b3c469039d02363f3863d011a12847ec408d823e273c31e89eb011a033c30385c3099e43dc4ea411fa6de023618e863d1e6e0c2c4ed855f023e059c04682d286170c2c023431d86b2011c06784fd03aa4a220b3d07b063a3ccc0b3833885a71074213408d8c7a3cdc0cc8305157a18b418e40478d1e011c56e863d1e6e1a3c0678047011a0b4c2af8af7075a12bc2368d131da24f9c65e832c875b18f479b868f019e11ac04682d30abe2bdc30385c10b8626d41d68301061e459c4ff43ad8c6e20dc3ca8a710d7e4bec1d644cf8922113480842d38d1e277c23582d303aa033c91d86c30e8e18f479b854108d607548c3868f15e50b4e3478ae6811b02341ac846b019e18f479b85410d1e0b4c2af8929229a2b9a169c0470d1e2b7431e8f370d1e158c285808d08d624a40e7846d03a23862046c2f90c7a3cdc18e863d01e5011e023863d0c0e170c1698f36808f1acc31e868f1e6e011c17c88331556066439289ef01e60b840ce84cf053241ec9ea825f080e3302023c6b3019e18f430385c30d1e22ec4948199157a0234555807f0136444402391ed240e4eb227bc9e3159622f4542842b093611a491444d587a64a42262cb990f1d11ae3478980833318f430385c10d1e3cdc94984d709aa18b407983bf063a3e8c26240cf8d1e06640678980868722f40858aca819f041406781990d1e488c347819916a22b2218ed07b068506660cc830b8d1e09ee0f480052036472c19c4199927a066413d810b10ed09ee5a889ce83330414067c2fb0c7a181c2e2827b068604c4067828103260664009930d224246aa067c63d019e0cf20ebc3071335046e40d833e8203075c080800d0616075c080800d272e48dc201831d094e221c9cd811b0bba129c58c8d8526de132c28681df0ebe0dfc123841b1bbd) (ReplayFast.packedGroup 6 0x135c40d8ff6812f176c03c8011012e32040948b2f03f62cc204bc079025e176c8e480110c4e186c2ec82cd27b60cfa041c5db23922c4422e8b0108b21d6c589407980f22e1402b85db0bba1d7c1c140798022176c2ec8b77161601e45c685610a32020c0fd8004810700445bb80d111ae4f7c5c740798022081c5bb4011810600442ed85d90ad2004403c80d703162c5203cc5bb0b7201e404b853a80f303cc00885db0bb215942cc807881e7035c00881cf0bb617640798565053a2c549df817d972e0e445d340f3812e4a5206ec73707f1035e00881cf0bb617747c7837b00be035c1344037806e00d45a940d787260e84587409780223e3a041c0110bb6176437f4079839e176c2ee8ba1071e0dec5cb40118106004403c802300ea420c89d40838106025c0f383370a82035c06e82910bb617642ee85cf069a201c5688af903aa17c4154842b0c1e138c10486a50e6103762ec85db15de035e04b8fc902060cda04bc097066e020c2ed840e812f0cdc04186250b7616e404b80d7077e14fc32986270c360cf41fd85bb0b7216fc2de819503123a5206bc0970c4e0cdc30d80f2812f020c1f486250bb616ec2dc861b0bb2025c26b8fb923f1025e041809702fa02fc05583370662146406b864501ba108c1e140d381a606a206ec38d07722c445a28b9b16d22e44069827707e215cc29386fb0cb23fea06bc3370662020c2a085bf025641ec1df812d01ae2b6406e917d0c864f9206bcb35168a2e6c5b48b9116520b1406b827707e2000206ec05f052217642ee85bd15b2037422882731235025e19b85db0c8e1bf4204829b012d10262dd85b90a7e16fc2de840908163a52323c5db0bb22bbc2dd85b90a7e19142c485dd202217645718aff15a2127c3dc46458bb217749f645fb9dd623ea1f4c3370106176c2dd85b904fe0a0c29f840e866f0cdc13f85d90bb6189c3118085205e088219bc3370bb2020c2ed8561121a16ec2dc859b0a7d0cde14185b90b76020c2ed85d923f1020e3288082854314ec41c4083866e020c150864705320fa4324859b25290fa60418647053218942de85fb03e20fa494a45fb810616ec2dc853b0c890a8631285db0bb216f441c929505420fa6204840b090d0a862ec85db10724a5419b808305420a642cd43378c96020e041800d0bb61894313861b1fb2135c39b84b9066d020e2ed896115ae020c1ac865b078217742f185db12c23bac2fd87730e3a40449db81050bba178c2ed89611dd617ec3be86eb0ee61b4c35f90110c4a189c31185bd081a256c25684af091225fc43589dd02f6051c9729041144e249c6d5810307d1020e2ee85e30bb6258477585fb0ee61c74326865b0bba176c4b08eeb0bc617ec3b9871d0c9a4044041465b8bba176c4b08ac71be6162494a87f68ca3038407283c88c9b17748088d771575065631286270c3616f419e819d032a1222324c5db0bb21922150c5db0b7616e42ec8ff920160a8432380331071192e4868fdb0bb616ec2dc85d9018600cc324c8390c89191e2ed85d90dc519162ec8595196a2ea2321c5db12a114b62ec81d5069912ce574858b15e1058695a924f02c109e618682a908560af435e86c50d7e14b439086e5088a0cac24d8121861a1b2c37287951eb2048419491e3246a09e406a84b30ae913de27b86188b03174c2c087548c7b129c237463986ae1c7a10bc2171c3d18c685f897285130a24862422d893608b230ac21b03b21f62309c16310f9181614f8e0681b325cc06c88ac81d711d407545b58462184c1f34451852217d402f812d08a20374139889a887f472408144139976104a156d1e922f20ab44df4097812e03fa039c4a308623cb48458073118210fa0b7c64702dd09b622c8d6880b709b402d45af895e12d227bc30d05521bac3638655065249f40fa8f5886874b9487f8fe086270d0c27b426d8a361c220c8ceed0982378a01ec313007902960c1826d03221a7c052421f86e2087a2d1cf35277e145a1cfc39f039d15f6478857d1459168615285a30b5e3eba077c5db01dd03ae23b8aba80030004075415f8002057a2bac0011f2d068600081a08ae700045f6456b8002190a2b3c0010cf1029600080a48aaf00043384527800219ba28fc0010c890fee20583fa89ff3ae42858e1689ab34fc50e40a7814e4ef21e6c9731b2a2872119c36303aa15fc11985b30b6a13fc91983cc88fb471c185446f91322334227440f808e15821f7c47d14c50fa652c8d4b14990e2608583ee86af0bdc94c4313862607ec1038e648627261c75342d9817a0492143c3570a7d090e12180e31d9a3b4c123c397039d090e9de8ebf1da608e61c881ce846b16dc93a41e191de073a0d3c595035505be60b852518ad05b61438079062505ae12381e082d334cc4478566813b26a41e181ce812f276c56b892308de31cc8bc40739e5a422c26a40718a3e3b5a037cee91cae07f4748406d8baa4122004c60d119d00060008009064a0032004c0010012178c00f85f880131fe400480010dfa20a2004c7730d7e1f443f28001051249f2000c6390ff2000400487ba800300040e887d080030a4c000806f00da01c411a86b10d6a3d8c34a8097214e01cc1608b510fb9025e149806d00e208d40b986e90f8a149c3eb4073855201b4038829303a215aa035c5f30ab22072004c0091085))) (q (q (ReplayFast.packedGroup 6 0x442ed85d91f1e4a5414e8397174100460148011006e176c2dd85b90c4e17643118043069a158429f809f16ae0a140e881d504ba248a021c5d9174e176c41c802900222df45d380370b7616e429b809f04062d5a014c037008604ac0148083008600dc0958b37005300dc021812d01a600dc00886270c4601641ad802880b33e0c01b4029806e372c01b8043025a073c01486250c4e17642ee817b00b2025c06b8b3d163e2d5c0ad886081af00a42ed85d907f1025e0088b23164a08bc04d4059839e17642ee89150f3a11a4594402980520164082809701a700dc033804302560044313861b0bb24ea48ba811a812f073c2aa81cf08e200dc00885db0bb22df45d385651f0614c45ab81f516d1016602180370c4a176c313861b0bb2188c02c81cf025a2ca423a80970ad226ea04bc5db0bba153c56140598086034c01480370022189c30d85d90256019c02c801910360cfc9d440598086034c5948029095a17742c480370c4a189c30d8623137642a41df84dd12cd00a602180590052177401b85db0bb204b459485fb012e21fa014c0290c4a189c082817500b2176c2ee896103263bac041cb3508c62e92014c059008600dc01480d301060efc06b804301a617742c480370022176c313861b0bb207940958eeb10d64ea48fa8f1a81af18942ed86270c3617642ee8623165226ec2a885fa8107016404140978a7a259a041c0831686025a069c12d006d025e2ee8f128107176c5cd8b4712c22b5a014c0590bba176c0e780eb01062e945cd8097168e2e5455d897300523354594810b082d025e2ee80eb0bb62e6c5a383a515760d8406c4083810600da02cc6250c36135a021c043012e028c5c6801116ee00dc2ed85bb0b72176441c80590a75028e01b83bd170a2e241df8b870c4a189c30d85dd0c462d042638abb088211ac093845d1665025e021803701062e1c0e781e7071e2e12041c0e318ed010e02186250c361372021c0370bb616ec2dc85d900860efc5c682a1006e010c1df8b8d00222ddc02cc09f04062d3a021c5db0bb2225201bc097008600dc2ed85d900b2028c0698b0701062c542b480d706b20f0a06bc5db0ebe17748138b0e81a7176c3af81fb16ce146406b80d316c9035e2ed85dd204d028e00885db008601643af8097006e17745bd8b09226e028c8138b78814714640d440598146016458281fb1691016610080588147004458481a11699025e02180110bb617642b08839162a2dfc0fd8b6a808700442ed85d90086158441c81f3162a2dfc13480110bb6189c31181b701ad010e2ed85d90086077c04b8b0505a60d3204bc04301ba00dc2ec85db010a077c1008b570c4a17642ee865327d9010e04b80370bb617640218b150ad20f0c0518b05162214b40808aee8087037404b8037008614c48c781cf078a028c13440438a3200dc02180e907e2004401b91370a3203cc83f8b8481e70044313861b0bb2188c1668249067d03a6008913717464f7c5c940438022189c31180a30085037604b80370022189c3118b7f16f603740218011006e025c5bf8b7b01ba03a45a640dd8022176c2ec80a3223e0fb40ef8b79005e2c84112813e812f00442ed86270c4603cc0088097161208145a640a380ae447a04bc2070022176c3138623040603cc5824043850a097201bc043006e0a347dd4037806e15042ed85bb0b72176403cc5351071010e01b85410bb616ec2dc85d9054100de2dd85b90b7e16f401b840108063a5201bc079006e08245ab403781ba06540c58079008606241dc803701460e340ce86590dea025c0088201034307dc5af40a380f206540c580dd008606241dc8037014606fc7ce419d802231c459f82011679028e1c680110c4e188c12e80a30cb20684074c5db0bb20fe4081808481470a2c1dc838d0dea025c0518b6f08b20d1c8108b7307162dc40ce83fd00f6203c1fd8b74812f0e345a98347204211641c58b5516b20ff403d809716b9028e00881b304022de41a3856b08ba03a49ed8b308087065402183c70a32062c5dd933d1fd2028a021c5190085037603c8b0500222c2402c8079160a00442ed86270bb2188c585828504ba0374166419580f200442ed85d9032a15a45bf826984022d6a0f3c5db0bba0dea0cac5db0bb215a458a418b832a146403c81e7071a062c5828b5b16ae0ee401b845916b2068432c86f520422d5422e8a451659068600893eb1699062e0f3838d032a1464008818b16122c5458683b9161e0d1c0fa8b070a622c5c1fe838b0dee0044584826903422c0a134c1831605062e0f382690772062a134c19503ce00441e3826904022de2134c035071a14640088347040207dc5af853117020ff41c586fb0cc231c459f420980222c441008b7c83cf176c2ec81e70ad22e9a0f3c1cf0bb617741cf839106f62c3a0cac043032906260c48b5a8087176c2ec8560806f00dc58780431609065603c8b5b03172c540c4c01104022dfa051cb6d20c9020e00881ff03fa2c2203cc0790bb6176441c808300f1025e312861b051e067448183fa8107150404b4079810601e405140f3836e0a1406bce8103bd028e04b80a3238e2daa051c01103f62dfa04bc5bb0b724a54814853a80f3176c2ec8561012e01e405185db03be339c00886250b7616e4313861b0bb2188c64090870a7e16dc20280df0846) (ReplayFast.packedGroup 6 0x2bba152c00d0fb50a860068994853b003457a4297801a4822147c00d06950a2600687e284eb00344854273801a28d2134c00d0b2509660068cb484a300344d74235801a2bf2106c00d0ffd079e006883e837b003423c4199801a29820c3c00d156105e600688c282df003457c416b801a2b8a0a0c00d15fd04ee0068a30824700344ce4107801a2b42081d36901850406006936481ff00344f440e9801a24c206ecff50f96166a064c4b315cd029606a826f01d1028606984c1265102460f489ea8103035405240739b963cd411a404392520a4c52d403f852626b200fca25061e276a006c0910086178c00690110122007c01f81cb00e6018486290b080e7007c62f85a123d50036048803f0396003400f80ff0202178c2fb87730d7e49f44f5400d801a028400f8fc70ee61afc04885f5019201cc702857d052e0d32039c0810142024401f807320a5032605080810bc21834048801f007e2ab462f8491036614349b7905281430244006858505f2079a040c08100060032040c0ff003e024401f81cb250a3f1c3ba860d0ba202840408a0d112e083447840a18122010e9b7837300850246050896115d2024400f8fc70ee617d41a68961116e1e9c5524091801a024400187368123003439b896115d2258400f80a11f8e1dc478c87790ea200342fa880701220ac45128ae701920c049f48f808193051c0879389024614245ff85cb0b8a417c34590bd050e481a050c96115e102464b08fc70ee23c644ed93e9251d0206252814705ee05e47a9403b99ce25c200dc8591391001e2bf88e280070c442a58003000e006c06e879e8037001c001854b06f618fc18884a9097a089417d8151064a1bfc2b48de90036050434d866501224d5466780c9010200ec0188e2d068a3122048cdcb020e09546248e2d04023a62003c4a90271000e2548139062212a4329854b0006007c0039365081a43f45688aef15f22ac424c81d50466024488940078272001a001c4a90272000c87584a90ca6106420d854b062244fc17d80a1000e258421f81030ebe428401681bd03760bec25490a1095a44fc31f8141020e05ac1288ddf1956361c240830101e646642ef8101144e45444bf40a18396040c57781d512bd001e24f8aee800718fc87584a90ca60e342a584bd044a0bec0a8832504e6006c34e869b0dee1a1c0b7805f0eee1d240a08139005e001c00180350142216c1c1802b0ebe15c464f8255091d02861c6832504d2103c28c90210716028409d8e29020e332a09dd25b09061d7c09d8d9282df054425e832504e6006c34d86870d3a1bdc87586b30952194c1c6863f02de09641348139081e14648108c43148a120c5e6818717c505be1c6863f09523c74535885b189a408428c81990b2a05ba139c6b30952194c31f827304ea3c7442d8bfa84eb09645fa42738c7e0e342a584a9044a0bec0a88777028204e41398c91020e09546dd82011ba109ce0a88225071a1ddc25483e510b60e0c64a875f04aa36fc1008dd684d308946f48c490eee1d246678035020e38b212cc06502563ce46b7845d1ded092618688de8487112427a4237921e011c2b442118c7629b2104c20905262232104c84f108d081631489c28023004413a41e7802223820f2c01106a50776008837c838f00441d741b380222c620d4c0111a6d06860088bc0833b00444f9419580221fa207cc01101f1062e008883a83130044856417d802220ba0a0c01119c504fe0088f848237004480041158022071a083c01104b103ee0088f4081ef004431740f380221732075c955262e231a021c0eb008603cc06e84a31b0a012423781dc81d703ac0798043009200ac03480af07a64f9c85740eb81e6010c024806901c64e5c0064043820203dc06e80f326de142c021801f083a3c0407981cb0c62007c2fe87730d7e45e4075916910e2018462f40b786060f32021c00d0022129c06e80f326de142c28680fb01ee010c31f939716324a041db82110842224407281b7016d03ee95780f281ef037407980f7001a12ac08c87df268232fc4b640f780220374079801f001a12ac0e585f5069a178c2fc87730d7e3f0407b899b020e1c7a07bc5f5069a007c14480dc81e700fc06e40eb8b5217842f282bb127d037606e800c81d30ffc2ba40dd8e6e03dc37e81cf01d2037426581cb01d611dc4e98115218903ae26581cb0dfa03ac8bc89dc81d7183426581cb0dfa22cc2e890b70ee60ab439f40dda68e03a41bd85f5039e10742b480dd074503a6074801f01ee17d40758fc70ee61afc07d810501e6201a07dc011095218fc17c908104b2040a079c98f247503ae37e8af081d303dc37e8aed003e132c0e590c513b20dac07d82a481bb372c006801f048604ac0968101064a335c6bf8d2b1bde00e40ad81812096089439b40d98c6e43b422f40d78c1a175c27b40d385520c3436040a3860e0f8204bc1d10526175c11b8f2a810715fc30688b5082a003a03cc467022d016617b8140808716141d540378ba615fc0078f2b1aaa3d1432a85b3122100a637085668023189430d802909ba1914008402980b2010c0088029006e176c2ec83bf252a20e422e8b3880b3010c01b86250c3601641df812b09ba028a02cc029006e176c2dd85b90bb204ac03c8b8c808700dc0218f1d0bb617647c786ff02fa073a021c029039e)) (q (ReplayFast.packedGroup 6 0x47c453833f05c6123424483cb095a4a740d4829c823f172c0128337041e0b9c08f42a18946087a13cc35d04b21cb2106c34d004a083410fc33701fe0a8498b420d8b920ad415b888f0b0a087c4658a7482c70d342eb8025066e0bd40a0860d02de05e40b58163001a16140808385065a1d643ca9101053a156c14782b082c7009419b860d069a01340bc816f0af20cb43ca85d70c321b1c31b830127ca086c0ea8c5d05820d6c150843109462afa026c163041a009419b81990282013407f416384f20d3401282f502de041c2518dbd02c6190213cc14108760d340128179052e066407f922704f10afe15485eb18c50ab65df836b1a4d05666628da502b2344207ac0f51636253c87242899c160d4c600426986fa2ee2125c247073e2eda0bbc24702ed02d6060811b016902c664e839f0161091664e80b106a6326a0f0ca430af6297a0e4c5d701d2061c24e8275046a255463a801304d106b607482a504ea175c07f92e50d8e4a0c0a04163894e079c0b184310559058e0bc8337033205042eb860f0276058c080861882ef0e7c5f3414381fe48141a6410f92aa11040f041038b16179c3e692c10f05022e2188681091a439c25b92fe80f7009438f4059804a03a2026c0d7069900960a3807b09520bdc0bb807b0006009425482f70116022402c84b7009a12e4081404d80f612a4001802501160164044804c80b3051424484370b59013603d8003009a083425b83d900b2050203dc04d001a05bc27184a5028e05042e985e903920c0403d91df091a12b42148aeb069a0aa407f407b83920c040a384a5035a043c68c804d001a0a240b78141079601ec7ff856f15020a741e88407028605142e185c70b5a07ae855853e839306b4026800d051205bc252814702820bdc17585cb091a12240a183cb095a4a7414e41ad894a051c17b8641031207240d682ec839301340068289094a051c0a082f700b206b6125817680b30c040b784a5028e0bdc17785cb0b8a17242468489079601647a4856f051614fc14e4143894a043c17b848d09123ffc9038407005613b495082d6823f12341e591fc80b30bdc86f82ec809b0164012816f02020bdc0a384a5035a36f42568641097212dc02681770112030c10c814305de0bb42d685cb0b8a27e4145848d07960a1c14e929d0281016617b8003028e12940d68dbd27460164203848d0b9610dc21c82eb12da16b4199808b023d01660d68003094a051c0878d1927460bdc06182f3150201642e585c9056e0ad4176804d048a12345a58542835b12940a382f723be0514244807b0b8e0d542c285ad12da354c28a41758856111a0b2c00d041a0a7400982bf0699004e0b28013008e0a82009d0eb020a4d5467784a905f605d40cb800317963d3c00988f682cb04149cf915a80b7150402d80850be620741ca8541010a016c2f9881d1f4a05942e38fbb0a6905960d6805b010a05942a090370c3e17cc40e8fa5089e40dc30f85410be6006464584ef175e068408d8115039106b62a0808500b617cc40e841c82cb1504042805b0be620741ba841c810b02141ba83790dfd02160428373059a07ac91b8403084229ac2538349036618ac2a0805b010a3c745d7837303d60b342538139085e4c7431f939d081a0d64056833f09ae06b49cd89f9020a14e414291ab026e061c074816502f10b36166808506e6243c78e837103d600642a08fdf14ca09a474483511845021600686ff05a607ac00683bb010a0cbc1068359066e050430681e106990cbe00182cd141d02160c383bb001a07ac2068359263a03a40e9832f02f2152c042432f8a820cbc03f870f0d6e0ea414882070d42408c5d641eb872a1bfc1ca820d054a10c4251844f020a0e5c0f58147027645041a641eb8862128c2278395001a07ac1ba836d145608341cb82a5030e174c00c838d21ca29d417a8a6b05ae0e1a1cbd1270d010e360bc840d06b203a4197870b23aa05020f5c395071a07ac1dd86fe871b100c20084490896121a0f5c05b0a82101429c80bf018204bc0f58124870f128c24341e18ba611ea02dc05b053a0d7c02d83731071016e1c3839503c20e1c1ca838d0a820eec5158fa5008e136c190839715ce295c578830d03e2016a1cbc04714563e94190906d03e2151c4648af7061a296a1c6c38713be0e341cac37308390e4e251844e870f0e1c1b98393072a25ec2a38980872b150441c80a9020a011c31d84a7072a295c9d38af0872b011c1ca854714b50e562a080a9020a18ec25391591312151c57b4393870e0dcc1c8c9df071b151c4ed4387870e18ec0238db5071a0e3e1af89de871b12b41af898115ee12d452d438786be0a72031c38d00c506f61c681bc839f0e1c0e7438b872a073a1bec39b039d0dae1d081ce86c30e740e7435f8a9a073a1adc553039d0d4e1d881ce86a30ed40e7434b88da073a196c5d724d10bce179832c816718ac0594033817a00ca121c5ef1ed1057e1a8824282870bdc0a141538926057a059c62902a500ce0598032868b18447d6433d8216455a090c30d0dca04841954337830e12740bc426d84da146c4b7433186be073a192c3c10732073a188c0fb0b49048e15582a902450c3e1e3831c85f325cc2978a1c85a713c40ea90fc82870adc0a1408d84be0232158c3f5039d0ab617a85850c7a297430a400d801a) (ReplayFast.packedGroup 6 0x58c06080f505ea29d410d8862846b29d410d864e81ff02fc05780c1080603fa10fc4a3086229742268047094610c49b1816306da03d40d48a750436193c0a589788423000c02384a308624d8c0b1844d219a0ef412f8067025a3cdc304861d0c4217142db890d1fb625e4416864f01e90836251843126c611bc0f5c4a3086211341b88a5d219a16140ec868303cf0bd44c9407b808e000c251843126c601ec21e8677053e43342268a5d02260dc401681e7277a04b478e81c927ce373c57241e7800610f40f3812903d630a422e8bc683d7000c1cf836b1d4e142c2ff813f0a45079e001843d18460e7c744407ba68e01ec0ebc4a3086211343fa90cd034a077c09181d70252011c0ef81a5087619dc14f8199192e351460080c70062018c32f872f037a116c25e8997224e383a0ebc12d0247011c33b860480f7000c2518431089a43340d281df00f64ef40968f1d060a36dc70c8ae527ce0ce203dd347094610c42269393219a34e495d814d091a052c79081d7024601ea0ebc04703be069433b829f0512066602381df034a19dc14f8e0c82c7058c55f4139827226320b0c047129504e60cc81610271072600184a70c760b8409690cc833342c40018161039217cc2ac881d0331072600191e90be605842518199035a330c0d98beb1a7213bc3458fbb0a7d06ce21890e6835b08440014199a56625cc20e8631069613120b0c047129624f4001843d02c225cc31d8199095a36d20ccc5eb061a47a44bd8f5112b9058640084ad0d02433409b810502c1061e0bf8ad3008e292c55d8fcf139d05fe5698969139e011c0018a4b096a128418f4179808e000c525834312261614154832b0d821b9c0e586cd24c2090c564417583a223a20b7d1cb000905ae643890082d312b485e416585560aa44cf4141895e2b7209dc1d5019104e606789808247330c345410186b61ea2023c047000503fe67890ae817b07c40f780bd1f4d03a60eb89ac817302e411c838b187d02e676f839f1875021622e8d50810730bc70a82011d0501ee00181df008e0a7c05c4077800610f420e404d8006011c4289266802f04b41d9400d825a0272001c00d0332000c03b8336800701ec006804d02760504080834d0bae183436786d10e7e1e540018307002e4d1203dc07700f60d34074817903a2072203dc1ad069901de00190cd0232000a02cc331092a020a00bc1370bd23dc42568680802716dc213400d801a000c2188059094e004c09c807721ce000c2188beb1a72169400b40778006016400680130862129c873836d14ba022c03b814b002e322c53a81b927ca0c54165401380b2000c253800d036618fc0098335104a161a009c00300b200349cb84a708621134535848d036602142a5863f0126451417285870a1a141c11380e8801b00341398059002603a41a6807b066e074413a8954801b000c2188059094e004c1a6813902de003400181d511564ada03dc0030a960166001843113ce01ec02c80f5000501ee1528059051e05ac09d814101fe0d2c1b44059820208d4091834d0bae01ec19b86190d8e03fc15481e700b20d32091c27500f60cdc0914163886610d469d86f2829b128c9484143894610c444f4121886203ea083c02d029a06a2061c0bd1ef9016692e80168007050c0908225020e061c24c85d50202050430680c300b2000c09d816302d5030e061834c8287041c0c384990202048e0a0860d028603a2090c34d0246048419b8101052e4504026813a82470404090810702f20d340b7860f01d207449b5412182a204041a685d7024601ec25e816f0c1e041c0cc80ff0282061c15484990e7e0482091c10704a20d340918165033227b4074416584a204ec1a681010bae129407f8187093245040828dc10689058e1ee8152823f07a431a411b821605d207ac43109464334226836d01ea06a206ecbf9048e2fda012ce81036e229a00bc04d002e0c5c17a814b05da05bc05f8ffd041e02ac17982b50b9217142e58021004a0cdc06e848d0796046c8fe800c82374df40b440dd846a0d3401284a30187040410f4017809a009417a80c3015a030414c8315043205fc12e825b0b9618a4047801707a6121c0b184ba8187047c08d80dd094201340b1816503d6123424382e5096e096c06180df0ca507ae02684a10c7e00941e581eb1e9a096c241879109b107ae02684a1027205bc0068013069a083c8488757240603fa0b2c11f02360134250813902ca0bd42e185c703d63ffc2428d8d05dd07ae026811f023603740b184a10c7e07ac8838fb51036101426c41eb82c6128409c81650c7e0bd40f580c3041a1204177828510090836250848b09b20b944be41eb8b8e170c2508025015e12dc24582e504b607ac04740dd809a128409c81650c7e0a6c25b84d901ba1064200856918b2121a08dc04d094204e40b285cb0b8a172408d829b038e12dc2438fff0a7d046e2e285cb009a128409c8165004a046c0b182e3035212347ff828682c718fc8a2411f869a009411a810105420094026834d02c617142e48141046a040410685cb0236096414e811f04f2030a14ec101046a17242e285cb0536071c12c82a104f3175c19b8487095a236413c4259801a05bc19b83cb1ffe14fc12c8cf8835312349038488823f0134883823502de17242e285cb004a0bd4080820d001a)))) (q (q (q (ReplayFast.packedGroup 6 0x15c0fb855f0a8207a499090f480af000c2ae855f15ce013e0f489da806707ec0178033009e000c21e80311902081c73085ff08620682027c033040e08047198df90006157401885ff08620652020c0851cbd00ce017804f0066015402080030056081c1008e330abe0e0a020c003009e081c1008e33008237e2027c02f000600c414882070066013c73085ff230606ec078404f800606dc6408feb0b0a14148e385f301de03e417e823d102500ce02f809c805f000c0f280330abe015c01784fd03c500be001802f1a42015c01980311a4617fc07d847f08b23492017c0651a12015c0638bbf005e06dc0fd8cfe805f000c0f280330abe015c0638bbf00ca342406883cb03f208940f1910b005e013c68e809b278a1d9c333865d00c5031e001805703ca00cc2af804903c6000c0f2803307ee031c7d5805703f208942ae81af0372341c10a85951a51031e0328d0900ae027c67f826b006233cc06a8557030204ac66e40658006011c02b81e5006615748998cff03f2093411f855f248234a43af8065177e46e40248281115e149446e8d1a80cb015c0fc824f0136079426680c700c6011c00181e50066157c02b875f0aba4904694913319fe07e411f8d07036a243411286590d4e08541e98d2080af33dc0ec8d0900ca015c023800303ca00cc2ae92411a52157c06440658006011c0f280330aba157c0f38065248207540648d2883b333dc0188d23040207620fcc04700060794019855f053e342446881df101a33da0f6c04711a2075442087b08067011c00181e503fe248410880331a4e07b46848cf31fb612ec69281f915c907fe0198d2703fe34a428d8af683ff08446938f2f03fd08460238d27121a07fa019c0031a4e0794108892103fe011c69381e5006200cc7ed91cb072225e41e48cff1a3604ac1628cdc8423011c0f380650422349425782131a1200cc56b81d514a240ec4ea421383da349a108c0471a4e030c9f382a303ff07b468441f98982348a0f6c1fd040e080c67f8bbf013e33da0f3c4a3089e348c22e84591a4a4e6466e41e58062348c1cf81d9977e04ac22e8cdc8317000c79980ad0096088c0f8855924c500ce001818b0be6443c02380331faa0ab2019c0470006062c27385f31a4e0a7c48685851a6600cc1648bbf03fe3e1c67f418b808e062c5df8d27053e16140f681ff19fd062e023818b1a4e00648dc8fd501c20a7c4868283050233fc5328d291a3614741e08813004223720c5c047055a168c2c2829e82df33b400140a1814205bc55d41798006150440e416f800633b408bc1871151028602380a1097a404452589cf061a045a050c0a100c903b60c388a48143011c52589cf014203b40ea8ac281db011c525830d096a13040bc4079830e21ba032c0470006019403c80ed08ce175425e90110c1a17a40b78935095e215c21584c90b121ce439d871d0e4e110c23282c30ea6137c2908949244a487c4a3855d266105be8f0807980ca12f4808807912d105960238a9081e3142c0f2406592e624f400181650c76095c0788ced00ca17542f5881923d20acc32b41659302000c67680650baa20644ae8159130903c6078893c82b3000c2f3863b0b1615ec25084d30e5903c6186816081db011c525830d127101960c3885e80af07544c6405383aa1e02020c55d03dd00c601881930d7100c6001816519c200c47668041238e001402981fd1d0d014e001804702ca33840188041238e001430485c51d9a0a7c920823f1fb63b3c7a68fe50a3a23747574041800605940188ecd19c2385c10181f902de3a1a018c0030062385c0b2855f19c2165476780c903aa24ea018c00302ca157c673875f2392077c02985ad005a06bc0dc81b71ce600c4023800302ca157c67391c90ebe014c01681b91ce606bc0ef85ad044a36941de8eb9068e015c020851f0d56084c18d8eae80833b2c0208d11024e11746af405781e203b46af81271a2100c6023822502ca369461992c31d0e3f6c1278fe5198a3abc06380310426400c031405382ca3b2c6d2806500ae013c0298c331d7233140ac8d11018e19ea0b2c003008e05942f984f30c0e1874310818b1b9601cc131800302ca13cc0c585f30c0e187431080731c2e0cec765834b197501ce03981de83173b2c1cf8c3282cb3b2c1cf8c331b963b2c1b0839f186608e475c8cc5277a011c7668eb920f63a1c2cf85631d9e13fc285822f03ea00140f983410cee3d94495414d82ca2b9420e814c82cb0d2c572414da5a22e7403d414b808e128c17a8585085a11bc00a81d903cd02d61af8af680f7000c251843126c64d1c03d820d219a113452e8113007a05340a585f309de05f4188818b175e0d3c857848d016a004474e863b0a9206b411b825a8297000c218934700f6083425190cd007a0534226856302963cdc95c812d002e09f43af8bfd066a10720a5c003268e01ec106803d02ca052c31d91bf1142317457841bd805608d20b2c35b15e105362518431268e01ec10690cd007a113408992bb0299052e09c88668183011c0b282bd079e1afc52c88ed207100f6108821f01ea011c251843114ba4334089844d06da03049b18163035e089421d82cf05ea086c2d6814b046a0c8459d826705164bfc13090af0c3a3a7425e885b079200f402d81bd0e563eac7f183a68183011c251843126c6) (ReplayFast.packedGroup 6 0x8c0138cb9045e187428a81cb0c62135455687e08163027401980e326260c9204ec0ab006602bc07184a3053612ec857843125fe113204ac05d056e09b4734404d9f16010602681ea807f175c55686190e7e1b1c3ca863310ee22fc9728f64806700fc0158023002a0a6453a9389002a008c01380331972010414c803f005608d404e84a3016229d404a843101e6089418240338066158c02040dd845e135a04ac41d0129027602080330ac64c4c00a8023004e32e406e85150c5200fc020809d0172107426b862b016200540158299115e21e40df8011044a300a06ed313013a02e4072829900560054011803f037202ac25084d700820bc424080dd01f5039698983ac81bb089490640b9845e1072058c03f0046005407c8299037901060588a6501f200cc056831d01564c4c1d9841d063a016c7a181f126720e7c22e8bd4807f00fc02080b19a720c72020c041007f02ac015803f094610c44d581a8807f02c405580ad03f2039419c931301720a8c15880df05a203741498347007d037e00d82e3138d02ce27d898c81634c4c04e40418ac600ce14c8041006606dc0158023002a02c411a8586816300cc0db802b002a0dfc020861d0c5202bc04e841d09ae02c424080b3004e00549cc812f03660472058c033036e00ac00a837f013a037c0728299017201043148223027e045407d844d04ae096c06e878701ee0c9c1524041808200cc0db80ab0162498c0af84a31e4204ba058c0410156009c00a809d01ca037c05885b705fa3ca40978431023902c604e80df01ca010401981b7015a0a6405c80ef05860ac40e980b103be03de291839f0472301a058c2851f0e02c2077c2990b96008c01380150f7a02b4015910705020a1417382f10c4218b424084d708390376613839f1d2d02861be80dc80cb0194134815506fa2fa2032c24b02aa05da02ac13910c901060118027002a1ef411180af015a04fc2cd82808067088c0118027002a1ef405780ad0b3614d2017c27108ce0a8a016d2d115c90036018802f006604b4006822f02de29b47aa809c801b00bc0188033025a0ecc2a08225038625cc006835900aa00b42bb80ef0a0e057c9c98065007605f415382bd0d861d1c2688ad6805b00bc0068055038600c4019812d00820ecc112802d036e071c0af939309460d4c032803b031205f415c820705de04fc72a8c3d03ee3882032ccbb00ca130c042402d806600c4017812d001a015402083b3044a02842b184a30232044c224850306e203dc01681dc83d7081c177805c805b128c9b1802d14ea07ac126400d801a00ba0e3c031006600bc09683b3036e0dea0e1c1c300660d2a0e1c031006600bc09683b3044a313c13d8ef1038611241a98e2f040207dc74f81c71cbd0d4e28581a084f700bc1ac800c83872394717820103ee3a7c72f8fd1239606dc93140ef806200bc019812d076608940e1835301dd070e09681ef23ca070c0ee809c81df00c409683b304f6319c077435386b20272006c00d0061095e1519331058503be622852b1cb90286019837b0082095c0178033006204b41d982250a0603bc05084a501ed028617b80a102ce081c1a78ee2814302845694041806600bc0188237002e00c2019c033005e01041aa8353179d0d56094803086a711746274041808200ba074c4b104b5011e02380e8807f011c01f41e1808e07821a8c0471af5082602382088077011c01d4043808e010a00dc047003502de02380b6869f011c428400386ae000a1a6c63900050d26809800280d701ac001401d803a000a1a3c04707dd0d160238f6684af095c0014341808e19da182c30500050b86170800284e309c4001433f808e25e219dc36700050ce64dc8002866f011c4b543338676000a198c04711a10cbe0238962865b011c4d94321808e243a18fc04712190c6e0238fda863313cc00143178a26000a18ac04708490c464a28002860f011c8184303808e25c217fc04708590bee023893685e7011c40142ef808e0c0a173c04710c50b8e0238858815302a400142d38ff6000a166cd1700050b2e02388688593306c00142c3808e23b215bc04711b90ac602388da855b011c8dc42a5808e1ec2151c0470ec50a860239240853f4984001429d903a000a14dd2d900050a660238b3a852f2484001428fa39e000a144c04726490a1e0238884850349240014279a472000a13ad371000509ce869800284cf40dc00142639ebe000a12cc60b0005094679d8002849b011c17f423f9e6e000a11ec603000508de3008002845f18ec00142258bfe000a111c5f30005087e02389a2842b011c5254213808e290a108c0471119081e023831a83ff011c52b41fb808e0a8a0fcc0470631079e023894c83b3011c52f41bb808e296a0dbc559000506d62ae8002831b011c4d640f9808e0a7a078c55f000503463048002818f181c001409b808e23e2042c04714a1018e02389b080bf011c5314057808e27ea020c12d006100ce02f8033079100d60238974806700cc0178057006204a402080030aba157c01885ff2396320458e8195203607c47058d5719d63a8c1338035031a018c32c8527211a0ffc74d847f1d41015e02b80030aba04f2032c047053e077c70540578006011c2ae805714b607a44d64057800600cc0fb855d05821b0c3a3805713be40ec57b40578006)) (q (ReplayFast.packedGroup 6 0x1d611f861f0911014e019831b063e0ab4129825500920384416833f01560a8400f805320f6034401785c50c9d014e01c8033049e0b34019824f01560a8418d833f00d20ab412982550092085c47e80530191019e13a808e8093030c11783330942483a019c067045e00e402483bf006601d410284dc80eb08bc06d80451dfe023a033c039009203c42a0801f000a02ac03480910072050c024c033003e2f6a019c07501a217040198f1d01c64d5c0dc80ac806702ac03a823f0c42457c19282590062008c30f8049039600e400f8067015a083c0dc81e302c60dbc05880b7097e16540d59051006502c611f862122be03442e1861f020d02b612c802301a2171411f86210c3a02ac00f82610b2a0c440d5905108b200cc0a38f4c8067096480880690bd200cc1038b830cad01d6024803901e20ef40f180750c3a188411785b701b600e40788541003e00140558069011e4bd4048d011012101d6024803901e2078c0dc83bd077e01d40568eff016218a43168260816300e41df83bd09ba02b2023c2b703d2011a056c0c70b86133c01c80f10a82007c00280ab00d202468df809080eb019c01cc039045e1284170401f815a0a14058801f04460c6406383ed114d007e05680b1050a01d403481ef2036471c8da80bd002a229c0de823f003e3b5404e8e191d621e046e581d501e20b0a041c0f11b95007e03480f30f02007c70a808303aa037c6e5401f856e0d3c2c5845701e2007c2da89e481e711746b240b186360c7c80740ad850a0f541118319018e187431082210049024609e809103aa02b2048c60d027a0244056c1ff01ae276a048c78d18ba13844c04073863e02c2034c0ad00d201cc8e5800501222bda056c0ad171601a4011822f04b2031c11191cb01f20a842b183d709f2260c03d8312815b01a41238321006101a603480ab844609440da80c7045e00e2034caf700d208fc068861d0b8202ac28891c7034d02ae034823f0c421874079847d015501a605580691d1202f40d8406981ee0a2c0f781c1238e0a340f983410c9e229c1ea80bd00d203c40568d6508ba3b52056c0c9131a28cc99a917080d300540568563007201a445c83d713e2091c8e9803081ef07c405540cb800a149406540f383be069409140ef80e6008c11f80d10c3e18842e185c502ca0ba474e848d017e14944d583f308ce1fda072c023007201cc06280e501de01047648407097611740cd8d6481df165476c40e5804600e403980c501ca03bc079800503e2030c1458eb281e714940fa81bb15ee260499489de81df00e4039802308ba03bc0dd8af7061a277a077c525000a039e01c807303e2030c05e8d6081cb3a1474584070976066c0d840c588b2008a039c1b504a100e6011824700e5008e0118251036a031401c8073883a00c201cc223018e188430e8251036a0c6401c8e891b9601cc70c826503d903160118251036a088c063831f062a00c401c80b181c23cd46e58336813b4cfc8e389f08047008c76893e7018601040fd8ed5016239d404e805f018a3b142b68afa813b008c76893e7018607ec0208ed5016239d404e80c51d8a1e0425a856d13c9037e07880c881633a240f9800501624cfc9d781fd009206e476980f103c5031620387ac813b008c768912700622e2c0dd808502c202747698213051203c41ef81fe8047008c0a08af681634cfc80e93ae8047165425684f90046406c96d40239daa027476980c5016215dc30e862b018e03242e2901b18d627ac75883e7004502c60cc81f31daa02c406385c52036471c758864f019238640ea8022818b03c406740b18c4207cc0cc830b22660092055c0e713d502762ca851b1da9025625684a101b90206572846715a50136042830d13a9010606190da8073091c1be8c34806708fc13882b70546119c76a851b1da500be1038094801700bc123800a805f30f41cf8ee28047250c0f3400b86fa30fa000c09d0066038c000800b1bda08e49898de4801700cc071809d0046002c00081e5009a00e400a80ad01563e9c02082cf018a06bc040815b005e3b8c9e38d751fae39f40dc8fbf1c5e36bc334914a805f00cc071809d008200ba026c03301c6000406d809d008200bc669400181563e9c000400b804e00cc07180150082047414c85088003000401980e300160a64026400b813a4c4a000c001048e027400593131bcd0006013809d002a00cc011830101c60104284811d0162091c07080db0016038c06280e50316000466f8c7b01be3562000c0011c82340406f8ca880030b1413b818300160fc4072800111ca336c0fa8d0a810300cc07181e5002a056c01793c7039e0202017c16706962aea011c0ab015a07e4058809d0066036c07080e30056008c096802f036e0e0402682a304ae059c072cef11a3e3a5c6f38ccd01bf0fc40ad8080809b0134771800b1dbd013612382391db900be01980230256038c017804189420a6a017c0ad015e02ac0fc84bb0081008e01980150046027407180af0156009c0638125044604c408e816f09760132011c0b1013a00cc06d80e101c61874310822f046e16dc808803100460c64422924d09aa184430c86c708260334109890901be160455240238066038c058823700620274117901101c2188406d861d0b6e02ac05681f90ac607c401188e5275e00bc4d34023802a) (ReplayFast.packedGroup 6 0xc43af8010801b128c00480050026433408c8105031215dc20e814d00ba003401180cd0c62271470080d68023128c01e8563001200ec0028013219a046427780471b6a0cd42a4808b0022096a02ec4a3007a00240028013219a046408281890aee15040a689730c1a275456b9317055244642d3403d800a004c00490bb029500be01180848003128c029842708aa00049de4005800a10c44f380f4801700f40eb40058026128c005823d0b86113c0028013001608f411184a30b86113401784bd040e027402d834f03223ba2005c05d005e12f410390cd00a61074005405da6de0d640238541094600bc25e80b3069610c49b190cd033a041402983530232044c69d82cb000204fc2a2805d013a46cc0068065014101762918291219a041401786810176053c2578ff9041a01ec2d580c0805f00bc17784a7035a017404990dc80bb00bc02e8013047a088c1a7405d805e0bbc0d68013104a099c16182b700ba08f405485c3020a439c1ac805b05b602ca02ec02f05de129c0d684310e7900be1038013005e023c04a84a300ba015422a844f07720a3a02ed12700b9025604a802e813b107c8384095883a023e10381b300b6023c049c047077206740098030811f02a402a8240805f06b4103808f035a1a048668137020a00ba047ca1d095a023c2f48f710f2a1afc5a884e8811f184403d4073868e0632017d26705f1004e004861f0026187431082ff02c600ac00a8825004201241178073011e00d418d9123046a3c8425d83c9055a0a0c29c802e811f187c009861d0c420bfc0b18015009216dc7469347011d01ce30f80130c3a188417f81630056005405780bf05e60c7c11a85b713561184047401381721874310800905fe187c02483b3000a01cc6e58012812307547b78025055237ac0ea84b50d7a034c81d83ff0d92061413780d51eb200a40fe91190b210076012801d13be06344ed899b127a088c0ea82ab0ec24d7c4f29321269e20443f0817906b2055c80892f510ed0076012858913be276c49e81d5003a0d6c4f2909d230e1d2c36382c1020a024486689ce8123126c7848876803b24f411189db0c1a06d411e861d003a008400488e9069a273c3fe8876803b06d4111823d0c3e0a5c4ea87e7003a13bc990808382a6273a03ec29311d101d6420816080d31d144e240258cea009428c878080cf10ac3b2402583d200940338068804b0094034c58b03b100961868025055227b2012c2a90b1616342c7851903d20764186923f0d961b3435f86d30dce49f419481cb039a080410180c9052a0a4425a830d057e061404380250b0a01a4167827d05ea097413285570d0e1b7c03882e500fa020c6cc40719826020c72c4069945a1aa416a406785520c342f382c706ca1b2a00bc98113be2b9c84f8af2800b005c002405582520012029c12d0009012611b8004808f08940024045830e212a021c2150526244a020c1d5116d00e606993291ede40ec0c280a4806708bc124403189460a6c1db842108624d8c0008f5a80134d1c01880550bae07440198039052600240e883432076068c462403980aa175c0c6821100be4b9424b860d1ec60c1c3b4403380aa00c4019818d010a4b9411786c30e8e00e41338825037647340ff403980aa00c4019818d25ca1b0c38581730e8e0214117821103a2128c07c80930392084c18381b3093a01fc1ac823b07d60404107840d03fe0ecc2858244806700c402a81d10bae00cc004c87713d600244e2403380620a4c02a81d125ca40ec36188c502e60ea4559403190a623a446a809b094624cc25a8fcf095a037448e40258526009448e88e9012a12d2012c2930b5e23a2011c0cd04250086310861d050a009413f8fc906a1007e0d1833c800b007c01c800504b203c40ef8021077e00c4055809d180602f422e8bc8800b00e40188021003e008c00280f1077e077c019845d08b22f244db8e1a806731cc2c14005804602ac010823f01a218842e2845900660014020840302ca41c416b819b008d010601880ab003e01c40218e8a8067008c22c845d01cd00c600f80f8804302ac010801f01f200c474480cf008500c601882470043007c03480f9006609642a080f103be0acc010880d1c0e010c92690f50e823c64020818d07ce0582020c29323c623a2019c01f01f2008c01980f1047e034492a83c901ca18742e083230796116404f8fed000a16540d580431d1603bc7474033818a007c0ef80f900d200844068e1b1c0e030c020804303e235ca010c33113b645940ff401f803e00e40108045006602fc18f8125180630dc07891c8806700cc0298049008a008401c801f0156300c61b80f100ce472416c859c80cf00140e280cb056d014e02480450326008401c801f05ea0bac2e585c501fa0344092813501e20c6c0d08c02809301140c9802105e60a6494d820702da3d32022c021026500ce010831b2419008601c80ab003e00cc18d831f01c20cfc41680450042011c32785c5056a031c068833701e249d2023c00500d2011c6ae845d1d610086022803301c20c7c18d833f01560a8400f8005024e064c0928171105600841658eb51175011601980e100720c7c18d882d067e0ab405582a1068a01a4022825304aa012496d806700a6049c7948193024a343c176802700ea0efc1de8e0311d6110455d82a31bc1))) (q (q (ReplayFast.packedGroup 6 0x5c8c2861d0479005e0078223053a00ec4bd89db03fe4fa425a400f800221d4005803b0c1a003c10a8161031a06ec0ec82a90bd6090c27280670d95003e0008875001600ec00c85eb001e25a44c2878112ba4e5400b4019800221d4005803b13ca277c08689cf0bce01844e2801789321e0a007c03b001212d4256800f01ae005c97482031edd005e01d802520a1003e000849101ba4042005c0090016003c0008017060200ec3068013031a07fc00c81bb00d60cec808804a803300040c6821500320d7c166837706de0d6453a842b0212008a007c0010016002400b803b0c1a06346f5835b0a8e1b1c0dd82972022003c109400b801613c401d830d26420004004803b061a002c278839104460a74041804c8017000401d830d0012005c2eb89cf13b62794005838f0b2a277c08682cd00a201844e28f1d02a612640ac804c8017000401d830d13b6273c8c2806b0aee054c02640098012002c00bc16123c200ea005c00b0012005414e85c1044600ec4c0816112f600941148d331081005614e82230076177c4c0813d004a104429440098036004c00d8301002e002c14e85c50446002418190610c9e09f410c9389002a007c5fe8ef503f5007e12f82ad040a037200ac197096e0a74111822f0942240c26e833508e60052004c01700160a7411180f9002a014c5e593cd001100560008bfd03de00540158383061d002600080170016493407c829d0bbe1714111822f007618340298bcb00120a1463582270c5a135c184804501d612b4085803e8013000407c829d044600240bf810b1a0633ec0fa8d0c8013010400482091bf9006e00b800b053a088c00f801b1c4e075401b8e5903ea3a4c1508028806f46d4014c0c91ddd006e14e8223040e0a6401a82f305ea006c029802901ba0f6478493a0805318a4254808c803f0a7411180f900362f2c02985950b0e128413c801f1c4e04ec777401f81f2081c16f82dd05ee05ac1138852802f002c14e85c1044608bc6998273062e03e4314938f002e006e35d8916802f0004005822f062e0d641398577053a088c2e08d330076006c1868017003e01e4116805c803f000401d830d003e273a00bc22f062e09cc314938f053a088c2ca803b002e0094028401b80020c0414e85c5042a00a424c8287043e4e2400d4029800208541ac8577045a084400fc3590aee255c8bf400b8002002c808801f127a063401489db006e1c7c4748723002627b201bc00113ca063449e8875007618342c2833b1a660bf44ef810d0b8e01842f380a30e5a05a44cd40298002007c49e9011007618349708c5c803f00040058151003e404401d860d0bd600a402a830d00ca25a44bd895d06c600da032c5af007501560009011007618340b081ff001a3172014c001202200ec306802902c2012c19d8a65037616540f781e9004a39b2025c307240a026a014c001001621d4808803b00522614858822b124a260419d807480530c3406b84b50aee12b414f85110a2e12940a285c70b8213ac0b48195090e081c5a5804b0efd007e01d8973009a275404282a9007227b40ea891d15ae0cec85185ed0c69002e000803b00162aec4b9804d13aa021445882a9021627b40438029123a17b419d8ad68017015400081170076002c00f85af10ed007e00f803a80bb00ec45d805b917e08ac43b4055807624f40b08fcf10c900ee4c68ff100020154808803b13d62bc40ea8149255501560008ad3053a088c01d89eb15ee2bc42158230807700044f5803b0b0a0154117829d04e617040e582d3260a05fc1ac927d0d8a1c84462849b023501564f58ae500be015401380991189015601d804700aa009c05a801915ca29940f789eb15ee119c0f4805b040649f435e8dc70d920c9c121405b94ca07bc57b81e920c63904519803505f605741e04055800200ec5728a65008e07bc56989eb08ce39940f48af6808f1614164403b800227ac01d893303a24bf4559800113d649f4363806d02fd00f602f8af7132224ca01dd01125fa4814499403181aa0c3415486cb0f2a43047ac923523c6060413583ff0c6e15d2014c30d22b2021c35e86bf1e321b24372923523c64304194832b004a0ffc137818f01aa07d4014892d0b21009e0008ad280474e2410840178002404403584bd002e12644e0401780022aec03589cc802701cc439920a802300044e7400d842615fc0ff400b8002045c0b0818d01320842004c5970659001608b8001802600040028223047900160008011035a0034873805b053a17142538a5d04c6004c1db80dd000a0d2401e8f790046106c004803b05ea0f546458cb30b2a08740e5800b004e009400b4027800202a402a81ad001a439c02d8d8308ba3c1a011c011094e00f400080a9001a439c0118d39210d008e00880230022129c0068a5d035a000400983491ef202a4029934d0011008e19081ac802300340088053072500460008011215e008c1e3836d24b60f22011c011215e128c0068023004e113403b92ba804f0034229807711fd008e00083b28023000400880ff076600041e440118022001417a80088023004c002800105ae171411e400d8002004c1474001894600340a180530002029c22a400d894600f40238005001a002401d8163002a009c0de821b27b6356c09084310e7a0a6401a80e8801b128c01e8013001a) (ReplayFast.packedGroup 6 0x6000800f0006150499883db0f2a075400286170922005428080dd0e9612b43638deb057627ac2d4801d0c6500160018541237e3172000c0270052003c0028007000212a406e84ad096a0042000c1d50002016400d401780322622000c001157500560009010801b0004564400580020014076800f13b6059c00088b701da4e1436287210216126c2158444800b000c2a0800f000e001499883e310ee024446240078026001c00181b50375001e000801903fe08540079331002a000c00682130a8212640ea819f04662eac0038211020a015c3a584a9031a0bdc36384dd076e49fc0bd84210112026a00ac00106f607fc10a933100020854042802f083a119c7784013802e004c0ff8001003e005417e8013042a1464004858508fa06340f482d3005e10740158084802b008400f8015001e004c0118001004a00240f482150a3200b413e859502ce399a016c00103d217bc10a8211068e0e22011c01300bd008600b801303fd00560c68013802a003c00f80230042004c46240158002003c00f80230042004c2c280090a320bf423e801503d20b4c20e802d0102397a015c4671cbd005600f8021001e008c4f580138032000c2a085850a32179c012801500560bf423e80310026081c4cd8229245e0a441008dbd039607d40388204806300642c284a5031100ae001854100b500a60008ac28047003c00f85190042161401189eb004a00c42ca802b00522752018c9eb004a004c309899a805700040c381a308ce37c2014c01909420622011c001030e042c0f49385010e1af457d8ff109ca10ac50c40218042005c0018541002a276a010c01715e1007e00f80210422008c0018541001e2644010801f10ed00860008023001e07440018541002e061c08582c10d861a940108331009e4cba010c001001e008c0e8818702160b0436181730d4a000c2a0800900420a4c78583a913890086000800f0046061c014802100c500a60e8810b00061504012818d055207a43a6820b0b620e2c0844023813623a400780030a82146400a803c803f007c00789eb0043000c2a085190079007e011802100fa003c0108175004a003c01182290042007c88688e90c1a21cc17b89c511ce254c04b8f6325e1008e0c68021801e009415481e926f2000c2a080210e9a13940ec4021801e009415481e926f2026a00fc001004a003c10a801105520c3408f401b80022a5200bc001002e085400d8547002a273a00dc017004d00660248002802f151c00b89eb0c1a01a200bc00f085616d200ac02503d20c3400b400f800600540074017a46a18d43cb85b30ed500564c6893d036e15040b0898104562612007c97b131a003c000896900060124012898104ce4cc42a0895d09323bec4c2400f931a26140008969000625741b18541195e1d0478c8161246a24f2005c1b5000500260788003801224f401d8161061a000c005800f12e60a7400a82230031003e0008009127a00ec0b0830d12d2000c00580d912b900260008003001600ec00482150122273a004c0090006002c01d860d001e275414e8223003201a44ef400f8006002c01d860d0122021414e8223085608c40dd40098076000c005860d00120244215846710da084a004c003001600ec970815280072ab400080032022003c43a8009039600ec30687691ec649f40b088411249000e000800f0012077c43a803b00d6471c00185770c5218ac2868595061e014c5e5817b022e43e401982130422026c0dd807f004a32b2001c0010012077c03591c7053a170425e800f01f221d40e5803b0a1e0d64001811721f210ac00b801b1082234c492401b821200e200bc001022e05840848210800708bc2548003271e081c00988f4801f000449e80090396063401d88e90526390c4cd89cf0c1a239c4e2936b00da126443b86c705ee0aec15380968017000443a8009039600ec306800b127a06344e789db138a126402389df0bce0094917899b05ea2794030810326d6051c43b400b8012072c01d800b02a2003c4bd81ff24fa40ec06986bf0061003e004803b0b0a29940ed804705a6003c0b08981027a0c34012911d0c6a1e5c2d982af0e9e374c4a0835f156e0444299400f808e000480888750012072c01d860d24fa1af436386c90c32003c0f0400b8016005c111829d008e00240e5803b03fe0cbc0694017800200240e5800b24fa1af4364811721f2003c108810b0012072c93e86bd0d92003c01d860d03c22552007c2a90076035c91f90508017000408b90f9007617ac43a816112f60c340238981004a42c43c140098002003c004835b00320a5c808826709e2002c01d860d002e00d40b2801b02c225a44b9858108ce12bc46a80211231006e000800f00120d6c00c8297002e059401d81d5003608540428467095e38d200dc0010012003c00c835b052e13c401d8091139e275499081528033151c278803b0722260404881ba802f0004007800906b613c4005803b0c1a099c14b90110032006c0ea8e091c46005c0108043021e119c42e401b80020064007800906b60a5c808826709e2002c01d860d02c225a44b9858108ce2354010806e8033003c004835b052e00ec148831f063612ec00c8161127a484c4b94019801e00241ad8297001600ec0ea8db91c46389426089d52076021200bce0903fa37da007c00f0446)) (q (ReplayFast.packedGroup 2 0x600780130002000c0db80070376003457b89df096a12b413a88bb270a128400b40078002000c0db801313be000400181b70026001c56e8001000606dc00981bb0b5e003a003c001000606dc002c01315ed00067f88007001e00040028af113b646fc06b4005800e003c248801501ba12b44ed84b515e1) (ReplayFast.packedGroup 0 0x40058005002606ec007800315ce02444ef40038012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28669 : (runProg 6 (evenMask 217) (s28669,get4 s28669 0) p28669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h35 h43 h56 h64 h76 h80 h84 h90 h91 h99 h102 h107 h108 h109 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s28669 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4528 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z982 20),(R (R Z5529 u56 56) u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2007 71),Z6795,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3115,Z7507,Z3115,Z3115⟩⟩,⟨⟨Z268,(R Z4978 u127 127),Z268,Z268⟩,⟨(R u71 Z1163 71),Z5696,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u109 Z2334 109),(R Z6922 u28 28),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3425,(R Z7684 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z430 65),(R Z5257 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,Z5962,Z1553,Z1553⟩,⟨Z2586,(R Z7103 u108 108),Z2586,Z2586⟩,⟨Z3663,(R Z7844 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1762,Z6530,Z1762,Z1762⟩,⟨(R u62 Z2790 62),(R Z7289 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4663 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),(R Z5571 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2079 u102 102) u120 120),Z6827,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u126 Z3203 126),Z7534,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5011 u102 102) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5737 u102 102) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6960,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3473,Z7724,Z3473,Z3473⟩⟩,⟨⟨(R u43 Z512 43),(R Z5299 u117 117),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6058,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u35 Z2625 35),Z7158,(R u35 Z2625 35),(R u35 Z2625 35)⟩,Z3713⟩,⟨⟨Z773,(R Z5431 u91 91),Z773,Z773⟩,⟨(R u35 Z1828 35),Z6682,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u57 Z2935 57),(R Z7349 u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4062 u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,(R (R Z5604 u102 102) u117 117),Z1105,Z1105⟩,⟨Z2151,Z6854,Z2151,Z2151⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7584 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5053 u117 117) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5775 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2461,(R Z6993 u28 28),Z2461,Z2461⟩,⟨Z3566,(R Z7747 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z628,(R (R (R Z5337 u56 56) u90 90) u120 120),Z628,Z628⟩,⟨(R Z1657 u80 80),(R (R Z6310 u28 28) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2666,(R Z7200 u80 80),Z2666,Z2666⟩,Z3775⟩,⟨⟨(R u65 Z851 65),(R (R Z5459 u91 91) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1865 u99 99) u108 108),Z6748,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u121 Z2955 121),(R Z7412 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4945 u90 90),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1126,(R (R Z5650 u56 56) u120 120),Z1126,Z1126⟩,⟨(R u43 (R u35 Z2204 35) 43),Z6888,(R u43 (R u35 Z2204 35) 43),(R u43 (R u35 Z2204 35) 43)⟩,⟨Z3359,Z7625,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5211 u91 91) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1484,(R (R Z5849 u117 117) u127 127),Z1484,Z1484⟩,⟨(R u57 Z2509 57),Z7055,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R Z7783 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5372 u90 90) u102 102) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1726,(R Z6409 u28 28),Z1726,Z1726⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7254 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3830⟩,⟨⟨(R Z913 u84 84),(R Z5501 u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1940,Z6770,Z1940,Z1940⟩,⟨(R u57 Z3019 57),(R Z7458 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4356 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4543 u56 56) u102 102) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5536 u102 102),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u71 Z2019 71),(R Z6802 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3121 u108 108),Z7513,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z287,Z4984,Z287,Z287⟩,⟨(R u71 Z1171 71),(R (R Z5705 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6931,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3445,(R (R Z7693 u28 28) u108 108),Z3445,Z3445⟩⟩,⟨⟨Z457,(R (R (R Z5265 u56 56) u102 102) u120 120),Z457,Z457⟩,⟨Z1558,Z5986,Z1558,Z1558⟩,⟨Z2599,Z7123,Z2599,Z2599⟩,⟨Z3672,Z7852,Z3672,Z3672⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u43 (R u35 Z1773 35) 43),(R (R Z6554 u28 28) u108 108),(R u43 (R u35 Z1773 35) 43),(R u43 (R u35 Z1773 35) 43)⟩,⟨Z2825,(R (R Z7297 u28 28) u80 80),Z2825,Z2825⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4683 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R (R Z5578 u56 56) u120 120),Z1079,Z1079⟩,⟨Z2083,(R Z6835 u108 108),Z2083,Z2083⟩,⟨(R u126 Z3207 126),Z7540,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5018 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),(R (R Z5742 u102 102) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2390 126),(R Z6967 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3519,Z7732,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5304 u56 56) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6154 u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2635,Z7166,Z2635,Z2635⟩,Z3722⟩,⟨⟨(R Z781 u12 12),(R Z5437 u91 91),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1832,Z6710,Z1832,Z1832⟩,⟨(R u57 Z2941 57),Z7365,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4926 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1110,(R Z5613 u117 117),Z1110,Z1110⟩,⟨Z2171,Z6861,Z2171,Z2171⟩,⟨Z3324,(R Z7591 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z336 7),(R Z5195 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),(R (R Z5780 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2475 u64 64),(R Z7005 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3572,(R Z7758 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z637,(R Z5347 u90 90),Z637,Z637⟩,⟨(R u1 Z1666 1),Z6350,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2674,(R Z7211 u108 108),Z2674,Z2674⟩,Z3782⟩,⟨⟨Z859,(R Z5466 u91 91),Z859,Z859⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z6754 u28 28),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u121 Z2962 121),(R Z7421 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4952 u91 91),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1132 7),(R (R (R Z5660 u56 56) u102 102) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2244 43),Z6892,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3376,Z7630,Z3376,Z3376⟩⟩,⟨⟨Z387,(R (R (R Z5219 u56 56) u91 91) u120 120),Z387,Z387⟩,⟨(R Z1495 u125 125),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2541 121),(R Z7064 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3617,(R Z7792 u108 108),Z3617,Z3617⟩⟩,⟨⟨Z683,(R (R (R Z5379 u56 56) u90 90) u120 120),Z683,Z683⟩,⟨Z1735,(R Z6434 u108 108),Z1735,Z1735⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7261 u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3839⟩,⟨⟨(R u20 Z926 20),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1948,(R Z6775 u108 108),Z1948,Z1948⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7466 u80 80),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4570,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,Z5544,Z1032,Z1032⟩,⟨Z2045,(R Z6808 u28 28),Z2045,Z2045⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7520,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4991 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1182,(R Z5712 u102 102),Z1182,Z1182⟩,⟨Z2348,(R Z6938 u80 80),Z2348,Z2348⟩,⟨Z3454,(R Z7701 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z467 76),(R Z5273 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1574,(R Z6014 u108 108),Z1574,Z1574⟩,⟨Z2608,(R Z7132 u28 28),Z2608,Z2608⟩,Z3689⟩,⟨⟨(R u7 Z725 7),(R Z5419 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u35 Z1820 35),(R Z6586 u108 108),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R Z2848 u56 56),Z7309,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4699 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1089,(R (R Z5584 u56 56) u120 120),Z1089,Z1089⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6840 u28 28),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3231,Z7558,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5039 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1250 57),(R (R (R Z5750 u56 56) u102 102) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2409,Z6976,Z2409,Z2409⟩,⟨Z3530,(R (R Z7737 u28 28) u108 108),Z3530,Z3530⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),(R (R Z5310 u56 56) u120 120),(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨Z1637,Z6190,Z1637,Z1637⟩,⟨Z2646,Z7177,Z2646,Z2646⟩,Z3742⟩,⟨⟨(R u1 Z814 1),(R (R Z5442 u91 91) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,Z6719,Z1836,Z1836⟩,⟨(R u57 Z2945 57),(R Z7393 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4933 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1115,(R (R Z5635 u56 56) u120 120),Z1115,Z1115⟩,⟨(R Z2186 u108 108),Z6876,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3333,(R Z7595 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z340 7),(R Z5201 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1461,(R (R Z5786 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2488,Z7025,Z2488,Z2488⟩,⟨Z3589,(R (R Z7763 u28 28) u108 108),Z3589,Z3589⟩⟩,⟨⟨Z652,(R Z5356 u90 90),Z652,Z652⟩,⟨(R u65 Z1694 65),(R Z6363 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u20 Z2681 20),Z7222,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3789⟩,⟨⟨(R u20 Z875 20),(R (R Z5472 u91 91) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u109 Z1908 109),(R Z6760 u108 108),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7436 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4959 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z5667,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2250 43),(R Z6897 u108 108),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3384,Z7641,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5232 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1499 u125 125),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2560,(R Z7073 u80 80),Z2560,Z2560⟩,⟨Z3635,(R Z7808 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5399 u90 90) u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1746,Z6470,Z1746,Z1746⟩,⟨Z2741,(R Z7279 u108 108),Z2741,Z2741⟩,Z3858⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5510 u102 102),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u35 (R u7 Z1984 7) 35),(R Z6780 u80 80),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R (R Z7485 u80 80) u108 108),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4580 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1051,(R Z5550 u127 127),Z1051,Z1051⟩,⟨Z2061,Z6817,Z2061,Z2061⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z7527 u28 28) u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5005 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1210,(R Z5732 u102 102),Z1210,Z1210⟩,⟨(R u62 Z2365 62),Z6953,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3469,Z7710,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z479 76),Z5292,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1600 u91 91),Z6029,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2613,(R Z7136 u28 28),Z2613,Z2613⟩,Z3694⟩,⟨⟨(R u71 Z748 71),(R Z5426 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u35 Z1824 35),(R Z6673 u108 108),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7330,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4720 u117 117) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1100 u30 30),(R (R Z5595 u56 56) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6847 u28 28),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3237,(R Z7568 u28 28),Z3237,Z3237⟩⟩,⟨⟨(R u71 Z328 71),(R Z5046 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5770 u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u109 Z2431 109),(R Z6988 u108 108),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3548,(R Z7743 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z620,(R (R Z5317 u90 90) u91 91),Z620,Z620⟩,⟨(R Z1653 u80 80),Z6226,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2662 u99 99),Z7186,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3759⟩,⟨⟨(R u65 Z843 65),(R (R Z5453 u91 91) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1856,(R Z6727 u108 108),Z1856,Z1856⟩,⟨(R u121 Z2949 121),(R Z7402 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4214⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4939 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,(R Z5642 u127 127),Z1121,Z1121⟩,⟨(R u43 (R u35 Z2194 35) 43),Z6884,(R u43 (R u35 Z2194 35) 43),(R u43 (R u35 Z2194 35) 43)⟩,⟨Z3351,Z7603,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5207 u90 90) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1471 u30 30),Z5841,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2504 u80 80),Z7037,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3595,(R Z7767 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z657,(R (R Z5367 u90 90) u102 102),Z657,Z657⟩,⟨Z1712,Z6390,Z1712,Z1712⟩,⟨Z2694,(R Z7244 u108 108),Z2694,Z2694⟩,Z3806⟩,⟨⟨Z897,(R (R Z5495 u91 91) u117 117),Z897,Z897⟩,⟨Z1929,Z6766,Z1929,Z1929⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4327 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4965 u91 91) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5690 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2268 u12 12),Z6901,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3390,Z7661,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5244 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2581,(R Z7091 u108 108),Z2581,Z2581⟩,⟨Z3649,(R Z7837 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z703,(R (R Z5404 u90 90) u117 117),Z703,Z703⟩,⟨Z1758,Z6502,Z1758,Z1758⟩,⟨(R u62 Z2777 62),Z7285,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3862⟩,⟨⟨(R u20 Z974 20),Z5516,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1993 7),(R (R Z6789 u80 80) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7496,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4459 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4539 u102 102) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z983 20),(R Z5531 u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2012 71),(R Z6796 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3118 u108 108),(R Z7508 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z269,Z4979,Z269,Z269⟩,⟨(R u71 Z1165 71),(R (R Z5699 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u109 Z2336 109),Z6923,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3427,(R Z7688 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z436,(R Z5258 u102 102),Z436,Z436⟩,⟨Z1554,(R Z5970 u80 80),Z1554,Z1554⟩,⟨Z2589,Z7105,Z2589,Z2589⟩,⟨Z3665,(R Z7845 u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5411 u90 90) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1763 u102 102),(R Z6533 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 Z2792 62),Z7292,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4664 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1075 u117 117),(R Z5573 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z6829 u28 28),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u126 Z3204 126),(R Z7535 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z316 7),Z5014,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5739 u102 102) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z6961 u28 28),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3475,Z7726,Z3475,Z3475⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z5300 u56 56) u120 120),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6114,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u35 Z2629 35),(R Z7163 u108 108),(R u35 Z2629 35),(R u35 Z2629 35)⟩,Z3715⟩,⟨⟨Z774,(R (R Z5432 u91 91) u102 102),Z774,Z774⟩,⟨Z1829,Z6686,Z1829,Z1829⟩,⟨(R u57 Z2938 57),(R Z7353 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1106,(R (R (R Z5605 u56 56) u102 102) u120 120),Z1106,Z1106⟩,⟨Z2157,Z6857,Z2157,Z2157⟩,⟨Z3317,Z7586,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5054 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1353,(R (R Z5776 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2463,(R Z6995 u28 28),Z2463,Z2463⟩,⟨Z3568,(R Z7754 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z631,(R (R Z5339 u90 90) u127 127),Z631,Z631⟩,⟨(R Z1658 u80 80),(R Z6330 u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2668,Z7202,Z2668,Z2668⟩,Z3776⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5460 u91 91) u102 102) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1866 u99 99) u108 108),Z6750,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u121 Z2956 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4254 u90 90) u91 91)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z4946 u90 90),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1127,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1127,Z1127⟩,⟨(R u43 (R u35 Z2207 35) 43),Z6889,(R u43 (R u35 Z2207 35) 43),(R u43 (R u35 Z2207 35) 43)⟩,⟨Z3372,(R Z7627 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z367 71),(R Z5215 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1485,(R (R Z5850 u56 56) u120 120),Z1485,Z1485⟩,⟨(R u57 Z2512 57),Z7056,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3614,(R Z7787 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R Z676 u30 30),(R Z5375 u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1729,(R Z6410 u28 28),Z1729,Z1729⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7255 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3833⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5502 u91 91) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1942,Z6771,Z1942,Z1942⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7459 u80 80),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,(R (R (R Z4358 u56 56) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4546 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5538 u102 102) u117 117),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u71 Z2023 71),Z6804,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3123 u108 108),Z7517,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z290,(R Z4987 u117 117),Z290,Z290⟩,⟨(R u71 Z1172 71),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6934 u80 80),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3446,(R Z7694 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z459,(R Z5266 u102 102),Z459,Z459⟩,⟨Z1559,(R Z5990 u28 28),Z1559,Z1559⟩,⟨Z2602,(R Z7124 u108 108),Z2602,Z2602⟩,Z3675⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u35 (R Z1788 u3 3) 35),(R (R Z6555 u28 28) u108 108),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨Z2836,(R Z7298 u80 80),Z2836,Z2836⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4684 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R Z5580 u127 127),Z1082,Z1082⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6837,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u126 Z3208 126),Z7541,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z320 71),Z5019,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5744 u56 56) u102 102) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2393 126),Z6969,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3521,(R Z7733 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6162,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2640,(R Z7168 u108 108),Z2640,Z2640⟩,Z3726⟩,⟨⟨(R Z783 u12 12),(R Z5438 u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1833,Z6713,Z1833,Z1833⟩,⟨(R u57 Z2942 57),(R Z7366 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4111 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4927,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1112,(R (R Z5614 u56 56) u120 120),Z1112,Z1112⟩,⟨Z2180,(R Z6870 u108 108),Z2180,Z2180⟩,⟨Z3326,(R Z7592 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z337 7),(R Z5196 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u76 Z1439 76),(R Z5782 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2477 u64 64),Z7010,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3574,(R (R Z7759 u28 28) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u109 Z641 109),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u1 Z1668 1),Z6351,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u20 Z2675 20),Z7216,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3783⟩,⟨⟨Z864,(R Z5467 u91 91),Z864,Z864⟩,⟨Z1871,Z6755,Z1871,Z1871⟩,⟨(R u121 Z2963 121),(R (R Z7424 u28 28) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4953 u91 91),Z194,Z194⟩,⟨(R u7 Z1135 7),(R Z5661 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2245 43),Z6893,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3378,Z7631,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5221 u91 91) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1496 u125 125),(R Z5858 u117 117),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2542 121),Z7066,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,(R Z7793 u108 108),Z3619,Z3619⟩⟩,⟨⟨Z684,(R Z5380 u90 90),Z684,Z684⟩,⟨Z1736,Z6442,Z1736,Z1736⟩,⟨Z2729,Z7262,Z2729,Z2729⟩,Z3840⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1950,Z6777,Z1950,Z1950⟩,⟨(R u57 Z3031 57),(R (R Z7475 u80 80) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4576 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,(R Z5547 u117 117),Z1044,Z1044⟩,⟨Z2052,Z6809,Z2052,Z2052⟩,⟨(R u62 Z3181 62),Z7521,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z297 u102 102),Z4995,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u20 Z1193 20),(R (R Z5713 u102 102) u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u62 Z2360 62),(R Z6940 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3455,Z7703,Z3455,Z3455⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5274 u56 56) u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1577,Z6018,Z1577,Z1577⟩,⟨Z2610,(R (R Z7133 u28 28) u108 108),Z2610,Z2610⟩,Z3690⟩,⟨⟨(R u71 Z742 71),(R (R Z5420 u91 91) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u35 Z1821 35),Z6610,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R Z2850 u56 56),Z7312,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4700 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1095,Z1095⟩,⟨(R u121 Z2117 121),(R Z6843 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3232 u64 64),Z7559,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5041 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1251 57),(R (R (R (R Z5751 u56 56) u102 102) u120 120) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u43 Z2418 43),(R Z6978 u108 108),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3531,(R Z7738 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R Z5311 u56 56) u120 120) u127 127),(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨Z1641,(R Z6194 u28 28),Z1641,Z1641⟩,⟨Z2648,(R Z7178 u28 28),Z2648,Z2648⟩,Z3750⟩,⟨⟨(R u1 Z817 1),(R Z5447 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,Z6720,Z1837,Z1837⟩,⟨(R u57 Z2946 57),(R Z7398 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4195 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4934 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1116,(R Z5637 u127 127),Z1116,Z1116⟩,⟨Z2187,(R Z6878 u108 108),Z2187,Z2187⟩,⟨Z3337,(R Z7596 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5204 u90 90) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1464,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1464,Z1464⟩,⟨(R Z2501 u108 108),(R Z7027 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3591,(R (R Z7764 u28 28) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z653,(R (R (R Z5360 u56 56) u90 90) u120 120),Z653,Z653⟩,⟨(R u65 Z1695 65),Z6370,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u20 Z2682 20),Z7236,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3795⟩,⟨⟨(R u20 Z877 20),(R Z5488 u91 91),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6761,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7439 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4960 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5669 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,Z6898,Z2254,Z2254⟩,⟨Z3385,(R Z7647 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z415 65),(R Z5234 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1530 126),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2563,(R Z7077 u80 80),Z2563,Z2563⟩,⟨Z3641,Z7810,Z3641,Z3641⟩⟩,⟨⟨(R Z700 u80 80),(R (R (R Z5400 u56 56) u90 90) u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1752,Z6482,Z1752,Z1752⟩,⟨Z2744,Z7281,Z2744,Z2744⟩,Z3859⟩,⟨⟨(R Z969 u91 91),Z5511,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1986 7),(R Z6782 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),Z7490,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4411 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4582,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1054,(R Z5568 u117 117),Z1054,Z1054⟩,⟨Z2074,Z6818,Z2074,Z2074⟩,⟨(R u126 Z3200 126),(R Z7528 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z5006 u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1222,(R Z5733 u102 102),Z1222,Z1222⟩,⟨(R u62 Z2367 62),Z6954,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3470,Z7718,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z481 76),(R Z5294 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1601 u91 91) u127 127),Z6030,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u35 Z2619 35),Z7140,(R u35 Z2619 35),(R u35 Z2619 35)⟩,Z3696⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u35 Z1825 35),(R Z6674 u108 108),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7337,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4722 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1101 u30 30),(R Z5597 u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2136,Z6848,Z2136,Z2136⟩,⟨(R u126 Z3302 126),Z7576,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5048 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5771 u56 56) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6990,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3550,(R (R Z7744 u28 28) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z5321 u90 90) u91 91),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1654,Z6245,Z1654,Z1654⟩,⟨(R Z2663 u99 99),(R Z7189 u80 80),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3760⟩,⟨⟨(R u65 Z845 65),(R (R Z5454 u91 91) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1857,Z6729,Z1857,Z1857⟩,⟨(R u121 Z2951 121),(R Z7403 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4940 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1123,(R (R Z5644 u56 56) u120 120),Z1123,Z1123⟩,⟨(R u43 Z2196 43),Z6885,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3352,Z7604,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z361 71),(R Z5208 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1472 u30 30),(R Z5843 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2505 u80 80) u108 108),Z7039,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3596,(R Z7768 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z663,(R (R (R Z5369 u90 90) u102 102) u117 117),Z663,Z663⟩,⟨Z1720,Z6394,Z1720,Z1720⟩,⟨Z2695,Z7247,Z2695,Z2695⟩,Z3823⟩,⟨⟨Z909,(R (R (R Z5496 u56 56) u91 91) u120 120),Z909,Z909⟩,⟨Z1931,Z6767,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7451 u28 28) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4966,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),Z5691,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u109 Z2323 109),(R Z6913 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3413,(R Z7674 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z424 65),(R Z5246 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1542 126),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2582,Z7093,Z2582,Z2582⟩,⟨Z3651,(R Z7838 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R Z5405 u56 56) u90 90) u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1759 u102 102),Z6514,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u62 Z2780 62),Z7286,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3863⟩,⟨⟨(R u20 Z976 20),(R (R Z5518 u56 56) u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u35 (R u7 Z1995 7) 35),(R Z6791 u80 80),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7497 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4486⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4540 u102 102) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z986 20),(R Z5532 u102 102),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u71 Z2013 71),Z6797,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3119,Z7510,Z3119,Z3119⟩⟩,⟨⟨Z270,(R Z4980 u102 102),Z270,Z270⟩,⟨(R u71 Z1167 71),(R Z5701 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u109 Z2339 109),Z6926,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3441,(R Z7691 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z440,(R Z5262 u102 102),Z440,Z440⟩,⟨Z1555,Z5974,Z1555,Z1555⟩,⟨Z2596,Z7112,Z2596,Z2596⟩,⟨Z3666,(R Z7849 u108 108),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1764 u102 102),(R Z6538 u28 28),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u126 Z2816 126),(R Z7294 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4666,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R (R Z5574 u56 56) u120 120),Z1076,Z1076⟩,⟨(R Z2081 u120 120),Z6830,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3205 126),Z7536,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z5015,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5740 u56 56) u102 102) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6965,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3512,(R Z7727 u108 108),Z3512,Z3512⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z5301,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1606,Z6126,Z1606,Z1606⟩,⟨(R u35 Z2632 35),Z7164,(R u35 Z2632 35),(R u35 Z2632 35)⟩,Z3716⟩,⟨⟨(R Z779 u12 12),(R Z5433 u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1830,(R Z6690 u108 108),Z1830,Z1830⟩,⟨(R u57 Z2939 57),(R Z7357 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4079 u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4921 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,(R (R Z5607 u102 102) u127 127),Z1108,Z1108⟩,⟨Z2159,Z6858,Z2159,Z2159⟩,⟨Z3321,(R Z7588 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z334,(R (R (R Z5055 u56 56) u120 120) u127 127),Z334,Z334⟩,⟨Z1358,Z5777,Z1358,Z1358⟩,⟨Z2469,(R Z6996 u28 28),Z2469,Z2469⟩,⟨Z3569,(R (R Z7755 u28 28) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z5341 u90 90) u102 102),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1659,(R (R Z6334 u80 80) u108 108),Z1659,Z1659⟩,⟨Z2669,Z7204,Z2669,Z2669⟩,Z3778⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1867 u99 99),Z6751,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u121 Z2957 121),(R Z7418 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4255 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1128,(R Z5652 u127 127),Z1128,Z1128⟩,⟨(R u43 Z2212 43),Z6890,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3373,(R Z7628 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z370 71),(R Z5216 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1487,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1487,Z1487⟩,⟨(R u57 Z2518 57),(R Z7058 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3615,Z7788,Z3615,Z3615⟩⟩,⟨⟨(R Z677 u30 30),(R Z5376 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1732,Z6418,Z1732,Z1732⟩,⟨(R Z2716 u84 84),(R Z7256 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3835⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R (R Z5503 u56 56) u91 91) u117 117) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1945,Z6773,Z1945,Z1945⟩,⟨(R u57 Z3022 57),(R Z7463 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4359 u56 56) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4562,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R (R Z5539 u56 56) u102 102) u120 120),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2030,Z6805,Z2030,Z2030⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7518 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z294,(R (R Z4988 u56 56) u120 120),Z294,Z294⟩,⟨(R u71 Z1174 71),(R Z5710 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z6936 u28 28) u80 80),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3449,(R Z7695 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5267 u102 102) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1560,Z5994,Z1560,Z1560⟩,⟨Z2605,Z7126,Z2605,Z2605⟩,Z3677⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,(R Z6562 u28 28),Z1818,Z1818⟩,⟨Z2842,(R Z7305 u80 80),Z2842,Z2842⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4686,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1083,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1083,Z1083⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6838,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u126 Z3209 126),Z7544,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z321 71),Z5036,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1245 57),(R (R (R (R Z5747 u56 56) u102 102) u117 117) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2401,Z6970,Z2401,Z2401⟩,⟨Z3524,(R Z7735 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z586 76),(R Z5308 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6178,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2643,(R Z7173 u80 80),Z2643,Z2643⟩,Z3727⟩,⟨⟨(R Z784 u12 12),(R (R (R Z5440 u56 56) u91 91) u120 120),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1834,Z6717,Z1834,Z1834⟩,⟨(R u57 Z2943 57),Z7383,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4112 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4931,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1113,(R Z5616 u127 127),Z1113,Z1113⟩,⟨(R Z2183 u108 108),Z6872,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3327,(R (R Z7593 u28 28) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5197 u90 90) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5783 u56 56) u117 117) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2480 u64 64),(R Z7012 u108 108),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3575,(R Z7761 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z5351 u90 90) u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u35 (R u1 Z1672 1) 35),Z6358,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R u20 Z2676 20),(R Z7217 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3784⟩,⟨⟨(R u20 Z866 20),(R Z5468 u91 91),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1893 u45 45),Z6756,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7428 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4955 u91 91) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5662 u102 102) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2247 43),Z6895,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3380,Z7632,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z392 1),Z5222,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1497 u125 125),(R (R Z5859 u117 117) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 Z2547 121),(R Z7070 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,Z7794,Z3620,Z3620⟩⟩,⟨⟨Z686,(R (R Z5381 u90 90) u127 127),Z686,Z686⟩,⟨Z1740,Z6446,Z1740,Z1740⟩,⟨Z2735,Z7263,Z2735,Z2735⟩,Z3841⟩,⟨⟨(R Z966 u84 84),(R (R Z5508 u91 91) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,Z6778,Z1977,Z1977⟩,⟨(R u57 (R u43 Z3032 43) 57),(R (R Z7479 u80 80) u108 108),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩,(R Z4379 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4578 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R (R Z5548 u56 56) u120 120),Z1046,Z1046⟩,⟨(R Z2053 u56 56),(R Z6814 u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 Z3182 62),(R Z7522 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4999 u56 56) u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u20 Z1199 20),(R (R (R Z5714 u56 56) u102 102) u120 120),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u62 Z2362 62),(R Z6944 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3456,Z7704,Z3456,Z3456⟩⟩,⟨⟨Z473,Z5275,Z473,Z473⟩,⟨Z1581,Z6022,Z1581,Z1581⟩,⟨Z2611,(R Z7134 u28 28),Z2611,Z2611⟩,Z3691⟩,⟨⟨(R u71 Z745 71),(R Z5424 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u35 Z1822 35),(R Z6614 u108 108),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7316 u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1097 u30 30),(R Z5586 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2119 121),(R (R Z6844 u28 28) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3233 u64 64),(R Z7561 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z5043 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),Z5768,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2425 u45 45),Z6980,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3533,(R Z7740 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),(R (R Z5314 u90 90) u91 91),(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨Z1643,(R Z6218 u108 108),Z1643,Z1643⟩,⟨(R Z2660 u99 99),Z7179,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3754⟩,⟨⟨(R u1 Z823 1),(R Z5449 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,Z6725,Z1838,Z1838⟩,⟨(R u57 Z2947 57),(R Z7400 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4199⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4935,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1118,(R Z5639 u117 117),Z1118,Z1118⟩,⟨(R Z2188 u108 108),(R Z6879 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3339,Z7600,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1469 u30 30),(R Z5839 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z7031 u108 108),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3593,(R (R Z7765 u28 28) u108 108),Z3593,Z3593⟩⟩,⟨⟨Z654,(R (R Z5363 u90 90) u102 102),Z654,Z654⟩,⟨(R u65 Z1703 65),Z6378,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u20 Z2686 20),(R Z7238 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3803⟩,⟨⟨(R u20 Z879 20),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1925,Z6762,Z1925,Z1925⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7440 u80 80) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4962 u91 91) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),Z5670,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2256,Z6899,Z2256,Z2256⟩,⟨Z3386,(R (R Z7648 u28 28) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z418 65),Z5241,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1535 126),(R (R Z5866 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2566,(R Z7080 u80 80),Z2566,Z2566⟩,⟨Z3642,(R Z7812 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R Z701 u80 80),(R Z5401 u90 90),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1753,Z6490,Z1753,Z1753⟩,⟨Z2745,(R Z7283 u108 108),Z2745,Z2745⟩,Z3860⟩,⟨⟨(R u20 Z971 20),Z5514,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1987 7),(R Z6785 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,(R Z7491 u28 28),Z3071,Z3071⟩,(R (R Z4412 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4660 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1060,(R (R Z5569 u56 56) u120 120),Z1060,Z1060⟩,⟨(R (R Z2077 u102 102) u120 120),Z6823,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u126 Z3201 126),(R Z7529 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z5008 u102 102) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1229 u84 84),(R (R Z5734 u102 102) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2368 62),(R Z6955 u108 108),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3471,Z7722,Z3471,Z3471⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5295 u56 56) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6031,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2620,Z7147,Z2620,Z2620⟩,Z3708⟩,⟨⟨(R u71 Z751 71),(R Z5429 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u35 Z1826 35),(R Z6675 u108 108),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7338,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4723 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1102 u30 30),(R Z5598 u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2141,Z6851,Z2141,Z2141⟩,⟨(R u126 Z3303 126),(R Z7578 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5050 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5772,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2454,Z6991,Z2454,Z2454⟩,⟨Z3563,(R Z7745 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z623 u45 45),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R Z1655 u80 80),(R Z6294 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2664 u99 99),(R Z7191 u80 80),(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3762⟩,⟨⟨(R u65 Z847 65),(R (R Z5457 u91 91) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1860,Z6732,Z1860,Z1860⟩,⟨(R u121 Z2952 121),(R Z7408 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4941 u90 90) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1124,(R Z5646 u127 127),Z1124,Z1124⟩,⟨(R u43 (R u35 Z2198 35) 43),(R Z6886 u80 80),(R u43 (R u35 Z2198 35) 43),(R u43 (R u35 Z2198 35) 43)⟩,⟨Z3353,Z7607,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z363 71),(R Z5209 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1475,(R (R Z5844 u56 56) u120 120),Z1475,Z1475⟩,⟨(R (R Z2506 u80 80) u108 108),Z7048,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3609,Z7771,Z3609,Z3609⟩⟩,⟨⟨Z665,(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),Z665,Z665⟩,⟨Z1723,Z6398,Z1723,Z1723⟩,⟨Z2700,(R Z7248 u28 28),Z2700,Z2700⟩,Z3824⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5498 u91 91) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1936,Z6768,Z1936,Z1936⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7456 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4331 u91 91)⟩⟩,⟨⟨⟨Z247,Z4973,Z247,Z247⟩,⟨(R u71 Z1158 71),Z5693,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u109 Z2325 109),Z6919,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3415,(R Z7678 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5255 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1546 126),(R (R Z5871 u117 117) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2584,(R Z7097 u28 28),Z2584,Z2584⟩,⟨Z3656,(R Z7839 u108 108),Z3656,Z3656⟩⟩,⟨⟨Z705,(R Z5406 u90 90),Z705,Z705⟩,⟨(R Z1760 u102 102),(R Z6518 u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 Z2781 62),(R Z7287 u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3864⟩,⟨⟨(R u20 Z977 20),Z5519,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u35 (R u7 Z1996 7) 35),Z6793,(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7499,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4502 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4542 u56 56) u102 102) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z989 20),(R Z5535 u102 102),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2018 71),Z6798,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3120 u108 108),(R Z7512 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z271,Z4981,Z271,Z271⟩,⟨(R u71 Z1169 71),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6930,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3443,(R Z7692 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z446,(R (R Z5264 u102 102) u117 117),Z446,Z446⟩,⟨Z1557,Z5978,Z1557,Z1557⟩,⟨Z2598,Z7113,Z2598,Z2598⟩,⟨Z3670,(R Z7851 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5413 u90 90) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u43 (R u35 Z1770 35) 43),(R Z6550 u28 28),(R u43 (R u35 Z1770 35) 43),(R u43 (R u35 Z1770 35) 43)⟩,⟨(R (R (R Z2821 u102 102) u117 117) u120 120),(R Z7295 u80 80),(R (R (R Z2821 u102 102) u117 117) u120 120),(R (R (R Z2821 u102 102) u117 117) u120 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4682 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R Z5576 u127 127),Z1077,Z1077⟩,⟨(R (R Z2082 u102 102) u120 120),Z6831,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u126 Z3206 126),Z7537,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z5017 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R Z5741 u102 102),Z1235,Z1235⟩,⟨(R u126 Z2386 126),Z6966,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,(R Z7728 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z574 76),(R Z5302 u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1614,(R Z6130 u28 28),Z1614,Z1614⟩,⟨(R u35 Z2633 35),Z7165,(R u35 Z2633 35),(R u35 Z2633 35)⟩,Z3719⟩,⟨⟨(R Z780 u12 12),(R Z5436 u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1831,(R Z6694 u108 108),Z1831,Z1831⟩,⟨(R u57 Z2940 57),(R (R Z7358 u28 28) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4922 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1109,Z5610,Z1109,Z1109⟩,⟨Z2161,(R Z6859 u108 108),Z2161,Z2161⟩,⟨Z3323,(R Z7589 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5193 u90 90) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),(R Z5778 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2472,(R Z6999 u28 28),Z2472,Z2472⟩,⟨Z3570,(R Z7757 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u109 Z635 109),(R Z5346 u90 90),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z6338 u80 80),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R u20 Z2670 20),(R Z7205 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3780⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5463 u91 91) u102 102) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1868 u99 99) u108 108),Z6753,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u121 Z2961 121),(R (R Z7419 u80 80) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4951 u90 90) u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1129,(R Z5656 u102 102),Z1129,Z1129⟩,⟨(R u43 Z2243 43),(R Z6891 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3375,(R Z7629 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z5218 u91 91) u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1490,(R (R Z5854 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u121 Z2535 121),Z7059,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,(R Z7791 u108 108),Z3616,Z3616⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z5378 u90 90) u117 117),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1734,Z6430,Z1734,Z1734⟩,⟨(R (R Z2717 u84 84) u120 120),Z7260,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3837⟩,⟨⟨Z917,(R (R Z5504 u91 91) u117 117),Z917,Z917⟩,⟨Z1946,Z6774,Z1946,Z1946⟩,⟨(R u57 Z3029 57),(R (R Z7464 u80 80) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4360 u56 56) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4566,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z5541 u102 102) u127 127),Z1023,Z1023⟩,⟨Z2041,Z6807,Z2041,Z2041⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7519,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4990 u127 127),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1175 71),(R Z5711 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6937 u80 80),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3452,(R Z7696 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R Z462 u12 12),Z5271,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1566,Z5998,Z1566,Z1566⟩,⟨Z2607,(R Z7128 u28 28),Z2607,Z2607⟩,Z3679⟩,⟨⟨(R u7 Z723 7),(R (R Z5417 u90 90) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u35 Z1819 35),(R Z6566 u28 28),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2843,Z7307,Z2843,Z2843⟩,Z3879⟩⟩,⟨⟨⟨Z35,(R (R Z4698 u56 56) u120 120),Z35,Z35⟩,⟨Z1088,(R (R Z5583 u117 117) u127 127),Z1088,Z1088⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z6839 u28 28),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7557 u108 108),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5038 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),(R (R Z5748 u102 102) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2407 43),(R Z6972 u28 28),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3528,(R Z7736 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),(R (R Z5309 u117 117) u127 127),(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨Z1633,Z6182,Z1633,Z1633⟩,⟨Z2644,Z7176,Z2644,Z2644⟩,Z3729⟩,⟨⟨Z811,(R Z5441 u91 91),Z811,Z811⟩,⟨Z1835,Z6718,Z1835,Z1835⟩,⟨(R u57 Z2944 57),(R Z7388 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4932,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z5634 u117 117),Z1114,Z1114⟩,⟨(R Z2185 u108 108),(R Z6874 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3328,(R Z7594 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z339 7),(R Z5198 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1447,(R (R Z5785 u117 117) u127 127),Z1447,Z1447⟩,⟨Z2482,Z7014,Z2482,Z2482⟩,⟨Z3579,(R Z7762 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z646,(R (R Z5352 u90 90) u102 102),Z646,Z646⟩,⟨(R u65 Z1692 65),(R Z6362 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2680,Z7218,Z2680,Z2680⟩,Z3787⟩,⟨⟨Z873,(R (R (R Z5470 u56 56) u91 91) u120 120),Z873,Z873⟩,⟨(R Z1897 u45 45),Z6759,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2965,(R (R Z7434 u28 28) u80 80),Z2965,Z2965⟩,(R (R (R Z4302 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4956 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z5665,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2248 43),Z6896,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3382,(R Z7639 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z396 1),(R Z5231 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1498 u125 125),(R (R Z5860 u56 56) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2548 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,Z7796,Z3632,Z3632⟩⟩,⟨⟨Z695,(R Z5397 u90 90),Z695,Z695⟩,⟨Z1741,Z6462,Z1741,Z1741⟩,⟨Z2740,Z7270,Z2740,Z2740⟩,Z3854⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z5509,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1981 7),(R Z6779 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),(R (R Z7484 u80 80) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4579 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1047,Z5549,Z1047,Z1047⟩,⟨(R Z2055 u56 56),Z6816,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 Z3191 62),(R Z7526 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z5002 u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1206 u56 56),(R Z5715 u102 102),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 Z2364 62),Z6948,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3458,(R Z7708 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z477 76),(R Z5276 u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1582,Z6026,Z1582,Z1582⟩,⟨Z2612,(R Z7135 u28 28),Z2612,Z2612⟩,Z3692⟩,⟨⟨(R u71 Z746 71),(R Z5425 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u35 Z1823 35),Z6622,(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7322 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1098 u30 30),(R Z5594 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6846 u28 28),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z3234 u64 64),Z7566,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5044 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),Z5769,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u109 Z2429 109),Z6986,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3534,(R Z7742 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z599,(R (R (R Z5316 u90 90) u91 91) u102 102),Z599,Z599⟩,⟨Z1650,Z6222,Z1650,Z1650⟩,⟨Z2661,(R Z7184 u108 108),Z2661,Z2661⟩,Z3756⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1844,Z6726,Z1844,Z1844⟩,⟨(R u57 Z2948 57),(R (R Z7401 u28 28) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4936 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,(R (R Z5640 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u43 (R u35 Z2191 35) 43),Z6883,(R u43 (R u35 Z2191 35) 43),(R u43 (R u35 Z2191 35) 43)⟩,⟨Z3341,(R Z7601 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z343 7),(R Z5206 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1470 u30 30),(R (R Z5840 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z7032 u108 108),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3594,(R Z7766 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z656,(R (R Z5366 u90 90) u102 102),Z656,Z656⟩,⟨(R u65 Z1704 65),(R Z6386 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2687 u56 56),Z7243,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3805⟩,⟨⟨Z882,(R (R Z5493 u91 91) u127 127),Z882,Z882⟩,⟨Z1928,Z6765,Z1928,Z1928⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7442 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5689 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2259,Z6900,Z2259,Z2259⟩,⟨Z3388,(R Z7656 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z421 65),(R Z5243 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1536 126),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2576,Z7090,Z2576,Z2576⟩,⟨Z3645,(R Z7813 u108 108),Z3645,Z3645⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z5402 u90 90) u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1754,(R Z6494 u28 28),Z1754,Z1754⟩,⟨Z2772,Z7284,Z2772,Z2772⟩,Z3861⟩,⟨⟨(R u20 Z973 20),Z5515,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u35 (R u7 Z1990 7) 35),(R Z6788 u80 80),(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R Z3092 u64 64),Z7492,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4458 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4662 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1070,Z5570,Z1070,Z1070⟩,⟨(R Z2078 u102 102),(R Z6825 u108 108),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3202 126),(R Z7530 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5009 u56 56) u102 102) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5735 u56 56) u102 102) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2370 u45 45),Z6957,(R Z2370 u45 45),(R Z2370 u45 45)⟩,⟨Z3472,(R Z7723 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z493,(R Z5297 u127 127),Z493,Z493⟩,⟨(R Z1603 u127 127),Z6046,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u35 Z2623 35),(R Z7148 u108 108),(R u35 Z2623 35),(R u35 Z2623 35)⟩,Z3710⟩,⟨⟨Z761,(R (R Z5430 u91 91) u127 127),Z761,Z761⟩,⟨(R u35 Z1827 35),Z6678,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7339 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4724 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,(R Z5601 u102 102),Z1103,Z1103⟩,⟨Z2147,(R Z6852 u108 108),Z2147,Z2147⟩,⟨(R u126 Z3306 126),Z7579,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1312 u28 28),(R Z5773 u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2459,(R Z6992 u28 28),Z2459,Z2459⟩,⟨Z3564,(R Z7746 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z625 u45 45),(R (R (R Z5326 u90 90) u91 91) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1656 u80 80),(R Z6306 u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2665 u99 99),(R (R Z7198 u80 80) u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3763⟩,⟨⟨(R u65 Z849 65),(R (R Z5458 u91 91) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1863,Z6743,Z1863,Z1863⟩,⟨(R u121 Z2953 121),(R Z7409 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4246⟩⟩,⟨⟨⟨Z141,(R Z4942 u90 90),Z141,Z141⟩,⟨Z1125,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1125,Z1125⟩,⟨(R u43 (R u35 Z2200 35) 43),Z6887,(R u43 (R u35 Z2200 35) 43),(R u43 (R u35 Z2200 35) 43)⟩,⟨Z3355,(R Z7623 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z364 71),(R Z5210 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1476,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1476,Z1476⟩,⟨Z2507,(R Z7049 u108 108),Z2507,Z2507⟩,⟨Z3611,(R Z7772 u108 108),Z3611,Z3611⟩⟩,⟨⟨Z667,(R (R Z5371 u90 90) u102 102),Z667,Z667⟩,⟨Z1724,Z6406,Z1724,Z1724⟩,⟨Z2706,(R Z7252 u28 28),Z2706,Z2706⟩,Z3825⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5500 u56 56) u91 91) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1937,(R Z6769 u28 28),Z1937,Z1937⟩,⟨Z3018,(R (R Z7457 u80 80) u108 108),Z3018,Z3018⟩,(R Z4332 u91 91)⟩⟩,⟨⟨⟨Z267,(R (R Z4976 u56 56) u120 120),Z267,Z267⟩,⟨(R u71 Z1161 71),(R (R Z5695 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u109 Z2332 109),Z6920,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3417,(R Z7683 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z428 65),Z5256,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1547 u90 90),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2585,Z7102,Z2585,Z2585⟩,⟨Z3661,(R Z7843 u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5407 u90 90) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1761 u102 102),Z6526,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 Z2789 62),(R Z7288 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3866⟩,⟨⟨(R u20 Z980 20),Z5527,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1997 7),Z6794,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3106,Z7500,Z3106,Z3106⟩,Z4506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28669 ok28669)
