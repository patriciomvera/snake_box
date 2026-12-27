import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s28182 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117015860944044056) (lf 90117) (lf 90117)) (node (lf 1958059) (lf 1026930672914726964) (lf 1958059) (lf 1958059)) (node (lf 52232909905947) (lf 1130534357749841932) (lf 52232909905947) (lf 52232909905947)) (node (lf 3424565) (lf 936849887495585812) (lf 3424565) (lf 3424565))) (node (node (lf 112161729912964) (lf 918820093004709916) (lf 112161729912964) (lf 112161729912964)) (node (lf 11585104751532957909018) (lf 12214550582) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 131407143297191) (lf 1130512369530224682) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424613) (lf 828759099465662500) (lf 3424613) (lf 3424613))) (node (node (lf 85232590831888008332066826) (lf 918839882200645672) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 56630687883331) (lf 918844281186779208) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023603) (lf 891794094777597960) (lf 2023603) (lf 2023603)) (node (lf 94561490010123) (lf 1071984266475061296) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 1026915284114751620) (lf 864785692227010604) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465223) (lf 868438) (lf 5436465223) (lf 5436465223)) (node (lf 3326211) (lf 5534689831825006821388) (lf 3326211) (lf 3326211)) (lf 918828887084204056))) (node (node (node (lf 1597587) (lf 85767947091996) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 136347495612468) (lf 3691421747) (lf 3691421747)) (node (lf 1843297) (lf 1130496975025029142) (lf 1843297) (lf 1843297)) (node (lf 3473729) (lf 7969732112650693017622) (lf 3473729) (lf 3473729))) (node (node (lf 1543675923) (lf 9150593952646429409308) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244511) (lf 7527172404258653405242) (lf 35738356244511) (lf 35738356244511)) (node (lf 61030076604459) (lf 1130534360165761072) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408241) (lf 1071946878650187812) (lf 3408241) (lf 3408241))) (node (node (lf 10537361549) (lf 123151745466408) (lf 10537361549) (lf 10537361549)) (node (lf 44535120453641) (lf 8486511190180933402696) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986667575) (lf 792723697592205320) (lf 7986667575) (lf 7986667575)) (node (lf 900822184887795723) (lf 972888582535184458) (lf 900822184887795723) (lf 900822184887795723))) (node (node (lf 1333091880732508196) (lf 1008900880974135340) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 123709085556937) (lf 1035951066711900256) (lf 123709085556937) (lf 123709085556937)) (node (lf 3211535) (lf 6051207673089068548108) (lf 3211535) (lf 3211535)) (lf 136347495333912))) (node (node (node (lf 11074183301) (lf 85767947190300) (lf 11074183301) (lf 11074183301)) (node (lf 1387172460461588500) (lf 16643981364) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 7181492323) (lf 1130512368456482842) (lf 7181492323) (lf 7181492323)) (node (lf 3490121) (lf 101165136855062) (lf 3490121) (lf 3490121))) (node (node (lf 29139004465171) (lf 1026915279751708712) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115691389105) (lf 1026922976333479994) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676941) (lf 1130534361105285182) (lf 15906676941) (lf 15906676941)) (node (lf 3539321) (lf 891813892429758502) (lf 3539321) (lf 3539321))) (node (node (lf 1835164) (lf 126450951569448) (lf 1835164) (lf 1835164)) (node (lf 58829979623499) (lf 1035940071327088716) (lf 58829979623499) (lf 58829979623499)) (node (lf 1153058410315186360) (lf 936845484885409800) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 7114276875) (lf 127556905418820) (lf 7114276875) (lf 7114276875))) (node (node (lf 26941055131661) (lf 1026915280154820652) (lf 26941055131661) (lf 26941055131661)) (node (lf 14497235092) (lf 138002266234954) (lf 14497235092) (lf 14497235092)) (node (lf 3244315) (lf 7453250294686092181516) (lf 3244315) (lf 3244315)) (lf 918839882200645656))) (node (node (node (lf 106507) (lf 8264979100320919928860) (lf 106507) (lf 106507)) (node (lf 9076653869361651925158) (lf 109963377180726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 127558718603428) (lf 1130496976098770982) (lf 127558718603428) (lf 127558718603428)) (node (lf 3359067) (lf 7453250302382673575962) (lf 3359067) (lf 3359067))) (node (node (lf 1237138) (lf 837769590141796392) (lf 1237138) (lf 1237138)) (node (lf 5033746499) (lf 1026926274868330560) (lf 5033746499) (lf 5033746499)) (node (lf 1657385143260282928) (lf 130857453920366) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 6039994379) (lf 891813893100847152) (lf 6039994379) (lf 6039994379))) (node (node (lf 15235113123) (lf 7084369473998944649260) (lf 15235113123) (lf 15235113123)) (node (lf 51132458688581) (lf 125351037190230) (lf 51132458688581) (lf 51132458688581)) (node (lf 2105533) (lf 118753161936904) (lf 2105533) (lf 2105533)) (node (lf 900805692213133336) (lf 8781623065464292442182) (lf 900805692213133336) (lf 900805692213133336))) (node (node (lf 103915728511117) (lf 102260353220660) (lf 103915728511117) (lf 103915728511117)) (node (lf 66526426882121) (lf 138003205521416) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522857) (lf 1071933684510867468) (lf 3522857) (lf 3522857)) (lf 13690830872)))) (node (node (node (node (lf 548871) (lf 15301640216) (lf 548871) (lf 548871)) (node (lf 1450033) (lf 112155958018100) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357961242) (lf 1130494775867523092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3359035) (lf 7969885233938512265236) (lf 3359035) (lf 3359035))) (node (node (lf 647185) (lf 1026906483659030556) (lf 647185) (lf 647185)) (node (lf 9224227824150620029082) (lf 123157516910646) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076870067985174806694) (lf 138004279935018) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408231) (lf 792723700679311396) (lf 3408231) (lf 3408231))) (node (node (lf 102265051635858) (lf 105560230330408) (lf 102265051635858) (lf 102265051635858)) (node (lf 98531217821735768159698950) (lf 918844282260521032) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859795) (lf 765694402843820040) (lf 1859795) (lf 1859795)) (node (lf 1026915279751708683) (lf 127556101013566) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 56628540137507) (lf 105564659515436) (lf 56628540137507) (lf 56628540137507)) (node (lf 6375989323) (lf 15033172058) (lf 6375989323) (lf 6375989323)) (node (lf 3178761) (lf 6272559594774731063308) (lf 3178761) (lf 3178761)) (lf 94565113888792))) (node (node (node (lf 872488965) (lf 10469310492) (lf 872488965) (lf 872488965)) (node (lf 3691405347) (lf 136347495645236) (lf 3691405347) (lf 3691405347)) (node (lf 1585320401457348688) (lf 1130512368188047382) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178821) (lf 828753600967917590) (lf 3178821) (lf 3178821))) (node (node (lf 1812127763) (lf 126454307012636) (lf 1812127763) (lf 1812127763)) (node (lf 1432179320012849182) (lf 109963645616186) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 109412288167125515646877738) (lf 138002266783818) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539313) (lf 972867685774458916) (lf 3539313) (lf 3539313))) (node (node (lf 10537312397) (lf 123151745499176) (lf 10537312397) (lf 10537312397)) (node (lf 48933166948361) (lf 125357748158536) (lf 48933166948361) (lf 48933166948361)) (node (lf 136356019617974) (lf 972867685371379720) (lf 136356019617974) (lf 136356019617974)) (node (lf 918839882200645643) (lf 127557308973136) (lf 918839882200645643) (lf 918839882200645643))) (node (node (lf 58826892337187) (lf 1116987273641639980) (lf 58826892337187) (lf 58826892337187)) (node (lf 15034097868) (lf 15033253984) (lf 15034097868) (lf 15034097868)) (node (lf 3178773) (lf 7453160222693544607756) (lf 3178773) (lf 3178773)) (lf 100061329932312))) (node (node (node (lf 319495) (lf 10469408796) (lf 319495) (lf 319495)) (node (lf 34638307581975) (lf 837769592020877366) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789603) (lf 137999044821018) (lf 15369789603) (lf 15369789603)) (node (lf 3293515) (lf 909809593067536406) (lf 3293515) (lf 3293515))) (node (node (lf 10182836931262867980292) (lf 100059182432296) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115557171377) (lf 123157785346106) (lf 106115557171377) (lf 106115557171377)) (node (lf 1957999) (lf 1130514570432561222) (lf 1957999) (lf 1957999)) (node (lf 3391869) (lf 101166210596902) (lf 3391869) (lf 3391869))) (node (node (lf 2617548835) (lf 819749693805723692) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 8486511192379956658252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056315) (lf 12348588040) (lf 2056315) (lf 2056315)) (node (lf 15033171979) (lf 1071971067906097220) (lf 15033171979) (lf 15033171979))) (node (node (lf 11068532859376786292772) (lf 1116987273641803820) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232775721031) (lf 137998775795720) (lf 52232775721031) (lf 52232775721031)) (node (lf 3375389) (lf 792710506539778060) (lf 3375389) (lf 3375389)) (lf 918844280247222296))) (node (node (node (lf 1155085) (lf 864776896402423836) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 918834386655871030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 61029808365607) (lf 137999849914406) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539291) (lf 855768597904474138) (lf 3539291) (lf 3539291))) (node (node (lf 13745439023113) (lf 1008906378532012072) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235342531) (lf 1026926274868363328) (lf 15235342531) (lf 15235342531)) (node (lf 974947) (lf 765688905285599240) (lf 974947) (lf 974947)) (node (lf 85767678558219) (lf 1071957878195994672) (lf 85767678558219) (lf 85767678558219))) (node (node (lf 55528894275619) (lf 8412535047308448284716) (lf 55528894275619) (lf 55528894275619)) (node (lf 51132727140365) (lf 1026943867054456918) (lf 51132727140365) (lf 51132727140365)) (node (lf 17249018049) (lf 972886377069330440) (lf 17249018049) (lf 17249018049)) (node (lf 85769020735512) (lf 1071967769371328586) (lf 85769020735512) (lf 85769020735512))) (node (node (lf 6936768500368374268044) (lf 900825483422728244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53332287234073) (lf 1130484879725854732) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309867) (lf 828744804740546580) (lf 3309867) (lf 3309867)) (lf 126450683002904)))) (node (node (node (node (lf 286739) (lf 16643981336) (lf 286739) (lf 286739)) (node (lf 4362477613) (lf 112157300195380) (lf 4362477613) (lf 4362477613)) (node (lf 6241869853) (lf 1130507970007253012) (lf 6241869853) (lf 6241869853)) (node (lf 3506491) (lf 7010456384819777716246) (lf 3506491) (lf 3506491))) (node (node (lf 9961593097067841011718) (lf 1026906483659063324) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 12953559227) (lf 9150620988537844842550) (lf 12953559227) (lf 12953559227)) (node (lf 136904835899593) (lf 1130507971886301232) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391851) (lf 972878685588357156) (lf 3391851) (lf 3391851))) (node (node (lf 12483518610) (lf 112155958018088) (lf 12483518610) (lf 12483518610)) (node (lf 126457260597442) (lf 1008916274136924232) (lf 126457260597442) (lf 126457260597442)) (node (lf 991349) (lf 891795194289242120) (lf 991349) (lf 991349)) (node (lf 5771788295) (lf 118759604551748) (lf 5771788295) (lf 5771788295))) (node (node (lf 10847144912192639614982) (lf 900814490588217388) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449862223) (lf 15435874394) (lf 7449862223) (lf 7449862223)) (node (lf 3326217) (lf 666609715228344332) (lf 3326217) (lf 3326217)) (lf 105557411659800))) (node (node (node (lf 1409392645) (lf 774704903586414620) (lf 1409392645) (lf 1409392645)) (node (lf 12282388627) (lf 1117015860944044084) (lf 12282388627) (lf 12282388627)) (node (lf 17248821465) (lf 138004279771158) (lf 17248821465) (lf 17248821465)) (node (lf 3342661) (lf 828759098526138390) (lf 3342661) (lf 3342661))) (node (node (lf 12013707411) (lf 819749693805658152) (lf 12013707411) (lf 12013707411)) (node (lf 12819325111) (lf 918836585679126586) (lf 12819325111) (lf 12819325111)) (node (lf 7315742797) (lf 16845832286) (lf 7315742797) (lf 7315742797)) (node (lf 3539315) (lf 1071984265669754916) (lf 3539315) (lf 3539315))) (node (node (lf 2080595991) (lf 737320) (lf 2080595991) (lf 2080595991)) (node (lf 119311039013063) (lf 136352864600136) (lf 119311039013063) (lf 119311039013063)) (node (lf 1693419988264583256) (lf 891803990382395400) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 112157300195339) (lf 15570763870) (lf 112157300195339) (lf 112157300195339))) (node (node (lf 10994736881380117200906) (lf 94565114265644) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5839151171) (lf 1117018059967381604) (lf 5839151171) (lf 5839151171)) (node (lf 3162391) (lf 6272586616372495335436) (lf 3162391) (lf 3162391)) (lf 1035927976698888216))) (node (node (node (lf 22541666230281) (lf 819740900128636956) (lf 22541666230281) (lf 22541666230281)) (node (lf 11437512784544503578646) (lf 7379562420672666271798) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1876069) (lf 1130496975964553252) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 1044943975268007958) (lf 3211601) (lf 3211601))) (node (node (lf 47830433718291) (lf 112155286732840) (lf 47830433718291) (lf 47830433718291)) (node (lf 141300197695665) (lf 136351925076026) (lf 141300197695665) (lf 141300197695665)) (node (lf 61030076833871) (lf 1130517869235929162) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506557) (lf 7969930279830390702118) (lf 3506557) (lf 3506557))) (node (node (lf 6644097059) (lf 918828887084269612) (lf 6644097059) (lf 6644097059)) (node (lf 13691871426) (lf 1026932872340865100) (lf 13691871426) (lf 13691871426)) (node (lf 2056379) (lf 118759604551688) (lf 2056379) (lf 2056379)) (node (lf 868359) (lf 130857453862980) (lf 868359) (lf 868359))) (node (node (lf 97318390292645) (lf 900819985864507444) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641372183) (lf 138000118136840) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522845) (lf 127555697999884) (lf 3522845) (lf 3522845)) (lf 109958276907032))) (node (node (node (lf 81000834017446539126980612) (lf 8265042150715703230492) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 136352328261814) (lf 1008906378532274230) (lf 136352328261814) (lf 136352328261814)) (node (lf 13208400242012121219142) (lf 1130522264866586662) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375457) (lf 1044949473094664218) (lf 3375457) (lf 3375457))) (node (node (lf 1261056275853262868) (lf 1116992771199516712) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 55530505150531) (lf 1008911876761583680) (lf 55530505150531) (lf 55530505150531)) (node (lf 1007667) (lf 936825693675814920) (lf 1007667) (lf 1007667)) (node (lf 94560953106443) (lf 96763332034608) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 55528894341157) (lf 7527109346167288709164) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082829) (lf 15033172054) (lf 114912724082829) (lf 114912724082829)) (node (lf 3187075) (lf 127556905418760) (lf 3187075) (lf 3187075)) (node (lf 102258474024984) (lf 127557308235856) (lf 102258474024984) (lf 102258474024984))) (node (node (lf 8707709974640019669132) (lf 1026926274868150324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101272265) (lf 1130494775330652172) (lf 15101272265) (lf 15101272265)) (node (lf 3457325) (lf 6125057704176870785044) (lf 3457325) (lf 3457325)) (lf 123151745499160)))) (node (node (node (node (lf 1204357) (lf 837755296490520604) (lf 1204357) (lf 1204357)) (node (lf 11215908654132547092496) (lf 123151745466420) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53332690034775) (lf 1130534358286712852) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309887) (lf 6125057705276382412822) (lf 3309887) (lf 3309887))) (node (node (lf 3288473609) (lf 10469720092) (lf 3288473609) (lf 3288473609)) (node (lf 12953559197) (lf 7379562422871689527354) (lf 12953559197) (lf 12953559197)) (node (lf 136355080077512) (lf 1130517867491098672) (lf 136355080077512) (lf 136355080077512)) (node (lf 3285391) (lf 7969849213937586257956) (lf 3285391) (lf 3285391))) (node (node (lf 1279072873654468628) (lf 112157300195368) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 44535120453701) (lf 1035937872303833160) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121147479) (lf 101165404733448) (lf 8121147479) (lf 8121147479)) (node (lf 837769590141796363) (lf 972886383511928902) (lf 837769590141796363) (lf 837769590141796363))) (node (node (lf 26940786663461) (lf 8412634126500250615852) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436448841) (lf 8486529217773582450784) (lf 5436448841) (lf 5436448841)) (node (lf 3260685) (lf 7969660049559096819724) (lf 3260685) (lf 3260685)) (lf 6040223768))) (node (node (node (lf 4630683653) (lf 9150359765465805717532) (lf 4630683653) (lf 4630683653)) (node (lf 29140480991253) (lf 1117018059967332404) (lf 29140480991253) (lf 29140480991253)) (node (lf 6913040483) (lf 1130500273828397082) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 101165136642070) (lf 3260743) (lf 3260743))) (node (node (lf 14161207443) (lf 918828887084204072) (lf 14161207443) (lf 14161207443)) (node (lf 21475369022) (lf 1008908577555529786) (lf 21475369022) (lf 21475369022)) (node (lf 892973) (lf 1130512370872401982) (lf 892973) (lf 892973)) (node (lf 3424633) (lf 7969786164642314584102) (lf 3424633) (lf 3424633))) (node (node (lf 6375596055) (lf 1035953265466703912) (lf 6375596055) (lf 6375596055)) (node (lf 118761216090310) (lf 1035940071327055948) (lf 118761216090310) (lf 118761216090310)) (node (lf 141303956185305) (lf 972870983906312200) (lf 141303956185305) (lf 141303956185305)) (node (lf 126450683002891) (lf 972886377069330500) (lf 126450683002891) (lf 126450683002891))) (node (node (lf 12550758563) (lf 1008900881645305900) (lf 12550758563) (lf 12550758563)) (node (lf 1728659) (lf 136354877866086) (lf 1728659) (lf 1728659)) (node (lf 3326231) (lf 1044925282898968588) (lf 3326231) (lf 3326231)) (lf 102260621656088))) (node (node (node (lf 79791760533807327459983364) (lf 7379535384781250838556) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105015777091751) (lf 105565330604086) (lf 105015777091751) (lf 105015777091751)) (node (lf 13134604257418382180388) (lf 972867687720615972) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3408215) (lf 1044949472826228758) (lf 3408215) (lf 3408215))) (node (node (lf 84022336846697872777953286) (lf 125351036878888) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1597507) (lf 918839883140268096) (lf 1597507) (lf 1597507)) (node (lf 7449747505) (lf 138002668699728) (lf 7449747505) (lf 7449747505)) (node (lf 102258473893899) (lf 1044931881982099498) (lf 102258473893899) (lf 102258473893899))) (node (node (lf 15235063971) (lf 1026915279751774252) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 1117004865827848268) (lf 1679437) (lf 1679437)) (node (lf 2105595) (lf 972881979022753800) (lf 2105595) (lf 2105595)) (node (lf 85765396856856) (lf 936857580453101638) (lf 85765396856856) (lf 85765396856856))) (node (node (lf 130303739125901) (lf 100062672109620) (lf 130303739125901) (lf 130303739125901)) (node (lf 1777753) (lf 16844881928) (lf 1777753) (lf 1777753)) (node (lf 3260711) (lf 8781541968785162420236) (lf 3260711) (lf 3260711)) (lf 112156226453528))) (node (node (node (lf 112711552835717) (lf 918820091662532636) (lf 112711552835717) (lf 112711552835717)) (node (lf 1531963) (lf 1116992771199778870) (lf 1531963) (lf 1531963)) (node (lf 131407277777095) (lf 1130500274902138922) (lf 131407277777095) (lf 131407277777095)) (node (lf 3514795) (lf 7969741127546529169444) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 102261695397928) (lf 1269787) (lf 1269787)) (node (lf 11953940559313576148996) (lf 126456722931776) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 111830139851395718072385586) (lf 765693303332175880) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 6040125451) (lf 1044943977012838448) (lf 6040125451) (lf 6040125451))) (node (node (lf 94569074278532) (lf 9150422824656682041388) (lf 94569074278532) (lf 94569074278532)) (node (lf 114362968260748) (lf 15301640278) (lf 114362968260748) (lf 114362968260748)) (node (lf 3252619) (lf 118753564753928) (lf 3252619) (lf 3252619)) (node (lf 327704) (lf 130857453863006) (lf 327704) (lf 327704))) (node (node (lf 1564849) (lf 918844280247222324) (lf 1564849) (lf 1564849)) (node (lf 136354476007624) (lf 1130512367516958732) (lf 136354476007624) (lf 136354476007624)) (node (lf 3244337) (lf 6494001592850987663380) (lf 3244337) (lf 3244337)) (lf 136347495645208))))) (node (node (node (node (node (lf 155653) (lf 15033171992) (lf 155653) (lf 155653)) (node (lf 1564839) (lf 109958276907060) (lf 1564839) (lf 1564839)) (node (lf 52232909840411) (lf 1130485979774369812) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473717) (lf 972878684514615316) (lf 3473717) (lf 3473717))) (node (node (lf 112161730035853) (lf 112160655638556) (lf 112161730035853) (lf 112161730035853)) (node (lf 11585104749883086422042) (lf 8412724203990356328502) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9076870068535266394310) (lf 1130514568553513002) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457381) (lf 7305703376888051138596) (lf 3457381) (lf 3457381))) (node (node (lf 85232590957989897477251082) (lf 105558888153128) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 98530627489893313900199942) (lf 8265060189303468556360) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056419) (lf 693636807732150280) (lf 2056419) (lf 2056419)) (node (lf 819749693805658123) (lf 936853188446388286) (lf 819749693805658123) (lf 819749693805658123))) (node (node (lf 125355869642884) (lf 8412580083304722071596) (lf 125355869642884) (lf 125355869642884)) (node (lf 6376005711) (lf 16643981398) (lf 6376005711) (lf 6376005711)) (node (lf 3482023) (lf 5682263784414951669772) (lf 3482023) (lf 3482023)) (lf 94563771711512))) (node (node (node (lf 1597603) (lf 1008892084880736284) (lf 1597603) (lf 1597603)) (node (lf 3959857203) (lf 704564) (lf 3959857203) (lf 3959857203)) (node (lf 53332690051153) (lf 1130500273559961622) (lf 53332690051153) (lf 53332690051153)) (node (lf 3506497) (lf 738672808569372694) (lf 3506497) (lf 3506497))) (node (node (lf 1812111379) (lf 123155772080156) (lf 1812111379) (lf 1812111379)) (node (lf 11732417495893935570974) (lf 900822186095870010) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 109412288176133265261609034) (lf 138001461477438) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3441009) (lf 7969885242734605287460) (lf 3441009) (lf 3441009))) (node (node (lf 12684861595) (lf 125351037157416) (lf 12684861595) (lf 12684861595)) (node (lf 48933166964745) (lf 1008916274808094792) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712130791) (lf 101166075904008) (lf 16712130791) (lf 16712130791)) (node (lf 102260353220619) (lf 127556906319946) (lf 102260353220619) (lf 102260353220619))) (node (node (lf 1333088032240467976) (lf 1026915279752052780) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 123159329734856) (lf 9150621011627589025888) (lf 123159329734856) (lf 123159329734856)) (node (lf 3244303) (lf 6272568601973985820684) (lf 3244303) (lf 3244303)) (lf 426008))) (node (node (node (lf 90169886736517) (lf 1008892084880834588) (lf 90169886736517) (lf 90169886736517)) (node (lf 1499191) (lf 7084387493895012302902) (lf 1499191) (lf 1499191)) (node (lf 7181459523) (lf 1130514567479771162) (lf 7181459523) (lf 7181459523)) (node (lf 3162443) (lf 127555698081814) (lf 3162443) (lf 3162443))) (node (node (lf 29139004497941) (lf 1035922479140667432) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953575609) (lf 1035930175722438714) (lf 12953575609) (lf 12953575609)) (node (lf 15906676909) (lf 138002668585028) (lf 15906676909) (lf 15906676909)) (node (lf 3187075) (lf 909828290939273254) (lf 3187075) (lf 3187075))) (node (node (lf 1835200) (lf 15435874344) (lf 1835200) (lf 1835200)) (node (lf 58829979639883) (lf 112157300310092) (lf 58829979639883) (lf 58829979639883)) (node (lf 1153058410315055288) (lf 972874282441244680) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 737287) (lf 972891874627551300) (lf 737287) (lf 737287))) (node (node (lf 24741897609229) (lf 9150611975841031946284) (lf 24741897609229) (lf 24741897609229)) (node (lf 1720468) (lf 16845283422) (lf 1720468) (lf 1720468)) (node (lf 3277083) (lf 7969759128750899150860) (lf 3277083) (lf 3277083)) (lf 105558888153112))) (node (node (node (lf 221195) (lf 102265050841116) (lf 221195) (lf 221195)) (node (lf 9076653869361651925142) (lf 918834385313693750) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 129757741858980) (lf 1130500274633703462) (lf 129757741858980) (lf 129757741858980)) (node (lf 3391835) (lf 828759098794573850) (lf 3391835) (lf 3391835))) (node (node (lf 12215050386) (lf 864791188308672552) (lf 12215050386) (lf 12215050386)) (node (lf 6644359235) (lf 1035933474257289280) (lf 6644359235) (lf 6644359235)) (node (lf 202317522141232) (lf 138004683096174) (lf 202317522141232) (lf 202317522141232)) (node (lf 196619) (lf 936849889374634032) (lf 196619) (lf 196619))) (node (node (lf 8338730055520019054755) (lf 7527091331768779194412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 7114276950) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941693) (lf 6308790280) (lf 1941693) (lf 1941693)) (node (lf 918820090991050776) (lf 1071984267951456326) (lf 918820090991050776) (lf 918820090991050776))) (node (node (lf 130304007577741) (lf 102261695397940) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106505241) (lf 16845094920) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162411) (lf 1071984264059142156) (lf 3162411) (lf 3162411)) (lf 6040502296)))) (node (node (node (node (lf 155659) (lf 126450951569432) (lf 155659) (lf 155659)) (node (lf 35737416605737) (lf 112156226453556) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584816600607743361050) (lf 1130496974890811412) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3391803) (lf 7674755343157132083220) (lf 3391803) (lf 3391803))) (node (node (lf 253963) (lf 1035913683047989276) (lf 253963) (lf 253963)) (node (lf 9224227824150619963546) (lf 1026920777712959542) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136904835916005) (lf 1130534359763107882) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424615) (lf 1044931881579446308) (lf 3424615) (lf 3424615))) (node (node (lf 10470252690) (lf 1116998268757737512) (lf 10470252690) (lf 10470252690)) (node (lf 127007083520195) (lf 9150503904843137646664) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859763) (lf 792716001010696200) (lf 1859763) (lf 1859763)) (node (lf 94565113888779) (lf 108863999754308) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 10846928731713944436742) (lf 7527172396562072010796) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7449731147) (lf 125351439925338) (lf 7449731147) (lf 7449731147)) (node (lf 3211529) (lf 6493920523659648335884) (lf 3211529) (lf 3211529)) (lf 1116987273641295896))) (node (node (node (lf 1409359877) (lf 774704901304713244) (lf 1409359877) (lf 1409359877)) (node (lf 3691405331) (lf 737332) (lf 3691405331) (lf 3691405331)) (node (lf 1585320401323098192) (lf 1130514567211335702) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195205) (lf 6494019608349008805910) (lf 3195205) (lf 3195205))) (node (node (lf 3422773267) (lf 10469851164) (lf 3422773267) (lf 3422773267)) (node (lf 106115691405495) (lf 918836584605384762) (lf 106115691405495) (lf 106115691405495)) (node (lf 1941613) (lf 138002669437008) (lf 1941613) (lf 1941613)) (node (lf 3359091) (lf 8781623046772594769956) (lf 3359091) (lf 3359091))) (node (node (lf 12684861581) (lf 125351037190184) (lf 12684861581) (lf 12684861581)) (node (lf 48933703852041) (lf 1035937872572366920) (lf 48933703852041) (lf 48933703852041)) (node (lf 2039929) (lf 90166262005768) (lf 2039929) (lf 2039929)) (node (lf 12885426187) (lf 118759604600920) (lf 12885426187) (lf 12885426187))) (node (node (lf 58827831877675) (lf 11543429164) (lf 58827831877675) (lf 58827831877675)) (node (lf 15034097864) (lf 136354475212896) (lf 15034097864) (lf 15034097864)) (node (lf 3195157) (lf 7674521151578461880332) (lf 3195157) (lf 3195157)) (lf 100061598367768))) (node (node (node (lf 581639) (lf 7084369465202851627036) (lf 581639) (lf 581639)) (node (lf 65425170161703) (lf 837769592289312822) (lf 65425170161703) (lf 65425170161703)) (node (lf 15504007363) (lf 138004279803930) (lf 15504007363) (lf 15504007363)) (node (lf 3391821) (lf 936831191234412566) (lf 3391821) (lf 3391821))) (node (node (lf 10537312403) (lf 102258474123304) (lf 10537312403) (lf 10537312403)) (node (lf 12953559225) (lf 125356808634426) (lf 12953559225) (lf 12953559225)) (node (lf 7449960551) (lf 1130517868967493702) (lf 7449960551) (lf 7449960551)) (node (lf 3416479) (lf 127555698212902) (lf 3416479) (lf 3416479))) (node (node (lf 2885984291) (lf 837764092583641132) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385855918090) (lf 1008918473831350348) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1007723) (lf 108863999754248) (lf 1007723) (lf 1007723)) (node (lf 125351439925259) (lf 118753564753988) (lf 125351439925259) (lf 125351439925259))) (node (node (lf 11068532859376786292748) (lf 11543593004) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232775720983) (lf 137999044263944) (lf 52232775720983) (lf 52232775720983)) (node (lf 3391773) (lf 1044931879968833548) (lf 3391773) (lf 3391773)) (lf 109957203165208))) (node (node (node (lf 42334217805837) (lf 7527172387765978988572) (lf 42334217805837) (lf 42334217805837)) (node (lf 136902151184567) (lf 9150503894947532996662) (lf 136902151184567) (lf 136902151184567)) (node (lf 56631493189671) (lf 1130512369261789222) (lf 56631493189671) (lf 56631493189671)) (node (lf 3277151) (lf 127553684144154) (lf 3277151) (lf 3277151))) (node (node (lf 48929945346069) (lf 1026920777309929512) (lf 48929945346069) (lf 48929945346069)) (node (lf 14161633475) (lf 105560230543424) (lf 14161633475) (lf 14161633475)) (node (lf 974899) (lf 792710503452475400) (lf 974899) (lf 974899)) (node (lf 85767946993675) (lf 891809487940780080) (lf 85767946993675) (lf 85767946993675))) (node (node (lf 29140078370853) (lf 819749697295401004) (lf 29140078370853) (lf 29140078370853)) (node (lf 51132458639373) (lf 1035951066443415638) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248821441) (lf 108857959956488) (lf 17248821441) (lf 17248821441)) (node (lf 10469212184) (lf 1071984268219891786) (lf 10469212184) (lf 10469212184))) (node (node (lf 8707709976289488486564) (lf 918839882200645684) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526963769369) (lf 1130485979237498892) (lf 66526963769369) (lf 66526963769369)) (node (lf 3375405) (lf 7010438369321756573716) (lf 3375405) (lf 3375405)) (lf 7114244120)))) (node (node (node (node (lf 548883) (lf 774704900767809564) (lf 548883) (lf 548883)) (node (lf 35737416572945) (lf 1117004865827602484) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510321741) (lf 1130512368053829652) (lf 6510321741) (lf 6510321741)) (node (lf 3522875) (lf 7453178242589612261398) (lf 3522875) (lf 3522875))) (node (node (lf 1140957193) (lf 1035913683048022044) (lf 1140957193) (lf 1140957193)) (node (lf 12685107373) (lf 126456051843126) (lf 12685107373) (lf 12685107373)) (node (lf 136355080093924) (lf 138000521003056) (lf 136355080093924) (lf 136355080093924)) (node (lf 3441003) (lf 101166076379172) (lf 3441003) (lf 3441003))) (node (node (lf 1286173) (lf 112156226453544) (lf 1286173) (lf 1286173)) (node (lf 15436677319) (lf 109958277021768) (lf 15436677319) (lf 15436677319)) (node (lf 958565) (lf 936831191234035720) (lf 958565) (lf 958565)) (node (lf 5771788299) (lf 12348801092) (lf 5771788299) (lf 5771788299))) (node (node (lf 127005875298467) (lf 109962706092076) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712209) (lf 136347495776346) (lf 1712209) (lf 1712209)) (node (lf 3178765) (lf 7305577262904345001996) (lf 3178765) (lf 3178765)) (lf 109955995041816))) (node (node (node (lf 2483134469) (lf 774704903854850076) (lf 2483134469) (lf 2483134469)) (node (lf 12550824099) (lf 15033172020) (lf 12550824099) (lf 12550824099)) (node (lf 17248821457) (lf 1130534358420930582) (lf 17248821457) (lf 17248821457)) (node (lf 3162439) (lf 7305703369191469744150) (lf 3162439) (lf 3162439))) (node (node (lf 14161191059) (lf 837764092583575592) (lf 14161191059) (lf 14161191059)) (node (lf 105565935583414) (lf 9150503897146556252218) (lf 105565935583414) (lf 105565935583414)) (node (lf 7315742765) (lf 16846225592) (lf 7315742765) (lf 7315742765)) (node (lf 3252619) (lf 828755801064947750) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 1026943867054456872) (lf 4228112411) (lf 4228112411)) (node (lf 128107132035271) (lf 112156226535500) (lf 128107132035271) (lf 128107132035271)) (node (lf 206716307144792) (lf 972868784883023880) (lf 206716307144792) (lf 206716307144792)) (node (lf 13690830859) (lf 130854232637534) (lf 13690830859) (lf 13690830859))) (node (node (lf 11611234467) (lf 1116987273641672748) (lf 11611234467) (lf 11611234467)) (node (lf 5839151123) (lf 15301689444) (lf 5839151123) (lf 5839151123)) (node (lf 3227927) (lf 6493947545257412608012) (lf 3227927) (lf 3227927)) (lf 100062672109592))) (node (node (node (lf 40134926016521) (lf 8264961085922410414108) (lf 40134926016521) (lf 40134926016521)) (node (lf 11437512780695877238806) (lf 7527136373262611120182) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 55531981545509) (lf 792723702625468452) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244369) (lf 7674755344256643710998) (lf 3244369) (lf 3244369))) (node (node (lf 47832447000599) (lf 5771788328) (lf 47832447000599) (lf 47832447000599)) (node (lf 17248559289) (lf 900825484362317888) (lf 17248559289) (lf 17248559289)) (node (lf 1648378493627318350) (lf 138002266046538) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3539325) (lf 936839988267057190) (lf 3539325) (lf 3539325))) (node (node (lf 11208532131) (lf 94563771777068) (lf 11208532131) (lf 11208532131)) (node (lf 1671371) (lf 9150611993433217990732) (lf 1671371) (lf 1671371)) (node (lf 1007725) (lf 12348801032) (lf 1007725) (lf 1007725)) (node (lf 868363) (lf 7674755370644922777670) (lf 868363) (lf 868363))) (node (node (lf 97318390292621) (lf 918834384642424884) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151174) (lf 138000520839176) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162407) (lf 1071933684510654476) (lf 3162407) (lf 3162407)) (lf 1117002666804314136))) (node (node (node (lf 81000834017453136398098442) (lf 8486403079600620503068) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16644513974) (lf 1026920777310191670) (lf 16644513974) (lf 16644513974)) (node (lf 13208400242012121219110) (lf 137999850127398) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408225) (lf 1071941381092261914) (lf 3408225) (lf 3408225))) (node (node (lf 10330573011789929414664) (lf 12214255656) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 55530505183301) (lf 123158187999296) (lf 55530505183301) (lf 55530505183301)) (node (lf 811091) (lf 76972122275848) (lf 811091) (lf 811091)) (node (lf 102258474024971) (lf 7674737344151785357360) (lf 102258474024971) (lf 102258474024971))) (node (node (lf 55528894275589) (lf 837764094462738476) (lf 55528894275589) (lf 55528894275589)) (node (lf 130305886871693) (lf 1035953265466703958) (lf 130305886871693) (lf 130305886871693)) (node (lf 3195139) (lf 972891874627551240) (lf 3195139) (lf 3195139)) (node (lf 105557411561496) (lf 1071971067906211920) (lf 105557411561496) (lf 105557411561496))) (node (node (lf 8707709976289488437388) (lf 1035933474257109044) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16711950553) (lf 1130496974353940492) (lf 16711950553) (lf 16711950553)) (node (lf 3522861) (lf 6493992585651732906004) (lf 3522861) (lf 3522861)) (lf 125351037190168)))) (node (node (node (node (lf 1335429) (lf 864776894657396764) (lf 1335429) (lf 1335429)) (node (lf 12953460909) (lf 125351037157428) (lf 12953460909) (lf 12953460909)) (node (lf 53332690001999) (lf 1130488178931875862) (lf 53332690001999) (lf 53332690001999)) (node (lf 3350935) (lf 6272631657866327261206) (lf 3350935) (lf 3350935))) (node (node (lf 5435957257) (lf 8412724189696705167388) (lf 5435957257) (lf 5435957257)) (node (lf 12684992669) (lf 7527136375461634375738) (lf 12684992669) (lf 12684992669)) (node (lf 61030211084331) (lf 1130522265537675312) (lf 61030211084331) (lf 61030211084331)) (node (lf 3309935) (lf 891802890871013412) (lf 3309935) (lf 3309935))) (node (node (lf 1279072873654468620) (lf 1117004865827602472) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 48933166964805) (lf 109958277054536) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121147447) (lf 972862187813158920) (lf 8121147447) (lf 8121147447)) (node (lf 100061598367755) (lf 108863999950918) (lf 100061598367755) (lf 100061598367755))) (node (node (lf 22542605918217) (lf 918828889097732140) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510223437) (lf 1026943867457142880) (lf 6510223437) (lf 6510223437)) (node (lf 3293453) (lf 666609716973174796) (lf 3293453) (lf 3293453)) (lf 123151745187864))) (node (node (node (lf 4630814725) (lf 900805692213329948) (lf 4630814725) (lf 4630814725)) (node (lf 1387172460461703204) (lf 15301640244) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 7181475939) (lf 138001058578458) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 909828289865531414) (lf 3293511) (lf 3293511))) (node (node (lf 14161240211) (lf 94563771711528) (lf 14161240211) (lf 14161240211)) (node (lf 175926223028272) (lf 1026922976333447226) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693645) (lf 1130514569895690302) (lf 7315693645) (lf 7315693645)) (node (lf 3449251) (lf 1044931881713664038) (lf 3449251) (lf 3449251))) (node (node (lf 6375858207) (lf 125351439925288) (lf 6375858207) (lf 6375858207)) (node (lf 127557309112518) (lf 112157300277324) (lf 127557309112518) (lf 127557309112518)) (node (lf 141303956185273) (lf 101166881308680) (lf 141303956185273) (lf 141303956185273)) (node (lf 704519) (lf 108857959956548) (lf 704519) (lf 704519))) (node (node (lf 102266125508770) (lf 9150593961442522431532) (lf 102266125508770) (lf 102266125508770)) (node (lf 14564352149) (lf 16643981418) (lf 14564352149) (lf 14564352149)) (node (lf 3408153) (lf 8781388846397831544844) (lf 3408153) (lf 3408153)) (lf 1026922976333217816))) (node (node (node (lf 79791760605864921497911300) (lf 7527109337371195686940) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015777091735) (lf 7527172402059630149686) (lf 105015777091735) (lf 105015777091735)) (node (lf 130307766132901) (lf 127554355683364) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424599) (lf 828752501724708890) (lf 3424599) (lf 3424599))) (node (node (lf 84023517438318590189256710) (lf 126450682724392) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4765294659) (lf 8265060184905422045248) (lf 4765294659) (lf 4765294659)) (node (lf 7315529777) (lf 1130534362313244752) (lf 7315529777) (lf 7315529777)) (node (lf 105557411430411) (lf 127555698245674) (lf 105557411430411) (lf 105557411430411))) (node (node (lf 12013854883) (lf 94565113954348) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 13691076684) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056429) (lf 108856349327368) (lf 2056429) (lf 2056429)) (node (lf 819740897712504856) (lf 1044949476047454278) (lf 819740897712504856) (lf 819740897712504856))) (node (node (lf 103915728511141) (lf 1116992771199516724) (lf 103915728511141) (lf 103915728511141)) (node (lf 53332287348809) (lf 138001997414408) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309863) (lf 7969903243938975268876) (lf 3309863) (lf 3309863)) (lf 1008918473160097816))) (node (node (node (lf 112711552966797) (lf 918820091930968092) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638576115739) (lf 12214517814) (lf 34638576115739) (lf 34638576115739)) (node (lf 131407277777063) (lf 138001058709546) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539297) (lf 1044926384021225508) (lf 3539297) (lf 3539297))) (node (node (lf 50031738724379) (lf 1116994970222805032) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630279) (lf 12885770304) (lf 1630279) (lf 1630279)) (node (lf 2056439) (lf 792714901499052040) (lf 2056439) (lf 2056439)) (node (lf 125351036780555) (lf 7969930285327948841008) (lf 125351036780555) (lf 125351036780555))) (node (node (lf 125355869642914) (lf 102266124582956) (lf 125355869642914) (lf 125355869642914)) (node (lf 129756131049612) (lf 126450951569494) (lf 129756131049612) (lf 129756131049612)) (node (lf 3260675) (lf 127557845057544) (lf 3260675) (lf 3260675)) (lf 94561490010136)) (node (node (lf 1958065) (lf 109956934729780) (lf 1958065) (lf 1958065)) (node (lf 52233044189259) (lf 1130514566540247052) (lf 52233044189259) (lf 52233044189259)) (node (lf 3309873) (lf 828753600833699860) (lf 3309873) (lf 3309873)) (lf 737304))))) (node (node (node (node (node (lf 286725) (lf 1035953265466703896) (lf 286725) (lf 286725)) (node (lf 1958055) (lf 1117002666804314164) (lf 1958055) (lf 1958055)) (node (lf 50033349713947) (lf 1130488178797658132) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522869) (lf 101165002637332) (lf 3522869) (lf 3522869))) (node (node (lf 918828892453707908) (lf 85767947468828) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015911276699) (lf 1008906379203444790) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076870068535266394278) (lf 1130517867088445482) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539301) (lf 7674638258362913259556) (lf 3539301) (lf 3539301))) (node (node (lf 85232590957989897410068490) (lf 1008911876090232872) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217785703672605851654) (lf 8412634141893413404744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056403) (lf 738672804676943880) (lf 2056403) (lf 2056403)) (node (lf 918828887084204043) (lf 972881985465417790) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 1368103) (lf 864785693569187884) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 1026943867054456922) (lf 7449747535) (lf 7449747535)) (node (lf 3514795) (lf 6051198665889813790732) (lf 3514795) (lf 3514795)) (lf 94564040146968))) (node (node (node (lf 106663500726404) (lf 1026906483658653724) (lf 106663500726404) (lf 106663500726404)) (node (lf 3557187603) (lf 123151745499188) (lf 3557187603) (lf 3557187603)) (node (lf 12986944728738600517712) (lf 138001058545686) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522881) (lf 8781388851895389683734) (lf 3522881) (lf 3522881))) (node (node (lf 3422724115) (lf 9150611967044938924060) (lf 3422724115) (lf 3422724115)) (node (lf 1432179870104240158) (lf 8265042167208377647162) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 109412288176133265261609002) (lf 16845832260) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3457393) (lf 8781541981979301953572) (lf 3457393) (lf 3457393))) (node (node (lf 86322065875085) (lf 136347495612456) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933703852101) (lf 9150593976835685220424) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712130743) (lf 90164517175304) (lf 16712130743) (lf 16712130743)) (node (lf 102260621656075) (lf 972891881070067792) (lf 102260621656075) (lf 102260621656075))) (node (node (lf 1333091880732491784) (lf 1035922479141011500) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 123159329734856) (lf 126458870415456) (lf 123159329734856) (lf 123159329734856)) (node (lf 3260687) (lf 6493929530858903093260) (lf 3260687) (lf 3260687)) (lf 900819985864507416))) (node (node (node (lf 73735) (lf 1026906483658752028) (lf 73735) (lf 73735)) (node (lf 34638307680295) (lf 7379535399074901999670) (lf 34638307680295) (lf 34638307680295)) (node (lf 15504023779) (lf 1130517866014703642) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 7969849206241004863510) (lf 3195211) (lf 3195211))) (node (node (lf 29138736029701) (lf 1116987273641295912) (lf 29138736029701) (lf 29138736029701)) (node (lf 12953575601) (lf 102261695660090) (lf 12953575601) (lf 12953575601)) (node (lf 15906480301) (lf 16845094980) (lf 15906480301) (lf 15906480301)) (node (lf 3219847) (lf 936849888703545382) (lf 3219847) (lf 3219847))) (node (node (lf 15033958556) (lf 868392) (lf 15033958556) (lf 15033958556)) (node (lf 58829979607107) (lf 13690945612) (lf 58829979607107) (lf 58829979607107)) (node (lf 1121531562716496056) (lf 127555160375304) (lf 1121531562716496056) (lf 1121531562716496056)) (node (lf 737291) (lf 114355518177348) (lf 737291) (lf 737291))) (node (node (lf 26941055082509) (lf 125355869110316) (lf 26941055082509) (lf 26941055082509)) (node (lf 1769620) (lf 137998104625160) (lf 1769620) (lf 1769620)) (node (lf 3293467) (lf 1044928581433901068) (lf 3293467) (lf 3293467)) (lf 1026926274868150296))) (node (node (node (lf 352267) (lf 7527136358968959959068) (lf 352267) (lf 352267)) (node (lf 9076626847213796245654) (lf 918834385582129206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 129757943210148) (lf 138001058676774) (lf 129757943210148) (lf 129757943210148)) (node (lf 3440987) (lf 101165405077530) (lf 3440987) (lf 3440987))) (node (node (lf 1491095) (lf 918834384642424872) (lf 1491095) (lf 1491095)) (node (lf 13624729795) (lf 12885606464) (lf 13624729795) (lf 13624729795)) (node (lf 202317387923504) (lf 666609712007053320) (lf 202317387923504) (lf 202317387923504)) (node (lf 819740897712504843) (lf 972878686393663536) (lf 819740897712504843) (lf 819740897712504843))) (node (node (lf 1351717) (lf 819749695953223724) (lf 1351717) (lf 1351717)) (node (lf 59928820162629) (lf 136347495645270) (lf 59928820162629) (lf 59928820162629)) (node (lf 140754267504828) (lf 15569813512) (lf 140754267504828) (lf 140754267504828)) (node (lf 85767678558232) (lf 936859779476357194) (lf 85767678558232) (lf 85767678558232))) (node (node (lf 103915460010125) (lf 1116994970222805044) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426882073) (lf 16846225416) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195179) (lf 6051207677487115059220) (lf 3195179) (lf 3195179)) (lf 123151745466392)))) (node (node (node (node (lf 286731) (lf 15435874328) (lf 286731) (lf 286731)) (node (lf 26941055115281) (lf 1008918473160097844) (lf 26941055115281) (lf 26941055115281)) (node (lf 6510321755) (lf 1130500273425743892) (lf 6510321755) (lf 6510321755)) (node (lf 3440955) (lf 1044946174157078548) (lf 3440955) (lf 3440955))) (node (node (lf 647179) (lf 1116978477548617756) (lf 647179) (lf 647179)) (node (lf 9224218816401005428890) (lf 9150611981338590085174) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108608659657) (lf 101166881923120) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457383) (lf 855785095276511268) (lf 3457383) (lf 3457383))) (node (node (lf 12483526811) (lf 12885426216) (lf 12483526811) (lf 12483526811)) (node (lf 13423403202) (lf 112163608428616) (lf 13423403202) (lf 13423403202)) (node (lf 1728691) (lf 101165136265224) (lf 1728691) (lf 1728691)) (node (lf 11543085067) (lf 111063023042628) (lf 11543085067) (lf 11543085067))) (node (node (lf 10847144904496058220550) (lf 900814489246040108) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6375989319) (lf 15301640282) (lf 6375989319) (lf 6375989319)) (node (lf 3227913) (lf 828743704692031500) (lf 3227913) (lf 3227913)) (lf 11543085080))) (node (node (node (lf 2483101701) (lf 7379472334386467536924) (lf 2483101701) (lf 2483101701)) (node (lf 12550856883) (lf 1026943867054456884) (lf 12550856883) (lf 12550856883)) (node (lf 141302345441489) (lf 1130522263792844822) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227973) (lf 7969759134248457289750) (lf 3227973) (lf 3227973))) (node (node (lf 10134659219) (lf 136349911810076) (lf 10134659219) (lf 10134659219)) (node (lf 12953575611) (lf 8265060181606887161914) (lf 12953575611) (lf 12953575611)) (node (lf 893035) (lf 118759604838488) (lf 893035) (lf 893035)) (node (lf 3391859) (lf 127554355445796) (lf 3391859) (lf 3391859))) (node (node (lf 103914386137229) (lf 126450683035688) (lf 103914386137229) (lf 103914386137229)) (node (lf 12101460473106039095364) (lf 126457259802696) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1693419988264583256) (lf 127554354970632) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 109957203165195) (lf 127557845844056) (lf 109957203165195) (lf 109957203165195))) (node (node (lf 10994520700901422022666) (lf 1008900880974168108) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1728595) (lf 1035953265735155812) (lf 1728595) (lf 1728595)) (node (lf 3227925) (lf 7969669056758351577100) (lf 3227925) (lf 3227925)) (lf 1008906378532012056))) (node (node (node (lf 22541666164741) (lf 7527091322972686172188) (lf 22541666164741) (lf 22541666164741)) (node (lf 65425170161687) (lf 8412553067204515938358) (lf 65425170161687) (lf 65425170161687)) (node (lf 15504007331) (lf 1130534358689366042) (lf 15504007331) (lf 15504007331)) (node (lf 3457357) (lf 972859988790247446) (lf 3457357) (lf 3457357))) (node (node (lf 10537312389) (lf 105557411659816) (lf 10537312389) (lf 10537312389)) (node (lf 12953559217) (lf 126456320278586) (lf 12953559217) (lf 12953559217)) (node (lf 7449960527) (lf 138001997611078) (lf 7449960527) (lf 7449960527)) (node (lf 3441021) (lf 1071957877524906022) (lf 3441021) (lf 3441021))) (node (node (lf 3422855203) (lf 864785690750517292) (lf 3422855203) (lf 3422855203)) (node (lf 99740291233317385788735498) (lf 9150593979034708475980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007707) (lf 111063023042568) (lf 1007707) (lf 1007707)) (node (lf 15301640203) (lf 127557845057604) (lf 15301640203) (lf 15301640203))) (node (node (lf 11068532857727317475340) (lf 136350985551916) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48934106488855) (lf 137999715434504) (lf 48934106488855) (lf 48934106488855)) (node (lf 3440925) (lf 8781442889593360089100) (lf 3440925) (lf 3440925)) (lf 1008916274136809496))) (node (node (node (lf 80999653353768227677749252) (lf 900805693153017884) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12886417590) (lf 112162400469046) (lf 12886417590) (lf 12886417590)) (node (lf 65428391780391) (lf 1130514568285077542) (lf 65428391780391) (lf 65428391780391)) (node (lf 3318163) (lf 7969885237237047148570) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346057) (lf 1035927976698888232) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235375299) (lf 12885639232) (lf 15235375299) (lf 15235375299)) (node (lf 1007715) (lf 76970377445384) (lf 1007715) (lf 1007715)) (node (lf 85769020735499) (lf 936845484885573680) (lf 85769020735499) (lf 85769020735499))) (node (node (lf 55528357437477) (lf 9150404810258172526636) (lf 55528357437477) (lf 55528357437477)) (node (lf 100344827939109294114947084) (lf 123152416637014) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 141303889002688) (lf 127556636950536) (lf 141303889002688) (lf 141303889002688)) (node (lf 94560953106456) (lf 972891875030270032) (lf 94560953106456) (lf 94560953106456))) (node (node (lf 8707655931444491223180) (lf 105558888153140) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526426767385) (lf 1130488178260787212) (lf 66526426767385) (lf 66526426767385)) (node (lf 3391789) (lf 7969669061156398088212) (lf 3391789) (lf 3391789)) (lf 136347495612440)))) (node (node (node (node (lf 548899) (lf 85765396955164) (lf 548899) (lf 548899)) (node (lf 4362477609) (lf 13690830900) (lf 4362477609) (lf 4362477609)) (node (lf 6510321693) (lf 1130514567077117972) (lf 6510321693) (lf 6510321693)) (node (lf 3244351) (lf 7969687076654419230742) (lf 3244351) (lf 3244351))) (node (node (lf 3288473613) (lf 85769021243420) (lf 3288473613) (lf 3288473613)) (node (lf 12685107357) (lf 12214681654) (lf 12685107357) (lf 12685107357)) (node (lf 128108541542600) (lf 1130512369932877872) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457387) (lf 127555698196516) (lf 3457387) (lf 3457387))) (node (node (lf 15944730714125) (lf 1008918473160097832) (lf 15944730714125) (lf 15944730714125)) (node (lf 15436669122) (lf 1117002666804428872) (lf 15436669122) (lf 15436669122)) (node (lf 958517) (lf 972859988789870600) (lf 958517) (lf 958517)) (node (lf 6040223755) (lf 15570763844) (lf 6040223755) (lf 6040223755))) (node (node (lf 15503646887) (lf 918828888023990316) (lf 15503646887) (lf 15503646887)) (node (lf 6510223439) (lf 868442) (lf 6510223439) (lf 6510223439)) (node (lf 3195149) (lf 7453151215494289850380) (lf 3195149) (lf 3195149)) (lf 112155286732824))) (node (node (node (lf 4630618117) (lf 8412490002516081475612) (lf 4630618117) (lf 4630618117)) (node (lf 12550824083) (lf 1035953265466703924) (lf 12550824083) (lf 12550824083)) (node (lf 140752589619408) (lf 1130494776270176282) (lf 140752589619408) (lf 140752589619408)) (node (lf 3211591) (lf 7969786155846221561878) (lf 3211591) (lf 3211591))) (node (node (lf 10403111059) (lf 864785690750451752) (lf 10403111059) (lf 10403111059)) (node (lf 1581121) (lf 112162668904506) (lf 1581121) (lf 1581121)) (node (lf 893029) (lf 138004682702958) (lf 893029) (lf 893029)) (node (lf 3375481) (lf 828759099599880230) (lf 3375481) (lf 3375481))) (node (node (lf 6375596059) (lf 1117015860944044072) (lf 6375596059) (lf 6375596059)) (node (lf 128107668906183) (lf 1008918473160179788) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905775456441) (lf 127554489204744) (lf 136905775456441) (lf 136905775456441)) (node (lf 6040502279) (lf 130857454469230) (lf 6040502279) (lf 6040502279))) (node (node (lf 12550774955) (lf 11543461932) (lf 12550774955) (lf 12550774955)) (node (lf 12470404365078690807826) (lf 136354743648356) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3277079) (lf 7969732107153134878732) (lf 3277079) (lf 3277079)) (lf 12214255640))) (node (node (node (lf 40134926082057) (lf 9150404801462079504412) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015777091763) (lf 8412580088802280210486) (lf 105015777091763) (lf 105015777091763)) (node (lf 13134604257418382426180) (lf 1130500274499485732) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3277139) (lf 7969903249436533407766) (lf 3277139) (lf 3277139))) (node (node (lf 47832446984211) (lf 6040223784) (lf 47832446984211) (lf 47832446984211)) (node (lf 17248559281) (lf 900825485704495168) (lf 17248559281) (lf 17248559281)) (node (lf 1958118) (lf 138004280197194) (lf 1958118) (lf 1958118)) (node (lf 3383707) (lf 1044949473899970598) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 94564040212524) (lf 11476967587) (lf 11476967587)) (node (lf 13691871426) (lf 125358016593996) (lf 13691871426) (lf 13691871426)) (node (lf 893021) (lf 15570763784) (lf 893021) (lf 893021)) (node (lf 16643981323) (lf 909835982688829510) (lf 16643981323) (lf 16643981323))) (node (node (lf 130304007577771) (lf 100061329932340) (lf 130304007577771) (lf 130304007577771)) (node (lf 103367511432038939215151126) (lf 16845832200) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211559) (lf 7453376395475658784780) (lf 3211559) (lf 3211559)) (lf 13422362648))) (node (node (node (lf 95118293049477) (lf 900805694495195164) (lf 95118293049477) (lf 95118293049477)) (node (lf 136352328261814) (lf 1035927976699150390) (lf 136352328261814) (lf 136352328261814)) (node (lf 13208400238163494748198) (lf 138004279902246) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440993) (lf 828753601907441700) (lf 3440993) (lf 3440993))) (node (node (lf 1261056275853262856) (lf 102260353220648) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 11953832472922519257092) (lf 1026926275271098432) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 811059) (lf 738671705165299720) (lf 811059) (lf 811059)) (node (lf 105557411561483) (lf 7969885249331675054128) (lf 105557411561483) (lf 105557411561483))) (node (node (lf 125905692565667) (lf 8412553061706957799468) (lf 125905692565667) (lf 125905692565667)) (node (lf 130306155323533) (lf 125351439925334) (lf 130306155323533) (lf 130306155323533)) (node (lf 3219847) (lf 114355518177288) (lf 3219847) (lf 3219847)) (node (lf 5771690008) (lf 1071984268622544976) (lf 5771690008) (lf 5771690008))) (node (node (lf 1450155) (lf 105560230330420) (lf 1450155) (lf 1450155)) (node (lf 16711885001) (lf 1130500272888872972) (lf 16711885001) (lf 16711885001)) (node (lf 3178801) (lf 7010501419716539875348) (lf 3178801) (lf 3178801)) (lf 126450683035672)))) (node (node (node (node (lf 1597573) (lf 918820090991149084) (lf 1597573) (lf 1597573)) (node (lf 12886352044) (lf 126450683002932) (lf 12886352044) (lf 12886352044)) (node (lf 12913153249393756454942) (lf 1130493676490096662) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3408193) (lf 6493992586751244533782) (lf 3408193) (lf 3408193))) (node (node (lf 5436219409) (lf 8486511165991677591580) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 864793389076840506) (lf 1564735) (lf 1564735)) (node (lf 61030076801099) (lf 138000521216048) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342703) (lf 972867685371641892) (lf 3342703) (lf 3342703))) (node (node (lf 1279072873654419468) (lf 13690830888) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 40136939708425) (lf 13422510152) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798679) (lf 127553683800072) (lf 7986798679) (lf 7986798679)) (node (lf 100062672109579) (lf 127556637884486) (lf 100062672109579) (lf 100062672109579))) (node (node (lf 26940786663433) (lf 9150503889449974857772) (lf 26940786663433) (lf 26940786663433)) (node (lf 6510223433) (lf 9150612004428334268512) (lf 6510223433) (lf 6510223433)) (node (lf 3326221) (lf 1044916486805815308) (lf 3326221) (lf 3326221)) (lf 125351036878872))) (node (node (node (lf 10000375941) (lf 918820090991247388) (lf 10000375941) (lf 10000375941)) (node (lf 1387172460461703188) (lf 15435874356) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6778806339) (lf 1130507970409906202) (lf 6778806339) (lf 6778806339)) (node (lf 3342663) (lf 936849887629803542) (lf 3342663) (lf 3342663))) (node (node (lf 1220629) (lf 94564040146984) (lf 1220629) (lf 1220629)) (node (lf 21475369008) (lf 1116994970223034426) (lf 21475369008) (lf 21475369008)) (node (lf 7315693613) (lf 1130517868430622782) (lf 7315693613) (lf 7315693613)) (node (lf 3473785) (lf 855785095410728998) (lf 3473785) (lf 3473785))) (node (node (lf 15101075613) (lf 1117018059967332392) (lf 15101075613) (lf 15101075613)) (node (lf 127557846040777) (lf 13690912844) (lf 127557846040777) (lf 127557846040777)) (node (lf 136904835801273) (lf 96761587040264) (lf 136904835801273) (lf 136904835801273)) (node (lf 704523) (lf 127556636950596) (lf 704523) (lf 704523))) (node (node (lf 1417261) (lf 123156845821996) (lf 1417261) (lf 1417261)) (node (lf 1769682) (lf 137998105485324) (lf 1769682) (lf 1769682)) (node (lf 3490073) (lf 828753600296828940) (lf 3490073) (lf 3490073)) (lf 1035930175722176536))) (node (node (node (lf 79791760605869319544422404) (lf 837755298369716252) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101717107859607) (lf 900819986804178998) (lf 101717107859607) (lf 101717107859607)) (node (lf 129757943210210) (lf 1071946879120293924) (lf 129757943210210) (lf 129757943210210)) (node (lf 3490135) (lf 7969732114849716273178) (lf 3490135) (lf 3490135))) (node (node (lf 84023517546408279781031942) (lf 136347495333928) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033730115) (lf 112163071557696) (lf 5033730115) (lf 5033730115)) (node (lf 202317522370640) (lf 138003205570648) (lf 202317522370640) (lf 202317522370640)) (node (lf 5771558923) (lf 855785096081817648) (lf 5771558923) (lf 5771558923))) (node (node (lf 15235080355) (lf 1116987273641361452) (lf 15235080355) (lf 15235080355)) (node (lf 51132727140427) (lf 136353133035596) (lf 51132727140427) (lf 51132727140427)) (node (lf 2056381) (lf 111055641018376) (lf 2056381) (lf 2056381)) (node (lf 837755296490422296) (lf 972886377472131142) (lf 837755296490422296) (lf 837755296490422296))) (node (node (lf 97318390243469) (lf 12214255668) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769431) (lf 138002265882632) (lf 66526963769431) (lf 66526963769431)) (node (lf 3408169) (lf 909804096851623948) (lf 3408169) (lf 3408169)) (lf 1026932871938015256))) (node (node (node (lf 94568470126724) (lf 8265060165114212745244) (lf 94568470126724) (lf 94568470126724)) (node (lf 34638576050203) (lf 1008906378532306998) (lf 34638576050203) (lf 34638576050203)) (node (lf 135805324288199) (lf 1130507971483648042) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375461) (lf 7969759141945038684196) (lf 3375461) (lf 3375461))) (node (node (lf 50031738740763) (lf 12482723880) (lf 50031738740763) (lf 50031738740763)) (node (lf 56629748359235) (lf 136352327729216) (lf 56629748359235) (lf 56629748359235)) (node (lf 2023651) (lf 101165002031112) (lf 2023651) (lf 2023651)) (node (lf 7113867275) (lf 936845485825196080) (lf 7113867275) (lf 7113867275))) (node (node (lf 1026915284114751620) (lf 7379562415175108132908) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129756332400780) (lf 1117019159478976598) (lf 129756332400780) (lf 129756332400780)) (node (lf 3293443) (lf 15570026504) (lf 3293443) (lf 3293443)) (lf 864785690750451736)) (node (node (lf 1400999) (lf 109957203165236) (lf 1400999) (lf 1400999)) (node (lf 52233044189211) (lf 1130517865075179532) (lf 52233044189211) (lf 52233044189211)) (node (lf 3375413) (lf 7969759133148945661972) (lf 3375413) (lf 3375413)) (lf 1026943867054456856))))) (node (node (node (node (node (lf 548869) (lf 125351439925272) (lf 548869) (lf 548869)) (node (lf 1958079) (lf 13422362676) (lf 1958079) (lf 1958079)) (node (lf 104576584825608357357961290) (lf 1130493676355878932) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3359031) (lf 7969849205141493235732) (lf 3359031) (lf 3359031))) (node (node (lf 253969) (lf 1008892084881113116) (lf 253969) (lf 253969)) (node (lf 9224227824150620029098) (lf 9150593966940080570422) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076843046387410583718) (lf 138000118562858) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359079) (lf 7969786163542802956324) (lf 3359079) (lf 3359079))) (node (node (lf 102814874558611) (lf 1026926274868150312) (lf 102814874558611) (lf 102814874558611)) (node (lf 98531217821735768226848774) (lf 8486421118188385828936) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056371) (lf 747680004065902600) (lf 2056371) (lf 2056371)) (node (lf 94564040146955) (lf 104465953439806) (lf 94564040146955) (lf 94564040146955))) (node (node (lf 56628540153895) (lf 9150449846254446313516) (lf 56628540153895) (lf 56628540153895)) (node (lf 5302214727) (lf 1117015860944044122) (lf 5302214727) (lf 5302214727)) (node (lf 3383707) (lf 6124985642184786214924) (lf 3383707) (lf 3383707)) (lf 1026915279751708696))) (node (node (node (lf 1089541) (lf 85769020833820) (lf 1089541) (lf 1089541)) (node (lf 3959873587) (lf 7114276916) (lf 3959873587) (lf 3959873587)) (node (lf 1585320401457348696) (lf 1130507970141470742) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3547567) (lf 6494001593950499291158) (lf 3547567) (lf 3547567))) (node (node (lf 5570207763) (lf 125354795368476) (lf 5570207763) (lf 5570207763)) (node (lf 1432179870104207390) (lf 8486403096093294919738) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 109412288176133265261412394) (lf 138001998348358) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3482023) (lf 8781587017975575740452) (lf 3482023) (lf 3482023))) (node (node (lf 103914386186381) (lf 704552) (lf 103914386186381) (lf 103914386186381)) (node (lf 44535120437257) (lf 123158724870216) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781943) (lf 891802890870751240) (lf 16577781943) (lf 16577781943)) (node (lf 12482723851) (lf 114361558089808) (lf 12482723851) (lf 12482723851))) (node (node (lf 1400875) (lf 94565114232876) (lf 1400875) (lf 1400875)) (node (lf 14027423944) (lf 1117015860944126048) (lf 14027423944) (lf 14027423944)) (node (lf 3293455) (lf 675616914483101708) (lf 3293455) (lf 3293455)) (lf 918834384642424856))) (node (node (node (lf 188423) (lf 1116978477548339228) (lf 188423) (lf 188423)) (node (lf 34638307680279) (lf 7527109351664846848054) (lf 34638307680279) (lf 34638307680279)) (node (lf 15369789635) (lf 1130522264061280282) (lf 15369789635) (lf 15369789635)) (node (lf 3244363) (lf 855766398881218582) (lf 3244363) (lf 3244363))) (node (node (lf 10182728842672787832836) (lf 11543085096) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 17248559295) (lf 12482986042) (lf 17248559295) (lf 17248559295)) (node (lf 130307430383788) (lf 138004682096708) (lf 130307430383788) (lf 130307430383788)) (node (lf 3375485) (lf 972878685722574886) (lf 3375485) (lf 3375485))) (node (node (lf 1335331) (lf 16643981352) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 8412724216084984234060) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1153058409375531192) (lf 104465953177608) (lf 1153058409375531192) (lf 1153058409375531192)) (node (lf 123152416636939) (lf 127557308121156) (lf 123152416636939) (lf 123152416636939))) (node (node (lf 59926672416805) (lf 126455380754476) (lf 59926672416805) (lf 59926672416805)) (node (lf 48934106587159) (lf 137998641561608) (lf 48934106587159) (lf 48934106587159)) (node (lf 3326235) (lf 7969786150348663422988) (lf 3326235) (lf 3326235)) (lf 12885426200))) (node (node (node (lf 614411) (lf 864776896133988380) (lf 614411) (lf 614411)) (node (lf 9076653869361651826838) (lf 8265060179407863906358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892455) (lf 1130507971215212582) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 936849887898239002) (lf 3490139) (lf 3490139))) (node (node (lf 12215050386) (lf 100061598367784) (lf 12215050386) (lf 12215050386)) (node (lf 14161600707) (lf 1008911876090445888) (lf 14161600707) (lf 14161600707)) (node (lf 1007735) (lf 738667307118723080) (lf 1007735) (lf 1007735)) (node (lf 837755296490422283) (lf 127555698294832) (lf 837755296490422283) (lf 837755296490422283))) (node (node (lf 55528088969251) (lf 8264961094718503436332) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535388872717) (lf 737366) (lf 44535388872717) (lf 44535388872717)) (node (lf 17249018081) (lf 936857579513495560) (lf 17249018081) (lf 17249018081)) (node (lf 1035913683047514136) (lf 1044949476315889738) (lf 1035913683047514136) (lf 1035913683047514136))) (node (node (lf 130303739076749) (lf 12482723892) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769417) (lf 138004682096648) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244331) (lf 6124994653782087483412) (lf 3244331) (lf 3244331)) (lf 125351037157400)))) (node (node (node (node (lf 548875) (lf 868376) (lf 548875) (lf 548875)) (node (lf 3288703017) (lf 1035940071326974004) (lf 3288703017) (lf 3288703017)) (node (lf 6241869901) (lf 138001058529300) (lf 6241869901) (lf 6241869901)) (node (lf 3473723) (lf 127553281703956) (lf 3473723) (lf 3473723))) (node (node (lf 647199) (lf 10469687324) (lf 647199) (lf 647199)) (node (lf 9224227823600260169882) (lf 125356540198966) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904835915977) (lf 138001058758704) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359083) (lf 936849888569327652) (lf 3359083) (lf 3359083))) (node (node (lf 102265051635858) (lf 13422362664) (lf 102265051635858) (lf 102265051635858)) (node (lf 126457260597442) (lf 109957203279944) (lf 126457260597442) (lf 126457260597442)) (node (lf 1126035161941164210) (lf 855766396733407240) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 109955995041803) (lf 114361557975108) (lf 109955995041803) (lf 109955995041803))) (node (node (lf 10847144912192706764806) (lf 8265042159511796252716) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7449731143) (lf 126450951569498) (lf 7449731143) (lf 7449731143)) (node (lf 3293449) (lf 7010429357724455305228) (lf 3293449) (lf 3293449)) (lf 102258474123288))) (node (node (node (lf 4630585349) (lf 7527046286976412385308) (lf 4630585349) (lf 4630585349)) (node (lf 12282388643) (lf 123152416636980) (lf 12282388643) (lf 12282388643)) (node (lf 15101272273) (lf 137998776385558) (lf 15101272273) (lf 15101272273)) (node (lf 3293509) (lf 8781415873493153955862) (lf 3293509) (lf 3293509))) (node (node (lf 10403094675) (lf 94561490010152) (lf 10403094675) (lf 10403094675)) (node (lf 12953575607) (lf 8412634134196832010298) (lf 12953575607) (lf 12953575607)) (node (lf 7315742821) (lf 138003206307928) (lf 7315742821) (lf 7315742821)) (node (lf 3424627) (lf 1071946878650400804) (lf 3424627) (lf 3424627))) (node (node (lf 846763051944411276) (lf 7114276904) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12101460473106039095304) (lf 13422641224) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 206716307161204) (lf 101166210138120) (lf 206716307161204) (lf 206716307161204)) (node (lf 112156226453515) (lf 1071975470918910040) (lf 112156226453515) (lf 112156226453515))) (node (node (lf 10994736873683535806474) (lf 1035922479141044268) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6107619411) (lf 126459138850916) (lf 6107619411) (lf 6107619411)) (node (lf 3277077) (lf 8781325796003048243212) (lf 3277077) (lf 3277077)) (lf 1026920777309929496))) (node (node (node (lf 40134925950981) (lf 819740899860201500) (lf 40134925950981) (lf 40134925950981)) (node (lf 11437512784544503578662) (lf 837769593363054646) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1035953273856082082) (lf 1130494776941264932) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178833) (lf 7969885235038023893014) (lf 3178833) (lf 3178833))) (node (node (lf 85771907383428) (lf 109955995041832) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953526449) (lf 12483117114) (lf 12953526449) (lf 12953526449)) (node (lf 7449927759) (lf 1130534361642156102) (lf 7449927759) (lf 7449927759)) (node (lf 3473789) (lf 91265773895718) (lf 3473789) (lf 3473789))) (node (node (lf 2886000675) (lf 900814488306352172) (lf 2886000675) (lf 2886000675)) (node (lf 13691871426) (lf 123158993305676) (lf 13691871426) (lf 13691871426)) (node (lf 1007675) (lf 114361557975048) (lf 1007675) (lf 1007675)) (node (lf 15435874315) (lf 15570026564) (lf 15435874315) (lf 15435874315))) (node (node (lf 11068532859376786243596) (lf 864791188308672564) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 65427317907527) (lf 137999849668616) (lf 65427317907527) (lf 65427317907527)) (node (lf 3490077) (lf 936849886958714892) (lf 3490077) (lf 3490077)) (lf 1026930672914726936))) (node (node (node (lf 81000833945388945089052676) (lf 900805693421453340) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 136352328261814) (lf 100061598629942) (lf 136352328261814) (lf 136352328261814)) (node (lf 61029808136231) (lf 1130517866820010022) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342687) (lf 8781559990880253329434) (lf 3342687) (lf 3342687))) (node (node (lf 48929945329673) (lf 100062672109608) (lf 48929945329673) (lf 48929945329673)) (node (lf 55530236715075) (lf 8412724209487914467392) (lf 55530236715075) (lf 55530236715075)) (node (lf 1007699) (lf 909804095508938760) (lf 1007699) (lf 1007699)) (node (lf 10469212171) (lf 972874282441408560) (lf 10469212171) (lf 10469212171))) (node (node (lf 55528894308389) (lf 100067101294636) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306155323595) (lf 1117015860944044118) (lf 130306155323595) (lf 130306155323595)) (node (lf 3162371) (lf 936859778536783880) (lf 3162371) (lf 3162371)) (node (lf 3489988632) (lf 1044953874765119568) (lf 3489988632) (lf 3489988632))) (node (node (lf 8707709976289488486540) (lf 1008911876090232884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12691792317210438467608) (lf 1130493675819008012) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3440941) (lf 1044919785877618708) (lf 3440941) (lf 3440941)) (lf 704536)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819740897712603164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670225) (lf 6040502324) (lf 3288670225) (lf 3288670225)) (node (lf 6241755165) (lf 137998642167828) (lf 6241755165) (lf 6241755165)) (node (lf 3277119) (lf 693636812295585814) (lf 3277119) (lf 3277119))) (node (node (lf 5435957261) (lf 1116978477548650524) (lf 5435957261) (lf 5435957261)) (node (lf 12953559213) (lf 136351656640566) (lf 12953559213) (lf 12953559213)) (node (lf 136355080093896) (lf 1130514568956166192) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539307) (lf 1071957877390688292) (lf 3539307) (lf 3539307))) (node (node (lf 51129237020685) (lf 1035940071326973992) (lf 51129237020685) (lf 51129237020685)) (node (lf 1646665) (lf 13422477384) (lf 1646665) (lf 1646665)) (node (lf 8121147495) (lf 127553415331848) (lf 8121147495) (lf 8121147495)) (node (lf 425995) (lf 936857586492899398) (lf 425995) (lf 425995))) (node (node (lf 126456052375714) (lf 8265060173910305767468) (lf 126456052375714) (lf 126456052375714)) (node (lf 53331750395977) (lf 16643981402) (lf 53331750395977) (lf 53331750395977)) (node (lf 3244301) (lf 7674512144379207122956) (lf 3244301) (lf 3244301)) (lf 5771788312))) (node (node (node (lf 2483200005) (lf 774704904928591900) (lf 2483200005) (lf 2483200005)) (node (lf 837769598262853778) (lf 125351439925300) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1859683) (lf 1130496975293464602) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 792716004097916950) (lf 3227975) (lf 3227975))) (node (node (lf 12013723795) (lf 900814488306286632) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028272) (lf 102260621885498) (lf 175926223028272) (lf 175926223028272)) (node (lf 893005) (lf 138001460527166) (lf 893005) (lf 893005)) (node (lf 3408249) (lf 7305703377987562766374) (lf 3408249) (lf 3408249))) (node (node (lf 4228112407) (lf 15033172008) (lf 4228112407) (lf 4228112407)) (node (lf 128107668971721) (lf 1026932871938097228) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905775325369) (lf 792726996127137800) (lf 136905775325369) (lf 136905775325369)) (node (lf 6040502283) (lf 936857579513495620) (lf 6040502283) (lf 6040502283))) (node (node (lf 102815948431523) (lf 8412724198492798189612) (lf 102815948431523) (lf 102815948431523)) (node (lf 1728707) (lf 15435907174) (lf 1728707) (lf 1728707)) (node (lf 3293463) (lf 738667311011233804) (lf 3293463) (lf 3293463)) (lf 918836583665713176))) (node (node (node (lf 79790579942186610048679940) (lf 100066027552796) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101717107957927) (lf 8486367065097252634678) (lf 101717107957927) (lf 101717107957927)) (node (lf 13134604257418382426148) (lf 138001058660388) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3359063) (lf 7969930271034297679894) (lf 3359063) (lf 3359063))) (node (node (lf 47832447049751) (lf 123151745187880) (lf 47832447049751) (lf 47832447049751)) (node (lf 9445602264933595545776) (lf 109964048269376) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449976881) (lf 1130534361910591562) (lf 7449976881) (lf 7449976881)) (node (lf 94560952975371) (lf 7969786166841337839658) (lf 94560952975371) (lf 94560952975371))) (node (node (lf 12013838499) (lf 1008900880973856812) (lf 12013838499) (lf 12013838499)) (node (lf 1663170) (lf 126457528238156) (lf 1663170) (lf 1663170)) (node (lf 1711434936395595868) (lf 130854232637448) (lf 1711434936395595868) (lf 1711434936395595868)) (node (lf 774704900767711256) (lf 7969930297422576746566) (lf 774704900767711256) (lf 774704900767711256))) (node (node (lf 95119232770189) (lf 1026920777309929524) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511405016791359471638) (lf 138001460477960) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227943) (lf 7969885229540465754124) (lf 3227943) (lf 3227943)) (lf 112155958018072))) (node (node (node (lf 112710479093893) (lf 109961632350236) (lf 112710479093893) (lf 112710479093893)) (node (lf 16644571321) (lf 100062672371766) (lf 16644571321) (lf 16644571321)) (node (lf 128108608643271) (lf 1130534359494672422) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490145) (lf 7305658340891777351716) (lf 3490145) (lf 3490145))) (node (node (lf 1261056275853246472) (lf 102260621656104) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 97926681079912863791333380) (lf 125357211287616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 679987) (lf 747678904554258440) (lf 679987) (lf 679987)) (node (lf 112155286634507) (lf 891809489551409200) (lf 112155286634507) (lf 112155286634507))) (node (node (lf 125905692565637) (lf 837764095804915756) (lf 125905692565637) (lf 125905692565637)) (node (lf 129756332400842) (lf 1117018059967332438) (lf 129756332400842) (lf 129756332400842)) (node (lf 3227907) (lf 127557308121096) (lf 3227907) (lf 3227907)) (node (lf 125351036780568) (lf 127557845106776) (lf 125351036780568) (lf 125351036780568))) (node (node (lf 1450151) (lf 12885426228) (lf 1450151) (lf 1450151)) (node (lf 136904298930377) (lf 1130507969470382092) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211569) (lf 7969732111551181389844) (lf 3211569) (lf 3211569)) (lf 7114276888)))) (node (node (node (node (lf 1335443) (lf 85767678656540) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 7114244148) (lf 1466419) (lf 1466419)) (node (lf 12913148743045081579550) (lf 1130494776001740822) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3440961) (lf 828752501456273430) (lf 3440961) (lf 3440961))) (node (node (lf 1204243) (lf 1008892085552283676) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 864793390150582330) (lf 35738356244535) (lf 35738356244535)) (node (lf 61030076801067) (lf 138004279984176) (lf 61030076801067) (lf 61030076801067)) (node (lf 3375473) (lf 90166262267940) (lf 3375473) (lf 3375473))) (node (node (lf 10537361557) (lf 6040502312) (lf 10537361557) (lf 10537361557)) (node (lf 48933703852103) (lf 8412724213885960978504) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798647) (lf 765702099425329160) (lf 7986798647) (lf 7986798647)) (node (lf 864793387331960843) (lf 936859785516154954) (lf 864793387331960843) (lf 864793387331960843))) (node (node (lf 26940786647049) (lf 112161729380396) (lf 26940786647049) (lf 26940786647049)) (node (lf 101553310987325458780586000) (lf 125359358771296) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3162383) (lf 8781316788803793485836) (lf 3162383) (lf 3162383)) (lf 7113965592))) (node (node (node (lf 11074117765) (lf 85767678754844) (lf 11074117765) (lf 11074117765)) (node (lf 11363716796102272647188) (lf 868404) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6778806307) (lf 137999044608026) (lf 6778806307) (lf 6778806307)) (node (lf 3457353) (lf 972878684648833046) (lf 3457353) (lf 3457353))) (node (node (lf 29138736029715) (lf 1008900880973791272) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953575613) (lf 12482953274) (lf 12953575613) (lf 12953575613)) (node (lf 7315497005) (lf 138001460740158) (lf 7315497005) (lf 7315497005)) (node (lf 3506553) (lf 101166210383910) (lf 3506553) (lf 3506553))) (node (node (lf 1573020) (lf 15301640232) (lf 1573020) (lf 1573020)) (node (lf 1663051) (lf 1008918473160212556) (lf 1663051) (lf 1663051)) (node (lf 1153058410315186392) (lf 891809487940616200) (lf 1153058410315186392) (lf 1153058410315186392)) (node (lf 125351037190155) (lf 1071965570347876420) (lf 125351037190155) (lf 125351037190155))) (node (node (lf 26941055131685) (lf 8486529189186280128556) (lf 26941055131685) (lf 26941055131685)) (node (lf 14497235092) (lf 138000118751274) (lf 14497235092) (lf 14497235092)) (node (lf 3195163) (lf 747674510265991180) (lf 3195163) (lf 3195163)) (lf 12482723864))) (node (node (node (lf 79791760605869320014209030) (lf 837755298638151708) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7010591510958326464662) (lf 8265042165009354391606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1062977070778040484) (lf 1130534359360454692) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3342681) (lf 828753601236353050) (lf 3342681) (lf 3342681))) (node (node (lf 12215050386) (lf 426024) (lf 12215050386) (lf 12215050386)) (node (lf 5570601027) (lf 1008911876090413120) (lf 5570601027) (lf 5570601027)) (node (lf 202317522370608) (lf 138004682096734) (lf 202317522370608) (lf 202317522370608)) (node (lf 6039994375) (lf 101166881472560) (lf 6039994375) (lf 6039994375))) (node (node (lf 12013887651) (lf 11543150636) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 123151745499222) (lf 44535388921869) (lf 44535388921869)) (node (lf 2105581) (lf 114354578554888) (lf 2105581) (lf 2105581)) (node (lf 864776894657298456) (lf 1044953874094030918) (lf 864776894657298456) (lf 864776894657298456))) (node (node (lf 130304007577765) (lf 900822184887795764) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332287348761) (lf 138002668584968) (lf 53332287348761) (lf 53332287348761)) (node (lf 3457321) (lf 1044946173620207628) (lf 3457321) (lf 3457321)) (lf 112157300195352))) (node (node (node (lf 112160656171140) (lf 8486421093999130017820) (lf 112160656171140) (lf 112160656171140)) (node (lf 11585104751532957909034) (lf 100062672404534) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 128108608413863) (lf 138000118349866) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391845) (lf 1044928583044513828) (lf 3391845) (lf 3391845))) (node (node (lf 85231410240267290920763402) (lf 900825483422728232) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 56630687899719) (lf 918844280918343752) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023635) (lf 855765297221763080) (lf 2023635) (lf 2023635)) (node (lf 327691) (lf 972874282844225584) (lf 327691) (lf 327691))) (node (node (lf 125355399856260) (lf 7527136367765052981292) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465227) (lf 15435874390) (lf 5436465227) (lf 5436465227)) (node (lf 3318163) (lf 130857453862920) (lf 3318163) (lf 3318163)) (lf 900814488306286616)) (node (node (lf 1564843) (lf 1008916274136809524) (lf 1564843) (lf 1564843)) (node (lf 51133398212635) (lf 137998105296908) (lf 51133398212635) (lf 51133398212635)) (node (lf 3391797) (lf 828759098391920660) (lf 3391797) (lf 3391797)) (lf 123152416636952))))))
set_option maxRecDepth 524288 in
private def p28182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23680d8c4318562f7405480990ae90226044808d070a0e2c1c8838f205e41cc26885710b26334c2bcc35317f20d64014806e841b154416182b3048607fc024820d067e3ee41ab906b00423f7480d80910b4615e42eb9065033a2f448399079829e11bc0c8506580923fd40c7846f190108362a882c30566090c0ff8049041a2f746418099033a019404890231fe940b635985d6841b044c2a882c30566090c0ff825b0092019c83f9017205a12841069061a0f206745e48bcb015215d2106c09917963e94497820d136115d6024809120f216840ce8575179616fc7d28100a05b3084816906120c941fe0338113009241ec04885a10b4615d42bc85e50b66175c8408c21205a419408f907ea103019c024814f1fea12840ce81af03822f1283fcc2118162f4483ec0e901b141ee04c8095178941e680d80490122168c2bc85d71fea3084816906519052f360cc819d179931460e281c118a1096e12d80e48b1b1acc2c644d18092167c2e9809107160e3c839819d207213444a2507397ba3ee45ed505d8092067482e50699ff2080c83c9073183e41a409c8c72a0f301940ff8c60a0d3080c60f906918be41d42a882c30566090c06e814318e60f2c638842f09b231ba83bcc6d1f7231aa83ac39118e503760238091204a0372839c099179d41a604f80a920d141c61e88c72a0df1b54304506d885e050a835c099012a40647fe8bc4a0d33f7461a4bf99f720d4c5fc83711995419e28a823b1f5614ba832c067202a30dc04885a10aea16fc08090638806321a830c1ff01322f4282fc1ff1fba02bc6058fe7022601242a882c3202e0acc5f98243006201b42c985710ba6063c26589ca97df06fc5f7505d8056015a82dcc6d08de332282ccc6f1ffa2fc282bcc35188611bc7dc8c409f3313e42ab8f990d5541562658b94a0a700fc03e50518d8a1792811d0230bad413e0249038a09b0244037904b8b3e1b0c2c950498aa22b3280ec38b071e33222bfc5d30bb615c42bf85890c764072823c579208b168c04850438122167c2d185710af2162431b901da03a016a820c091060a168c81fc6b30c6d40f62ed866d0c7540ee024804b18d532c67fc8cb0a073053c0c65037825204fa81ac38b071e40ce64b8fb9192940c67dc8ccca05f0e44643502d813e02a47ee8c36a05731047dc8c42a053015c00180d8a04f01b410c85950bef1b142fb50258b66408e35985a2a04313645ef45fb8afe17ea80fc131026a30ba80ec0070609406e0318065186d406604e809917bd405661b813118413fb60948fec8b631b0c2d84fef81223fbc2c445c38d32170a7ffc551035623f262fcc5f03f2328262fcfff18be15742ad820903fe07aa808c0490aa202447f885a3056a15e415985d70486062a801d0030ba53ffe80a82432022317c0ee8ca117ce026402281d719163ffc09f8203025231dc60c819d1fea00ac2e985710b12015c65a80e904b630ca80bc1211fcd40562a88fff0565404e36185d2a023317c807c1f9201b15742ad81ff03dd18ce3618632a0170e0402581350122167c2d185710af2193c31b839f08320c0a804c6c50b41317e62f8cb49fcf15440864c5f8aa23fdc0ff8c8b1fce07e465081bf18be0704600803f00fa080c63b824304b630cc01f8179003e3f740948c4d015204c40248c1917ce03a4015819d0132401e06c8057200b16c4801c6c30b1140061ac83469fff0b0c65a4ffd86e20d4a7fdc57f0bb51a4636586909fe7176c048857f0b4d060e2a88ff282f705ec00d81829ff3154412d8ff785860aca7fac14f03153fce05a81109fe3086404885f51fdf1b0c2cf4fed807a01f27f5c38d07123fa66678fb919ad3f9e10181f918ee3284463819d17cd1a9626f85838b061a927f2c01d004605e2363c6c70aad3f8e28283bc9fc31e0c1f0877e9fbf0e4c1bb4fdd8aa204422c3c2810c12161c35a852e8d5f1abc304415d82b605742874fdb87ea3f66247853e9faf10542134fd58a2e14b27e9c0fb02313f2e7e586089f571adc2ffc6cb0bfd10a62ab84291f561b227e8c5250ad209ac2a146078daa181a7d5c6cb0ce51abe36a85fc8cc308f4300c5571f561802128c0d304a1172635784f88b7b198436a85c88b0b16142de4fcf80aa0f8c68a4fcd8daa19827e5c6d50d69195e36a86569f9317347e3c6bb0c010f5629083df01a60f527e2c4c106ed3f0e1f985670a7d3f0629684250ceb1ae435d86749f7f055c0aa8fb29f7b0a240ff8fb29f7702c4067434f85ca0d3a7dcc2e506ad3ede2b385469f6b033c00f817e851b1544149828c9f6715441464fb1852e15927d7c6990b6911de23b847d0a1d3eb62ab86811f571aec366415982ae05642874fa98a4615127d3c551159d10ce21985649f4b2f742018be29f47155c15b86c90d961872298c51b07d614c27d0c29b0ac93e7e2828f9d853215927cdc40f0a9a0d0425884070aae19847ccc6d50d8d3e5e288852f08ae3e5635b867f8d9619fa7c9c54d081e12fc0e48f918aae17c435386ce9f1f14147c6c4c50ac93e2e2a6840f0682102a7c4c5110a320f9429840bb8176042a7c3c5110a3614c27c2c3b7077200927c1c4b90422139213fc54f044e0a7c13f4f81881a153420c83af080d3dfe7bf8a5d07ce29c27bfc3dd07c2297a7bec21109720722296c5110a593dee1cc839d1699) (ReplayFast.packedGroup 6 0x100c65d5063a0c6083283fcc21190e0f445b350438aa22b1c13e8c21190e0f4420f503186b20d4a817c359073d40ae07480da879f0f3c7cc5029821a15d62ba8c4c869b12841a646538b1a194a811c4a1159d0d1613e8013002a04141a281b0849b01148214247849a091c7cc501d9f72334a804c20f04222432803d01d199e0e1c66b4ff98b3e02427f9cffd19753fae80d8c37029e329265ac389071a40aa659cc9f08f23252657c389071a32ec7dc8cb8995740c46694c2588de3092654c5490aa209f456382a9159e100c20083fd093e126c6368bc1194f092c1228f98994b3fcc0c64c5789422e5262acc7b18aa315a356c6cb0d5a13e2651c55115020a7c5634c8f8082033a2fcc58d0bf130ee14f87be8bc700a40158bf10bc63022612c31d0609303e02285b70cda176c0c58011000a401a2dbc0450b1e16dc8144a9f87223faa41dd023031d0a8e64882491845013628384fb0aa20154028804d107606740cd82a318ae323c6598c5518f607e40fd8ca304c232d46078c2520fe037c13e801f003200841ab8ca902f2128410d902f153d303e0a78045049203a40768c0f195e329461d811f1fcd329609b80650aa202a413e8a45066e0cd46528cab194e0b6c1c08c9b802e024480485728bd319b42f442a3907614ac15149df93be313262ac15521210a8e0cd819d009a014402a909b0545277e13e8c8a854731541518c91058609da151c0451ff2303407780e91936308c0c18c3901460a742a8827704e60ad4121909d17ea427c84b82a30226030c0a083f113bd427609980a300c60a742a881150546425c0aa81bb037a08040368ca10b2a40d484e42a38266018c1514ff9853a3fe2316c6b30c59429e0bf90a582aa07ba851c1f518c120ee632883b03f2081c834483b907631942958ff99ff2428605680e0a13309f4154463d8c3618f27fcc50709f609a4139483b98ca31d4026805100aa14ac0228c09213203bc0748c71183e060c7fc8c3518ce018c099883b018609dc13982b5059e090c631819f189e428484f8c6104fa0a8e15180ff0c33186433685c4a14330d40318c750aba2fc40978877066e428c637483b981203a460f8183186a03bc63880550aba42845f8812f022a20ea851c33518d231ac1b383812099412e825809090772fc42ad883b066e31a41be8c6f06ce20f2850cc0901d2307c0c18c351ff2319c099806301de31c40288055008a154484d8c63033e313c13b8273056a090c84f8c6104fa277c1518337066a18646378c6b0cda0e042d3509f807e075c0aa8178a13b1b142d08090a1370b3c13b50998146028461a8183183d425e63c827d1921424e84382bca12315440e881baa11f16342cb508584fa06b2204c40d075e10642044c0788322e7a575c0650359043608782c1021a060c2ae850709f6156c80b900f212104361608183211e2bac60e8551021a047c8428c0695d70b048498aeb02f1425610582bca127154400c8110a12309a40fe81f703dd423e160894502ca405c8478a3f02d6272a847c55d0ab6417e0f981f503e1312e0fb81ea8c171b2c30542c197962e044a282c11872312c61d8fe30a7a043c0ce8c3504ba306c82f83f918920cd41e88c40a0bf2514407805507e22cba160d05f0582417c087850709f6423c1678262a11f417c087850709f6423c1678260a0bf043c7f181f920be423c28384fb04c2312c29e8276a11f043c12e8c3aa0bf07e40fb905e8b3717a4336859aa11b0ccc189508b83ba414a844c1f91871421e35c861ea10b03a4407457d8bd2005c336857ca0c314bc618c5570d6e1b2c36445df8c060a0635385de821f2a540878281205e41842ae855b186230140c1901718062fa41248c0f18120b3c0fe8c0d210e302a618c281205e41844a2908503063f7480b801f0032203c61882cf17aa03a483f4c318aba156c8448bc9184606740cf8055183e30746188b2f03fa065c24681ef02f942262ae855b01d209245e28bd3179e07f45e8908783de07044e55085901e03945c080d31835043e2a89085015e047c0875085a106306c4078bcb01da30ec6238c4b0a7a09ca841c0ad01c50a067d38281152941a68348c628cc71b2c33146098916117a2c3c333074d0a06113854905022eec288851b0b0d0a061138a3f0a2a25142a482810c121b542fe90831946080c0fc8a3f18ca323c0cc823aa107140c2ad8505147e08ec11e816502de02f45d9845f0a7a0efa35cc6bb0d71169e2d38090a10330f40c18c26a0ff30940c18c3aa0cb1454111823ca05f0ad48178fa6a0c315448178a9ea0bf30d461e850709f6154460d8269049240bc52742c1858230ea817ca95053e2bea80ac1b10bce1acc2eb9011a0723e9623384d498a3088c11d4bef8aa206ec575c01f1fb9178e2a880af024a043a044c089118d15d661b84a118850226101808918ca06745ea45719f4a2f2a044c089040e41a2268c38d071241da045c19f189d022610389cb0112022c0438c5f03fe3fe4268901517a2067482f44d1894213440ce88c689a32f245ee813106ae2f2c0108fdc81130824044425b8d86178a109cc5117de2fca106cc831f723202046c14f20223ffc4a24089a0d2317c12d8551058607fc159813f0486044c044820d201a01ec80b8353011a134404c8bd117963e942508aeb042624ba268d01b20c1)) (q (ReplayFast.packedGroup 6 0x1006039834301be05f41528247153e04d403180450122167c36185930802080c64884d905c63fca200c1f702f90a9609a806304fa07dc200835705b2008c0fb81a71f722a7c022855d0ab61544048849f0b3e168c2d286c30d661a6432786370c2e2b3415482a509363ff40f7897b177e2ef41088c94977f090c2338196977b01141828211063a324a24dc55109363262566c551159e3ee454f80450996136464a8321208e0c1c16c8419205e0d5224fca9f008a02442d286990c2e154465082a50937085447e42e3838240c41e7417d80e6037c1a1817d09360264049809b1fe607e4171449b8686037c039817d048e0d5c16c8fb9153e04d403180450122168c3598637093607e424f8c6908de15e224dc343048e01148488c67184a32da0bec4fb1f72140c2448a9f026a018c022855104fa05f4048809301362fe48578acd08de41620bec4fb0a06122409a85510936169434c861709f6140c244817d18ed15e68348c64893f32e4635808d192905f62a88acd0552061c47e407380e605f40fe820318f905f61a18073048e2a7c09a806302fa07fc0fa909118ce32442378099033a431c65b424798be33020bec07318fa418c06f81f906a60d5c1ac82d9217242da039c0df06862a7c09a8063008a15742ad835306ae0d64011801d05b201cc0fe81f720c631fc63c90b9005e0c7404c90ad012201a42cf81ef0d86164c314807105ee084c228817c80e7037c1ab80230aa2091c0fa81bb00e6100604c809b05c743147fe8c9880e706f41a184fb01be3ee4281848906a60ff42008a9f026a018c02285510122167c36185890c2a0b8c1c98ffd0936018c02280910b3e1b0c2c9835306b2152407d827b00e615e45f88bbd17ea11bc0ce815085c7156c2a8837d00f6127c1714615808a31dc6678ca1198e0674017831d00b5091e06f835705b20d4c1ac834320c6322c85c8247012642b224fc0fb09372b3c2658acc879f00a403842e39156132c454424786862a7c0318135008a02442d186b30c6e167c361859309f6037c7dc850309120ff420085490aa2418c5df8c6108de2edc56680fb04f612b412390ad005240c40374247808a0c84823830705c60f3a06fc40306862a7c09a806301be320c1238cbb040607e48058cc2848f100c06f8c830686335c5e083fd08022a7c09a8063008a15242a8827d159e126c24f861503ee325c04c80910b4a1a6430b82a90486091c65446158686100c66b80df190609f454f813500c60114636814f194e024430a8243049232a6072909a8c2b01142a882a90c2a1acc3df85d700a2062a653c40318da154413e8acf093e126c5e083fd080204d42a485a50d32185c65382a881bf0d0c2018a9f026a018c02281ff03fa07d465d8c6d192e026404885a10b4a1b1434c85bf0c2e32a415482a50486092415a909b027e037c089809f01fd32a61a18a9f00c604d4022840303ea325c04c81fd18da067466b81ff197632a45e083fd0802152413d815108ce416c8468cd482a302442d186b30bae32940c781510496135c7cc500b813242ea668c24301c932a61a18403153e04d4031804519a2026c04885a50d32185c8058c83195232ec10181f9198731b464b808d833a0232654c40319a2335c65481f7198532a62018ca919ad402e6688cd703ea330e26c8c96995304d4654434380c601148058cc306863ee41008ccd190e3314017831d202a33647fe8bff012607ec1028c9d18e607040a7819d035a016c2c685e6a02b018c022809b070207ec1028207193a31cc65f819d0266332a1a1ccc32016018c0228cd303f608141038201193a31cc65f8c870132053c0ce8133209a0d0c80a504d808a42fa823c04506420c12661c063026a100c0fd8205040e08046618c7d212232ec648835701320b647d28c689987330c1c98201040a07ec20181352016018c8608fb91ffa0d5c16c90b7218a011426a846718d231ac8268c9498d301141c6904718d1431604c809317e931a602286370bae0c1418e8c691926053c0ce818ca16f100c09a8063008a42b463c820d18c231fc0498029071a067485b50c1840208140fd80451906325c636904d833a053c26a8467031a175c35985e70c2a06b410882a4998708140fd8403026a018c82690c11f720d4c1ab835905b23e9466150b7863a332e85b8090998704d403190c518de32646658cc3033a02641c690c7863a0932862c13500c6011404d8383217231ac64a814f2187067465250c1808a334464b8c6d01360e0c0a7819d217f3e94652504d8402100c82650bb83f2325a826d0bb0419402e8058207217e32fa805c0fb01fa018c022904d20160e4c0fd820704023fcc63e8caf1922024c01481c1209601b2805d04d00c6156c860835306ae0d6416c837d00d2081c7f9900b212143068268403040e32ea85fc27d0402321a826c27d209a0804831504d84fa100c07d80fd00c601141c690bb0726080464190ad06a6024c0148359209942ee20190bb06a60d5c1ac82d9217242f61008c84a177080464150b980c6402e04d8321201542de2d1858d00b542d621783aaa167337c1e88c32a1632ffc7fe8cd8a15f30047fe8cda9fe732fc65e8bf708063fca856cc8717e632142018ffd190542ae1a2834ca153154484ec27d158d408e13e85512045426e61784031855424665c8cbf1f72) (ReplayFast.packedGroup 6 0x13ec1d584cb066612145c8404d82fa324409980df00e62fd40fe804c81bf05f464881330402013624d8c78800f001c1c08bc0800f037c0038c5f09b20132126c19d0af10136126817d01be001c62f82a500c601140268091026a3272026c5a10d8a1914026834583fe31e2026cfb9192e01cc031834d05ba324a003c04d09b2037c00381fd00c60114039824d009a2b3409980910b421b1432285e50b7e167c361858901f20d12003c40501be0134566804d09b2037c03180450122167c3618589049a01347f48c77033a001c02d8327198d001e03180450122168436286450b7e01cc0138007000600140148347020220ec6008359022606f4042483b80c6011404885a30d66175c039819d1fe2062c1218ca2868b3fa464589df068a25ec1cc8346809b05f412680731922325441d8fb903fa325c64e813300c6011404885a50d3219ac2d086c50c8a167c361858901be01cc20e839d073601341a340df840e0814202824d02fa018c06f8c670402127c63e40df80c601141268bbf0122168436286450bca16fc2cf86c30b1205f403984d501be09f44bd8105002600441cc8245068e41da06fc24d09aa080406f847919112efe0be8063192204cc100820518f2318c24fc14f060f091426a424d82fa01cc28184fb05f62efc126820318be122426c840118c509362028bbf049a07f4039817d093d09360be8bbf00e6018c0228307012204cc1268246860f0c842cf85a30d861acc2c486370bae0c1c5fa84d9008a31dc859819d00b60014668818a97eb0bec27d85030912318c2008ca0977f081c10284050642018c0228bbf0122167c2d085a30d861b1435985890b7e179431b85d7093625ec13e8c67033a3fd402d805f0486001c18180d301ca309a24dc063008a05f404885a10d8a16fc0d38073212e041404f80a909352efe5df832104022f0e0318c61033a3e945de4bbf82fa080463c449f90760c8403180450122167c2d086c30d8a16242df85e5093e25ec13e8acd89b2091a4bdc07300c6011408280030022016c10781ac9077154484b8ac6893f31e426c8c8a893b32741e88c2289370384611417d83ee05f2236c2e1069910160998135197d05f60fc817c860320ec048417d82fa01cc0fd8247060232e47dc8cbb03ea2b32180c24718ce140c27d82fb080905f6039817d03f62a7c66f838f071640745df417d80e6154424e813300c6011418081fb0122169434c866b0b421b14322859f0d861624039855102fa427417d846d093604cc0fd8073083a10840fa8c85093e0c5c1d5449f884201cc031804d068e0d641d4404d963a011428184fb05b2001c18a805900b61214247804d172d05f6039850309f612245df840102f9107e20f8b9107920bfc6388b1d066e31d20bec0730aa242740be44698d8a1912183c04506420c1a180c07300c601141808bc108d232fc65c81351f7232ec0fd8247012216843628645093e25ea5e0c38306fe32aa234c30100e615440fd8bbf08d21276563827d214511a60318133008a0244039855108d22f0484e85a50d3219ac2d086c50c8a04cc039806309392f0618b82d9061911a6039855108d242742d086c50c8a01cc03181f5041a0d1c1ad8c7e88d3168436285bf0b3e1b0c2c4813300e6018c02280070026016c0828101033609f4089846918a92efe28184fb199e122482a8b90977b0114048859f0d86162402d800519492b3662b8c7c92f70d3426bc1f518f9127e7dc8cbb05ba32da24ec46d083a0e5c1a3849b83ea0832236c1f5190d11a6167813e860301cc28184fb05f607ec244830118ce1004123430183f60c841c0807300c6011409980910b46169435986990c6e19ac183830106ae00840fa80e120850c062d186b30c6e1684362864509f60bec2818489070201cc0318301208e11a482d846f069a428a234c38100e613ec17d850309120c042d086c50c8a018c66b834706b6331a180c30117210c1e17d8303060e0b64170835720b6335a202c489080311bc5c84343840e091a154c091204a036a152c4d9192909ee0ce8942849b1364648424b864e0e7a122c04508ce32940ce8cb282fb07d464541518492303a06fc201190101ce1a1807301be3ee46668151049a092c65f817d1962407a0beccdf048a0e3c0318045029e07e4237817d1949092e12680630266092a126c093013642c2125ccdf1f7233341c780450122167c36185930496327426c8cd91ffa0b8c5ff424b9f72337c666838f008a02442d186b30bae07dc66f8ccd008a31cc0a7846f0322090c12480e5185d05461a1807319be037c7dc8ccd071e018c64381fd18e611bc12581ff197e04cc0a8424b80e6321c04c81f5193905460fe8c7302a23ee466681f5049a05f60ce8c9c82a33ee4666831d1989037e1a1807319be334c06f8099193a07e465f81f502a1037e1a1807319be334c06f8cbf03fe321c250817d048b080c639417d80e607e464e819d1289037e1a1807319be037c0fe8151a046321a06fc34300e6337c1c580630266011404885a10d8a179463980df190e128413e814f0361037e0398c730686337c1c580630266011404885a50d32185c1ff8405178615240fa8c9d033a135c06f82a91f4e092c122849d1f31037e26b8063026609ec0a8846d08d23e62039c34301be01cc0be82a50802024c04d82031fe5))) (q (q (ReplayFast.packedGroup 6 0x15e41a6841f0aa20444057809f03060bec8038007021a011412280670122168c35985b304f605f425090b3205630620bec045181605f4643427b868a30ca122c045190630ac60a8cd300ca03a41e882a8835b325c63c84a11941037600380730206041412281830af21544088809f015e0bec8038045054602442d186b30b6616d40818105048a060c15185510222027c28384fb04d215e417d9007035a03745f781bd04f50a8e27d82fb0a0612240338cd71856334c82d83d10e7109ee0ce82fb09f6140c244804509363fc42379049053e0c0206ecc970546308c24e806701b906b612281830af20bec803804505c206b41268c9700ca053c82d90c2848b0bec27d85030912001c6268c3508de001c13d8c38820708142df810509ae0c1c2a881110042040c635831508f231d2081c10509ae0c1c0c185790aa2044405782010042040c0ce86450b6e0c541228c2b0bb230522dbcc290bb2304a122c14f00ca0114233824520720e242ed8c2f182e19b412480e90b6d040e0828c97192a019c08183148c8b302c2ec8c20820731e4081814f04890c1e0038c43186a001c1008c37029e019c61c809900e6312465a830689af081426b81830b7e04142bc8551022202bc10082e1192e18566368c2b182a06742ecc24901d2303a2dfc00700e515e680b90c485c30b841c380670aa20444057809f03060114048859f0b42168c36186c50d6616242b985b30bae08342bc85b5983e3024838902a8af3154408880af013e060c022814f002e00ac6068c03033a09247fa420d8aa20444057818318f2302c610820d18c1135e0038c43040a04140038c39000e30d40ce8201186e053c1c380670132011403990be841b03a482e4105800e04342a881fb020a30f412381110042083425084d186ae32ea106c4d7020b07dc0038551020a08347dc846d86ae31040108110841b04140fd846d03ea154408880af013e060c003810d008a01cc126849f041a31b46158c15029e092407480d90b6a1a642ec84cb0321127e2a88111015e027c0c18007021a0114033838b094231846058c2101d2092406c85b50d3216940488093054b405c5f9424d800e01cc2a88111015e027c0c180451916337c2008065153e16d434c85a5054a0242082c4fb03f6140c17d8489000e0114039824d067e0d5c01082d91fba30fc6269057063a0e3c182874f0c6e1acc2d18091012604147fe8bec849b13ec0fd850305f61224003810d0a0e401c236818304d207d40d680650936128482d8cd3049a30aa24dc5510222027c0c1800700e630cc8598c7704920374152c093054911b60fa841f800e40a2126c3d116fd06b627d850305f6122412681ac880301146198c1905c631da1a6c137186630ac1a2c4a118410b8e124907c854b405c600424d991611bc63041ad98c230841248a9282fb0f448154105800e024c04d8bfd202e311206fc6330b1101ce09b813b185e060c62440518d52013631386250579001e03980070ff60144498400780e605f4003804d035a317c10180df020a41d20d6c2070099040e0d68c96809b01cc2a8804d213a001c0818a9f197d040e1028007020632bc65f4103849a1544039804d04fa040c639819d11ed0936003810309a20674026827d0aa201cc47b410382fa001c0819033035b0e2464e4103800e05f41c68c9c809b001c0268a9f19be0e3c1c58caa81bf40d4650404d800e0804026820d0712321a026c38d190d001e0be8073009a001c06f8203049a24c206fc207000f01340398063008a101404885a10d8a16fc2f28645035a037c00390a9048e32e47dc8cbb09420d341a58013002a0d6408081af022606f40e0808317ed001e06f81ad000e10140318045009a02442d086c50c8a167c361859300e6040c65e824708da32ec7fe82e317ed040e08180df800e037c0fe8c8518f60a946408c8906870ccc23f8312854b037c0fe8c7d080a018c02280910b4a1a643358073054a039482142a583fa097483f41ad840a037a081c0732151037e0818007080a018c02280df0122169434c866b00e606b463b8c6b18de0a9463941ad809a01cc082c19d1261040e039800701be040c27d850305f612242028063008a02442d286990cd6041420f8c72820b037c20284fb0a060bec2448073080205f417d8063008a02442cf86c30b121852081c4fb0a060bec2448c6f0802336a06fc40502fa018c1a180df0206127c633410380c6011404885a10d8a17942df804d02fa01cc13e81050206004408981ad037a07040df83070935037e06f840506860134100820d18c22f0c18b8063008a02442d086c50c8a05f403984d5048a0e9c00a900086870d0c026807300c6011404885a10d8a16fc2f2834518ce09f408281030022044c0d681bd038206fc24dcbf120a6313a1a2c5a30d66175c022819d20210d0e026820118fa04cc5e1831d18fd037e00390bc809b001c0be80731932013406f8ca10686325481981ff18f212844978c9f06662c6c02a87f68687080c6318ca10aba140c27d855b0aa20bec2378489171e2b0c1a281a7094206ac64b89af1ffa07ba06fc04d053a13241a1404d800e05f464c807300c60114648813301be328404885a10b4a1b1434c85bf0bca1914335804d192a40cc24d81fd215631e224dcc91194204cc0398c9d054b10742108b950a06) (ReplayFast.packedGroup 6 0x172635d85c88c631aec345462b8d76196a313c6bb0d01168e36585a28c4b1b2c32545ed8d9617b22e5c6cb0b9515de35985768b5b1acc2d6461b8d863fe22b7c6c30add185e36186428c2b189c31246138c4e184a302c6270c0917ce31385f28bc3189c2f045d18c4e17422fbc6790ced17d633c86668be319e432e45e58cf219022e7c6790b9d178e35386948bb71a9c34645d98d4e19322ebc6a70c7d174e35386828b031b542c045c78daa1a3a2dfc6d50d0d16de30d869c8b6b186c32f45b38c3618c22d7c66d0d350ed634c83b48ae71b142b945ab8d8a18aa2abc6d30aad169636885568b471b242ab45a18d9e155a2cfc6cd0aad13e635884f88b031aac27c43b58caa0ed200bc581002d15ee2bd80168aef15dc00b45738ae6005a2b7c56f002d16560248ff48af3145462844098a9a10222bac5231fb515c60208fba85131544144428f8aa20a3a145c55105150a1e2a88286800f001c83944d785ca0c32268c00717c5127e0038be0893b001c5ef449b800e2f6a236c00717b1107e0038bce883b001c5e44401800e2f121a6c58b0d8a16ac063434589821592183c60305f71a9c2f842e386ea10ca170c4c503d50b062fb85e4854f15ac14b8f8c848f13141bb41838a7a0fe2048c1f90117091c045800717ba2f5c0338fe7023e044c80b8183000e2f4c5e4907b178a2f1c023813700620a9c03685950d8a1684048838917c50a9e00381bd03822fbc5e8424783ee07d404581830a0e13ec13480f9048e043a151c00717a9091e0038bdd17a212840fd8be6820705bc7cb408b811607f412382050205091e0d6808b03fa091a082c007059e2f52080c00717c9022e106808b0359023612680072041022e0038bdd011a022c0828007042609345f1838b0266100c0318007054604fc0a18113025210845e3841d014619bc080861b0b8d0a8e3a1907b0122050c2d284210d3219ac20e4247800e2f442b890a8811b001c5ee81050116001c0468bcf0426093415a8049048e001c2b88931213e2f32123c38b049a04cc031907b0122169434c8617054e090c0728246811b022c046807284f7001c5ee408b8402001c5ee8073000e022c5f1424d800e2f4a123c007179e2f242b882491501091600382491791084e0038be6841b001c5e541ad800e2f5a0c7c4cb152904160fa8104821b412c038410580e607ec04681038aea0b02046c0070aa22f5c5ee8be704fa12842b88ac48117100c0038551213a2f5a039cbd1000f01cc10185510206063c0398007011607fc61b408b8116001c61c8c35033a040c7dc8c41067e0234047808700e60434022850309f6041462f848920ae3ffc4619039201a15fc7fe83211889040e03981ff0aa2040c0888019003e022c0398007021a04140d69017201a02240bc821281bb1a642d7408d80e60374101808c81bb0834039408d811a15440c7808d01163ee40398007008a30d46208c39033a037462f838f08de07fc7f5408d80e6080c039808d041b08340fc8578841b02640398007211102360468073000e043408284cd18bd04161038072811b01cc0ff808d00ca019c641408d800e04340458073020607fc10381ad18be0114048859f0d86162410684a1011a31b2081c07303fe081c20f408b83f201ce003855100e630f4088802109a2001c039810d0116319c0fe8c7d09420814123408b800e01cc840808b027232fa045c10500e632440039081187a154408880af182203a42bc905d0b121b0c2cf8067008a02441c48cbe80e70414003808b020607f410280731f72001c2a8846d0aa209140c78007008a30e460d901b189a02641c780910b461acc31b835705b230fc18e830307a23122122c35700420382081c00700e604140458fb9067e001c2a88103206631046358099030604440ce80af0b6d040e082808b0aa2040c0c7c11102fb00841ab410381ba0cfc0038045189a30e461a9057071e02640ce8c3f063a2ef42bf800d031903767dc8007008a08041ab80211fba30fc61c8c41186a30dc017831d0132067402d85890d86174c808408b800e0434081808b03fa107c0c1834d0206022c0fe841f0aa204440578021020a15e40c180dd008a05f46648c2b182a320c01580e900ca063c0488a9f19a5063e022859f0d861624122417d8206022c0fe841f0aa204440578021020a15e40c180dd008a019c0be818f012105f6003810d03fa09ec022859f0d8616240be84a11902302c01580e9048b016418b830c82fb167c3618589008a3064667802b01d2016418b8ce308fe0c42045c00700e6041408180dd02fa154408880af0af2060c04586152065022e081810502fa060c28384fb04d20914045818f87120e2c66f408b97de06f40338551022202bc04f8fe7022615e40c180450122167c2d186c30d66164c2c485b3080209340c785e3183e302403680e917e2015c0eb808a831f019c02280910b461acc2eb859f0d86164c0de8007021a06747f884cb194632940c78341000a05241248071183a075c5f5424d808a308c60682e318c5091624f824c82fb001c626841f1872310c61a8067071601cc0ce8099000e043402280910b3e1b0c2c485f502fa306c12484cb060105f60ce8099000e1544070801f015a06ec60281bd20ba086407784d9056a311c8368c4481bb040c0828007021a03740fe841f0306)) (q (ReplayFast.packedGroup 6 0xa54085432d8bca0cb273bc6050481386670c8d4b06523c2a70cc3231c3139a628c852c9c9714bc7d5823c9c8f15ac16585649c330c6c6a44e179e7a0ca47af4e11863a0c8c7a64e05829e192a6d5cc2f08b1369e1908f429adf0c7c18d8d5e99e335b418d8d6499bf00d40e0810c99b735bc1b18cf099b331148324cd789d608f266ac6b70bfe30a2669c52d19a3160435a400b8c7240fc7d790450016036a667c6030502068a666c43b095e115a650cca11a6917962f286be9993126424b844508c5331e2ff8240998b0c747874cc3898a01ec1be4cc18d6e32fe2ff823a989331242994cbd9976352a06fc015000a037a2d5c2ff1ad9162e17b85ab0b15319e25e8c6699770c841938f0a98e714941358c728cef088433b4cb9842a0af265bc3cd1c3132d673b819f1d6d32ce335823a996306640cd8d42995f30bc11d4cab85b60bd2654c19d01de37ca653cd0b01d633ea652c58b0b560bd2651cd531c8203a470246d58aa21b52650c1991a89327e2ff823c8b8b17141ea4c9d833a066c740467189861192323c19d1dc1171632b86708aff15fc0c645c38a1214340b1459b845a0a4c14440ff85b60c6c18140118c5a191a001c27d0382170c07f80030022166a2e1c5c50b8617a42cc8645000a01b264cc2950ac9325e16182cb050d3256176850e992701042314c918b42178c2514bcb81c209a22dec2911795046e2de811a8d9b15443664c838976320a645c56b1f61322629284950a7d321e1fa83bc990b10ec22a4c8385e61152640cc810ba6115c27484f50a5e3eac11f4c818c061af411f8c7f89d614ba63ec6a109c931a62228c6898f7132c22084a298f3082426f46018a2a180263bcd2f1d7e0c747604c758a4631ce2b4854098e3167c637cfc704751a6634c805a98db3b6c6e881c11dcd31ae1f9854298d3123422e4c6782da1162631c39909b931866308dab06b6369a630c35f06c6392a62bcbdb084d31560b8857898a30d047c04c4f8412072a624c6b70bfe4192623c23d188b1814360852c987f12ac2b24c3d8986159261cc4ad184530ce22b8c2f8ba6180a615c221018608f2614c221047918063008578984f1adc2ff8578984b146c611c51120c130861a084a2983f10ec22b4c1d8682101a128c52104a1306e1a084a8983316842c184dc8d4b1a942d04c178b42174c22a4c158da21292609c54f0b45304625b85a482c318140b04c0f84461982606c5830b41302e288852d0d6e301633f85a309da115a0b0c6c10a5d057e0af81610a1d300e2b085590466143c0b08fb29803198c33984268b4f01942d34bff8132026c7424bfd859e08725fccf11064e3c925fbc4b517912fd67ca852e97e708447d14bf18d9212925f6c4df17d7160c35e4be79b3203b46c04be58ace2f8e136854297c3100c1a3459b8382166a5efc32b064e39322cdc06d0b362baa5eec131015203fa5edc5f70b492f6601c80c6869b0ca41a642a9808e0aa25ebc44b17ab149c28742c184320b045754bd388c61304261808497a3052c0df81ae979f02d40734bcd9f8e187a5e5c2ab045a0a1a5e4c43908ad2f1e2df867c978b15a42b24bc38a1211725e0c2e5061d2efe28a85a0977b16842c184e4971f0884302823a963712bc3654acd896e167a562c5050785129e25986c70b8e129a561c56b08692a7e2e385ea93bf19cc21249af8d7e14b24bdc39b096e0db247bc0cd078520ee224844700491d0e84382b88e7308440e546d585261592369c3f107791b462f185a08d9f155c273852c8d9b0a442b2428384460a0a365c06700ca1b0a364c6b90d251b16618852c8d8710ec254463b809218ec81f8ffb208a00340c646bb803205e2359c04102fd1ac635981310d611ace3598e11027239a2359c137026604ec70b46b1826a04cc72340df860a037c02d46ab8d563bd41948eea8d570c741918eee8d4f02d4084469d898a0dea038c097006a0d9c038443188621592133c33704cd1a6e34d8383071a3d4a34dcf6507023d52227c44f0a1d0ba617482e70a1d1a66801818c859b0b5416685648d2b007c06742c985921592347c029064e0d9c02c868da11e01ba345c40d0b3d1a1e13e813301fd1a0e16d83028d030384010830c8cf30d9c0374677847617fc30e82b683cb079c0f285648cdf16ac17c466d9f7e05e206ec0dd0af519ae2c085fc8ccf0b6c18241ed8866050a0f4c1ed0ac607a232fc4b50b450d361a680588cbb155c30a82b88cb716942fb84248067025401981c50c99099e29e849684bf097c28082668cab40f4182464d80c2409a086c0610219192e0248ca486030124180457f809615fa322c0652109092e04d824a8c87012c83c464180823ed231fc5511f790f3e03083ce8c6f01040bc405b808a016a02bc04500ad0176022805c80b3011402c405f808a017a253c54b094d12a62a584a8894b152c25244a38a96128a203c54d080d03fe03180fe831701240c5407180c201c20d7c065035d0c16025830480db0184036434980ce0d22181c04b06050c260258308832301240c8418d8092063206dc04701b5036602380d8868f019c1a3434b80ce0d2a037c06100dd08fe28a823e847b145411e42418a2a090211dc515047506c603281b08a5f1444297440b8a9a102a141c54f050514ce288853288b3144c22c44558a26115222bc51308ad) (ReplayFast.packedGroup 6 0x448e2d191218c3a0af22e6c5cd02392e1e25c89c8820f0a241438107170d447e286863ea23b1304231511b8ad21b32859c5bd055642ca88cc4150826220288bc4b91395444e20c8b80933712dc25c899aa21f2ea45ca910f139612e42a68515067e444a332c62b0cc9445628d8a94a22716942fa8f81170144461ee8b80a21f10345ca510d8a32425a884c2eb05da0f0c1de80bd07b24424255901ba036139c2788c46a213118c0b29106997f3e5c35b84f5197d2e6e4dc8b9b02e212e463d80bd2211442e2758caea2130f141ec8b6d209a146427a8f96a20f40c42995105939612f45d945cd8a2a17342e88fc70aae13c411e4119882a0462881c3af080d43b60b890eca20305c40b788be970f07f45e54a2582e205bc4624897912e2e1c20888a0912f103420a8896941b28342078a24a1ff07f414350fd9456103451950fb80ee0df287cc37d024a0f0a421d0f91086104451250f9881a1054420501b8a22406a87bd0f7081a104c5a250f7969e103c5c44ae79d8a06746a74adba1ee2b6c2078ae6a1ef10342098ad8917b05c445e50f58a322d9a410c40d104143ce28b851916fd43c62ff84a6a1df14443624cd78a22167c7e383bd07860f6405e8cd7212d43b62cf8fc70d9608fa875cf950a5943a60b688d0a1cf26f40b58936913b104c44e501ba12e167c275901aa1cb05ac49950e382da235a870cc330481437e11682b1050d437620b8822a1b343645a790db882e228a86cc413082a220a86bcb9f08262d5286ad0d5141a105c42150d58826105441e50d380820f0a5c7c515171d43467e390ae97eb12bc5fa8c84a19f082415e467782de19da45ac17102de22d2843d0870a593eb67d68c84a19718148654cd38442334a866c16d1f2d432e275823aa193069c0f84c718a2a31c2863c22d0b7a0aac292826b03fa0982862c16f118d430617f83e1218214b2861c5bf0d69430635e85db08e142fe21c85171f2d42f6110851f0b01256625784b312b142ee6178240a173185484a50b782e233066608f869933154464c50b383fa400a858c171215f088411d4c9585d6325273bce770aad26662578998a15b12cc2588950971f2e3c2ab50ab8c0a08fa854c291045a0aac1444b5196a212f425d899a96a3270425f8b50933312cc2588998a1471464447509d82de2f2284dc06903e5425e28a86c4a12715441168bd6a123152c21d84af211b3eb422b4cc184423302648c54b087612bc6485089877a0edc1ab47cf87c21f3a843c6b70cc63e02526d065047a088452650858a720cdc1fc5081819600927d5cfab0a6541fe28c907d8a3629ea298c7a30a62277258fd07d163e0fb43fe507d87ce0fac3e7507b852e2f1283cc3d9077941de28885131471407e14f901ea0eb332423250738a3232027d3cfa70579277e33189de850703e41415059896a4002821ca33147a281c25684cb186a416482150719faa28f2834c0bd0479418e110823ea0c3159c2b2505da12614b282dc51916f11b0e25786c2a0b3171c34f505785da0d5a607c54f0a2a303a7edc5171fb630d282ac0b50215414e2fb842aa09b3304299504b8b46167c35b8fc719ae14ba823c48b088a40e275bc48b1d6d410e1ce84dca07b10ec62650398a46120a81acfc7048140ce2fe823a9f9f034c7e75031998e1ada817cbcd057940ae21d810297f32fe46a85029895e2bba813c01d02fd19d633a85328d5f0a0c3578578a04b0bfc23850238a5a408628c8a2299ab33547c3501f8e863e1a80ec17708c5406e7e3823ca02b05941205011896a2ec2800cc310a653fae28d89dc93c7153c2a589e29c2f3e1c4ee4e118a9628fa640c3dd0d89193604a864c98f712d46404c4d896a4002621ce111c2d19e604b86788d1f025c3474c4182b63faa1a3c37f068d30de05a80e0986b12b463d43cf81260f3a378c06300ce310c7dc8c4100ca30dc0fe8c350402313428184fb0de114c628885308e5f1034209872e81bf11bc06f500b80c6019414150078abe0db2378c46f09121d3a368c39b08491b2e05e83c283971c5c0e587528bb305c40e644a7817a09021b6c3f10869072e25586f103960db4365870d09861d321b6c4ab0a96145436841cb8a9614540338065094e019c03080651f22072c26c85a10bb20db2378c6f109821cca378c74d0956401c37884c50e621b2c21d86930c4e400437b5007895601940308171039a17bc7e385f30a2a08ec27885568de312ac38586cb08761a4c31390010de1400e1168260a00305bc22b4fff877a13fc2a14ff9877a13fc29f4ff582da12f40d18bc90cfe17727f9c01f003205fa7f5c257032d3fa60a981969fb71b24296457f89ca2fac29940df81be15fa0c8c14f03213b6e7918f3509423b6a7e9c4ad096e12d45a84fbd965a132c5974f5f8a4e11142414cb588223f4a422c44d00490d1e16e835b068d20d665a819d1ebd20ae7de8845105605bc41a484582d605b44224fbd902620940b888149f770504645813e9f6b11bc0c64e4d863a39325edcbdb08553ec621685648b4f2bac2f485a69f4f17dc3114fa5817a0f127d1c4ff0a1a09a27ccc13907a2036a4d7c211057904ae09585648be314641e985f1135d3d7e0cd8e829eab11747a9c50907853d0e2998beb09b9060e21781829d6f111422e42d18d7a14ca164c2d105913a160d5827e8bcb)))) (q (q (q (ReplayFast.packedGroup 6 0x19963328f809fbf0cfc7ef5165841e137a8b1c20f0afd1a9610886a4a2c315342a58b42a2bf0ebc20c83d4a2bb05ac498425983fa0964143515b868230d28acc21109bd1a7e2df869ea2af132c5d249058422083c48251558a962eea8a9c2210cc145160a585770bce2baa893c44508c142b6856914512b52f562228bd48d9f152c89346c58d9e181411d84f109d61b125f8cbf10a5d45462888517088233447ea514f8982007403b8ff8a29b082c15b50c18882132c860514ba2820a1a8a4c1b902c5277e20689dea28f146c28b8a92a127038412f505787360e744fc504387ba27ea601ca2907ba285a4efc4090832277a508c441099612922d2c3f907790fee60183fb146628441ec83bd0a12410c24885a50abe1172821d0430f260f7c4fd504387d20f6c3cb4f77877a157c5e14a1187f6300c519912914220fd42488f7694230fec6019057146644a41d1904314223dc41ce9092a25328ac88bc419144528465088a27143e0e6c20c8f70a087122c51f8a2b142a0d048215093a28627e44fd911713f9415e2608c81212644a47e29149190e0eaa601c3fb1806266c520879b20ae28ca3cdd0710f360f9450c507187d60f743cb5057a28638447bec5112001300e14a84c120e2300c22e850b088e451a601cc810ada41c48a483bd07f243e406684c1066e0ddc1be8f7d20ae04942948463180605e28a4c4c1052a14341db91478c7e04947fc507189820fec14a83c507860fe41ec83ad0a12143487c845d0c7e0cdc07c8377067e290487e90710d6e28ac331840aa28b12fc5085143882610345054e55a2820a225b2c0d31ca91fe63fc83df16c92c468a183e507da2c428a1c7cd07c21f9281ac21120694506119823500491b4620986d0a27f1cbc0e546618a2a198289ec413081a1f6288bc39b068244ea889c54d0a9629fa367c6c10d9d41f6209840d14c93fe61ab837a99af146428d8a708cdb103c3ed462b8d8e3f347c545eb8736104c32d45a587ea12447fc43fb87f60ffe256911687f70fec1ff85eb0cda43dc2d28b4516ce0e6c3fd83df172a152c83e45a58a2a0a542d283d9078a033431583d9077a14241d6854d0d8e3f3466b8b3d17061fbc7c58f8507d203e47df8b170922118266bc41907be3e6c3f0462b97020f7c40745a58a9a14542d085a50bc617dc66b91130c562cf41a08b830ad20e6c61a8b7f091615d41d18f668c5715343638fcd0b3e18ac20c8f81075e10241a080f9215229b41ea87e0a227153428a9113167a2b944d5821107362ef2889c54d0832315a66bcb5b0736444a336c3ff0bd60a54260837b0cda335c206854d1f8a0e4c83ec51517b519b603b8c8109820a543368b969f130f741f38b1687ff3e241ff90f720f944ee20c89df1f0141f689d854b20fa2cf428a90e787362f6a83ec54b22190ffe26085eb06f614ac640856d227a3e242a585150b3e1ae4873852b190215b403b913b07fe41f4877513d80ee130489d840d1ce60ffc2318a8102ca330289dc3dd22730fac3f74f89972a103489385150b3e1ae44078f891701444e8898424970f12b45c3466d9ce644a423181250cd9335e1ec83bd19ae0f124cdc4ad133544de25c896aa26b0fac3f1513187b20f12840c3ad09ee44c21fdcba9137a12cc2a58b890bd6145414a908117562dc41d783fb21ee2d3c2d085570d8e0d042f186051f9a102c61a80f9174a1114245846102ca18fc895c21f04750fee5d489bd0966152c2608c811f8a0dec75b9129072613545d2812509960fea840c5eb210243dc4de8ba90a961454259859f0d722dc4873c5190a5d420629584c119020dec2b6807707fe39cc54484630442146c8734bcb855608b45e54e738a1211242239081078539be0b5823a87f70fec60c43ffa15216f409283c303723e121fdc3fb1ed20ff473743fb87f60ffc7395129878a0f0c29c8bc2a23f0eb41de510f8d461ae42975015817a4052884c30d090d43e62608c689903130464c45eba1f232042f582950aa227344da840d22123df44b7851b136a0cfc29786b70cc63e044d55109939a15b42b284c122120d52640cc8121f30d4c849c2950aa2130482b856508ba14e48444cd7824a447a640d10f0bd6335c259854b0a2a0cfc84985570d8e18147e690f91f022e5c540851b190143e687c835505d60f0c05e8c2914f543e6260905708c605948578a7aa127103487b8b9721f22a0266bccd7056244ba66bcf7d09660a542a585150aa20cfc2b6856509820d541759093225616842f18cd7186a2ee22f5c9bd221e17ac7be82950aa212cc8949135178a13041a951358a2a152c2cf86b917562a24899c51b0a5d44c683483c2a253443c2f582950aa244c48948bc494fb29f42078a66a263443c2f58f7d175643dc54490f98a36130482b822108c6439e0b290669efb0d4c26090a906ae0bac17683bd21f2117419b83aa8bd726f457990e71efa152c28a84b30aae181485785eb15113df614a855122562bcc8738f7ca25f14941168107852a041a81ac61f05793df62f58f7d017a40d419f8693186a43dc5d284c11d6d3df67be8fc7215e2a227bed12d18df14341e145eb845a12cc14a833f225a0ac414381a71efa17ac2e384a909ea31ba896c211052a17bc30f82bb9efa069c143829d057544ae2b685652253130487b51278a9a2e52892c16b215d) (ReplayFast.packedGroup 6 0xef251bca7f04e228da53fc50d077928de14a82351c7e18fc08f8e031aa203a440849b183020adc2b389b10a0208b45f149b183020a16518918083030adc14a8551050a28dc6378180886301dc8368c9483030a540c08289146e41b409083c30aa213fc5a8837887fb0cfc2544181936214340c083c2850b131c2184181936208cc0668181017a0adc1f9822d04e20a1410f9155232e29045cb8661139a05c472d83fd1d2526c615b83f3232e26c251bc2b707e602f45dd82b707e6465c5208a2522f209024d8cbbb139a29040b889b09463047c1e249b1939a26c457e4a2781a638fa365c6cb144d28be82684f505a128a6293848493b7015469449b3899640924d8d12d183d14c6291856707ee3f621fdc2f318cd0ade29883fb056e2e7a335c7fd07ca2da215bc531056e0fec3358bb1136626c42068b8a93670f745ba49b187f614c43358b7507f60adc298866b1762146451b9171220a425a335c53107f619ac2068b8c908b0f74422466b8a620fec33584b3138919ae335854b0a620fec4b3c7a116f121161f587e68f431444839466b87f614c415b8bb48a630adc335821f045a14c43d08a2f174e26e454281710476181436091328f4319ac2869079108a1e8421d854b0a6219ac11685131362259c4d68cd3075e26824d8c17119822a22422c7a10a6243423d0c2b7175614c6335850d20f214c2365ca7f216e26c2298c66b0a621e84365822d043e14341e180bd222a311a365c7a10a6219ac28682b7232e27248aa8b93081a1b2a3d0c531147d19665038c83142914c632c866b045a087c28685310f4226d48ca843b0a9626ac1d7919a8f4310ec257854b0f4210348ce8cb323260f7453745318cd6196421d854b045a087c2898feb0a6225544a9894920e20ebc66845318cd644a41168659056e211429889dc908b3fac601919111a91e8628990ec8cb310ec2a5866b045a087c28982b70f4225b44d489b30a4210641d786ad0cb20f543c547a1856e144c335821f045a152c21d850d0f4205c425783c3017a45e411f47a193b628842908a2908320ebc35686590f4119ae518866b108a0adc5d383fb173518ae2a5840f0c55442e8858456908b4434518866b095e10ec42289a10a32040c45f4845a21a10ec2578a310cd605c48c78b708897112c422510d8cd60adc5d550e387ca200a518d0e30f3628c2866c51b2199438e3358a2f146219ac868c957143214648714a318cd60adc518466ba21a19ac88890d0a32b0fac1ee8782a21b19ac86883eb07ba468c8d0840d0a9a1e0c25783d90a2605c42cf8fc71f4a0902868d0d12346468433583fb081a15348ca89a7220a44328cac513097a4652868d1a3234219ac257840d0a9a469425790d0a34b44344d550d18a264652298ca230f4614c41d790d0a32312bc8c850cd887612bc86651a38cd641c451f91a1225212bc206854d0a26315a168c2d108ad468633583fb220a28ac8cfcb9516ce10ec28c8103126132ce0b8851319660eb40b8851b044208ec30286c120f214b2365c51302e2167c7e386cb048119ae8cf82b7232e468433590a901f210342a691a28cd7467c15b854d0a262e0c5208bbb139a2a5c1d7843b02e2088433551a1856e467c206854d232e468407c82b7081a15348cb91a38a261b1c7e6840917054686289829505122bf432ec29d0cb91e861ea87a0a33f0adc5cb4f95895e3e528cec5190a3629ba89ac3dd2269466e288895f19a625ba8ccc20f0349465e25e84af139146560b886c485a3174c16850e3895e438c7ca4cd38a36334a8c9c1711f2933466688f86a32305b47ca518f8a323e5a82cc51320b1462617d81a703913e562968f95183d43461ea86570d690ade15b90d107f62e7a897c20f00aa069215bd0d1056e2ea2871c17121c543fe11690ff200532ce1108cb2856f0adc863843b0a9643442898b89231226f215bd0d1231e44bc14e8af3137a28cc108843b056e187433f8c4d126d463e4de8b890876152c289918995122dc48c48a32a31b0c641eb518982e208841d7866b8a4219ac857516b922a103c49450fd8c4e2fda862c171218943460a190c707f643443678b79171a2ecc4e28a3b151e0ebc20c840d096614542d1865907aa202245ec16f1179434687e8143218e15a436684ab21a210345ca89b5150210ec0b8822122d5434636785130b46434432c8b9517022a548af880ea2d708ec30185d32311434621d85130ad2168c2d0859f0cb219cc2e9918d21a20ebc20c918f22d61ed28c7c3df07aa10944b7839d02e229845fb8575152543464d590d114f546364da8a8121a305c4868516b844214842e450fd8a26050c8638e11144628fc2578a2b21fa0ebc2d1865922d508d65e780e3046a18fa862d0c512bd300620683df18023e028c5c43b189a1de28c4cc4d1261461e1ef840d0812106460051858b46460e30e89aea3030a5431f517b82de45ea8bfc4cb1479441625691049f5b152c7d6517d82da1dba8bdd0af22f330bc60f51778a9a152c4d85175844245ce0b88caf995e307a028c05109c945c62a6854b17153fd60c38ff48b7717fc2dd512d8c4e44b28b7c4410a3e132c0c38472992b0d5c1bc4b51992a0d5a4ccc99916a145b61748314a123144c848516b94461e8c4ee912907a9430628c90c0a2d308542bf45c58b8a10928b3c21512f9)) (q (ReplayFast.packedGroup 6 0x1404285848297e712e45f9464d80521932674c4c31915339e6748d2119ce06fc6754d218382070c6904d1f882a2f6a674cce91a3e071469b51cd999e08fa8e5c3f5078947260118021046d3d4e7a9911ca38f152c25884170b4545ee257917aa1d743ac64251c58aaa3aea8e1c899082a2e22430c413082e218280ec4c32039470622481752239421626186d500f6330c8399089085a3fe48429022a37f152c25690eea37b0894060823ca37710542d15101914e05bc41441618a360584857495791ae28b40b68956a1cb440487289b6a37313d411d51b7896a32fa8dac371074d46ae25e91aaa36718cc314506d813641b27d6c4af1f591d0e28d8742946f28dc4014f098a4e09a2721cecb1c8609247844bf18882132c5f84c1f8bbe307a8d8c2210a3e061c7378473235f16fc2fe5175899645d461a51ad82da33327d5c0bd1f552f961328be501c13eae83283d91f5546ae0b88cbea353080c24451a7836e0a32042c03d0109469601e80250196021262acfc718a93aee0b78cbe9cf71114696c4c108b9328673d8ca11a5939ee73d819d03363a2a73dce7b033e3aea8d1c045008e012c68851a18046006c14a914aa33b054c359519b8a3210647e0401185ba0d2400882f6a32b00fc0404c1d875e30728c9c4c108c92c4e27f8b1281bf0e3c06f458b805e0b741b1858b2323024c02d518f86360b6c0a7838f0ca9463649e88dd02e22312887c16b02da28e24ebd10f09c925a68c689d702d625a28c6c16f02da252202bc02d00ad036e6d5823e815302a406d51818162033a2fcc5f90431015e0cf80569fcf3f9c106517982c2419248bc02900b1230e48b806b11850b060a581bf05813fc603281bf1fe116762d9859ca217130c22e4609888a1822325c2e50629005600780150c950da61b481ce9c5f0e442694049808e01241294cbf997e13a48854cbf997e14ba669c51519a5302e2898c0b09d2139c8464daf9c5e070c6d7517586b613728a4cf8507790cb6196852ca28710442d150018a22105c800513b88de3c72896c4ad096e2462886c1b5056d332e262821c869b0114665415d82ba065a07fc38d01fd0b1e015834c857f0b1c15f8564a1db1a7c23850d18132016a85bc4c318d142661f58c46a12f153c1118580a12717fc2a782232102160283ccd2f08de352a83bc4c31ea6118a839c07b0d3941c6262901c990b12bc6424ed789863b5a7dac51520ed002e023800a9953066c654465588de19547da506d864e00bc02c502fa05e4192602c51318093f26207859e996b32d47e490648e871d0c29750698446311e0618c469c7f12b425b8b589c07380c6a880e91c7d40d66218d7aa04b2e045d48419172928368a18a0ca047111c22e4003812a000a7c4c527090d3bce1dc81109ddb0d540454ed7889205d422f4e5b84620442637cc6f15f938e620988d09c2f23541a088d0839306ac0e44089849a02242004e0785fe2e0a6e3c40d2275370e2a6854f158d35661db83c29a83350476b8dc703863a1a6a0cd41037e07146e14d419b6a070473e4cd1853e2772044c1ff011207040394679806a19e235dc01f0d7532ce25081ae993b0d5c0454c95878613fc28683b91f0a054c641c0e104c91a1e28484628c33028c3438619213131be568829f152d319e6a08eed063a3bca542ca851c0d2e9e2938ba70a1d28be5178d23193a39d2588cf891621307e0b581a0980705ac2bc4be584ca2f8e05c850e974f08bc5d34b9b937a26d420c89aa945f2e6c5174ba7846200921cbc413072e10aa5d1cec71d22066c6a84b9b833e06646974b939aaa3b9c5c5c19d1d952c4e2868260950b39140748d58946f1fec518c4190fdd28be75a8c9d1a7502c605880b30a1d287e118826092b70e644ad4a03926a061c5d149f58a322cf24f4c519124d256e25b8bbc8fa309dc849479fa1e614ba11ac181020e0f6451882348cb33e5c2758cae846b041c1ec82b7046a06e43658107046a441432c477f965e0f845c04659856e0f640dc86588d971b2c4c683ed0f051b2e1f083e50efd196632c86cb16260fb43f546cb8d960fb43cb91750f511b2e21d854b14ba27ec28d8cb28cb30f841f287d10f4a45d43c94235a20a19645dd82351481196608383d90cb213fc2808a37077d196615b83d917c910c66d5823a820f0adc09e8106846b27348ba8a96830304f415b4107820e14341de8181020e08d429986b70bfe087c8348c6e846b44140838181056e0fc41168e170d6e384414a8235043e10c47f5851308761ab451583af144510c63cf86ca857327a4142c43b190506e61d083c5086a157c094837c820f0a148828181056e0fc408381b914060ae20dcc2b7020e0fc432c8180820f44140c0810703720ae64d88a2e837310ec86282d0820f28dc0c081b920461b0430a83c309fe041c14e82b913ed06e60c08feb0a5a1ae40dc89f5206a256a0dcc181146e44141e183b7086214247f5852d0d6e19fc60f8165052a3e1450f81b9050d287e1019148940710ec29982d10d6e05c433f8a028cb3408c35b867f147e10ec32c4a039326320c4cf49d9942a103c51549b182e2272a3cfc52b04e2276450f8a030f3e27d44ad8feb0a5a0ebc06982110d6a38e42bf865723190ff60d383fc830326c40c08a31946208b48c04a37852a047c31f49b1830226c451b4a7f876e) (ReplayFast.packedGroup 6 0xdf20a5ce3d1c0203a46a7413b845a396a07ece0301fa37a40778d0c81fb03b40758cfc81cf35841938d6881bf13141d340d98442311a04ec4ad1421023e26584dc80bf130c231405b898a0ada02bc50b09fa098200ac3830276186a008c0111db2070c7454011838a070473f400d81b2401402b4001802a017c6cb808f001a364c008805b1b0e33940ce91ed1b2200bc193834d0002019c328405f80be037c0068d93029602746ca8d9f01be039c8fa81ff1b12128402d8d87029e023c0088ce5033a434482785d520a211a40d88279074e0d641a580fd0611039e04e8d9500ce023c008805b1b0e33940ce91ed02a21a6407391f882a300346c980df0297119c18940e7811e004402d8d8719ca06748f690d117820c0206fc00d23be364a04ec00d1b26477c26b408f9b36004402d8d8723da33940ce863b011e037c6c78391040e367a047d1e91b3e00346c98d91011e365c198914d0625023e672802f011e00346c9801100b6361c0ce837f064e38146ca858902a2192a006c00d002b43440708d810272366a006d0d101c200346cb801500be367a00ac01100b6361c6c091ed071e00541e88d9a801b004402d8d8719ca00346cf809d0402362204ec05b1b0e3394008800d1b3e360c02d8d87029e01941c08ce5002206748f6804521a24764822902d1782062a02dc011040a367c8ea82031b1e07f46c482051b3e00448f68ce501ce0c5c02d8d85029636746c68333066e364c6cc8d91231e02720a5c31703fa362403282031b1e08146cf91ed19ca36741998d931b220e3c01791d90699016e0328045005a067c0df814b00b616242c7825b0bf62f4457582190542133430d40e79b3a039c1a18d9281cf33946c8831d01ce07f46c480110412060c7f491e31b09060e6728d91063a00bc07382051b3e0e3c0fe8d8900ca080c6c780110322067c6c28d8d030602720c8d1ed19ca476c1a640e7840a367c0fe8d8900ca080c6c780111b220b6c233838f23da339402290d11b220c74182903f01c2411409b8d808023362c70581db1b2e362c008838503f6367a008cd8b002216546c481db1b2e47c4672804503da0194822902d0322090c86881f901ce363a0f6cbe71b15076e6c58d9d03da07dc6c382c903ea36240a783330756017c6cf85870022087466581bd03b617548288cb31b4d076e10e8ce517d247840c88d850486076c6c6906104dd0b266ce81ed00be367c0fa8d890b0e0d6400882c906de36546c8838b09420b741a486490b5e134a0f6d1d71c16364c6728d91063a364c3218d9105b6017c6cf86550c8633945f4819b043a07b46c24655871e19540a781f51b11382e0fb8d8697cf07e48fa46439b26365c1c08ce523e2011486881f71b0e07d46c481fb03f2367c6c791f523ba40b43218bc18486039e12480e685932fa41648d8c873f0c84702401183ee361c2338d9d23ae07ec6cf846f1b260e7c5e080111b2e161c34e821c802307d46ce81fb1b3e07dc6c3846f1b26119c1cf8bc11b2a33946c48d9109420e4c1c5802f064e382c008845109290e7e18b8d9d23ae07ec6cf83331b2207d46c484670c96365c1cf84210285199e26589448b2b07d46c5425d87020c643334151833a47b40228467000247ec30d40df9b0204dc0a8409d871e36648f683230b2a3624032825d1b0e027406f425d9b320c8c1018fe91b1e09746c08be7079a04dc0094595a3da404c0fe8594a0270c8c06f91f280bf07ec6c5805f1b39165604e8d8680bf339402f819d2025017e8f38d9923da080402f8d890b121654809c2051b0d017e67290d107b2404c02f80e117cd404e1948d908b2b434480985950486038c6c082491b07081c6c7463ba1a20382184c1111b050056237809d0c76005418451fb870a45346cf51f99b1e07fc6c450d187720f0a002c19d21a200140c546519b2a119c325439f870a0e4c6ca8e0b073e128416e8650a3ef0ccc18651f59b1e476609b8d8102664762868c19d21a10e7e8f883931b2a382c1bf839ea31f47d46c3918f013a362a8fac02f05b60e3c18d8467060a18f42c883d903ee362c04c805917ce0974072518f99ca2fa46c3918f033636346c28bfd059e07b60ef81db03d9463e6c381f51b12463c6c851f383fa361a005c00b060547c604d8ce48b6b0c6434143ef8b7216d41f751ef86620c4a8f6c09919c947ae17383c2a3d30e3c1c2838b1b26365c6ca833109ad479e19b90b4a3cb026c1a651e383d206fc0cf88b697c702dc5f151e18296066c0c651df866636728eec0652089476e09b8d8d04ba36028eccc371b05039e0738d80a3af0b3c6c651d589b2365a702c09b00b51a660328e04813b0674672400d813a067419080de800300040068698a29b11e46ce4da789ae36520a8cd8117ce05425e6d14d179a39ba6b0d1d51b4e35828eac319063a35ca6d2ca8f15ee0a7c5654c3b8f6a30ec3e34d099f0e2a3a67cccf901d634226d0cda1038606fc6d24da19b42070470e4e0ba3aa382c1b18d96a3ab0d9c1ad8d94a3a70d6c00846518ca211a41a440138552002c00983029d2b3a54765819b1aa92b9655f8a7b053e2b927d3c8cd116a241a213cfa7084d18ae258862aa1cf104c8734fcb873610aa13fcf871f9609fa8e8c0c32035473e1f883c49a6f14ac13b4d2187e20efa648c513192133ae2628fa08907))) (q (q (ReplayFast.packedGroup 6 0x24611682ab056e42a42de905503d902260488088a277104c51951399f0a2e9a89ac34d16a93e460f58f9103dd25664ac8a3ea2630fb458b50e3a1c644e45b850e387ba438a659c4bf1965448e25b8fc8a1cf30dc1344b01896e439a435cb0110d621ba872c2731e5943865988aa59652281c25a8ebb121d2a6655284131541134e86e8a5121ba134c54c50dd95520a7c530415f82be06ea70fc513182d102e20a8c228237046c2054d0d87be3002581c0bd22612c062088417160121ae207886a90b3216420a8aa490e321c420b8415160521c6438841310d52c1625b84b5160933be0b5816d1401336e1118d66940b13646ab435f86be336c1ad836719dd233e7188e1f033e3432088c111025d22de45b88ce8853106421449fb940a1e4c1f289fa9b0f361c661507ba15e059483d50d1a102334a867c3e515fd22de0b888b6a17710348cd507ba19e410258ccb21081a2c62676c29b19d938ae284850d1c551a263488688a067339411a4f4f89ae12227a0c4c520f539ae0b78439044242f48194ced898a01ec0f84c63896a308a58acf4f1e82100c73547d38a962cba22fc49708bd0e563e98b1481330e548f2400d81320032514c19314512fae2968beb18c52f8e5f180e086bf0d7c67649b3888226ca130c3e504c142ae05e8e4a9bf33c64763846f1e5d37ce2568f7c984312c46104cfb817a473a0cdcdf919f6066c6f94e279a0e06646824ce78336389a2d7cce71a8203b42d742a189960a82709c06700c6384a828c4c31f41412e28b904aa09f19fc2ff91b91899412e25684cb17d93f262a68fc89bd308846f45041853601ec26281f2a07f0a6c2619060a05f0f4471a502d8a964542047c4ad011d2f2e0cf8d328d4f1a9c05a8bcb179d120e2858501090e08142415029873a0e6c55050139d0214f47434f5589823d527bbc49107ea3ddc29f436589960d9426e500589fe321a631c4b718c5255e0cb844902a6117a0edd0e512ad004e8948a32801f080c045400b8026003c005413b8276076c0884fcb85260a1a6e0c06500c2019c6e04ef79f0a0f0a729c3cd07963bda6d4c04b071e4102630c55b03fa07ba2ddcc610b7636a41b38e529f5b13140a8490b9dc20f3471848c5918a084448544f98a2a05bc85584f897e3145c5f84f91807e05fa7abc41321b90a3e2a78ad0835f053c0d741db83b60a3a79cc3cb0151128e20c8b1686cb0d941ad84a2984f309c2964f3785220a1a364cfd50d920272781d0c51db3237c0b6816f12bd39fe79a913b1d9539a61598f029cb7087477147d396222c941ef87d28bbf177c0d24b1596221fb458a83e916dd395603d84c51ff12ec68cb89c309662ec2724c1650af138ae2ca84889c370ee40674e0b877a142488e4c138a2612d46094e038a263eb26f5c56306f919de10a86769bd3146c7254dcb8a22412a64fc2bd20ba18742758c9e9b8b111402f4cff99fe03b46f54db9895a28fa6d3c4af1d752abe25a84b7155d368e25a86989b430ccc22e4d9f82de10c2160c099058104c609981311c89334666889e6955b2ab420a885a9b3b251c10a8afc821b088c0b78cae812b02540864af1a0522bc26cdc079019d366625a87dc9b2f146c5364d958a422a5a150c4b922b108c611882a0839312cc0e44c1d881e307211ac4510469041e228810683730fc40dc40038266000a1d2c331074916d61c085b48113403404449178126245a014c029232103fe1e480fe9b2704a41a44d91823e0d2a6b7c4fb0a0613542438fb9040e022a657c4af195d1b1628a86c48c3304cc30c4d67896645ca2ecc4bd0bb1358625c91628ff344d43fc497b882625ea6adc2911ca902a609880a881cf039c6b083231add039e0738d5b06520c946b34d5b9e6e0cac6ad40e781ce3ce265eccbd1e2d363e27e850b0a060d0a6c6c0cd0196112a33ac3eb0cea3f5a6c5c4251fbe101a6c4c4131f95361e104839309c9094614f82509b0b0adc2628c989b070854891426181a60982164c4b7059136060c9816284a3089c1284d5f87e602b607080ad01720efa5f6cbed0a5d3576222911c99fb103c6114ce5898a1b52513c3e5144d039e0738f56985f122c6394be788ae30bc5f34ccb9772132c5dd4cb380d6105c7c881ce874b10bc1d245af8b5e36846d142e9a3920ba2600c0d301e12fa60fe8203050d2f9e111823e979342ec5e44be1a1762fda5e8c16f21763132416c41510590996131820304c92f0610a804c959b0fcc7db4a118bba068a34cc16f0ca1167601a82f50b3a01ba328c5150b42155c2e986050ca1195625e81710cfe17fc328d1b908ad190e0b788ba8bf70f7473445e5866e0e8a27cc4390a3a13e2218c22308610d7e6af835f1ab916ee6308e488b5f01a46d08e1b038a38aa2cac2e90619163e2b586cc89a70a7c56b42c184fa0b02163c0a3058d0e261c48be0899b010401f812e88d3167c2768454872308041038286871711742238ff8869b12ec2588bb2869702bc0854349807a01fa078c0c301e216ec614434385d20c42184c16f21c10c0641d846085930e6c26e42a1a15216f415580b503fa09a2137c0c3205d098629980f10b0a1afa12dc4171599086602a8d5483db07f478441db8bca0a1a0d8c021003a033a0c8c9bb073626720c5c419180100460088dcb1b7206fc6e241838abe158c16b41518742) (ReplayFast.packedGroup 6 0xd920a6c6f7029a24421b2c91f0df2424a1aec6b70bfe0a16857816504c330a405e90768293421415b410385423f6c047835d117103d605280f513ee146c29686b50d6e17fc35e85db020612b430385830442449461490af017a05948e78f5320ee25f44c0897f01a60e64129819909c9040e28d86f5119a30a405e91cf11fe240c2d48d9481eb029428d852d0d6e17fc8df89f7185242bc05e81651ea62b6a052c0f5014a052440486fb0a3614b436086150d6e17fc65c88251856236207ac0f50a3614b435b867f190a152c2ff8d8b0f4503d60a480a50a3614b435b867f190a152c25785ff0206362c66686c10c2a32e428d852d0d72144440a88d30b3e104407a41038a3614b435b85ff0a5609d43e183651035029608180a50a3614b43608615197224fa052c4af0ede3aec28d852d0d6e19fc0a485ff0a5609d405282851e42235c3ca40a58292146c29686b7020612bc3b78ebb0d22182c0dc8261154a041c05289e0850b1dbc28d852d0a5609d40a486b70cfe12bc75d8845154a0a1450a48458a3614b435b85ff108a425a46bc28515491dbe28d852d0d6e19fc64285ff0a96362c46f41038292040c37dc7c5120e14ac13a8ae106cb211457441038a3614b435b867f020624043b941038292146c29686b70cfe33340b2843b095e1a442ff852b04ea42ec064836502de040c42289ec86cb146c29686b70cfe10ec2a588cd2372334c0c4c3ad0da505260a2852b04ea05241b2818909320fe479643658a3614b436086151972146c29686b70bfe152c3bb91db0edd06260c481490a3614b415ccbc10d81062628d8149062e46fc0c491dd06ca041c15c41898a3614b428886fb124623640c4909286cb146c29686b70d2209848ee88d68293146c29686b70cfe05241b2890095d32a9424c821892031f1481e879086cb052428d852d0d6e19fc1b285ff21761ad432b8d8715c2457c574436595de40f44f741498a3614b435b867f0bfe42ec35e85830d221ad43b986f5120e2334256843b199a3214130817312020d940a4481b8ee62334615881aa03f3d4c88e89eb819a032c41d42b9a03e232a07ac51b0a5a1b0430a82bd0a3614b435f858501a603d40cf88d4820710ec25791b902060ae44f551b992020a1447f50bba176241c4c1912513e142ee66688b5916a3e9c0b6894c9b0f146c29686b70d221ae413090ba829310ec303851b0a9614441108cd3020601240a4890298f3361c8204a5794ae3f5425684cb0d921af40d3858318f207aa86ac8ab1856203a868c411081e220a85ec39d132d3e561ce808e9f0f132c1644c35a1aa168a575cc3506ba023a2f3c31d1aa909862578f95087609460b280c88313034c7c386b50c0e094435f85850d7a160c2ed851b08820a8451484cb011e11cc0c48aeb0bce098407a858d0056381285dc4af0a9614448ee91b90b3d3c861f886d3239e0edc05e835518523c843ca83410f31425e1f886d3239e0edc05e835518523c845048341142d219e25991ba8f871f0c4f68c2b10cd03ce50d888918561f9a052c52d0d6e19fc2888107190a477405280f29b2b14446ca8cc0a1271adc2ff86b5215e053461447c19982335406c8165017a3d4c3e04e8588221e626cac14d19a921f6258882e90f721f443d4d8b9982114c86842e786220b9c1de4c618a2a471a60ac515212d2fc628c8d9495170f7485d4a29895a2fc24d9c44d145125de2ae8c60888f111c696496b881a362a4a5c51521251e3e2a58c1488d3144c234438b89820e2a06cc51b01b10b1e07782c68c03145485e45d58a9e18022d4c51d1365115629986b50c0e46ac22a898487fb1dec742878e835712d42568a8a829b00dc30382210092152c2ea40c999da0ff483940a5817a152c35a86570d6e1a4433f8113087632146668b1b05de00ec1e183ad0b02053405280c90b5215bc023804b07ae1c42079c53301e61e3c0d5877a81e71afc2c286b50c0e1af42c1825101a6252c07983271f0511563c4810712d6269c128897685df0bbc21e8454a3bf103c5ca4d678442359a8eec5330d6e17fc2a591db88764342505c4111415476627f8e2aa3af135c1bb4a4f949e22028e1c8a708222e3288cc86308222b1a71cd1c3081a10444514cd79b863df25a5c411184522462068415112105261d98148968710446124a4f8822105c5a14a278a32146c66b83eb0f51227e88c889f082e2d2a422c3f12392289a335c54f0a96293a2eac0bf0291110e422866a87632d540c6c417114d052630380d304a605240c685d50ae6110c1d8858091af38e446b51d58abe15840f541dd83ba02028e4c0e321060ee41df4bc389822f0a43ec40d10f9452e28c851b14e5366e26283bd078a0edc1dc8d9b1ff13d5e02083c496430a4c0108019036a452a4f0ca3f13da27844a98e8513a9299e4cf84131379214e4298415082e299a40ecf57122a105440e4853909a104c429489fa232227a44ec41711392c1e5908413160d299613982a29323105c2088a6484ff12b425c8990835706ac13f51b993de104c4f5519b8a9e152c4bb51978196033418051918ad63e728c7c4610a120ef2285cd2d1eaa099627e850b214209928b9c54b1289271e28b89c69683104420b8b408113022404551598c960de25e1cbc30779454620c8ba48b87170c77b514d882e47420f6c8bd11a9)) (q (ReplayFast.packedGroup 6 0x1adc35c867f08d117067a991c10af705dc77b42518876094466644b389663df22bbc417081e21a2269c34107f911562098c2287fb2c6c8a286c2876b2e14208889a86bb14ac24b42f5907a103c42042df875e180214fc1a70d910a16325833881e70a4c07942618a9610ec119d11f0b0106ae2a5886681fb12b42d140f3846606dc06ec34b1f65029666491928093029402480dd0f660f9453b40dd8092203c05280490a360f6429591c90a5e1adc2ff83d904e228fc61480bd01f9012602480dd0a961ea428c87ab095a03cc5a5875a81e7012405280dd0f520f843d283dd0f5a12b43d585190a9606e467e87a681bb0374052804907d60fb41f2854b109e297453891cf017a29bc20884ad1b96275206ec0a507b201241f283ed07d629c42a58a5d13aa06e41e28a63017a12c4537840f1b95029e7d28dca8093029c05280dd009203ca0b4c4b309621e02079c51b0a5e1adc2ff854b07b203cc2a587570f0a10440c4404980920374053851b014a14441ae852f0d6e1ae42ff816907b23f84259826102c20594705851103560f843eb8fc90fc506ae3e48fc90f9505a68e781b9017a30a43cc90ad1f921e52024c0a5014e0374024851b0a5e1adc2ff854b07b205a4079c4b3184a0f1405e8c291d0a1d62024c0f301ba029c052835d035606e402487cf0fcd012628d852f0d6e182c024823507f906ae28d852f0d7214444cc81ab0fba3f243f941ab8a3614bc35c851100921e547e4879882d31dec024878681e70374053877d0f8a43343b940dd814a029c1f283ed01ba146c29786c10c2a03cc4d7898c81e7029405383e507d603740d580f30a3614bc36086150d6e17fc8e780bd185226bc4a940f38a36152c4d08ab909660adc611888708222d7a06ec0a507d60fb41f28adf0a362b4c8e780bd0a5e1adc2ff8c2913d9029e06e80a501e60a12024c51b0a5e1adc2ff8c2902c200dc35a860704420124348854b0a2212bc21d8b1b17ea05a40538c250d5a46f4630841105be15ec00b83b50b660f8417a42858a360f64288852f0d6e089c3ac91c71b361e52130c79307c21e5a115c7d707c21f22114c76507c21d820c4c4ad184903ce0c480a507da0f9406e851b07b214ac29786b70d7a17fc2ed80f3045227ec615886c8453473c85b80bd1852234c8b78a1c81e7146c29786b70bfe152c07984af078a02f4614883f1686285a0c4c35d0149037605281890451029e01b852f0d6e1a442a5851108762c6c5fa81690d5a029c16f80dd17b108a628d852f0d6e17fc1ec82610f45089e28d852f0d6e17fc1ec826083570a7c3a14189814a0fb428d81ab0a5e1adc2ff86b907b206241428229044e134c3a14229850a0f64842822707da0f942888b0f22462bfa113d1cf0da60334284914902ea017a0c4c0a507da0f94295827102260f641ae90e10372146c22a82291436089c0c442299fa6146c29786b70cc6472422a8a1b14121c44389843b03122fd47cb84f7045608a401d82f10da615dc1db8a170b820d541a08f8b17ba38ea22ac51b0a5e1ae4288822103122cdc8918b6086bb146c29786b70bfe0a161ec879b04c33e9461441ab8f8e098405283eb07da0f9428d81ab0a5e1af42ed8ad3216e45bc57141ab8a3606ac28d89ef15de2bc48154261814a0f9448141ab954a06ac11089ec83572b840c4c52f0d6e152c288843b03121ab2052c0a5152a06ac052851b0a5a1adc2ff90d5147d06ae28d852d0d6e17fc0d580a5147e42bc0b2835d185202f47a982610d82185435c8511133632e4142435d84c2146c29686b70bfe029451f8455127644944e04261814a28fc28d852d0d6e17fc857816504c2146c29686b70bfe02941ae80f517650d760d5851b0a5a1adc2ff86c10c2a41ec0528fd30d721444142c9191f9224ba0d5c51b0a5a1adc2ff80a5121206ac4c29125147d06ae052851b0a5a1adc2ff81ab050a28fa0d5c9090a3614b435b85ff15ea28fc07ac16f215d029605287b5014a03d429986c10c2a32e447940f5835603d4052884b11c625844e780c302d6441a0d5c0f5014a06ac479896f0a6642e436041ab91c6273c4b0816b0a66441c35b86bd017a17fc1408c0314860adc8e7912f14a103d607a81ab014a12b429986c10c2a1bdc35f85850a963df437d835d10ad1bee40b841111cd1bde65c88c886bb0af40619107033e03da07ac1ab014a273c471884b018603d452a84c30a66441c62486b702ca290c630829314a6357452b41ab814a277425681ab06ba14cc35e85830d6e17fc05286fb0dee45a41c98cc314d91bee0d5835d014a23cc10a916920960e6454990b714c11bde472908511c2392463c41ab814a06ac37b89dd01ea2a3a37bc5330d7a160c2a588eb08760b440b2905918f2239420788e686bb029452c40f5887612bc0b782d0814b03d41ae80a50a3614b435b86f70a3614b4360861519721de237bc5110ebe471c3e0879086cb0e746b0435d814a146c29686b70bfe03d41ae83650dee1e3489287a28def146c29686c10c2a26bc3b64365895a146c29686c10c2a1af42ed86b70bfe1de48b79169101a42dc3ea83990fc241ec3d1435d81ea1f1a0a6c20f1301040e50a8399140d03d628d852d0d82185407a8cb911be144428d852d014a03d48df86bd0b061adc2ff86b5215e30a40b280bd1ea60d74081814d081e) (ReplayFast.packedGroup 6 0x8ac03584bf082e370c28883c5017a155c2e8811c810742a405d83bc80af14ac02b8083058a029a335c019019a0442162c2cf058a07dc58985a480af04f402b445f947e21bc46f405780ae111402f80a700ae19ac4cd8dc31efa14cc35b85ff130e0bd202bc0a708be020c29582c503ee015c4f0445f859e020a12fd05504bd020e22f844500be020c053845f027a0adc295844520ea156c35387910f370fe43cbc3c5019a4522041c45f088a017c053845f088a19ac29590750ab61a9c3c88dc31336020c05e8f7d05ea31243ad408381060f0c0218f848f2308bc6c046a78a4e07f41008e2b02bd19ae293822d055616f485481fd0d4e3c2222fc45f0a56125c4f08509232e0f0a22fc52b065a266c05390f30cd614ac22f8dc30f2119ae165899b0cd6029c295822d055642a412c8c3704d213f44f04169a1e635046e1875f184642b441b897120d205a2335d0f31b861e5c611445f85220aac87f818309fa117a300c9c721dd0cb62619074845308a41f683e510d908ae11583ed219d089e4548877111e220c1cc82ff0659029e02480a70a56089c1a591130df6144430085a318461adc8a390b712250d2e2618a651915029e113834b0df621f415b866b0c023df41ec80a70f351ed61f687b4935b18042d1499788262ef2489cf7f0a65089e113887d0a36144429786b7122644b48b985a2932b12b45214455a3be2d6a113ca19044e21f41a58a1908aa225602f89eb20ed115628d852d0d722254288899b056e466c4cb8455132a10346114997935a3f244cb4a43896e2ac250cc51b10fa285489d8a1890fb0d2c09e804890df12b450a895f10de281a41bc87d106d1bee25686fa910312b425b8880943328fc7088c388c97192c51f434b86960502505c48d224d267e8e38a3e92c71afc2fb8d88912b146c622912490df0e648b147819d2235440cf8ee486971e041ec886f239e1b4c8c780bd0a121434246805f08c6451c4cd85630696370c29786b70bfe267c611486f8a5609cc024856b10de0a5c1518c3c90df1e044cd86cf10de258a3c0c0490f02130c645850300bd1e0650587810a661ae428888951efa1d7c37b8cc102d627b24c3c75f0eb6300c4c34a0b8f02384417a8f7c912b153427384f10a961fdc623889492c72274612896307c2296a4b1cc2514c521be367886f184a29841f0896290df105c207886e92c7309453d489d8f2a0f84435486f90de0f84442487fa2c221fc2d1489395d62272417c51122c2168a3c8c52d0d7243bc435882f149e1e448608794905f144420b912317d6224c26588948f0312dc25c8951105e1e0406c896293ff2c9c1cc8b4e93df27bc1f3904293df28641f089fe93db24747e48930933f1bdc61482f48f13267c56e8b5705422d6a0b4c1690f11278624b8460939f12b489b486190c22ab24c3c829082224c24b8c4b9096e25c2480c111007e2402462c9871189058e28781631f0926de41a8d31033234fa4c3c215130d264605d863e889f056422741dd807e07724c6c4b7168d244e489916a930f083c4c343fd85e20ff24c2c0bd0f09204e4098415117d260621d8441127125fe89990c322dd25f64be8a790a3a2a424bec51f0a422df24bac3eb07ba1dd2489c40d0826244a4b0c211116524a625c84b7133922465b683e50ffd0ed644883b4924712e425b88b8921310ec2c04825896a2422352c4b90d491f1663388250f89247e25690109233381c59847eda1fa167a2f3cf1d0bce3c523e4c20921351ee63f687c8873f00b41cf4761811e3f7c7ed4285850a0dda3aec76107ca1ee4208875c922312d425c8974921312e44db434b869618fa480c081022123fe42884cb204921464288ba491cf455c5d447cd9ef61f32471c4b7096a2d4a46bc5670a85221e25b8d9890ff104420a8b3e90f3144c84647ad87b61eb2434c54d0a9e2b02433cc07171921961d4833890bf132c5d7485d90963caa428cb9108322dfa426cccb1ef2212e5d58b9708322e0a422c3e507d62cd2420c499020120ce2018d708f871f0c81a4825864e0c84775482399ea066467b48019002208c19483251aed208e6b2832b1e8d206e72b8bdf1a2920067a68f6f064e35ea3e6cb0b07362c923e4c7c907361f323f6c39d07321f6a3d5c44517aa156c22e4395872a2c443d547e39d8e03b471447999c321e623f0c4d70f491f763ee8cb11a52067474347dd9d722f2c73c47cf9d523bfc0cf8d788f9707dc10182d68f8f2c742518b268f8b34f418c8d3e8f87310c67846ab87b20ca419186ab033e3a6a3e0c49d08da0c6424d47b39e5235541938f148f4b32f43d28cc51a9d1eae3d583e907b61fb23d5c80107c62dba3d3c3a301cd1e663cc8f108f4b32ec18c8d488f33354418e8f188f2f1e4c5a2841111051e56599841110f11e163c28f528f27103c20b88988f232d0443f478d8826436a3c2c4c11ab23fe401f8ef7238201f23b7cb7907ca20223b2c3ed07c21f9a3b0c85d08222ada17ac2f5082e282a3afc75f082e103c419475f905e10444ca475b8eb6105c207885e8eb72aac208885a8eb3146487a8411081e21e22bbc57715b21044432475790921044515474390461044494444b97ae112c5d3471186b60d9c6ed46fb896e29a237bc991109a103c42846c98af2292a2bdc57b20ed192e2a58df28c0341f453e44698a5e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d82344c68909491e86220878e8f27146428b8b6a8f2312e460691648f1b363c22e478b8a2a2362041c2ab01051e262b38c6a8eff05bc0b6894e8ef726c451f41ed83da22f40b6895484c7320c10180e104c51a1e343876d02de1dea3afc1b123d51d7641c80c30f151d660d88d5885a30f7c16847518a1214345f2469f8d3e3e523a1c4d706f51a7e34f85a885630ac4590473b92322ee2362cbab08262d72343c17122f9175e45f83dd1175113622685d68bd7114445a4577a36632aa25fc0750cd510fe8488a3e87ab0aac8014279877a386c1e242398182012210dc7e106ed0306060852b08a209e411c84c5043606e4362421b818209e411c85eb0d6e086c8208165087d08e60608279046a030409e85eb0d6a195c35b873b07860eb46e1907f0cfe144c3438601087633343568239002612fc2bb8a2307aa1e8a39dc0c1017a04f434346c590824642343c4bf0a361a1a300c601147d1a1e6e184bf0aee318c6f48659881a28aa2f5c533144e14ba2f4c3371985171e27d856484f3005c0b282790b8e17a425a8d971f2d17a625d907f1f2d171e27484f520cd09e600b8165096a3fac13c45b78046409a2bbc5b7146512fe2bb89dc887f19fc2ff8ccd152a42bc51f43b182f6005a060c0c1009106be2f481ae86db0e841b6410f9fda0de2060c0c1021e12fc257854b1c7217aa060c0c1021e12bc2a5856b0b8e339421f84af0a9617ac88c83b10a3643d42088856887f3fac21f45c78b8e12fe0878feb095e152c21fc7571845043e0608659098a22ac087858f175212d420a843e821f4454567810f175214bc20a84be821f322c08780fb172919662e38a3e8c0346ac4e545c78aee43140b04577a35625ba277c1712335134e14b856b1f1e1b4a234c743082a2082215c3eb08550306060818d02ca46da060c4b50182274c28d818d02ca09e67cb843b147d06360c6805704f22d52196d0990fcd063613c8057031a015c13c84b7114e28ec21e82f18186202213cc0c1096a13bc50a41738a9a152c5b140c18f2615dc19684bb04f214448d58cbf087a11a40b982f10d9e308c36385190b8e223c39d8b8116ce030426943b18a5e10ec1d845778c0215dc20b88630cb222ac8518bf48c0312ec4f38601082e212232cc2f321b2088c43587592156473a2bbc4bb1d76370c2bb46018a9e09922f5c43d16063df2234c51108d213a42738c168baf3b6460545c3945a1ff444d8c2b150516de8d589bc897f304c35b444da18a302a06cc3e501b110fe83f86cf184510f66e584e709e2392a1a6c44d0f210cbe8028f7685a312dc2f5411b8822046a162c03d229108f628a8e6a818b12d46cf40438786010c2e140bf841e32ca00bc32f00ae0b142eb8017123a369c5ad4017869a005c49b8975097d005e0b780170876196200bc16f217e47145d487510ea60e6c63d823d101e14cc16880bf018a1af4274843d087e160c7e08017059216dc71745d796aa45c45cf90d70bad17c621d84af05a1175e1a68966858b04f416243b18d6e252c35a42c587620b14197457793d2308a162c4b51d7624748b98829082e372c7be80bd239e0b121d8c13d00ae2d541a691710762416c61144ef9d762472197ca15065e28cc3d183eb097f258c299432f827a0cba22ac7a114450cbe50a8849082e015c51d832d89763844132d021184508f68888890814f083c0e74057801a37140068a0b058a0034053852b00ae09dc4cd84450a661adc2ff86cf1efa118c2ad82650a1a087c1e180bd047a2762132c527088a06545f2425f842a2582113c5a9147d0036006889500ae43cc29786bd0b061adc34886b9133614443678c2308aa1e2457591231721017e11690e705110036288800d00be43cc29786b7044e1b3c611878d0659089e1ec8057014e14ac25584630a120f0413b826480bf003402b90f30a5e1b0430a832f04be1b4c28486cf00be308c113875e84bf003419790f3097e097c2a5889d184512fe879852f0d7a176c35b85110efe152c8e38c2310d6223c2d488a8865f12ac19786870da50cbe25b84ad04bf2cec1f08b08801b14cc35b800d04be0cbc86c882e865f015c29580a70956266c231827704ca41da12fc00d0a661adc34886bd0b0643cc25b825f0a96224c7be425f913e1b3c877400d80ae14cc3608615001a1b4c28490f30d9e017c4cd90ef04be089e4d78576801b14cc35e85db001a2d6c59e8b570b522c32006c0a721e614cc35b86910d7a160c1218511096e00348e3822722ea22a2006c4b721e614cc35a86570d7a160c2eb86b70bfe28fc5c088ab176e2cbc25f82ff082e46f48e8839909de0cbc1eb85f10d8a139409c800c897f4004455432d90fe21ea162c2c507ca0f843ea42c5a2621fba12fc75f22ee1802118c3af182905a60c9826880af015c44a8057027a438c02b813d21ee05a2115c50913d60f0a0b4c99b056e335a02bc0570281020e2de90a903fa097a02bc0570da6142402f899b09fe05a48e780bd1416029c0418dc321e6308c17a91790eb908a625684b70fbd05a602b80a707e23f8c36984ff0a1214340b4820305862f920b4c0570da6029c0b481f7059e2c4a0b4c0570da6142402f83b909fe0fc48e78d931416029c04180cf003606ec0b44083a15208c408540578106015c09e8b10810714ac1968057014e0f6404186cb0452) (ReplayFast.packedGroup 6 0x4a46de406f9d7e01bc0ebc0931a5d01be0378ec70032044c00a8d2f0d1e02a62178ec480df09ec03783cb1d9101be01a8113015218e42cc81d700de3b041ac8363069e3b0a054c0151f5e02a408f8e5e83af03fc76441c1922e024c346405d9a5e005402e891717263a548458dbc82770d641b383491b7904ce2da803506ce15da05bc4d71d8502ce836835b05ba329200cc0150031021e8fb8eca8053212c11c8866803328dc76440159a5e00a400a8ec5085e00641d5407d819e02cc1de4019802a3b1419b8eca802b04ec00a8d2f003204ec0e0813f00fa021c2b582b518ca005405b8ec1037a3eec0f281e31d6a28bc2fc821280fb04ec00a8d2f026600667f6807d1bf6006407480e11c5104ce632801502760704697809b0ad60ad405b8ec10702012c0f28fbb1cea07640f181328383050409dc01518ca04a46fd8d2f01d238a40728751078504d609a8ec882673ad45178ff11d6502de00a8393016e37ec09984d7017104ce00a80b71bf63fb40948d93206e134c0a040b99fda091c6c940b79a5e03a40778e291d8e1a0405ac3351d95005600a8ebe80533b1c3f180ef214237ea00ac1f11b7a00a40fc8ebd071234bc022809700c2005408986790b2607d430d8137026638a472f80b502762f3a00ac1f91d7a0e24697804506ce025c03080b70c9e005476440b7849610840a040299a5e36f475a80b70c5a34bc75a8dbd005202de1b38597079e13640e081d71d9900a675a8d2f06ce00d42c6802903fe28bc05b8dfb19563b0485087e3066a136445e8ecc816f319407780e91d8e38a41c78ec1066a02dc0708021017211dc188438f85b60bdc2288ff301c10e261c18ec885070d9c2ce40b7816e038213dd0a11c51084e6978a2f073e39d20ffcb8b005107c61938d2e83af080475941d19cbe30dc71441af825e069c14141ad8a7a3bd20a7c17b043a3a2a04ad0b90d510236291853e80e712b43c7400785d60d640de807303fa02340e881d703fe080434e833f1f72001c81d846d1fce09342008213071e00d42028094811b141c28184fb0a0a118a039c50320e2157417584c300e62f4c0f840738aba140c27d82eb098602340f7869d03f63ee4109849b03ee3f9c03981f9083e12240d6846f04fa4122046c2eb06b206f40468ffd011611b47f3807304f61344103820305ba0e2462f841f0c9212840d7408d85d6422c26181bd06ee02344f08fb920760cfc7f38073049a12740039019083e084c1c0814f040e06b413e81330b4d0236175808c93c30814109408da11602322f4c39d1b8d0bae2f489e1198641cc21782eb077927862f4807b0536130c6618433201e32722f4c5e902851f261d58cc28bd31f248398cc3027a395417583bd0bd20eaa3e4c4471ca9047630a85d1057a1f2408e49db8ada33aa4ecc2770ea1029e25c912502d6180c17d80a693a710642068c5688c7118c2ad850e939731bc11c8da4938712b425b8b08927b3b4477d819d1ae520d641a87dc920f0c5c189483b87ee0e8419e469580361a521eac83b1a59099e48383d4841b08348c64245819a3e12106c20d221e28944ae420d927a443c4e1400f8546003c106824509aa35bc23c849b08da1f0418d91e7093d0916106800f0aa2272c28184fb067e3ee400384890f8211b418d810104ce127a106c00f004207f40fb820300e609340d6808b040a41ac19f8fb91fba0d4c10980070f8211b4106835900960e3c8da813319be1002007c2d90042008c080824503fa065c10281f7040611fc039846704260934007849b00ca41ac7ee8da9080a0832122c5510042107c4e98207040206b40398fdd041a09f407182451489274e151850309f615441098fbd09120b944e5cff7011508fe28885572196308a119c43b02e2144c11f82330bf921062918840938f11142458523221208141869046920f0a4448349bd818632d24dbc20f030e307c8924907845a017e12c805e860f083c0b581c9060e300a3b9c773120d26c62898515140105a628684ff02d1260e18f8d0101d63442483c907041e260a138c3e313b5095612a8270930f281c2bc8aa892eb09b4292827692df21f477a49518abe0df22f5c5eb1f4e27c40b58982917322e48748950917346ac75d88b8916f36341e1477f8efe22da4b3cd4d1aa6100c68c486790ce2de24b1c3dd210d1fb625a87ec92c343ec0bf49218a2a05ac73b491982da23c2489c56b0689240e0b285d491af145473b48c1a2de46bc6144475887211d245ec479062522d60b288a9a23a015a44fc37f06b6092a44ec87d1dfd1df610782150ef921f67298e37079238ca41ac87d106a22740cc89b7079a341a44ecd27079a341241ac835033e067465b489b81de32a40768de690fb21f41e68e1d19ce342a449cdfd1a7203a4716414d829a22ec1088902829b08540a64891950a33fc07780eb1a1d220e0fe81f703d121fe47480d31241042e085863e90fb26dc741487b8a4a235a437c75f062121b6022804b1a9521ae1cc90bc801b464c00648639ea600323a8c4ff0ea1215e760838d1d91210624585408ee7085410888c08edb1db4108877290730bfc0358dd68da7112441086d2906f06dc1a6482f87ea3f420bbced7004a05dc8c94449898611240ba84629043142480e8f848853153421447c5a3ae1f123c4c5250f111f8629686bd0b06)) (q (ReplayFast.packedGroup 6 0x22fa2b9c5791591145e262807b14fe3fe2283c3df0b89140e6668a3e89db148c7ec44dd8a26197a0d7c785035e382a096ca7f09820ef41e28ff90a0a04b41a2424d849a001c10e44d9a35a1de207ac43901ea05bc61944d384d60a8a25fcfc70d7231fc11d438f871e1822258ce0b00ad128e20986988943382c24a447187e63f8a236c91d081e24c2231c4911075114e2458fc2889b13f4696444782ca02f47a9805682670c64099443f9fd2220a20fc29b097d0e5e1f4839682cf145c0b34405a28e25f2200c50d13210fbe28291d8879f12e439c43bf882630421d9c4490af5071e20a81c5038e173208ec293023904660618118801f003c776439f895e09421c7c48b138e3f94261902287130e6c4cb438394062a1a1c0c44118410d9e122812e86c712c460d434780aa34d2182cc9118320d6c70f42e5896a263208bc2c7097a05c410881cf0a2a0b94120811723090b962ff9182858f0bec156c621135d0aa61d0836d1fda254213dc77d0ed905de223817684c7083c0b585df1cdd036e25a816f01b509765e884ed1b45092e69d853d1a8908a60b78215034a413c2ee421385e612ec0b78dab01e907fe2ff80f483e32c24550898b060e27e2092c12512d907b6332915e83af030c45040c7818e0fd440840c787e2200c1ec81ed0fd61e8c0eb87e9018e1f5c87c87e70be205bc3ba40c78fd612b42a580c683af07b43d187eb07b2145c7ea84cb1fb61adc35e833f0cfe160c04782c907261f5c0eb82470fce1e0c0b88ccc83db08a489e83d903da146429686bd0b0607fc3d18229081a10542aa84dd07261fdc35b85ff07e2084c12581f1056e1daa0f8c52d0d7a160c35b87bd0ec213040f8424b8446420481687f48453146440783d9237d084e1ec84c519861f843b341ff83da203c265880c83db0f6428c81ed096e104c407854b21dd07b61ec85190a5a1adc0f6880f10121e8c33f918a83e31e8c33f87bb207a1dc20f6c5ff0a220fc487c90b714161f7c11481650a9646ec3d18763056e15e43db41d787b21f5c3f584c121f21f843f4408d891602320e8c4b50a26167a0e0d1cf07e206be020807c831f13fc28683b904c505b622084b10d1211c20b3c51d170504ee7748e97033e355a09cc969119222c40b888ea826b3c0c49f89c502d628ea059c6870165049648c8a8c820f0e6c53640d1845634b2067c291036a0ab414540c788263df205bc5191516258c1c9833f1f8902be01e80af024a033a055c187002902a614d807b035e33b2051c18f1525026e6ab819d1dd1021e83c8d56805b08740bd809b014600b405491ab010e084410788cc8153026c05184b5005a02a40bd821d04ee3a0410a8cbf129902a665f88ae805b17ac01682110136028c10a88bb03da02a41f286868153026c28c85330d721ad405481db0bd600b41088215115e028c25a8fb50a9a0ebc7e490591172104441581b9093209dc78a8453182a041c45940a98bd600b410a82110146026c21088bb0bae17ec35b86b50a3210841088215015243ac3bd40a9915e114c054881312960adc45940a9896a1132016c02d0146026c05a91ab0c8500b6051809b043a02dc05483170136028c25a851913ae2fb41c2852f0d6e3ed410e82770d0e3b9c6468493066a119c69d8edf1dc221b4016845305b60c1431a863d0b2238140b7816d02ce1c042b980d1076638c43568c370156398a054c21d093202a205bc2770d0e0f9477240b591a605b44a940a3843a1dcc051817b04ee3a040598d3b01da03bc71890a11bfd02ce3c3879d02d61dda051c773043a028c24980a984ee3b9a051c7730146087423382771dce3b9424c8335066e0c5c76f8ee11dc600ec16d825d0cde18d2051c77302f60874043409b843a05ec462820d010f09dc740406f8ca210fa02ec4ad097226e2022ced51eea11bc7ad40319ea2378c1b18f6a8033220441e85d510b5005675f805d062e00646fd8d2f005601140188ec3002a02cc0378ec480bb021c02e8ec51d7e34bc19490b51d8d021e00a87d480bb00c47618ebf1a5e0054193906d0152162430b834709463b22022c1f1008a006463280e50ea20efa022c0191bf638a405080311d863b041c380151d7e31dc0e88ec8807336141d14031818e00c46de803906e202da01cc0c71d8a00e476080b509ad00e600a8ebf1a5e41b42c6809b008a00e47148c371cbe018c09a8381208900e605180151d7e34bc83685890b623e64764403180620c5c26b8c76806300646fd80311cbe04546978ebf007200540e08359027500c603080191bf6005461b8e2901423b2409c8031010e3b0442b83d103ae0aa2018c0c7186e38a47648139003237ec050804700c23afc01c80151d8a00c404b811303fe0e0c76084d7062e0cd47f7805c83ff0c641c081d19f320f442dc863d0d05031e00c83c4810f0b9404340319d8a00646fd8031002a3afc33c85970b5a031c051c0191bf6028405181d0827700646fd8e5f022a34bc04980151d7e1a3c1638ec51d8e02de21783a8815341b4329889e8033006413d406f86663b2a00ccebf00de3b1c00c83291a5d00667648d911cbe01bc7638019084200541e583ef1e7101be75f8019015204ec0f88d2f00de0dfc05b41f19d7e34bc09d8ec1002a0c743ea413b87e20062037c06f0032108400a813b20da194c125406f80de) (ReplayFast.packedGroup 6 0xde0b78bc88017000451180bd03760ef40b983ad047a23045ba40019fa2136409b803701d6066c0dd80a101ca0b3c165800b1412286c000807f016a068423a80e91c4101fe26c8fd1087e037a000c83f000201ac03f895280173f4426c813701d6066c0dd80e5006e028416181bf0596002c4448a73166e030c0c38c2b0002180c03585db134610fc604843c80170c5c109800b109d084e21c80c317a106fe4458a1d14ea2ce45b980c302de00046f28df500d609244d2843f1be1028618b80a083770cbc01b419b806e15a40cd8491089a14fa0cdc19b021304dc08441a193aa28744a98ff51435066e26c80eb03360a5c26282cf03e5066e26c82cf1fa203947e884d9006e0c5c0cd813701d606843ee80a1037e037c2d783bd05860b2c6c8850d051206ea0dfc01f0d2a038c2c441a1862e07f40cb8fe903ee10fc00f80a101c616bc0cdc9a5042e254a084c641078903ae09b83c5007a09e206fc2cf034102863d187a90fd2002c3f3407f833607f40cb843f05c2006c03f407d83fa31041018f36806f1fbc58b807d026e3f4402a8213049e061c05e8b1709b23f44161847103fa31040cb8fe903ee0c4c79b801f0046051c08480e3193a22448d182cb178a037c6b48d150b2e224c6948d1b05fa028403281bf006e15f432240df817a2c5c0758cf9194e260c6818d05037e344c13e80df12e511c669980eb01ca341a127c9d50186213a109c1370282288c58b805500fa04dc7e88213109e061c11091cd02de05ac44484711061084e58b80551fa2084c250824f12c912867e88a77099e090430185d3199a1282267cfd102de1286539847188e233a2109c4d9162e015403e8187044230ac8e6860302de176c16582131fc610f62b48c3d22de2dd2109c221162e01540c391cd02d623044d3407d962e12841e28a1d026e3f4453a8b3904262dcc11087e900aa287403e83bd0036208421e44a1826e2c5c43783c500fa1f0c02084a088eb03b40778de4834316243ee4137834204dc23a848f16fd11d609b85690a7e148c5bf41a1826e15a47e88b17034214fc2918a1d0fd229d427d822100aa10f613189a483432c5c7e881a1027a11d426284c102f610f402a84cf07d234a411280b5143508960b78224899f28cc5388b6d22f62da223ac5691f3e0ef221ec7a30f521e0c3f38d670fd5068609e8b17026e3f440d0848b087a1e8c3d487d704261f9a21ec3a3162e3f44072805508ea28cc5b48b3505e60e646b98d1301d610f4538447587d20e746b941a187462c5c3f48b3916d601541cc8474826f119c09b8b17034213ec267849489f715a429f84fb19d6200409e83a2899f068409b856905d6130c2ac8f9c834304f41de8505053215a409b846709fe14fc24a8345162e3f4451181a100aa0e8c26789a110d611d2267c16b099e061c6679124899f14545318a71041e098c20984f112b511d61f48d72849f05ac12086030502466209bc13714463f444d589b714f5085e4b2800b134506863d489b70f0504de2ae8491062e288c7e88a7b16f2002e0c382210a3e10e40b78c4d0cfa1a1430385bf0bc21814127825308e611d40d081a320c604dc267821701d2002a2aeca231fa215742618a7b16f22e0421c8c4d178e45ba2aec5690a7e13ec7ce455989b23f44161800e8a0f034c17f83e3120e393c8418e0889b315a47ff443d8442036a1fec3af0a0d0f963af830c86c315842b1855d1f420a5c09f430992ea3f0a132ce17147d0946289878a844b05ac4d1412d87b209442588165044a152c09684ad047e0992128c76f044a04b4257854b07b2308c28c83c5017a10f45114225901e0f945c0412d84a204b4112840f07b2155418483e516790c263ef843b078a02f43d183090ef1094609683d90b3e16d40dc8a7f04a20fb472a87a323561b2a128c7d507ca2c5a096c3d90b3e16d412881b90b6214ac258914f025a0ef48a481530ab215ac4ec804884a3089420783d904a212c41e28165017a0d8412086050d8227d429743618b722822128c225081e2d52112c59f0b6a08940dc85bb21ea14bc35b86910cfe155429585c504a21b2c8d584d907da27ea112c5bb21ea17145fa852f0d6e19fc666803b0a220f6435a826108761a441b083e5142e2ccc39a91ab04490d8633f8ccd007610ec34884d90f461b7c3ec8225929608941b083fc8b8b2d8c1f287f68b7716ec5b083e50fe516ee87a852f0d6e17fc1ec84b102ca0f1405e8241142e16e61f287a28b6b16d42cf83d90a2216e41f2851907c214bc35b86b50cfe16ec3b48261199a087c0b2818d10ee0ef428284ff078a0e841548b51048d16ee20883e50ff516e62dc841116cd16e62da883f238a207a2dac3d90b6a16e44428889081e06bc3ca45b9882e104459981af16c116d61ec85190b6a06340b283c5017a0bd4818852e8b6b06bc8e145b18eca2ca22d6c555197d167e71c8b110b3e0f642d683e516be103c4228a7f078a395405e8a33056e268456491ab0446110c72590f90f2516b63f887e5081e146429787db0d6e29fc1e285ff1caa02f43d182b70b4f4194564459f8a5610343fc44b39c721b3c5cd84b32049166620c88988b13066c44d858901d6389a2cbce3501d2350a0cdc19b1046067c0ce8df08b1b3bec3888eee86bf16ec076835e8b13226c653457b921e083c8b34577920a))) (q (q (ReplayFast.packedGroup 6 0x247c71f82eb170d00263ae895c80072fc45c140018ad2000c26c804f078a03348a48d93059e00241de85051f3a000426381b303d10026019804f0ad20ef42829051056e0cbc00184d9076e01fc01581f1078a264c10787d507460d547e880e5059e364c1af858c80030ef4000804f0ad213fc282853f08b63e72000c04f0ad205ec2db83bd078a1414122919d1f3a07940aa81df00060d546e081bd006601c41d18001061a039c004869b06fe0e1c7ac4001800600cc1d18fd10002039401587c7146e0f8c7e7893d073a2a22038c56909da0c540504009809e0f147e884d901ca00ac05a80d7001235d4769819d1df90026089809700e20b0c08f82830b261ac4004861a81af36fc679819d1b9102d66b18ecf033a3bc2050c0330006219203fc08d06221e9a027c0330281011e2cc88a2806700cc00183a7158500ce19783c5027a13641678fd100020394298802b03621a543208197106a32848fb8ac280073f442b484d90002011c07282cb00060234231834506260352001c04f09b2000c3d18fd10002011c07282cf005600cc05091cf016a01fc13889d0809f00cc02380a109b2382c7e8800101ca000c3d1802b055202d4167807f13a225241f1804e80ff034c7e7807f1c3902d64b48fcf19de253a027c03309b2000c3d1802b059e3fb43ee81fd0b5d011e019800100061e8c51983df028202d40bd800109b21e8c51983df00560b3c00987ce8067000400187a3006628cc1ef8f4100263372019c4c5052e00047e8906101ca013a001c0011fa20394001804f1e81000e2b4800306da037c06b800301423f4426c800101ca00ac07880d5059e0b2c1718835030a07f41e280bd0066090430182810346011c3ea85af1325011e355804681e32b0c00140df87ca04f400140d78006382c050c0010ad23f440bd86bb011a118c07183130142035624f841d079a126a050c4d90982391a04cc33322b1014e0fe8c4a809f134424f83cb0839011e6948ea3063a3a72019c0330165000e0018140806705ac4b48fcf1325000e1e28fd100020a640728569014200cc01580bd013214841108003008e1f543e98b2901a60f7c20e8b231e8208cc4c9404787c60f6c3fe917b0ffd000e04c80bd1fa215a46c28797028e000414c80e5014200cc01580f102f6000c0238fcf0165011e88282210a4238846949063008e034c06b80d50c0617f43df85d3009e1e1c1838806809f41bc8058657009e014c28a82ef04c22f9c22c8c9b0ffe13cc18e841b07a5000e0bd8b290efe000a04cc56905320284019802b00023f4404c80f102f625a4001409981320f8c3d640998faa0f7c52f4033805600042b48fd1065e15d41e283bd017a0eb42828f4102f600cc6c28dc301be000c08480991511042628a85210442418c30185fd0ba6181c2c08109026233345d083df101504c640283df173104261108521030e13e4220825301a6201a06fc16b02de25a44e088c1137d000e26c811300560b0c1678129023e3a643ee8e871b6a39740fe80031cf900ce19783bd0a0a3d040bd850d09fe3f441e290830ad215d434a8197006502661ef87af17c21ec2019c02b00021364167916d106900ae46f8fd1000215a43bc80df07c6243c2ba8099065e09440158033044220a40618c290bfa042449c892d128215341d78908821300043bc80df07c6243c19785690aea0424495893b130203aa084c0010ef2037c1f1890f065e15a42ba82511fa20264110843901d6098449740eb8a9a0b7a06fc02b0ef200042b48fd101be03ac14b83c5210606c40788355021230044794109919209945b240f1893e3e32075c3c501be1de400080eb01a603c47e884d900021de4841802b0d2a18dc07580d31c420b3c7f6810881e303c445741099b5a071471a40eb9fa2232405e802b0ad200043bc80df21061a540d8863701d604e412086030ba623ac66688ee81d702f4046832f1c16243c18891a501d62394458883911d903ae0698507118636b206fc829005700043bc802b07be036e09e893680571de400085691fa200ac046832f01ca243c06d80d311da23bc34f813d11d1036e68a89071c9a393a04cc51d0a4223b2019cfd111e500ae26c825100561de400085691fa20ad416182cf01ca04f404c803301a621fc47288ef0a962c02019c1bd022630b47228e350066388468a80db0c9a36b206dc1e7025500ce61681130ef200cc6d68129024204ac0ec8d151c2a0b04449409981ca044c3bc817b0132388471a80331b5a04a41e2409982f60944069887f11ca04e462c8b0080570a6426c8779000215a47e882b501ca02d424f8ceb178a0b0c167813d030200ac06988c911d623bc4708cdb116100ae0bd81130ef2388471a81db006636b4094812106ea0dcc68a80db1c2a206c72b8e13005604c404c40db82f637b46fb80d3027102d614c8569093e0d12050cfe306890006000892680ff083c4a7400b83fa325a000c3c5026e00042b485230a7e122c320848f036202f45118b171fa201fc00580550f521f9c11080db063a0ca41868ea280ff04dc00085690a4614fc7e88a230a2a122c112816f052e1f9c4448a7316c230ac2a68411077a18142828c3f0aad002e6948d2506360c346934001837604247e8800114ea28740dd8b7322f62dea000c001017a06ec0cd8fd11446002c5318a730976) (ReplayFast.packedGroup 6 0x28ac084889901b2030c3fd40d981b2090430286c1024d036606c915d136904260068b1d02122e3408c90f50a5e1adc2ff8147202a473a08cc0d902122e340a390e302ca43d461382b7158d03660848b8d001a2c7485b86d317222e245b385fb0d7a160c06c8b451f0e2e5206cc00d163a2d9c3698b890bf61adc2e5844910420f7487a82eb077a2264063906901b2046408e8ac7150203e48548aec824f43d4297400d824e24c40b68b970a661adc33f800d171a28ac0b78ccd172900360b68b97024e14cc35b85ff001a05540b290af14550556006893102da2e5c09385330d6e17fc02b8a2b224a26d4175889918561fea006c16d172e0c5c0b98155092e00320aaca2b02e62e44540816d172e049c29986b70bfe05942bc8ac702aa16f414f8b9482ab24c40b68b97024e14cc35e828102ca1fec02a8155034905ce5408a2b12621fec02a852702da2e5c09385330d7a0a0435b85ff02e605940d2857903462b1c0c2821515da0aac1334173888a05b44548b9682db05cc49887fb00aa05b40c08c2f14562a0411081a10986098c4da41a1862e05cc1c7816c83032bb40b68173091624c43fd85231cf63f0c5a28b89072e19ec30a9095136a130c75b417392621fec02a8b8d03022e3449887fb00aa0c5c0008a2b02de05cc1f98b89073a068444c8e39018609720d0c00107e60a641518d4f1a462f141d184c502f505ce3fd89310002015429e826b15022d9c06980e51a2d05b6498816d00aa1fea0b6c16d171a24c45c88317092a05cc5c68c7303032bb41148a2a82e72a04515818703fe05bc508416d92622e440b684c109862d145ca89b50732132c10784e30d4618c42d48b6682db05cc0b680010a7a24c43fd8055172213545ca84cb1aad05ce5768931042a1fec02a812702e62e242b3818107260e645a2824d0aca067410e81e11bd506761258d4283370a54830418195da24c410a8051095a2e520b9c39d057a0144311855520a505b649887fb00aa05cc5408c7302da24c457682151722130c5ca84d5043a132c78041738ff62e444988173098626d44db8a2a82e7061c1218957068d05b65c8831716ce1e342d54155842a2bb208ecb89113238e4061901b193e12ac2998c49220e1b045638165038e04744da414780ae453c73988a8824f1fec1f18b66821312d48cf40fd9a6a35b42378d7e815729e40558924815302f40544067818e0f12032c695008206c413b817919d2001c1aa8349011101863a9810900c21a4c35c811a80c30424030806700ca12b425484e90dfe0ae429740638a9603f2030c10900c214bc08485190e79018639581470d6e05540b6810901821d2c0aa86b702da28fc0938ce90d6e18942e5806300ce01843a3897b02e61bb408c86e282e70bac398416d852e042406086910c4a019c03080650a9612b425484e90e9a05b42b5874912f61ccc175840b0ddd05b60938c3c82ab042406086b702da1d34348806500ce12b42548437021222d42ff85ed02e60554381417380c201940e6416d8212030435b85ff0bda0184032871d0e961c2c25c8a3f1852111c0e64155a15e1c020a3c72b0d6e051c25a86911636042451f8ebb0df9051e35b874d0ea61a4430585ff0212019c03284ad145212a43a784f50e2e1bfc8058e6f0e4e1c342a8822d0b7a06dc098c82117a9046e096853282130424377874500c6019c030873d075e046a090c3f1229104263aa81090242050a091c3c3076e0d52090c06300ce0194091829b024e41840a381d902620484730414787e604c40338061024e159c6758ddb1bba10d40a38dd507921cf20a3c06700c2161c6ef4131824e159c6758352824f019c03086f1024e04c45fd4127a02e1bc2091c06100ca048c3788bef0549048e0848127028e048c19784c6824741842b3806300c2019409581231b6207d46d9870d04221caa0a3c1270273159c1b641278e2e0fcc0939061039604e42b3806100ca051c0aa8345011a1d3c0b687290e620f3c54f809c82db0194207872d0e6e1d0417f851d099605b20aac74d0ace40cc399806100ca17642f78627081e1cb41fd86f8828f05543849033028d05561a281478e0a103c38341398e1a051c38f82c700c201941e74127852a04e43868147024e1c8c1f18720824f0a542b381470e3e049c291808d0a7e097c10e86f302f605ac8094127852a1c84391806300c21d3c18982ff1bae049c736414780c60184032900b0d5e183c0b582fb079e1bd209cc06100ca1b6c36b86d92016183c17d83ce821304243aa813787e60002098c17d1fb904263a4875500c6042420681cb026204dc36e84090cd2184c805911b0db104de098840d0396019c09b8f810e7904de03186690ba2184c08c900b0ad204dc3918c990dd104de2b4806703da04dc38c8c990dc904de2b490c70dce134c7ce413180020f6403383f50e2617a438741098e6e1b8438a856900c60194084872520161abc306860f0c2205947e385e30b9e419408c80bd0dd604c47a9874116361cfa098c72f03962b147ce41098e2a1b842b48551218e1c6c68686eb1f3a361489f40f1897a46ac51986591456153422a40df9bfe38c40748d3a81af1e8c83287be816b169c51940a1a14e410204bd0a503e501fe1208db880e300948a091a6809f16dc82f40338aae19843028223048223ec0b589788057)) (q (ReplayFast.packedGroup 6 0x243c0d190c704872cbc5038aa9060e264a0f0c3f3164d06b682b8a3283472cc428887d3035a078459881a3035a092412682431652270c081811b0d82185456a824b9972243a124c7d30467046c26e86b6835b06b459881a3027a2b5c08d86c11782243a0d6c877082200320d1c1a3165208cc598824905d6015c0ba81ac8493068c594824b04660924438423383462ca41258b3102361adc35c85ff049e094443882330f0a02f4117824084a3155428882b704a6094411580b1223a3924564425380ae392454c4251845644740b285791545093e1258a33081a27f2125cb310496093628887d304fe0782125c1a316522cc428887d302361adc2d189c3049347040d642438a22018c11ec6b70235068e59887d302361adc26e823d1662068c08d86b70d2219fc5938b2f082a0e7c43b423d9662046c35b84510a221f4c58290f70b4508ce416898e845f05ac4874225892e034210bc51521623f1c0584213843a3a020ffc11b0d6e17fc4ac8579122107ce2d18553037f152c0c18a3e81b31adc2ff86b90a2206fc89180d883e3046c35b85110b4607c44f184ef10d107c628885a30306278a075cdb90af22652069c6570c0e088407580d304a611ac1eb41ef847a154c07a41ed8ef21ee45738ee283af075c51941e98a9a450a0f3c2f519821bda0f2c51103c330c408d41d983b606c20e6c4b70305072e6dc8cc1139d071e29590e4837f42bc2bc8a46808f011c44741bb8bfe153c2bc8c34836700345d48ba507022d3a0d8c573146503ee07d918683430c2456641818caa460a0b9c40f047d053e110851b02c2059402b90ab1ea502c62a6868a803312e40b585d4800b02c42a884450a4e08b42878005024e2082002c0050162149c096805f003214ac13b8173029e3cb421787b2803306840588019088a22a40b28181056e43620d0c005016211142938d2d00be14ac13b814e8303266c0c1414f8a56053c0c0405f80be42ca093c175106d040e0038ce881630064222811b0d6e17fc45481650206049c12080bd0f0a046c35b85ff02ca15e44b880b0824f111445481750206059400c811b0d6e17fc41081a10a92001c08d86b70bfe15e43ad8995047d040e002810305d6111445481750032046c35b85ff02ca15e4293899510420684093829b098611140d8900d03de25dc04582011e9d06c61758d930765068622285272256143a093c11b0d7a160c295820909ca049c09e827703f207dc50f87d08207001400c811b0d6e17fc22288a902ca14ac081912b094e130429383c30a0a2d447e283ab23220682081c12d0032046c35b85ff088a22a40b2857902064134275825f20b9040e08d86b70bfe006422288a902ca15e44b886b90206129c35d89008207144414c8a9b1f922a72002c019088a046c35b85ff21f222a485b8c690956001408181b10a1a08bc47b8178836331a42b1855b091a43e43d583b9120203340d84103915205942bc80b18eb6060a002c527000a34dc02fc22d05560a4402f4019888a02c451f854b216e22a487c8c690ac6156c4cd812d02ca046c35f85f70d6e144408181b11eae00fc1f88a33141a02440d991bb0cd600620d9d1290da106c67f2848d088a149c0bc8ba71366081c5f18168820734dc00240b1888a22a408d86bd0b0602c408184c10362087450389f712be06140d98f828363111480e817505d6001c2e081b1227106ce1c987c4820702c45118a07142a27dc08188df07c212dc8b440b1816204b432540b1816204f43ab40b182361afc2fb8a3313de02c482b9129141a10920d6c8210b4902c622288a90a4e06b417585c1000e02c464741ad93de28cc08d86b70a2202440d689e30972168c20688d506ca27f20d6c953016e2552026c11b0d6e14442d1854d0099068e078899283431e1413b914f19290656260837c830708fc27384f120cd0186030856e824f40a4564402f83ee060a002c48d000a11140934005891a001487c834f1e46120424690f9062e11142288d55224e442c78a91951ba2162c0fd8b92800b001424690f9088a149c2428f5f069e00bc1988fa9224e442c0fb919503fa31b476d89c8805f12347948445090a43e41a7848d1e4643e4222845d1e2a07f42af835b1db621045ac4005834200142648445091a43e4096910b0676266c1c98f42800b12340d084c9088a43e41858481032a0054794812d062e1144121845d1e2a35542558351005e3c8c16e835b0a660bdc35e862f0b66160c7fd8591000a137a0d0c445091a43e418b84510a4e3cd42428f5f061606546aa8f29070a3c540fe8351005e3b6c8e98f22832b0cc40968f2c8303149c2228180830b40244c48215118d0606116855117c9053e24c814f08fe1e9485a8798829f05cc29390b3029e122c5984173940e149c859890f13262b5c0b584bf0c3e42520b6c16f121d055625a85131b05053e10e857b1dcd049e0ca8f88823b3fa40294119868a1252084c1ad1df1036685786c8801b24c406c8b97001a2c741978b8d14560134540822102de32bc5ca404d81b22e5c0068b1d009a20bc576404d945604245c88119171a10e44988c4d042a0134342411981b22e5c006832f1639042606c8b97001a2c74084832f171904260068b1d01b22e5c298848f14560ad42288931042a32e425a816f0c3a053c0288c05072638e466190f681b3) (ReplayFast.packedGroup 6 0xa5c0508099077a14147c6810f00f61e5c16a8096821f028404c8d9a814306d42de409980420f6404c8297098a20bc1d08393021e01ec20f81631096219c25a857f041202820b1c07b052e131420f80a109a20b32087c02107b2026441783a102ea1b3c08781418282212a087c021066e0a5c1578759193a043c7c64141a0b2219a087c2d31e61026601083a1105e0e4c85b84490b820bac41080bd077a0f6419b867102ee13540b282b1109a00346e1811b0d6e1afc2ff85f7016a01fc2068047084901de7eb88ac80df288444689bd15790086010824719861d641ab402f801a15344258867096a011a010c021005e0d5c7e2402f80420d5c04c80d506f2043c01783b9005a02440378077055e3e14070816880df4414006854d02ea07c4106806f1769043e010809909260c5419d402f9fda0f0a010cd591fda0edc00e80210132043c1be819506f2156c7dc82ed0676124c29384892352112c12b802f005902661fa91cb067a0ce42478fed0131044e0bd821d146e02cc13d8e88821f043c64383f50a4a14142868b5106ee157c27684d4821f03540878113078613fc28285090a1a2d447e28379092605ec23d820102c601dc0a04113835a035426a90f91f6a05ec0489105001a0d6418b8fed06f207ec1ab82d90eb2044c0d7811b1096083474f8d2b1b6e2ffc2ce41af8d6e1ae42ff80b103b106b626a90f90059043e0d6833b1f72043a0d6c3c31ab213fc282850906760c54240820717c63e8a0bac469112e210c8e283b481e3254c0788a1a8207428431d405d8206017410c80c10a5609cc0ba8fe5035a06bc035830d0bcd06be4cd804902ca116c2c78dc3025a41fc0f390ee835b040c295827300d60e8c58881e082eb14ac13982a30092040c02e8219018201ac1a583a3035a125c3d28175035e14341fc83c0835f11f42ca417582ea15c44108476835b0e8c0358d551e520cac0d6410380ba0864060852b00921e140d786950c6e040c1fc4047801a011c0098411047d06b610c8165035a071e29986b70bfe33040e3911310a61bec611405d80ba0304295806b0092072c1a5812d074609cc0f0c3f917f1072e02e806b03961e8c1f6845e839703040a7806b043201240b2852b039602f41e2813d07f1072e3da910680bb0304260821902ca14ac035804900ba29948c8405d85d60adc02e8a3302c22a2202ec05d1b860f9c0f08f7c80bb072c1f3805c8433030402b8d5d06ba464a0e3c4eb0a3608ec4ee40c180920864060852b163e12641fc81c6843304f410c80c1151e229c110851b05e2392a10cc0c111b214ac24c806b0a5609cc10c87a284871e94035422f82523fe2105d0d3229205e429c905083d70fdc43d416d82da085463e41cd87d201aa090c8f70241068e1cc806a833712d40264181882e07320b8c17117c104c62588fab1ea5049e093813082171aec085416d82de413a06ac2a9239d02fe192806a812b132c5d9407390be2eb2035c073165a01ac0d1838f0346281c06a890f012a159c03587d3165229841f9800115ae19dc86e80bf0daa21dc08b899281ab035404a8789034503560398b2d034609ac4878a0701aa2ca456b814982de060206ac1a3012a14942294095940e01cc59680950346052426980d48293052406ac0d515ad052659381a3121e0524594809500d61f4c2b490c71f3a368c20a8859021a21d20a4c1a300d63ada06ac149165201cc0b687d301aa2c6426e414982da243c10a81eb224201cc0cd8aa7164e14543e991bb0b4621cc0a48b0683d701cc2568b2a82db01ac0d18eb702da243c5948181a09e06020b6c06b03460594304816c8337243c0cd816500e601ac0d1816f16521824596419b921e15e42ff81818c3a32e204ac1a3012a281c3ea856900d62c5c0c08f9d0f8e13420c0cb2714c2343443b409595ae281c5308221164e1f4c0c088770336025463881e1881a003204acb27140e060443b819b012a05b60b68b28812b29841108b27012a01ac0d187d30c12122c222816518e2104c6968b0c833712d425b827f16520bac5864181830212b459741818a2a1f4c8dd80d58c3a092a04acb2d00e7281c59784ad00e6298404a87d3177e176c8b7890e80e72cbc22080d5012a119c03581a30fa6281c28a890f1f7a12b403180730aae1a840d3860509be082410a8ad7052e431c0f58165130d0356503890f012a119c4c985150fa63ef43c84095812a068c000800d034610340f0409588ce01ac0d18095001a103c208840d161a21dc59383f300f60a6c17585670e86418458b8c8901ca035204acad7121e264c5978095054102fe2a8819a80d7281c0358ad70ac6156c0c08b290abe30f44c9822f017e060459484c1161a14548578fc72246003205fc5630ab60604594855f187a264c10884c1161a2cbc28a84ab0fa62984487816b048602fc116820b09ee00342078f930c56235c30c8bf2830309244c9806b03022b5a105c20b0ac612ac5e6823b053a180c8c48286849b10ec1824249898a1f4c586890f1b46029e207800c80d72cbc12684c10ac6157c2ad8c3d121e092425587d3140e29844c98b0d0a2a029c107838900d62c9c09e8876849b243c1248b29140e45ec5304249921e092426189b11652068c262800107b21f4c126824f16122c04591424f8346431c554810d140d093609b81a28493)))) (q (q (q (ReplayFast.packedGroup 6 0x8e40cd80c70aaa32fc0b28079015e02dc820800d082222aa057c0c70472155465f8165016e02bc00480c9098a08b4149855101ae074c06a40d786f60df48448fb10755032626282930aa233b40db879719863ec43e440798472046c35b86910aaa10ec05b80c7197e059406484c5015e1b541168293001214ac06b80dd06f601e486f81b71f0a0ef421683f881bb131419f837121921b0a06bc0b7052613141bb833f0d86069c06ac0dd051a02ee05d83c2815f02bc6e18232815f031c08d86b70bfe03542bc816f0c1602dc010800d0d6a104406b80af02361adc063860b0bfe02dc010888e81af0034208843b104d035606380d702de02dc08d86b701aa370c06f88f9095e079206fc00d0822206206bc0c7025a370c2d6905881ab131403d80d51ab23fe206ac07b0536131405e8cc702ca417a069d0651031031e08d86b70cfe140c0b28691147e12bc05b843b01921444257884903d2003205bc11b0d6e19fc3008f03199902d600483b0815f146411840a99f92003204cc8e70365024604c810520820244151409985460264161808b1f7202a403580af1ffa1f02057c2cf0532022c2ad8551012e05f43598110815300241a9409985d602461a982c30115007e00f8ef680ef1454363406f801a219c60e4067845a1544093405b9e263c342018e64809f039c19c806a807b0fcc8e0914880530174012c005044900862bc906502ca02a2009c2250013004c09c8008802700241fa800102850026010800d00b6004c01280090a2200a487c804f080a0f6429686b70d7217fc3c280bd016a02dc0588db919aa336452440298042009400482392296004c1da8443001a1534014852d21de1adc25580f08013002401e804f8982004c1de83c504f21424649403d801243e45dc8021080a003402d8013004a204401e83d9009e22845438b6f18560ebc06985fc809f0f64004800d00b6004c0128811007a225c037841903160cfc7e28393066e058c2128f5502ca43c43394009801a016c0098025102200f47da8759112e008448f8009098a3fe4425807700f20f6413c403d9466211c4f280fb1441002648f8811013200f40eb80090186085c42a403d923e153446b9153024900be520822315a10096012855f06d900968e78151007a0fc413c801383720084072805b001a00941e283c300ce0f642828509005e43e426080d1223a1014139833702ca0df40a5812b0ada328c166884b0026037c288852d184e136c35c80b1159100be02d802507860ee40108029005e0a64088807b075a0f141ec800d1f6a013c11c8d090d6e1afc35c86630bee2e7c05884ab12d5013e7da800d17622ed45d5854d13a602c45108abd18aa26a2012c04f004a02f401080e500b6003487c84c104564474202852904e6054c0ab82a30a1e0eec14283931b4202444258bb910ba390478d83cd0155024629786b70d7e17fc2fb80d7016a1034215404f804200a401280bd01ca016c1398e41009e13140bd8e931aa602cc10680ed0121013e011822e805f0acc05740258252031c3cb837d066e0e2c06683d90196009405e805b004200bc14d804e818f016c26284c1017a00843cb83d9005f024401740af84ea272c783405b815e031c06a805b1ab203ca06ac0af018e035405780c700b6044c3cb80cd06fa0cdc1c582b7221a05fc676411380b6008c079cff901ab01ec15b40c7837202be05783f1239e03547d680f3058902be006854d004202bc25584c1018e08e409683b51ef9031e05784c10956003444b884b176a144c03b83d9018d01de2a685a30ce601dc5d540c7815e158c20083bc815f051401080c7109620443ac80e50d9a15441398e411e62044c19b8951015e328a089c811109621740768d52821f09cc79840c78042031c3668048818f008483f8239001a15b4096852d0d6e17fc331810f076a219c063410f8f0a15443ac8ff9015f00f405782bf1ab503c62ff8663018f110c2e18fc107260ddc19f8407220613dc50d832d1111026651c8a8d173a2ddc68688a4812308e429986b70bfe293451d402f95a229045da89cd19b62eea010c091004200bc1d08144812300bc048832f04ee043a048c099004200bc1d08393005a472c64383f5017a032c06683b702264284012813502f602446958ea901da388a048c17b005a003410e88670026144c5f08241096a21443018fc7091e064c4d9858301623284264857709c100be04c802107420e4c41780ad01220f1401782b7001a02f40bd80c7102208344258d2b1d5203b48508e22818f046c35b85ff03b2035c54583eb01e2312455f402f817a05ec0638135005e04b475440c782ea00342a6817b17622044106884b11ae3aa451983df1441024641780ad013200841d0839307b2031c19b818f02ea00342a68141045a02441488391220a3df40b4414182ea00342a6814102ee2ec4412895903fe19d4880418f80420cdc1ec80ad105e02641d08393056e05dc5d8813503fd05de006854d1f6a05dc2068f7d001a10342a6884b0cb505de0bd81d903b61814360811b10963ab20b4c17b041a212c6658eae815b00840b180ad007e3d5c19b838a82c7382c19b9192815b0084157809902f21aec0a983d5066e0ef40568fa2821f00842858337031e0ef204cc0210742026408783f504ee0a8c4ed8144821f145c6cd4099898a) (ReplayFast.packedGroup 6 0xc5c02c418d862e0c0a035c31900d5062e18f806a83130c740354183864201aa0c0c32300d505f6193806a82ef0ca4035405580aa01aa0bac39d00d505ce18d806a82d30cac035416387c601aa0b0c2ff00d5055e1ed806a8193002406441518f8a01aa0a7c21b00d5051e20684288283144c3f64139882602d2032c00900d613042328f5500ca179a098c00d082201e2086c10d009104b6179806a825716dc7f9844f02b208da093c00900e504962ff860b004100160028bb4805f001401740ab800a02aa08dc0051021000e0028002806700140194113800a0e0a088c0051771043e002820c8217001439d4107800a1b12082c0050f9903ee002892881ef001447140f3800a2ec2078c005051d03ae00288c481cf00146ce40e3800a332a06fc00503210376002915481b700145c340d9800a288206ac00514d5034e002899c8183001450940bb800a2d3205ac005126902be0028946815b00144dd40a9800a2bf2052c00516b902660028ad0812b00145c14091800a2eaa041c005156501fe00288fa80f300144564073800a246a037c0051351018e002895c80bb001446e4057800a23c2026c0051c7d01260028bba808f001411a8c81176900ae002802a8053001454b4025800a273200bc0051481004e04a8072800f085452c4005809a0124002800d009a00940a38165000e005c295801302361adc2ff81b10d72144407580b0802f0134012814702ca01240038017056e0bac096811b0d7e17dc35e85830d6e1a440378099059223fc3684025804a1b3c0038e3902361adc2ff804d005204b47be816500b90096367804902361afc2fb86b70d220094003804d002e16f402b84c3025a00a40b2909f00c601bc04c84b7008e1b42031c7591ff10176031898500fd015e0248025009a08b414890a90556020c12c905504d213f408588a880930094003804d002e14ac02e800900ae05940528079009204b4294879f0d6e17fc0e380912256112411588210a1d01e6026805d0012015c0528165000e005c03c82b7025a14cc06c804880f302948a3804d00ba002402b8165000e43644cd8078814b013402e80070a5642dc246812d014a12cc08740a5800e013402e800900ae04b429986b718d2158c2af90b7133614ac2468025002e144415b86bb1b8609cc07187cb172607e472189ac80931e7c35e8583146628fc0248a0f12fe041c0474079837e308a024d17f059100962958007009201342b6802500f2029405d84c300ae059408d86b70a2206ec0f986d510c10296261852b0ada046c35b85ff0d721444175800d00ae059464c80b1036101e603c84ad15f501e608d86c10c2a32e400b406380ae05940754025800e01240268017030a02ec1ff811b0d6e144402b816503e6015c0b283ff0092299c50680a90149001e0268079004a001c03c804d0a5600a4004878500ba001402086bb092e0f52003c079009a001c03140a982361adc2f686bd0b06060c1b484e4814b015c0b2800500dd01e6026805702ca00343678079009204f486880a5096e02a461289dc815312dc11f40a594da06245ad4079809a003402b8165002e046c35b8691000a01bc03c8a3f22b628f203cc00d096e1b3c0b9406f82361adc34885ff16b628545ab85792096027455a8215034e16f456e40638012017467480ba809b01e402680171476229c4048063001204b45aa91352299018e03c88a7018601ac02a83ed02361afc2c280f6809b018c03c8bb3027a01340608a8f22661adc331800900f201bc5aa404d80f204f45cf800d081a2ecc256804c80df01bc5bc406382361b0430a8079002e32e457b40298a5602940c6401780c6005c2108029056e14444a288c7105206ac11e4063928a018c02e811b0d7a160c01480dd00ce01ac00b8f951285018e4a280170a22002409685330d6e247420980628053037446f811b0d6e17fc05788fc804b14ac0048028802f005c06e802502361adc2ff852b01a602f405680a9048202d40b280a58982002405240a981ba005c054811b0d6e17fc06980bd004a02b400286bd0bb61ae428888cb11a6236c2a7825b11a20024113806a81a703740548005002e009408d86b70bfe1ae4295851110c605940d891cf092e3d540698815119623442a7825a81a70374054811b0d6e17fc00b800510c605940d8852b239e125c7aa80250af202d440c40ad81a6205200bc0a901ba005c05680bb801214ac03580050626125c13b85e6815b02b408d86b70a2202d44cf88d0816b00940c6816502361adc2ff824101861de2056c0251051005e2a880a9052216f485482ab22e6037401280a90a5602b400b912d02ca07d405a856b05ae019405d40b5804a28cc40e823e815b046c35b85ff0a56130448980ad0f0a28cc80a9074804b01e449f802505d6046c35c8511001a448c48e4025804a248c08d86b90a2227b2012c0a90a56002401240af8af2059409880568153012406d80a90092237c05a80af0012035400b40af815e0862054c04900f202a4295834b01bb01e449f40b5816a030206ac16501aa053c0c0881681ab23440a788e4815328cc0548932815f05940b088f28153053c474407982361ae403c84bb0a2202a203cc0af02361adc33f8079002e05946668b5a818f02f469040af80f202bc56e40b7916e143a057c11b0d82185465c891c80f3)) (q (ReplayFast.packedGroup 6 0x7c02680490176064407880170a2a1b1c0528fcd0682440c04a401f80f600c400b801f023500c600e852700be00dc01884c3002e1304024801901be00ec2098a3315920c1c0564031806e156c00e804b001213140bd86a700620d343cd81308097041c0578017000a03c46d1403b827201ca01bc03b006e066c0574037807600dc07b804b00e602d4209805c809700ec002804b14660434564404b802e00ec01b80f70096041c2ea404b807600dc07b800501e2128c041403b803a31a483a8165006e007463481050746046c1fc83951ae6003402a80bb009a017201bc009018600241fc8395001a06440a38f4b031235e2018c049000a043c848401f812a024403c8d0d00510076018801d006e05c400f803580120ea2018c4d5006e00740b8801f0012038c00681911ee60684052401f8986125c3c6806500fd007607184d500de007c00e80091b26473a00ec009006a002400e8080803f007c0378009007600c41998335158629fc01a403b80de00dc7f2845b007602248c881c080773f940378009006b0034024835503223da41a080a48063009408880370092110400f806f001203ec0b38031094a1a4c34886310d4211cc01a84df00920444037800901f607140508c5d1d420dac3d040358092002407d84a50d2e17cc6dd8c4f1b9a0664057403188a2069c0d480311b76374c6ec803b00960b6c0c786290c66018404f8de1071a06341e880e11b5d00c622881c31d423a9401a804b05b6063c314863300c2027c0188eab01fe3aba018c00907e217940708ea71d5e38941e88132803f01bc00480fb006e044402480dd09aa038c2208ce10062463c2308eb107e2142411583c3026202143c7801f0386378a018c049088200247f280cf1e0207740fa83510062030409380d301be46c42de80d4819f00241a880a1232a00c2050c009024e083c069406f806e125c05084d501c63ac40378d8f08c101be0888497015e3d8c0b080d902d601ba050c111092e3f9418880af019e058405080d8819f033c6b640a19fca0c4401b849700ca02bc05081ab02ca009410782410c060a040d280cf80aa046a050c49700ff0e8c082810b1eb501960688bc300ca0fe201bc493006e0444002843900fe005c0578c4d033612d434286050af2026405080ce80ff001421c810f02f603cc00b8c5b08ae21e434281310c0a01ec017823a80bb01742ea807e811300241aa8088803300940578019013102ae001802c808f011c055414783223d72047d0ed011d040e1cd80b9828e0032059c15717b5010e09b848f0756123c2458179000214f409b8569048611fc05c81b50486135c1f28f9d020603240a580b303da078c0ea81df0085032608f80c9001906d624780010a7a090c26b81b5001a0f9408f81b2836b123c000853d048611fc45e81b48173123c000853d0486135c23f88bd06f202e40dac3ef078502ce0bd814b01663a3a0d9c05b02fa259a0bcc2a30a0a14f41de41539f22054c8ea40c389ae0eac1bb4067a2a22dfa001c0670006027606e80050366189c024843b002e31340574067802e012425680dd000602a40988515177e030c2f1822d00ce044404e81a70cba3f2a061c003002e04c406e80c302f106ce09881d082f3454c0144057a2a6015a0a7ce711ee2100c7b341159b9e399c08a8e00824338f479280ed1a9d044e7878d4f03123c5a06fc0d300e60304183808281af118426681788157005c06b80ab02d602ba06bc0ab0972154406b919100f5035e00680df01ae03e620780a481bf32642b6800901be09dc0a740df852a154421940d7801a15340558295002e02a428a8b8f0aae00a411682110c2a17cc15d407580ea01ea067c02901ea02ba03ac075008e000c26340758aa2464403a40478abe000c02340ab8006009203dc003056d01d6001802c803f037c60c40038092000c0068095075e00ac00280f90aa2144c14a862b014a131403d800901ad000e0678551005600142898295001a007c145859b0512069c10f8049087606cc08986930a9a000c05585c8803f033c015800500ea23dc0da801f00e2008c09081b7025a02920dbc0cf027a0a540da800d0c7e09541a9805a803f032c00f411386c6029203ac50d052a0a340db836700ea3e12067c00d019e041c0488049014a0d040158005002e153405284bb00ee3f347c08094819f02446c2856d001a033c07c800902ea02541ca89de81570ebc04a402b80560034175804901560294207854b002e14542ab8615015232e405740ab801a04f402482eb015642dc1d18105032202941a083531ec902ae0dc805f027a130c14a811101c6135408e8273002a3ccc0558419022506e609e804905d606e408880e3014a0e0434886a10342023a0dcc4ff216e16920d0c39b012103260d08f1e812f002426280c905d6025c1d58960812f131403d829b036e025c0fc91a0836b154414d81b3898a10cc6614171806e1b4c24b81708363383470784031bdd05c601b84c301c613546718c8a806f00dc2498171054e038c26a8ce2806f001407b80af022206ac01b801682e3044400281ab002e05c401241af9e92060c79f40c38186046a0d6cd7d106634720d5c137023604f4061c017018601e20d0cf270806399a0cdc00502de005a0c9c137034106460488419012902ee206840f0175063e18b82f880b3) (ReplayFast.packedGroup 6 0xfd4001405980022b7202bc00113e501462478002809b000410e404b8922000a024c53d0005011e2a28002808b150c001404380022be2020c00115e500fe2db831480773e844cc403780020512019c00104d900c61978002804f009c61b80331c7a3c9c01d8f2507961fba013c003008600cc3d18779006e00c40de82931e521244022816f1d1e3efc0bf8027007e01046a78dcf022a024c036908f00b101160198808806f010c022803703d6000a022c001006630ec734404380763c946a781771e1d00c601980308077000c1f98037801a00cc0158f26806700cc01b84d7022500de001803702420fcc0008037029603240a240378002000c6a790a11c0203bc79283f3028500ce00180010066353c8508e0101de3c941fb81428067000c6a78e3d01da0fd47924031800209ec72d4029800206141094021801a1de40008927000a24dc20c840d004224341ef8185084d00868b98945124e237c28a8005126e12b40108829082a040c014800912390086006803111fa25142569173124e237c28a8005126e103420c80b1075e155c7cd8fc70c26008448e4031928a12b48b9892711be14540028937006224741df85f518a20032018c92711be145400289370012025c0ab81751a3e20a2017c00102f604d40c2821d1d0d00163678003006214c44a18033127e001448e84bb128a144c01b802e806300cc49f8005006100ce001832f0006001448e8567001602344a181a3124e14740b08032806f00142364033928a199c220808e80170fcc001400580060fcc0018567000a02344a180090ef213543338943124e0c4c0b1800a800b237c49f80050ef100be333824c800b0024019802f00060fcc53f8829006e0c34002403780022434228817b118e3c0c0c2821d18a6045a017c001000600cc1f9892702c6127c2b3890d08a212d48198ceb11fa05ec7818d29086205f40174033803212d40ba89270a2a02e2018c91d025a11b47018944805f000425a8051041241040c2401980022bcc5198019173e200c49b805504510066001801f045600bc44a82eb0766442c224801913fe091424e820a805f00040018803005a00bc49b821d00aa0672017c00115e6085449b402d805a1fbc0ab8802805b058c0e68b70803f000409f4011800227da005c1611ec10006001800b0086000429e83f5003e0c4c121400b8006002c00083f5003e0f94007c011001e3d1a008c0111aca01ac6b6400f9eb606246bb400b800600bc01880010a6e003c0058483020202dc2848487040a40e2005c003001e04dc006802f058600041fa8537006231cc2b484d70116002c016830d074a3614174400b80060004017853700620fd408f83c323d614242868ef300164422007c00300020fd4189800e805b06b458a817d029d003e006800f003f000c00083f5026e0eaa007c003005e00041fa8031026e00b4033800f00fa135402280fd002305f40c18f3c801f000c2b4802f058600c4639800107ea00440078f9d026e0a64016806700560b3c29b801f019603341dd811f02ba00cc828812b09aa328402280fd0cce05f40d74033898e08ac180815901ad007e1e18ef3000600c4639800107ea0394091801e8023000c09b800107ea0a64017802d00560b3c29b803118e603942b480d11b0a330c0bd801107863e7c779812f06e6007e0d681b101d2007a008c3bb02520df42ad815d02be004465088c6805f000c01980310ad2150427f83c3000200bc0064033800600c463a800123de15a42a084ff07860a642e383f5026e0e8c1b7800d023e016c4b381891e3900c6001829900020fd409b85690a7a010c151803102320e8a018c00300020fd429e804304860c4400691eb005f000c1fa824309ae047c0d980c8805b00b46b18d7500d635aa016c02d02fa060c79d402d9e8a06247ac402b9462200a012cd471d1a067c76e401f9ca2060c72c401d9a7605dc76f401980060cbc1d140179eb23db40c08d74800b0d84001856707e60ef40278f8f074d000e08d8019002e00740018099000a01e405480e704dd001600c800500560bac0528099014e001400c84b7002e240c44a40198066003406d8019004a03e400f80170a2a153407186a4803f005c00c8025012a153428a85a10b06001400f8191014a3e0c1c981a3200e31a200fc54d00ee3f340248c1d0149006600c854d003a001400484c1008e04c400f8063177e160c075821d09ca0e4c0a8401f855a160c002802d02ca357408882a10091006600c801f013100b6108800505f6160c0e78f8300d20e4c0ca401f8262103c0028025002e029480f81650af2180c17d82110392012200cc019002d001604e800d00ea00b400f8031012200bc00b80f1000a029425d840f19f61982018c07501e2001400f80a5012a144c08d83df160100b600e80ab002e007c00280a5013204b4018401f813a005c00f802d003a001409286a119860e4c25a80e709c900ce00e80a880630314057402d80ea0262014c1750165007e016801d801a007400f813d002e06ac03c8cb50131007600f801d0092005c0d5855119d2001421d8bd1015d00760128031003a007c014852700be04c42a681ab002e145406d80328053005c06d81310a9a007c0d58028806304f400f40299242015a00fc095003e00340c88031012200a4206817507fa046a00fc009001a))) (q (q (ReplayFast.packedGroup 5 0x2fdc342867f0c2a1a842728cb90081005600e804b0002014c010806300fa01140fb84ff002a009c0c389dd151e05bc0638be0804b0074796804b00a60084017807d004a009e5d78a93176e45ec51e40258002007402981f703f63cbc04c8df8803b000400e801300c601b402284fd0122009c1d3804d092a41c401e401d80ba0114031801380320eac0ba80268003000402e806b00a2011403180348003008400080430026085400e8ee48027004c0008a3d00860084025802382922eba009c001008628f4010806d006a05240188bae8003000403480470abe13f422e8001008e017c03485610abe0084014811d1725000600980210002135404340138026012c0108001007e28ba009c0970003080c1028059032e008c0008ee90026125418780951dc1004e76e8ee5032e056c01181fd009600a47e5831501ca242c03d4001840601640cb815b03fa008404080011f96026c02580e51fd2080c10280210f0204ec01288cf002601ec04483c703dd026e224849480b307f402f807d008a00d42b0855f0096054c014404180820e6c0048058812f008400a8187006a01f453d800102c20b9c7704087802a021c04d40938752009a043c08708de191a047cb57147a2ebc02184b702d900a60bd81350051014e028806a806b00d40178313012500d6035802f006a11e41d58027011e05a45024035812600be017806b00a2014a017cf2b005e014c04b8035004d025e1c9809700960cf204bc021195a2e942118a3d1b462eba029c0910756009a017c4d500a63c646fc8f2f1e5a008404a802f0956157c2b180450026140402f820317d2028c78280f5011100be017802103fa3cbc04b80450a02017c1018fe91e0a3f2c0098e9102de022204ac04b02c2025204bc56103fa00bc0fb815280a73cbc796809700be01142af856106260c5404c804b0b6e014c01740979e5e3cb404b809986260c5402585b71746199a04bc19700460c5204ac4cb1701024e0498d4b02ee3c2a049c17303023522048c0911aa205f47884091817e05a46a4408f804e05a469d408999a20042041c08f012202240c48082812305cc0bb8d3e811f34f477581811ddd02360ba8018802f005c0468d6b031635e2046c16903063d72003ca7f062900060008006800705e4001403d807a000a045c193000502260ce8002810b00040a640838212000a040c001030901fe000814280fb21ec001407b80022b9203cd03f000501de6af800280eb3f0c00140739912000a037c575000501b67db800280d73ea400140698a8e000a033c53f0005019629d800280c7159c00140618a6a000a02fc52500050176291800280b7) (ReplayFast.packedGroup 4 0xc41d68505001a153401580151466445c51d8a330a26288c1688a14802b00540128ac8802b103460785150a9a005420c83df18ad00ae00984ab007500968328fc7044614542a682e51f92245459a8b4909f22d1a00cc017017a003c00480310f7e1e8c4438c0f001a10343364017801e016c1e2400f802e003c02f80190003008c1de801f0a0a003c01580030046004c000807900e50006282800f00be14342ca802b00ee008c026800101020092000c023001e0134282805f0a1a16540428000803301d400c402b8032005e2108003062600bc0068033002e00ac010802d00aa02346b9403388420eaa017c4210756008c0018313003900a62078c0e8003020c000402780c20002011c0490001000e00080230092000c1de804f076e008c028830c800700040118049004e29fc8fb800300a2019400f8ceb17fa02040414027804601441d3402592de227443e902e8047022c03f401d8676001a00acabb1b4623d2009c06300fd003e0198000800f00040278049001d0006000805b0026002c000c025003a000402981fb002a01b40fb8023000e39fa011cba516fe0f7c4064015803a014c010804b002a28f40118042802b007400a800104120084014802714660024049839b142900a600a801d00962e7c004809307362d52013c16f096a)) (q (ReplayFast.packedGroup 3 0x2c02d80390626001a000c3bd000200142a8801309fe143403a806700b6000c01b834300720072000c02300020ef41db83b90a120f140138009006200142a880131b22003400d8071098e32648c0400d80460f141de8245003d001600b800f0062002400a805b078a00347e980bd002200140b78acb00522d52008c0250a9a008451d81550021005e0078031002601bc004801500b60f1421a800d017a00847e98393002e0064012c40f142900662a68019028228ea00cca3502aa015a00bc0170baa153455788d6802f155420782410c06174c047909d16a90056007805b077a006401b8017017a003c004801300de) (ReplayFast.packedGroup 0 0xa004c001801f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28182 : (runProg 6 (evenMask 217) (s28182,get4 s28182 0) p28182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h56 h63 h64 h68 h76 h80 h84 h87 h90 h98 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u16 := (R u80 Z758 80)
  have u23 := (R u87 Z1129 87)
  have u42 := (R u106 Z2136 106)
  have u111 := (R (R (R (R (R Z2453 u79 79) u103 103) u107 107) u109 109) u127 127)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s28182 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4887 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5357 u90 90),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2308,Z6100,Z2308,Z2308⟩,⟨Z3566,(R Z7132 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z5008 u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1470 u30 30),(R (R (R Z5487 u63 63) u109 109) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2658,Z6468,Z2658,Z2658⟩,⟨Z3778,(R Z7512 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z621,(R Z5116 u84 84),Z621,Z621⟩,⟨Z1779,(R Z5655 u109 109),Z1779,Z1779⟩,⟨(R u121 Z2957 121),(R Z6741 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4191 u90 90),(R Z7732 u52 52),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨(R Z915 u90 90),(R Z5238 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1984 7),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3327,Z6884,Z3327,Z3327⟩,(R Z4773 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4913 u84 84) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1239 57),(R (R Z5388 u90 90) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2454,Z6188,Z2454,Z2454⟩,⟨Z3617,Z7211,Z3617,Z3617⟩⟩,⟨⟨(R u1 Z389 1),Z5040,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1556,Z5521,Z1556,Z1556⟩,⟨Z2735,Z6532,Z2735,Z2735⟩,⟨Z3827,(R Z7545 u98 98),Z3827,Z3827⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5158 u84 84) u107 107),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1825,Z5688,Z1825,Z1825⟩,⟨(R u57 Z3034 57),(R Z6795 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4375,(R Z7755 u28 28),Z4375,Z4375⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5278 u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2067,(R Z5843 u117 117),Z2067,Z2067⟩,⟨Z3384,Z6903,Z3384,Z3384⟩,(R (R Z4797 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4944 u90 90) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5417 u63 63) u90 90) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2518 57),Z6268,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3658,(R (R Z7254 u28 28) u111 111),Z3658,Z3658⟩⟩,⟨⟨Z446,(R Z5067 u84 84),Z446,Z446⟩,⟨Z1637,(R Z5560 u109 109),Z1637,Z1637⟩,⟨(R u126 Z2815 126),Z6600,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3864,(R Z7590 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),(R (R Z5183 u84 84) u117 117),(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80)⟩,⟨Z1879,(R Z5727 u109 109),Z1879,Z1879⟩,⟨(R Z3119 u122 122),(R Z6834 u68 68),(R Z3119 u122 122),(R Z3119 u122 122)⟩,⟨(R (R Z4635 u109 109) u117 117),(R (R Z7806 u52 52) u98 98),(R (R Z4635 u109 109) u117 117),(R (R Z4635 u109 109) u117 117)⟩⟩,⟨⟨Z1079,(R Z5299 u117 117),Z1079,Z1079⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),Z5930,(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,⟨Z3445,Z6976,Z3445,Z3445⟩,(R Z4827 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4972,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1389,(R (R Z5453 u63 63) u127 127),Z1389,Z1389⟩,⟨(R (R Z2610 u98 98) u122 122),Z6404,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3733,Z7337,Z3733,Z3733⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R Z5088 u84 84),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u1 Z1672 1),(R Z5619 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6709 u52 52),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,⟨(R (R Z4019 u76 76) u109 109),(R Z7690 u28 28),(R (R Z4019 u76 76) u109 109),(R (R Z4019 u76 76) u109 109)⟩⟩,⟨⟨(R u65 Z856 65),Z5209,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1929,(R (R Z5790 u107 107) u109 109),Z1929,Z1929⟩,⟨(R u126 Z3203 126),(R (R Z6859 u68 68) u98 98),(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨(R Z4739 u76 76),Z7829,(R Z4739 u76 76),(R Z4739 u76 76)⟩⟩,⟨⟨Z1116,(R (R Z5331 u90 90) u107 107),Z1116,Z1116⟩,⟨Z2250,(R Z6016 u68 68),Z2250,Z2250⟩,⟨Z3515,(R Z7035 u111 111),Z3515,Z3515⟩,(R (R (R Z4858 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1182,(R (R Z5364 u90 90) u107 107),Z1182,Z1182⟩,⟨Z2318,Z6120,Z2318,Z2318⟩,⟨Z3589,Z7154,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z306 7),(R Z5023 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1496,(R (R Z5493 u63 63) u127 127),Z1496,Z1496⟩,⟨Z2665,(R Z6488 u52 52),Z2665,Z2665⟩,⟨Z3786,(R Z7519 u111 111),Z3786,Z3786⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5123 u84 84) u117 117),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1791,(R Z5659 u117 117),Z1791,Z1791⟩,⟨(R u121 Z2961 121),(R Z6752 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4231,(R (R Z7739 u28 28) u52 52),Z4231,Z4231⟩⟩,⟨⟨Z932,(R (R Z5246 u63 63) u127 127),Z932,Z932⟩,⟨(R u7 Z1992 7),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3351,Z6889,Z3351,Z3351⟩,(R (R Z4780 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1250 57),(R (R Z5395 u90 90) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6208,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3632,(R Z7217 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5050 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1579 u23 23) u63 63),(R (R Z5531 u63 63) u127 127),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨Z2744,(R Z6548 u28 28),Z2744,Z2744⟩,⟨Z3832,(R Z7561 u111 111),Z3832,Z3832⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5165 u84 84) u109 109),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1833,(R (R Z5697 u63 63) u127 127),Z1833,Z1833⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6802 u68 68),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨Z4427,(R (R Z7761 u28 28) u52 52),Z4427,Z4427⟩⟩,⟨⟨Z1030,(R Z5283 u107 107),Z1030,Z1030⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z3412,Z6911,Z3412,Z3412⟩,(R (R Z4804 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1358,(R Z5422 u107 107),Z1358,Z1358⟩,⟨(R u121 Z2542 121),(R Z6284 u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3668,(R Z7266 u98 98),Z3668,Z3668⟩⟩,⟨⟨(R Z465 u42 42),(R (R Z5073 u84 84) u90 90),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1643,(R (R Z5571 u63 63) u127 127),Z1643,Z1643⟩,⟨Z2825,Z6632,Z2825,Z2825⟩,⟨Z3874,(R (R Z7594 u28 28) u111 111),Z3874,Z3874⟩⟩,⟨⟨(R u1 Z814 1),(R Z5193 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,Z5733,Z1894,Z1894⟩,⟨Z3124,(R (R (R Z6840 u28 28) u68 68) u98 98),Z3124,Z3124⟩,⟨(R (R Z4671 u63 63) u127 127),(R Z7811 u98 98),(R (R Z4671 u63 63) u127 127),(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨(R Z1098 u30 30),(R Z5308 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2194,(R Z5964 u68 68),Z2194,Z2194⟩,⟨Z3451,(R Z6989 u111 111),Z3451,Z3451⟩,(R Z4838 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4983 u109 109),Z247,Z247⟩,⟨Z1393,(R Z5460 u117 117),Z1393,Z1393⟩,⟨Z2626,(R Z6420 u98 98),Z2626,Z2626⟩,⟨Z3741,(R Z7367 u111 111),Z3741,Z3741⟩⟩,⟨⟨Z548,(R Z5095 u84 84),Z548,Z548⟩,⟨(R u65 Z1701 65),(R Z5626 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2939 57),(R Z6719 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4087 u107 107),(R Z7696 u28 28),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩,⟨⟨Z873,Z5216,Z873,Z873⟩,⟨Z1939,(R Z5796 u107 107),Z1939,Z1939⟩,⟨(R u126 Z3303 126),(R Z6865 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩,⟨(R (R Z4747 u76 76) u117 117),(R Z7841 u111 111),(R (R Z4747 u76 76) u117 117),(R (R Z4747 u76 76) u117 117)⟩⟩,⟨⟨Z1123,(R Z5340 u90 90),Z1123,Z1123⟩,⟨Z2260,Z6032,Z2260,Z2260⟩,⟨Z3524,(R Z7043 u28 28),Z3524,Z3524⟩,(R (R Z4871 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u56 Z1197 56),(R (R Z5369 u90 90) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u62 Z2358 62),Z6136,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3595,Z7179,Z3595,Z3595⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5030 u109 109),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u126 Z1530 126),Z5501,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2706,Z6500,Z2706,Z2706⟩,⟨Z3803,(R Z7527 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R (R Z5139 u84 84) u107 107),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5673 u107 107),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6757 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4277 u90 90) u107 107),(R (R Z7744 u28 28) u98 98),(R (R Z4277 u90 90) u107 107),(R (R Z4277 u90 90) u107 107)⟩⟩,⟨⟨(R Z943 u23 23),(R Z5254 u117 117),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u7 Z1997 7),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3359,(R Z6893 u98 98),Z3359,Z3359⟩,(R (R Z4786 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4928 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1277 121),(R Z5401 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u80 Z2499 80),(R Z6228 u52 52),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3641,(R Z7238 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z421 65),(R Z5058 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u87 Z1590 87),(R Z5538 u117 117),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u62 Z2780 62),(R (R Z6560 u28 28) u111 111),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3841,(R Z7566 u52 52),Z3841,Z3841⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1849,(R (R Z5707 u63 63) u127 127),Z1849,Z1849⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6811 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R Z4539 u117 117),(R (R (R Z7766 u28 28) u52 52) u111 111),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩,⟨⟨(R Z1049 u23 23),(R (R Z5288 u109 109) u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u57 Z2097 57),(R Z5858 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3422,Z6920,Z3422,Z3422⟩,(R Z4808 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z4958 u109 109),Z158,Z158⟩,⟨(R Z1364 u28 28),Z5431,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2560,Z6356,Z2560,Z2560⟩,⟨Z3690,(R Z7276 u52 52),Z3690,Z3690⟩⟩,⟨⟨Z497,(R (R Z5077 u84 84) u90 90),Z497,Z497⟩,⟨Z1650,(R (R Z5586 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2837,Z6656,Z2837,Z2837⟩,⟨Z3878,Z7623,Z3878,Z3878⟩⟩,⟨⟨(R u1 Z827 1),(R Z5197 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5739 u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6844 u28 28) u68 68),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R (R (R Z4717 u63 63) u117 117) u127 127),(R (R Z7817 u52 52) u98 98),(R (R (R Z4717 u63 63) u117 117) u127 127),(R (R (R Z4717 u63 63) u117 117) u127 127)⟩⟩,⟨⟨Z1103,(R Z5315 u90 90),Z1103,Z1103⟩,⟨Z2207,(R Z5984 u68 68),Z2207,Z2207⟩,⟨Z3458,(R (R Z6999 u28 28) u52 52),Z3458,Z3458⟩,(R (R Z4845 u76 76) u117 117)⟩⟩,⟨⟨⟨Z270,Z4995,Z270,Z270⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5474 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2634 u52 52),Z6436,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3758,(R Z7390 u52 52),Z3758,Z3758⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5100 u84 84),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1718,(R Z5634 u117 117),Z1718,Z1718⟩,⟨(R u57 Z2944 57),(R Z6726 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4123 u84 84),(R (R Z7709 u98 98) u111 111),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨Z882,Z5224,Z882,Z882⟩,⟨Z1954,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1954,Z1954⟩,⟨Z3318,(R (R Z6872 u52 52) u68 68),Z3318,Z3318⟩,⟨(R (R Z4754 u76 76) u84 84),(R (R Z7846 u52 52) u111 111),(R (R Z4754 u76 76) u84 84),(R (R Z4754 u76 76) u84 84)⟩⟩,⟨⟨Z1127,(R Z5346 u90 90),Z1127,Z1127⟩,⟨(R u106 Z2279 106),Z6052,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3531,Z7082,Z3531,Z3531⟩,(R (R Z4876 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4907 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1203 u23 23),(R (R Z5383 u90 90) u107 107),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2402,Z6168,Z2402,Z2402⟩,⟨Z3611,Z7202,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1542 126),Z5509,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6516,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3823,Z7535,Z3823,Z3823⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z5144 u84 84) u117 117),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1819,(R Z5682 u109 109),Z1819,Z1819⟩,⟨(R u57 Z3021 57),(R (R Z6769 u28 28) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4315,(R Z7750 u28 28),Z4315,Z4315⟩⟩,⟨⟨Z971,Z5262,Z971,Z971⟩,⟨(R u56 Z2042 56),Z5838,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3376,Z6897,Z3376,Z3376⟩,(R (R (R Z4791 u76 76) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4935,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1296,(R Z5406 u90 90),Z1296,Z1296⟩,⟨(R u57 Z2509 57),Z6252,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,(R (R Z7249 u28 28) u98 98),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z428 65),(R Z5062 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5552 u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6576,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3860,Z7584,Z3860,Z3860⟩⟩,⟨⟨(R u7 Z723 7),(R Z5178 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z5720 u107 107),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z3114,(R Z6825 u68 68),Z3114,Z3114⟩,⟨(R Z4603 u107 107),(R Z7799 u98 98),(R Z4603 u107 107),(R Z4603 u107 107)⟩⟩,⟨⟨(R u87 Z1060 87),(R Z5294 u117 117),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5868 u63 63) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3430,(R Z6957 u52 52),Z3430,Z3430⟩,(R (R Z4818 u76 76) u109 109)⟩⟩,⟨⟨⟨Z163,Z4967,Z163,Z163⟩,⟨Z1372,(R (R Z5442 u63 63) u127 127),Z1372,Z1372⟩,⟨(R Z2586 u52 52),Z6387,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3718,(R Z7285 u52 52),Z3718,Z3718⟩⟩,⟨⟨Z514,(R (R Z5082 u84 84) u90 90),Z514,Z514⟩,⟨Z1659,(R Z5600 u109 109),Z1659,Z1659⟩,⟨(R u56 Z2888 56),(R Z6680 u111 111),(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨(R Z3995 u76 76),(R Z7641 u52 52),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5202 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,(R Z5748 u117 117),Z1924,Z1924⟩,⟨(R u126 Z3195 126),(R Z6852 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨(R (R Z4735 u76 76) u90 90),(R Z7824 u111 111),(R (R Z4735 u76 76) u90 90),(R (R Z4735 u76 76) u90 90)⟩⟩,⟨⟨Z1112,(R (R Z5323 u90 90) u117 117),Z1112,Z1112⟩,⟨Z2242,(R (R Z6000 u68 68) u98 98),Z2242,Z2242⟩,⟨Z3503,Z7021,Z3503,Z3503⟩,(R (R Z4851 u76 76) u109 109)⟩⟩,⟨⟨⟨Z292,(R Z5003 u107 107),Z292,Z292⟩,⟨Z1447,(R Z5479 u107 107),Z1447,Z1447⟩,⟨Z2645,Z6452,Z2645,Z2645⟩,⟨Z3763,Z7497,Z3763,Z3763⟩⟩,⟨⟨Z599,(R (R Z5111 u84 84) u117 117),Z599,Z599⟩,⟨(R Z1736 u42 42),(R (R Z5646 u63 63) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 Z2948 57),(R Z6736 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R (R Z4159 u84 84) u109 109),(R Z7716 u52 52),(R (R Z4159 u84 84) u109 109),(R (R Z4159 u84 84) u109 109)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5233,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R (R Z5806 u63 63) u107 107) u127 127),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z3322,(R (R Z6878 u68 68) u111 111),Z3322,Z3322⟩,⟨(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R (R Z7852 u52 52) u111 111),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127)⟩⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),(R Z5352 u90 90),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6076,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3547,Z7096,Z3547,Z3547⟩,(R (R Z4881 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5359 u90 90) u117 117),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2310,Z6104,Z2310,Z2310⟩,⟨Z3568,(R Z7133 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5011 u63 63) u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1472 u30 30),Z5488,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2660,Z6472,Z2660,Z2660⟩,⟨Z3780,Z7515,Z3780,Z3780⟩⟩,⟨⟨Z623,(R (R Z5118 u84 84) u107 107),Z623,Z623⟩,⟨Z1787,Z5656,Z1787,Z1787⟩,⟨(R u121 Z2958 121),(R Z6748 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4195,(R Z7736 u28 28),Z4195,Z4195⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5241,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3335,Z6885,Z3335,Z3335⟩,(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4914 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2456,Z6192,Z2456,Z2456⟩,⟨Z3618,(R Z7212 u111 111),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5041 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1574 u23 23),(R Z5524 u109 109),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2740,(R Z6536 u28 28),Z2740,Z2740⟩,⟨Z3828,Z7548,Z3828,Z3828⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z5159 u84 84) u107 107),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1827,(R Z5689 u117 117),Z1827,Z1827⟩,⟨(R u121 Z3046 121),(R (R Z6796 u28 28) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4387 u107 107),(R (R Z7757 u28 28) u52 52),(R Z4387 u107 107),(R Z4387 u107 107)⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5279 u107 107),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5845,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3385,Z6905,Z3385,Z3385⟩,(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4945 u90 90),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1341,Z5418,Z1341,Z1341⟩,⟨(R u57 Z2524 57),Z6272,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3661,(R (R Z7255 u28 28) u52 52),Z3661,Z3661⟩⟩,⟨⟨Z452,(R Z5068 u84 84),Z452,Z452⟩,⟨(R u80 Z1638 80),(R Z5561 u109 109),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u126 Z2816 126),(R Z6612 u98 98),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3866,(R Z7591 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80)⟩,⟨Z1885,(R (R Z5728 u109 109) u117 117),Z1885,Z1885⟩,⟨(R Z3120 u122 122),(R Z6835 u68 68),(R Z3120 u122 122),(R Z3120 u122 122)⟩,⟨(R (R (R Z4645 u63 63) u109 109) u127 127),(R Z7808 u98 98),(R (R (R Z4645 u63 63) u109 109) u127 127),(R (R (R Z4645 u63 63) u109 109) u127 127)⟩⟩,⟨⟨Z1082,Z5301,Z1082,Z1082⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R Z5942 u111 111),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,⟨Z3446,Z6978,Z3446,Z3446⟩,(R (R Z4829 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4978 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1390,(R Z5455 u107 107),Z1390,Z1390⟩,⟨(R (R Z2611 u98 98) u122 122),Z6408,(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3735,(R Z7343 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z5089 u84 84),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u1 Z1675 1),(R Z5620 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z6712 u52 52),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,⟨(R (R (R Z4047 u63 63) u76 76) u127 127),(R Z7692 u28 28),(R (R (R Z4047 u63 63) u76 76) u127 127),(R (R (R Z4047 u63 63) u76 76) u127 127)⟩⟩,⟨⟨Z859,Z5211,Z859,Z859⟩,⟨Z1931,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1931,Z1931⟩,⟨(R u126 Z3208 126),(R (R (R Z6860 u68 68) u98 98) u111 111),(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨(R Z4740 u76 76),(R Z7832 u52 52),(R Z4740 u76 76),(R Z4740 u76 76)⟩⟩,⟨⟨Z1118,(R (R Z5336 u90 90) u117 117),Z1118,Z1118⟩,⟨Z2251,(R (R Z6020 u68 68) u111 111),Z2251,Z2251⟩,⟨Z3517,(R Z7036 u52 52),Z3517,Z3517⟩,(R (R (R Z4868 u76 76) u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4894 u76 76) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1193,(R (R Z5365 u90 90) u109 109),Z1193,Z1193⟩,⟨Z2320,Z6124,Z2320,Z2320⟩,⟨Z3591,Z7158,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z308 7),(R Z5024 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1497,(R Z5495 u117 117),Z1497,Z1497⟩,⟨Z2694,Z6492,Z2694,Z2694⟩,⟨Z3787,(R Z7520 u52 52),Z3787,Z3787⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z5125 u84 84),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1794,Z5661,Z1794,Z1794⟩,⟨(R u121 Z2962 121),(R Z6753 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4239 u117 117),(R (R Z7741 u28 28) u98 98),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨(R Z938 u23 23),Z5247,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u7 Z1993 7),(R (R Z5824 u109 109) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3352,Z6890,Z3352,Z3352⟩,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4921 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1251 57),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6212,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3633,Z7227,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1580,(R Z5534 u109 109),Z1580,Z1580⟩,⟨Z2772,(R Z6552 u28 28),Z2772,Z2772⟩,⟨Z3833,Z7563,Z3833,Z3833⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z5166 u84 84) u109 109),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1836,(R Z5698 u117 117),Z1836,Z1836⟩,⟨Z3071,(R (R Z6803 u68 68) u111 111),Z3071,Z3071⟩,⟨(R (R Z4467 u63 63) u127 127),(R (R Z7763 u28 28) u111 111),(R (R Z4467 u63 63) u127 127),(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨Z1032,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1032,Z1032⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z5852 u63 63) u127 127),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3413,Z6912,Z3413,Z3413⟩,(R (R Z4805 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4953,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1359,(R Z5423 u109 109),Z1359,Z1359⟩,⟨(R u121 Z2547 121),(R Z6288 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3672,(R Z7267 u98 98),Z3672,Z3672⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z5074 u84 84) u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u80 Z1644 80),(R (R Z5576 u63 63) u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u56 Z2826 56),Z6636,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3875,(R (R Z7595 u28 28) u52 52),Z3875,Z3875⟩⟩,⟨⟨(R u1 Z817 1),(R Z5194 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1895,(R Z5734 u117 117),Z1895,Z1895⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6841 u28 28) u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R Z4679 u117 117),(R (R Z7812 u98 98) u111 111),(R Z4679 u117 117),(R Z4679 u117 117)⟩⟩,⟨⟨(R Z1100 u30 30),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2196,(R Z5968 u68 68),Z2196,Z2196⟩,⟨Z3452,(R Z6990 u52 52),Z3452,Z3452⟩,(R (R Z4841 u76 76) u109 109)⟩⟩,⟨⟨⟨Z267,Z4991,Z267,Z267⟩,⟨Z1427,Z5462,Z1427,Z1427⟩,⟨Z2629,Z6424,Z2629,Z2629⟩,⟨Z3754,(R (R Z7375 u52 52) u98 98),Z3754,Z3754⟩⟩,⟨⟨Z550,(R Z5096 u84 84),Z550,Z550⟩,⟨(R u65 Z1703 65),(R (R Z5628 u109 109) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2941 57),(R Z6720 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4091 u109 109),(R Z7705 u98 98),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩,⟨⟨Z875,(R Z5218 u117 117),Z875,Z875⟩,⟨Z1942,(R Z5797 u107 107),Z1942,Z1942⟩,⟨(R u126 Z3306 126),(R (R Z6866 u68 68) u111 111),(R u126 Z3306 126),(R u126 Z3306 126)⟩,⟨(R (R (R Z4750 u63 63) u76 76) u127 127),(R Z7842 u52 52),(R (R (R Z4750 u63 63) u76 76) u127 127),(R (R (R Z4750 u63 63) u76 76) u127 127)⟩⟩,⟨⟨Z1124,(R Z5341 u90 90),Z1124,Z1124⟩,⟨Z2261,Z6036,Z2261,Z2261⟩,⟨Z3527,Z7044,Z3527,Z3527⟩,(R (R (R Z4872 u76 76) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4904 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1199,(R Z5371 u90 90),Z1199,Z1199⟩,⟨(R u62 Z2362 62),Z6144,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3596,Z7182,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z335 7),(R Z5031 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1535 126),(R (R Z5502 u63 63) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6504 u98 98),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3805,(R (R Z7528 u28 28) u111 111),Z3805,Z3805⟩⟩,⟨⟨Z652,(R (R Z5140 u84 84) u109 109),Z652,Z652⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R Z5676 u107 107) u117 117),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6759 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4279 u90 90) u107 107),(R (R (R Z7745 u28 28) u98 98) u111 111),(R (R Z4279 u90 90) u107 107),(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨Z958,(R (R Z5257 u63 63) u127 127),Z958,Z958⟩,⟨Z2030,(R (R Z5833 u109 109) u117 117),Z2030,Z2030⟩,⟨Z3372,Z6894,Z3372,Z3372⟩,(R (R Z4787 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4929 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u80 Z2500 80),Z6232,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3642,Z7241,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z422 65),(R Z5059 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5540,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u62 Z2781 62),(R (R Z6564 u28 28) u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3854,(R Z7568 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z719 7),(R Z5172 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1850,(R (R Z5717 u107 107) u109 109),Z1850,Z1850⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6814 u68 68),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨(R (R Z4551 u63 63) u127 127),(R (R Z7767 u28 28) u111 111),(R (R Z4551 u63 63) u127 127),(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨(R u87 Z1050 87),(R Z5290 u109 109),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨(R u57 Z2099 57),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3425,Z6921,Z3425,Z3425⟩,(R (R Z4809 u76 76) u117 117)⟩⟩,⟨⟨⟨Z160,Z4959,Z160,Z160⟩,⟨(R Z1365 u28 28),Z5432,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2570,Z6359,Z2570,Z2570⟩,⟨Z3691,Z7278,Z3691,Z3691⟩⟩,⟨⟨Z503,(R (R (R Z5079 u84 84) u90 90) u107 107),Z503,Z503⟩,⟨(R u80 Z1651 80),(R Z5589 u107 107),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2851 u23 23) u63 63),(R Z6664 u111 111),(R (R Z2851 u23 23) u63 63),(R (R Z2851 u23 23) u63 63)⟩,⟨Z3879,(R Z7624 u111 111),Z3879,Z3879⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5199 u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z5741,(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u62 Z3181 62),(R (R (R Z6845 u28 28) u68 68) u111 111),(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨(R (R (R Z4719 u63 63) u117 117) u127 127),Z7818,(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R (R Z4719 u63 63) u117 117) u127 127)⟩⟩,⟨⟨Z1105,(R Z5316 u90 90),Z1105,Z1105⟩,⟨Z2210,(R Z5988 u68 68),Z2210,Z2210⟩,⟨Z3498,(R Z7015 u98 98),Z3498,Z3498⟩,(R Z4847 u76 76)⟩⟩,⟨⟨⟨Z271,Z4997,Z271,Z271⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5475 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2635 u52 52),(R Z6440 u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3759,(R Z7396 u111 111),Z3759,Z3759⟩⟩,⟨⟨(R Z570 u28 28),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1724,(R (R Z5637 u63 63) u127 127),Z1724,Z1724⟩,⟨(R u57 Z2945 57),(R (R Z6728 u68 68) u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4135 u84 84),Z7713,(R Z4135 u84 84),(R Z4135 u84 84)⟩⟩,⟨⟨Z884,(R Z5226 u107 107),Z884,Z884⟩,⟨Z1960,(R Z5802 u107 107),Z1960,Z1960⟩,⟨Z3319,(R Z6874 u68 68),Z3319,Z3319⟩,⟨(R (R Z4755 u76 76) u84 84),(R Z7847 u111 111),(R (R Z4755 u76 76) u84 84),(R (R Z4755 u76 76) u84 84)⟩⟩,⟨⟨Z1128,(R Z5347 u90 90),Z1128,Z1128⟩,⟨(R u106 Z2280 106),Z6056,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3534,Z7084,Z3534,Z3534⟩,(R (R Z4877 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4908 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1210 87),(R (R Z5384 u90 90) u107 107),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2406,Z6172,Z2406,Z2406⟩,⟨Z3613,Z7203,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z341 7),Z5036,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1546 126),Z5510,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2723,Z6520,Z2723,Z2723⟩,⟨Z3824,(R Z7539 u98 98),Z3824,Z3824⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z5146 u84 84),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1820,(R (R Z5683 u109 109) u117 117),Z1820,Z1820⟩,⟨(R u57 Z3022 57),(R Z6775 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4339 u109 109),(R (R Z7751 u28 28) u111 111),(R Z4339 u109 109),(R Z4339 u109 109)⟩⟩,⟨⟨Z973,(R Z5264 u117 117),Z973,Z973⟩,⟨(R u56 Z2044 56),(R Z5839 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3378,(R Z6898 u111 111),Z3378,Z3378⟩,(R (R Z4792 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4940 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5407 u63 63) u90 90) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2512 57),(R Z6256 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,(R Z7251 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5064 u84 84) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5553 u107 107),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u62 Z2789 62),Z6580,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3861,(R Z7586 u52 52),Z3861,Z3861⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5179 u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1867 u68 68) u98 98),(R (R Z5721 u107 107) u117 117),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z3115,(R (R Z6829 u28 28) u68 68),Z3115,Z3115⟩,⟨(R (R (R Z4617 u63 63) u107 107) u127 127),(R (R Z7800 u98 98) u111 111),(R (R (R Z4617 u63 63) u107 107) u127 127),(R (R (R Z4617 u63 63) u107 107) u127 127)⟩⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5296,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u106 Z2166 106),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3433,Z6958,Z3433,Z3433⟩,(R Z4820 u76 76)⟩⟩,⟨⟨⟨Z164,Z4968,Z164,Z164⟩,⟨Z1373,Z5443,Z1373,Z1373⟩,⟨Z2599,(R Z6395 u52 52),Z2599,Z2599⟩,⟨Z3719,(R Z7310 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z515,(R (R Z5083 u84 84) u90 90),Z515,Z515⟩,⟨(R u1 Z1663 1),Z5601,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2894 56),Z6688,(R u56 Z2894 56),(R u56 Z2894 56)⟩,⟨(R Z3999 u76 76),(R (R Z7650 u28 28) u52 52),(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5204 u90 90) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1925,Z1925⟩,⟨(R u126 Z3197 126),(R (R Z6856 u68 68) u98 98),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R Z4736 u76 76),(R Z7825 u52 52),(R Z4736 u76 76),(R Z4736 u76 76)⟩⟩,⟨⟨Z1113,(R Z5325 u90 90),Z1113,Z1113⟩,⟨Z2247,(R Z6004 u68 68),Z2247,Z2247⟩,⟨Z3505,Z7023,Z3505,Z3505⟩,(R Z4852 u76 76)⟩⟩,⟨⟨⟨Z293,(R Z5004 u109 109),Z293,Z293⟩,⟨Z1459,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1459,Z1459⟩,⟨Z2646,(R Z6456 u28 28),Z2646,Z2646⟩,⟨Z3764,(R Z7499 u52 52),Z3764,Z3764⟩⟩,⟨⟨Z609,(R Z5113 u84 84),Z609,Z609⟩,⟨Z1765,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1765,Z1765⟩,⟨(R u121 Z2954 121),(R Z6737 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4167 u84 84),Z7723,(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5234 u63 63) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1975 u98 98) u110 110),(R (R Z5807 u107 107) u117 117),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨Z3323,(R (R Z6879 u52 52) u68 68),Z3323,Z3323⟩,(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5354 u90 90) u107 107),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2297,Z6080,Z2297,Z2297⟩,⟨Z3550,(R Z7097 u28 28),Z3550,Z3550⟩,(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4889 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5361 u90 90),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2313,Z6108,Z2313,Z2313⟩,⟨Z3570,(R (R Z7134 u28 28) u111 111),Z3570,Z3570⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z5021 u107 107) u109 109),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1485,(R Z5490 u117 117),Z1485,Z1485⟩,⟨Z2661,Z6476,Z2661,Z2661⟩,⟨Z3783,Z7517,Z3783,Z3783⟩⟩,⟨⟨Z625,(R Z5120 u84 84),Z625,Z625⟩,⟨Z1788,Z5657,Z1788,Z1788⟩,⟨(R u121 Z2959 121),(R Z6750 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4211,(R Z7737 u28 28),Z4211,Z4211⟩⟩,⟨⟨Z917,(R Z5243 u117 117),Z917,Z917⟩,⟨(R u7 Z1987 7),(R Z5817 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3337,Z6887,Z3337,Z3337⟩,(R (R Z4776 u76 76) u109 109)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4915 u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u57 Z1245 57),(R (R Z5390 u90 90) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2475 u64 64),(R Z6196 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3619,Z7214,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z395 1),Z5045,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1577 u23 23) u63 63),Z5525,(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨Z2741,(R (R Z6540 u28 28) u98 98),Z2741,Z2741⟩,⟨Z3829,Z7551,Z3829,Z3829⟩⟩,⟨⟨Z683,(R (R Z5163 u84 84) u107 107),Z683,Z683⟩,⟨Z1829,Z5691,Z1829,Z1829⟩,⟨(R u121 Z3048 121),(R (R Z6798 u68 68) u98 98),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4391 u109 109),(R Z7759 u28 28),(R Z4391 u109 109),(R Z4391 u109 109)⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5280 u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5846 u63 63) u127 127),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3386,Z6906,Z3386,Z3386⟩,(R Z4801 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4946 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1352,Z5419,Z1352,Z1352⟩,⟨(R u121 Z2535 121),Z6276,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,Z7261,Z3663,Z3663⟩⟩,⟨⟨Z454,(R Z5071 u84 84),Z454,Z454⟩,⟨(R u80 Z1640 80),(R (R Z5562 u109 109) u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u126 Z2818 126),(R (R Z6620 u98 98) u111 111),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3868,(R Z7592 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨Z1888,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1888,Z1888⟩,⟨(R Z3121 u122 122),(R (R Z6837 u52 52) u68 68),(R Z3121 u122 122),(R Z3121 u122 122)⟩,⟨(R (R (R Z4647 u63 63) u109 109) u127 127),(R (R Z7809 u98 98) u111 111),(R (R (R Z4647 u63 63) u109 109) u127 127),(R (R (R Z4647 u63 63) u109 109) u127 127)⟩⟩,⟨⟨Z1088,(R (R Z5302 u63 63) u127 127),Z1088,Z1088⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R Z5956 u68 68),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122)⟩,⟨Z3447,(R Z6980 u52 52),Z3447,Z3447⟩,(R Z4832 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4980,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1391,(R Z5456 u109 109),Z1391,Z1391⟩,⟨(R (R Z2612 u98 98) u122 122),(R Z6412 u28 28),(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,⟨Z3737,(R (R Z7354 u28 28) u98 98),Z3737,Z3737⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R Z5091 u84 84),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u65 Z1698 65),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z6713 u68 68),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,⟨Z4063,(R Z7693 u28 28),Z4063,Z4063⟩⟩,⟨⟨Z864,(R Z5213 u107 107),Z864,Z864⟩,⟨Z1936,(R (R Z5794 u107 107) u109 109),Z1936,Z1936⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R (R Z6861 u52 52) u68 68) u98 98),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨(R (R Z4742 u76 76) u107 107),(R Z7834 u111 111),(R (R Z4742 u76 76) u107 107),(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨Z1119,(R Z5338 u90 90),Z1119,Z1119⟩,⟨Z2252,(R (R Z6024 u52 52) u68 68),Z2252,Z2252⟩,⟨Z3519,Z7039,Z3519,Z3519⟩,(R (R Z4869 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1194,(R Z5366 u90 90),Z1194,Z1194⟩,⟨(R u62 Z2351 62),Z6128,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3593,(R Z7161 u52 52),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z310 7),(R Z5027 u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1498,Z5497,Z1498,Z1498⟩,⟨Z2695,(R Z6495 u28 28),Z2695,Z2695⟩,⟨Z3789,(R Z7522 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z5126 u63 63) u84 84) u127 127),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R Z5662 u63 63) u127 127),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2963 121),(R (R Z6754 u28 28) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4251 u63 63) u127 127),(R (R Z7742 u28 28) u98 98),(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨(R Z940 u23 23),(R Z5249 u107 107),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u7 Z1995 7),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3353,(R Z6891 u28 28),Z3353,Z3353⟩,(R (R (R Z4783 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4925,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1274 121),(R Z5397 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2497,Z6220,Z2497,Z2497⟩,⟨Z3635,Z7234,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5056 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u87 Z1581 87),Z5535,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6555 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3835,(R (R Z7564 u52 52) u111 111),Z3835,Z3835⟩⟩,⟨⟨Z695,(R (R Z5167 u84 84) u109 109),Z695,Z695⟩,⟨(R Z1839 u52 52),(R (R Z5701 u63 63) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6804 u52 52) u68 68),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,⟨(R Z4483 u109 109),(R (R Z7764 u28 28) u52 52),(R Z4483 u109 109),(R Z4483 u109 109)⟩⟩,⟨⟨(R Z1044 u23 23),(R Z5285 u109 109),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2083,(R Z5853 u117 117),Z2083,Z2083⟩,⟨Z3415,Z6913,Z3415,Z3415⟩,(R Z4806 u76 76)⟩⟩,⟨⟨⟨Z155,Z4955,Z155,Z155⟩,⟨Z1360,Z5425,Z1360,Z1360⟩,⟨(R u121 Z2548 121),Z6292,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3675,(R Z7268 u98 98),Z3675,Z3675⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z5075 u84 84) u90 90),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u80 Z1646 80),(R (R Z5580 u63 63) u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u56 Z2828 56),(R Z6644 u111 111),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3876,(R Z7596 u28 28),Z3876,Z3876⟩⟩,⟨⟨(R u1 Z819 1),(R Z5195 u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1897,Z5736,Z1897,Z1897⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6842 u28 28) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨(R (R Z4691 u63 63) u127 127),(R (R Z7813 u52 52) u98 98),(R (R Z4691 u63 63) u127 127),(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨(R Z1101 u30 30),(R (R Z5312 u63 63) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2198,(R Z5976 u68 68),Z2198,Z2198⟩,⟨Z3454,Z6991,Z3454,Z3454⟩,(R Z4842 u76 76)⟩⟩,⟨⟨⟨Z268,(R Z4993 u107 107),Z268,Z268⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5463 u63 63) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2631,Z6428,Z2631,Z2631⟩,⟨Z3756,Z7379,Z3756,Z3756⟩⟩,⟨⟨Z555,(R Z5097 u84 84),Z555,Z555⟩,⟨(R u65 Z1704 65),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2942 57),(R (R Z6723 u68 68) u98 98),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4107 u117 117),(R Z7707 u98 98),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩,⟨⟨Z877,Z5220,Z877,Z877⟩,⟨Z1948,(R (R Z5798 u107 107) u117 117),Z1948,Z1948⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6867 u52 52) u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,⟨(R (R Z4751 u76 76) u84 84),(R Z7843 u111 111),(R (R Z4751 u76 76) u84 84),(R (R Z4751 u76 76) u84 84)⟩⟩,⟨⟨Z1125,(R (R Z5343 u90 90) u107 107),Z1125,Z1125⟩,⟨Z2262,Z6040,Z2262,Z2262⟩,⟨Z3528,Z7049,Z3528,Z3528⟩,(R (R Z4874 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4905 u84 84) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u56 Z1200 56),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u62 Z2364 62),Z6148,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3609,Z7184,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5032 u109 109) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1536 126),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6508,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3806,(R (R Z7529 u28 28) u52 52),Z3806,Z3806⟩⟩,⟨⟨Z657,(R Z5141 u84 84),Z657,Z657⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z5678 u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6760 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z4283 u90 90) u109 109),(R (R (R Z7746 u28 28) u52 52) u98 98),(R (R Z4283 u90 90) u109 109),(R (R Z4283 u90 90) u109 109)⟩⟩,⟨⟨(R u87 Z961 87),(R Z5260 u109 109),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u56 Z2038 56),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3373,Z6895,Z3373,Z3373⟩,(R (R Z4788 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4931,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1280 121),(R Z5403 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2501 u110 110) u111 111),Z6244,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3644,Z7244,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z424 65),(R Z5060 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1606,(R (R Z5541 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6568 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3858,(R Z7578 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u7 Z720 7),(R Z5176 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1852,(R Z5718 u107 107),Z1852,Z1852⟩,⟨Z3106,(R (R Z6816 u52 52) u68 68),Z3106,Z3106⟩,⟨(R (R Z4589 u107 107) u109 109),(R (R Z7768 u28 28) u52 52),(R (R Z4589 u107 107) u109 109),(R (R Z4589 u107 107) u109 109)⟩⟩,⟨⟨(R u87 Z1051 87),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R Z2105 u42 42),(R (R Z5862 u63 63) u127 127),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3427,Z6955,Z3427,Z3427⟩,(R (R (R Z4812 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z161,Z4964,Z161,Z161⟩,⟨Z1368,Z5437,Z1368,Z1368⟩,⟨(R Z2581 u52 52),Z6360,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3703,Z7279,Z3703,Z3703⟩⟩,⟨⟨Z509,(R (R (R Z5080 u84 84) u90 90) u109 109),Z509,Z509⟩,⟨(R u80 Z1652 80),(R Z5594 u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z6668 u52 52),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z3881,(R Z7625 u52 52),Z3881,Z3881⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5200 u90 90) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R Z5742 u63 63) u127 127),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u62 Z3191 62),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩,⟨(R (R Z4731 u63 63) u127 127),(R Z7820 u111 111),(R (R Z4731 u63 63) u127 127),(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨Z1106,(R (R Z5318 u90 90) u107 107),Z1106,Z1106⟩,⟨Z2212,(R (R Z5992 u28 28) u68 68),Z2212,Z2212⟩,⟨Z3500,Z7016,Z3500,Z3500⟩,(R (R (R Z4848 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z290,(R Z4998 u117 117),Z290,Z290⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5476 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2637 u52 52),(R Z6444 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3760,(R Z7491 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z5106 u84 84) u107 107),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R Z1734 u42 42),(R Z5639 u117 117),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 Z2946 57),(R Z6734 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4139 u84 84),Z7714,(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩,⟨⟨Z897,Z5229,Z897,Z897⟩,⟨Z1966,(R (R Z5803 u107 107) u117 117),Z1966,Z1966⟩,⟨Z3320,(R (R Z6875 u68 68) u111 111),Z3320,Z3320⟩,⟨(R (R (R Z4759 u76 76) u84 84) u107 107),(R Z7848 u52 52),(R (R (R Z4759 u76 76) u84 84) u107 107),(R (R (R Z4759 u76 76) u84 84) u107 107)⟩⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5348 u90 90) u117 117),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u106 Z2282 106),Z6060,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3545,Z7086,Z3545,Z3545⟩,(R (R Z4878 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4910 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R Z5385 u90 90) u107 107),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R Z2425 u63 63),Z6180,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3615,Z7204,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z344 7),Z5037,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1553,(R Z5513 u109 109),Z1553,Z1553⟩,⟨Z2731,(R Z6524 u111 111),Z2731,Z2731⟩,⟨Z3825,(R Z7542 u98 98),Z3825,Z3825⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1822,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1822,Z1822⟩,⟨(R u57 Z3032 57),(R (R Z6777 u52 52) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4355 u117 117),(R (R Z7752 u28 28) u52 52),(R Z4355 u117 117),(R Z4355 u117 117)⟩⟩,⟨⟨Z976,Z5266,Z976,Z976⟩,⟨(R u56 Z2047 56),Z5841,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3380,(R Z6899 u52 52),Z3380,Z3380⟩,(R (R Z4793 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4941 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2515 57),Z6260,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3651,(R Z7252 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z440,(R (R Z5065 u84 84) u109 109),Z440,Z440⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5557 u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2790 62),Z6584,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3862,(R Z7588 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R u80 Z800 80),(R Z5181 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R (R Z5724 u63 63) u107 107) u127 127),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z3117,(R (R Z6831 u68 68) u98 98),Z3117,Z3117⟩,⟨(R (R (R Z4619 u63 63) u107 107) u127 127),(R (R Z7801 u52 52) u98 98),(R (R (R Z4619 u63 63) u107 107) u127 127),(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩,⟨⟨Z1076,(R (R Z5297 u63 63) u127 127),Z1076,Z1076⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),Z5878,(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122)⟩,⟨Z3437,(R Z6961 u28 28),Z3437,Z3437⟩,(R Z4821 u76 76)⟩⟩,⟨⟨⟨Z165,(R Z4970 u107 107),Z165,Z165⟩,⟨Z1375,(R Z5445 u107 107),Z1375,Z1375⟩,⟨(R (R Z2607 u98 98) u122 122),Z6397,(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,⟨Z3722,Z7316,Z3722,Z3722⟩⟩,⟨⟨Z519,(R (R Z5086 u84 84) u90 90),Z519,Z519⟩,⟨(R u1 Z1666 1),(R (R Z5607 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z6692 u111 111),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨(R (R Z4015 u76 76) u107 107),(R Z7688 u28 28),(R (R Z4015 u76 76) u107 107),(R (R Z4015 u76 76) u107 107)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5206 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1926,(R (R Z5752 u63 63) u127 127),Z1926,Z1926⟩,⟨(R u126 Z3199 126),(R (R Z6857 u68 68) u98 98),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R Z4737 u76 76),(R Z7827 u111 111),(R Z4737 u76 76),(R Z4737 u76 76)⟩⟩,⟨⟨Z1114,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1114,Z1114⟩,⟨Z2248,(R Z6008 u68 68),Z2248,Z2248⟩,⟨Z3509,(R Z7024 u111 111),Z3509,Z3509⟩,(R Z4853 u76 76)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5005,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1461,(R Z5481 u109 109),Z1461,Z1461⟩,⟨Z2647,Z6460,Z2647,Z2647⟩,⟨Z3775,Z7508,Z3775,Z3775⟩⟩,⟨⟨Z615,(R (R (R Z5114 u63 63) u84 84) u127 127),Z615,Z615⟩,⟨Z1768,(R (R Z5652 u63 63) u127 127),Z1768,Z1768⟩,⟨(R u121 Z2955 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4175 u84 84) u117 117),(R Z7724 u111 111),(R (R Z4175 u84 84) u117 117),(R (R Z4175 u84 84) u117 117)⟩⟩,⟨⟨(R Z913 u84 84),Z5235,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z5809 u107 107),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨Z3325,(R (R (R Z6881 u52 52) u68 68) u111 111),Z3325,Z3325⟩,(R Z4771 u76 76)⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5355 u90 90) u109 109),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2299,Z6084,Z2299,Z2299⟩,⟨Z3563,Z7114,Z3563,Z3563⟩,(R Z4883 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4890 u76 76) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2316,Z6116,Z2316,Z2316⟩,⟨Z3572,Z7141,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z304 7),(R Z5022 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1495,Z5492,Z1495,Z1495⟩,⟨Z2663,(R Z6484 u111 111),Z2663,Z2663⟩,⟨Z3784,Z7518,Z3784,Z3784⟩⟩,⟨⟨Z631,(R Z5121 u84 84),Z631,Z631⟩,⟨Z1790,Z5658,Z1790,Z1790⟩,⟨(R u121 Z2960 121),(R Z6751 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4223 u109 109),(R (R Z7738 u28 28) u111 111),(R Z4223 u109 109),(R Z4223 u109 109)⟩⟩,⟨⟨Z926,Z5245,Z926,Z926⟩,⟨(R u7 Z1990 7),(R Z5821 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3341,Z6888,Z3341,Z3341⟩,(R Z4778 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4917 u84 84) u117 117),Z35,Z35⟩,⟨(R u57 Z1248 57),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6200,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3620,Z7216,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5046 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1578 u23 23) u63 63),Z5527,(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨Z2743,(R Z6544 u28 28),Z2743,Z2743⟩,⟨Z3830,Z7560,Z3830,Z3830⟩⟩,⟨⟨Z686,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z686,Z686⟩,⟨Z1831,(R (R Z5692 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u121 Z3059 121),(R Z6799 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R Z4419 u63 63) u127 127),(R (R Z7760 u28 28) u111 111),(R (R Z4419 u63 63) u127 127),(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨Z1023,(R (R Z5281 u107 107) u117 117),Z1023,Z1023⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5848 u117 117),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3388,(R Z6909 u98 98),Z3388,Z3388⟩,(R Z4802 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4950 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1353,Z5420,Z1353,Z1353⟩,⟨(R u121 Z2541 121),Z6280,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3665,(R Z7262 u111 111),Z3665,Z3665⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u80 Z1642 80),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6628 u98 98),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3873,(R Z7593 u28 28),Z3873,Z3873⟩⟩,⟨⟨Z811,(R (R (R Z5192 u63 63) u84 84) u127 127),Z811,Z811⟩,⟨Z1893,Z5732,Z1893,Z1893⟩,⟨(R Z3123 u122 122),(R (R Z6839 u28 28) u68 68),(R Z3123 u122 122),(R Z3123 u122 122)⟩,⟨(R Z4659 u117 117),(R (R Z7810 u52 52) u98 98),(R Z4659 u117 117),(R Z4659 u117 117)⟩⟩,⟨⟨Z1089,(R (R Z5306 u63 63) u127 127),Z1089,Z1089⟩,⟨Z2193,(R Z5960 u68 68),Z2193,Z2193⟩,⟨Z3449,Z6988,Z3449,Z3449⟩,(R (R (R Z4837 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4982 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1392,Z5457,Z1392,Z1392⟩,⟨Z2613,Z6416,Z2613,Z2613⟩,⟨Z3739,(R Z7357 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R (R Z5094 u84 84) u109 109),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R u65 Z1700 65),(R Z5625 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2938 57),(R Z6717 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4067,(R (R Z7695 u28 28) u52 52),Z4067,Z4067⟩⟩,⟨⟨Z868,Z5215,Z868,Z868⟩,⟨Z1937,(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),Z1937,Z1937⟩,⟨(R u126 Z3302 126),(R Z6864 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩,⟨(R Z4746 u76 76),(R Z7835 u52 52),(R Z4746 u76 76),(R Z4746 u76 76)⟩⟩,⟨⟨Z1121,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1121,Z1121⟩,⟨Z2259,(R Z6028 u68 68),Z2259,Z2259⟩,⟨Z3521,Z7040,Z3521,Z3521⟩,(R (R Z4870 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u56 Z1195 56),(R Z5368 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u62 Z2356 62),(R Z6132 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3594,(R (R Z7170 u52 52) u111 111),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1499,(R (R Z5498 u63 63) u127 127),Z1499,Z1499⟩,⟨Z2700,(R Z6496 u28 28),Z2700,Z2700⟩,⟨Z3801,(R Z7526 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R (R Z5137 u63 63) u84 84) u127 127),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z5672 u107 107) u109 109),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6755 u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,⟨(R Z4267 u90 90),(R (R Z7743 u28 28) u98 98),(R Z4267 u90 90),(R Z4267 u90 90)⟩⟩,⟨⟨(R Z942 u23 23),Z5251,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u7 Z1996 7),(R (R Z5828 u109 109) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3357,Z6892,Z3357,Z3357⟩,(R (R Z4785 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4926,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1276 121),(R (R Z5399 u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u80 Z2498 80),(R Z6224 u111 111),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3639,Z7237,Z3639,Z3639⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5057 u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u87 Z1584 87),Z5536,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u62 Z2777 62),(R Z6556 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3837,(R Z7565 u111 111),Z3837,Z3837⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1843 u52 52),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6808 u28 28) u68 68),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨(R Z4523 u109 109),(R Z7765 u28 28),(R Z4523 u109 109),(R Z4523 u109 109)⟩⟩,⟨⟨(R Z1046 u23 23),(R Z5287 u109 109),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u57 Z2095 57),(R (R Z5856 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3417,Z6916,Z3417,Z3417⟩,(R Z4807 u76 76)⟩⟩,⟨⟨⟨Z157,(R Z4957 u107 107),Z157,Z157⟩,⟨(R Z1363 u28 28),(R Z5427 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2556 u117 117),Z6352,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3689,Z7274,Z3689,Z3689⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5076 u84 84) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u80 Z1649 80),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u56 Z2831 56),Z6652,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3877,(R (R Z7609 u98 98) u111 111),Z3877,Z3877⟩⟩,⟨⟨(R u1 Z823 1),(R Z5196 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R Z5737 u63 63) u127 127),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6843 u28 28) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R (R Z4707 u63 63) u127 127),(R (R (R Z7815 u52 52) u98 98) u111 111),(R (R Z4707 u63 63) u127 127),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨(R Z1102 u30 30),(R Z5314 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2206,(R Z5980 u68 68),Z2206,Z2206⟩,⟨Z3456,(R Z6996 u28 28),Z3456,Z3456⟩,(R Z4843 u76 76)⟩⟩,⟨⟨⟨Z269,(R Z4994 u109 109),Z269,Z269⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5473 u107 107) u109 109),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2632,Z6432,Z2632,Z2632⟩,⟨Z3757,Z7387,Z3757,Z3757⟩⟩,⟨⟨Z561,(R (R Z5098 u84 84) u117 117),Z561,Z561⟩,⟨Z1715,Z5632,Z1715,Z1715⟩,⟨(R u57 Z2943 57),(R Z6725 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R Z4119 u63 63) u127 127),(R Z7708 u98 98),(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨Z879,(R (R Z5221 u63 63) u127 127),Z879,Z879⟩,⟨Z1953,(R Z5800 u107 107),Z1953,Z1953⟩,⟨Z3317,(R Z6869 u68 68),Z3317,Z3317⟩,⟨(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z7844 u52 52),(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R (R Z4752 u76 76) u84 84) u90 90)⟩⟩,⟨⟨Z1126,(R Z5345 u90 90),Z1126,Z1126⟩,⟨(R Z2264 u42 42),Z6048,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3530,(R Z7066 u52 52),Z3530,Z3530⟩,(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4906 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u56 Z1201 56),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u62 Z2368 62),(R Z6160 u111 111),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3610,(R Z7185 u111 111),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z338 7),(R Z5034 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1541 126),(R (R Z5508 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6512,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3809,(R Z7530 u28 28),Z3809,Z3809⟩⟩,⟨⟨Z670,(R Z5143 u84 84),Z670,Z670⟩,⟨Z1818,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1818,Z1818⟩,⟨(R u57 Z3020 57),(R (R Z6762 u52 52) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7749 u28 28),(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5261,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2041,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2041,Z2041⟩,⟨Z3375,Z6896,Z3375,Z3375⟩,(R (R (R Z4790 u76 76) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4933 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1282 u90 90),(R (R Z5404 u90 90) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2507,Z6248,Z2507,Z2507⟩,⟨Z3645,(R Z7245 u111 111),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z427 65),(R Z5061 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5551 u107 107) u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6572 u98 98),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3859,Z7581,Z3859,Z3859⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1861,(R Z5719 u107 107),Z1861,Z1861⟩,⟨Z3107,(R Z6818 u68 68),Z3107,Z3107⟩,⟨(R (R Z4591 u107 107) u109 109),(R Z7798 u98 98),(R (R Z4591 u107 107) u109 109),(R (R Z4591 u107 107) u109 109)⟩⟩,⟨⟨Z1054,Z5292,Z1054,Z1054⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3428,(R Z6956 u111 111),Z3428,Z3428⟩,(R Z4815 u76 76)⟩⟩,⟨⟨⟨Z162,(R (R Z4965 u63 63) u127 127),Z162,Z162⟩,⟨Z1369,Z5438,Z1369,Z1369⟩,⟨(R Z2582 u52 52),(R Z6364 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3716,Z7283,Z3716,Z3716⟩⟩,⟨⟨Z512,(R (R Z5081 u84 84) u90 90),Z512,Z512⟩,⟨Z1654,(R (R Z5597 u63 63) u127 127),Z1654,Z1654⟩,⟨(R u56 Z2882 56),Z6672,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨(R Z3983 u76 76),Z7639,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5201 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R Z5746 u63 63) u127 127),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6847 u28 28) u68 68),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨(R Z4734 u76 76),Z7823,(R Z4734 u76 76),(R Z4734 u76 76)⟩⟩,⟨⟨Z1108,(R Z5321 u90 90),Z1108,Z1108⟩,⟨Z2213,(R Z5996 u68 68),Z2213,Z2213⟩,⟨Z3501,Z7018,Z3501,Z3501⟩,(R (R Z4850 u76 76) u107 107)⟩⟩,⟨⟨⟨Z291,(R (R Z5001 u63 63) u127 127),Z291,Z291⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5477 u107 107) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2642,Z6448,Z2642,Z2642⟩,⟨Z3762,Z7494,Z3762,Z3762⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5107 u84 84) u109 109),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1735,(R (R Z5642 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u57 Z2947 57),(R Z6735 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4147 u84 84),(R Z7715 u111 111),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩,⟨⟨Z909,(R Z5231 u117 117),Z909,Z909⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z5805 u107 107),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨Z3321,(R (R Z6876 u52 52) u68 68),Z3321,Z3321⟩,⟨(R (R Z4762 u76 76) u84 84),(R (R Z7849 u52 52) u111 111),(R (R Z4762 u76 76) u84 84),(R (R Z4762 u76 76) u84 84)⟩⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2285,Z6068,Z2285,Z2285⟩,⟨Z3546,Z7091,Z3546,Z3546⟩,(R (R (R Z4879 u76 76) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4912 u84 84) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1235,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1235,Z1235⟩,⟨(R Z2427 u63 63),Z6184,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3616,(R Z7205 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z387,(R Z5038 u117 117),Z387,Z387⟩,⟨Z1554,(R Z5517 u117 117),Z1554,Z1554⟩,⟨Z2732,(R Z6528 u52 52),Z2732,Z2732⟩,⟨Z3826,(R (R Z7543 u98 98) u111 111),Z3826,Z3826⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1823,Z5687,Z1823,Z1823⟩,⟨(R u57 Z3033 57),(R Z6794 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4371,(R Z7754 u28 28),Z4371,Z4371⟩⟩,⟨⟨Z982,(R (R Z5267 u63 63) u127 127),Z982,Z982⟩,⟨Z2052,(R (R Z5842 u63 63) u127 127),Z2052,Z2052⟩,⟨Z3382,Z6900,Z3382,Z3382⟩,(R (R (R Z4795 u76 76) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4943 u90 90) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1312 u28 28),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2516 57),(R Z6264 u98 98),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3656,(R Z7253 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z443,(R Z5066 u84 84),Z443,Z443⟩,⟨(R u80 Z1635 80),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u62 Z2792 62),(R Z6592 u111 111),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3863,(R (R Z7589 u28 28) u98 98),Z3863,Z3863⟩⟩,⟨⟨(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80)⟩,⟨Z1871,(R Z5725 u109 109),Z1871,Z1871⟩,⟨(R Z3118 u122 122),(R Z6832 u68 68),(R Z3118 u122 122),(R Z3118 u122 122)⟩,⟨(R Z4627 u109 109),(R Z7802 u98 98),(R Z4627 u109 109),(R Z4627 u109 109)⟩⟩,⟨⟨Z1077,Z5298,Z1077,Z1077⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z5906,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3443,(R Z6968 u111 111),Z3443,Z3443⟩,(R (R (R Z4825 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z166,(R Z4971 u109 109),Z166,Z166⟩,⟨Z1388,Z5447,Z1388,Z1388⟩,⟨(R Z2608 u122 122),Z6400,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3732,(R Z7322 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u1 Z1668 1),(R Z5618 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z6708 u111 111),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,⟨(R (R Z4017 u76 76) u109 109),(R (R Z7689 u28 28) u98 98),(R (R Z4017 u76 76) u109 109),(R (R Z4017 u76 76) u109 109)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,(R (R Z5789 u107 107) u109 109),Z1928,Z1928⟩,⟨(R u126 Z3201 126),(R (R Z6858 u68 68) u98 98),(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨(R Z4738 u76 76),(R Z7828 u52 52),(R Z4738 u76 76),(R Z4738 u76 76)⟩⟩,⟨⟨Z1115,(R Z5328 u90 90),Z1115,Z1115⟩,⟨Z2249,(R Z6012 u68 68),Z2249,Z2249⟩,⟨Z3512,(R Z7025 u52 52),Z3512,Z3512⟩,(R (R Z4855 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5007,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1469 u30 30),(R (R Z5484 u109 109) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2649,(R Z6464 u98 98),Z2649,Z2649⟩,⟨Z3776,(R Z7510 u52 52),Z3776,Z3776⟩⟩,⟨⟨Z620,(R Z5115 u84 84),Z620,Z620⟩,⟨Z1773,(R Z5654 u107 107),Z1773,Z1773⟩,⟨(R u121 Z2956 121),(R Z6739 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7727 u111 111),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5236,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3326,(R (R Z6883 u52 52) u68 68),Z3326,Z3326⟩,(R Z4772 u76 76)⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),(R Z5356 u90 90),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2304,(R Z6092 u111 111),Z2304,Z2304⟩,⟨Z3564,(R Z7118 u28 28),Z3564,Z3564⟩,(R (R Z4885 u76 76) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28182 ok28182)
