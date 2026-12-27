import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s14472 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 972862187813208090) (lf 286725) (lf 286725)) (lf 1126003273486385306) (lf 2007269) (lf 9372063005305799114848)) (node (lf 1204243) (lf 48933166964745) (lf 3244321) (lf 1130525563401519142)) (node (lf 4228128799) (lf 1777753) (lf 3441021) (lf 882780298318970888)) (node (lf 8707709976289488486564) (lf 1099008066820260004) (lf 136350985551916) (lf 828744804740546580))) (node (node (node (lf 9463472261) (lf 122052770775072) (lf 9463472261) (lf 9463472261)) (lf 96114251522628260181950494) (lf 17114783927) (lf 1130484879725854732)) (node (lf 954848892909928580) (lf 13826089154) (lf 3506497) (lf 138003608223806)) (node (lf 2886000675) (lf 136354476007636) (lf 136349911810076) (lf 891813890416492552)) (node (lf 16040468655) (lf 1108012517094375590) (lf 123158724870216) (lf 972858889278324756))) (node (node (node (lf 13422952585) (lf 999907981276201030) (lf 13422952585) (lf 13422952585)) (lf 15235342531) (lf 1941725) (lf 138002266505238)) (node (lf 5972877321) (lf 14966972619) (lf 3391835) (lf 630578716770140168)) (node (lf 125355399856260) (lf 140202833862863) (lf 9371981903129110954012) (lf 5682263784414951669772)) (node (lf 12550856883) (lf 8523735119) (lf 139654620758136) (lf 972858890352525332))) (node (node (node (lf 1695903) (lf 999907975907491910) (lf 1695903) (lf 1695903)) (lf 1026930679425286276) (lf 3383707) (lf 138000520839200)) (node (lf 102265185853586) (lf 121510599237843) (lf 3457387) (lf 5682272789415183171592)) (node (lf 837765199746654370) (lf 6913040483) (lf 105565330604086) (lf 6272568601973985820684)) (node (lf 135802102669479) (lf 2007219) (lf 9371981919621785370682) (lf 101165136592918)))) (node (node (node (node (lf 1204357) (lf 108863999754272) (lf 1204357) (lf 1204357)) (lf 12685107373) (lf 8121147495) (lf 1130488177992351752)) (node (lf 10403094675) (lf 57729259970569) (lf 3227943) (lf 1130512369530224682)) (node (lf 6375858207) (lf 729173) (lf 3383707) (lf 74773770272776)) (node (lf 1433647) (lf 57731273482279) (lf 116560447045686) (lf 675621314945531924))) (node (node (node (lf 10000375941) (lf 111063023796262) (lf 10000375941) (lf 10000375941)) (lf 175926222913568) (lf 1693419988264583256) (lf 138002266423308)) (node (lf 450583) (lf 2719812) (lf 3375437) (lf 1130525565414785092)) (node (lf 15235063971) (lf 23220437018) (lf 109961632350236) (lf 1071957875511640072)) (node (lf 1450033) (lf 57731273498697) (lf 123159530176596) (lf 6494019607249497178132))) (node (node (node (lf 9887652997286160605188) (lf 999917876880851032) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 5704851525) (lf 69826438225983) (lf 1130534358420930582)) (node (lf 5972959241) (lf 16040845519) (lf 3318163) (lf 909804099669688328)) (node (lf 10847144912193109418018) (lf 139653010940062) (lf 126455380754476) (lf 6272559594774731063308)) (node (lf 12550824083) (lf 16040911023) (lf 8486367065097252634678) (lf 891795194289324054))) (node (node (lf 1140957193) (lf 6912811079) (lf 3178765) (lf 138003205521440)) (node (lf 15944730714125) (lf 121510599237781) (lf 3359091) (lf 828744803935240200)) (node (lf 102266259726498) (lf 15369789635) (lf 109963645616186) (lf 7305604284502109274124)) (node (lf 1107986125593821334) (lf 2023603) (lf 8486511185782886891584) (lf 1071957876451164182)))) (node (node (node (node (lf 1597587) (lf 12348882976) (lf 1597587) (lf 1597587)) (lf 12684992669) (lf 1040503) (lf 1130500272620437512)) (node (lf 14161207443) (lf 110514274869385) (lf 3211569) (lf 138000520953904)) (node (lf 122056462254230) (lf 991321) (lf 3539327) (lf 6494019600652427411464)) (node (lf 3154468903) (lf 57731273252903) (lf 116560715481146) (lf 909811797056503828))) (node (node (node (lf 13221666949) (lf 909835987520634918) (lf 13221666949) (lf 13221666949)) (lf 106115490054320) (lf 1121531563521802424) (lf 138002266488852)) (node (lf 12215050386) (lf 6375989319) (lf 3391829) (lf 138003206455384)) (node (lf 12013887651) (lf 15101304989) (lf 126454307012636) (lf 882780300735184904)) (node (lf 1369129474381430800) (lf 199018987405354) (lf 139652204838996) (lf 111060607025172))) (node (node (node (lf 94568470151309) (lf 909835989533900868) (lf 94568470151309) (lf 94568470151309)) (lf 125907571876035) (lf 1148555360443678942) (lf 137999044558874)) (node (lf 10404224882845128286226) (lf 1646737) (lf 3514795) (lf 6124985639985762959368)) (node (lf 126456052375714) (lf 193520556818520) (lf 1638472) (lf 7231790286609372577804)) (node (lf 34638307680279) (lf 1958125) (lf 8486457137089800208438) (lf 6493992586751244533782))) (node (node (lf 3288473609) (lf 126457260597442) (lf 3211535) (lf 1130512369127571492)) (node (lf 990878240020267148) (lf 9003002018649834406036) (lf 3408249) (lf 7969669054559328321544)) (node (lf 24741897609229) (lf 1876069) (lf 126457259802696) (lf 111060069908492)) (node (lf 136352328261814) (lf 1859795) (lf 9372062987713613070400) (lf 7969885235038023893014)))) (node (node (node (node (lf 1409359877) (lf 111063962533920) (lf 1409359877) (lf 1409359877)) (lf 69823350956087) (lf 17114800375) (lf 1130522262853320712)) (node (lf 5704491029) (lf 13490495625) (lf 3440955) (lf 138003608961118)) (node (lf 6510092321) (lf 136903762026697) (lf 102265050841116) (lf 7969759126551875895304)) (node (lf 7449468967) (lf 131407143297191) (lf 125357211287616) (lf 101165002129428))) (node (node (node (lf 9664798852) (lf 108863999754302) (lf 9664798852) (lf 9664798852)) (lf 14161584323) (lf 3113076) (lf 1130494776001740822)) (node (lf 1543675913) (lf 1695943) (lf 3359063) (lf 138004682850414)) (node (lf 125905692565667) (lf 794719) (lf 9371810766343270563868) (lf 999910177078231048)) (node (lf 12953460881) (lf 1941677) (lf 126459138850916) (lf 972888580119265300))) (node (node (node (lf 1302673) (lf 999906876395864132) (lf 1302673) (lf 1302673)) (lf 125907571875973) (lf 3187075) (lf 1130525562596212762)) (node (lf 837756402579759250) (lf 14295916691) (lf 3342697) (lf 909808497716264968)) (node (lf 32438747504683) (lf 15101321433) (lf 1884262) (lf 8191020978444014092300)) (node (lf 11437512784544503578646) (lf 974965) (lf 8486367067296275890234) (lf 909820593283874838))) (node (node (lf 1187981) (lf 48933166964805) (lf 3522841) (lf 1130500274633703462)) (node (lf 990895282651824268) (lf 5973270551) (lf 3219847) (lf 909811796251197448)) (node (lf 103915728511141) (lf 13134604253569890156580) (lf 139653010145376) (lf 5682272796012252938260)) (node (lf 34638576050203) (lf 991349) (lf 9150593983432754987092) (lf 972859989864153110))))) (node (node (node (node (node (lf 548869) (lf 891813891624452122) (lf 548869) (lf 548869)) (lf 9224218816401005428890) (lf 2007253) (lf 16845979765)) (node (lf 1812111379) (lf 57729259986953) (lf 3277089) (lf 1130534359494672422)) (node (lf 6375612447) (lf 6510288981) (lf 3473789) (lf 891787497707929608)) (node (lf 8707655931444491223180) (lf 9003074083391570215076) (lf 7084387488397454164012) (lf 7305586274501646270484))) (node (node (node (lf 10000343173) (lf 909820594357616678) (lf 10000343173) (lf 10000343173)) (lf 1581121) (lf 16577781943) (lf 1130485979237498892)) (node (lf 116558702747794) (lf 1687755) (lf 3522881) (lf 16845176894)) (node (lf 11208532131) (lf 136354006204616) (lf 139648446742556) (lf 111063023550472)) (node (lf 11745452199) (lf 1108016365720617126) (lf 126457259802696) (lf 81370840039444))) (node (node (node (lf 109960827576452) (lf 108864000032838) (lf 109960827576452) (lf 109960827576452)) (lf 15235375299) (lf 1941693) (lf 1130522263792844822)) (node (lf 2214764553) (lf 16040714443) (lf 3440987) (lf 6051162634893771505672)) (node (lf 125355869642884) (lf 140202833862815) (lf 9372062967922403770396) (lf 666609712812425228)) (node (lf 12282388643) (lf 13503584176538181550126) (lf 7084387493895012302902) (lf 7305604289999667413014))) (node (node (node (lf 1695919) (lf 122059347525726) (lf 1695919) (lf 1695919)) (lf 1026937276495052932) (lf 3178761) (lf 16844832800)) (node (lf 1286173) (lf 119311307530437) (lf 3285391) (lf 675614713043927048)) (node (lf 95669055742114) (lf 827491) (lf 126456051843126) (lf 6493929530858903093260)) (node (lf 135802102669463) (lf 2056439) (lf 9372062984415078187066) (lf 111063023665174)))) (node (node (node (node (lf 1335429) (lf 13557497888) (lf 1335429) (lf 1335429)) (lf 12685107357) (lf 991351) (lf 137997836353544)) (node (lf 14161191059) (lf 57730333745161) (lf 3309863) (lf 138002266669098)) (node (lf 10671579287) (lf 8120967257) (lf 3408255) (lf 6272631650169745866760)) (node (lf 3288719403) (lf 61029942616135) (lf 125356540198966) (lf 828747003763834900))) (node (node (node (lf 11074117765) (lf 972878685722574886) (lf 11074117765) (lf 11074117765)) (lf 106115557171377) (lf 136905775325369) (lf 1130485979774369812)) (node (lf 100615985488019) (lf 22280699916) (lf 3457357) (lf 138002266898502)) (node (lf 11476983971) (lf 23220437018) (lf 116558702215196) (lf 7305793433487435923464)) (node (lf 11215908654132681342992) (lf 1621361843598295112) (lf 125358553464916) (lf 882806691967041556))) (node (node (node (lf 774704907479523460) (lf 118759604682840) (lf 774704907479523460) (lf 774704907479523460)) (lf 6778593349) (lf 1720444884563640414) (lf 137999044313114)) (node (lf 1261056276323024916) (lf 1695945) (lf 3375457) (lf 5534689829625983565832)) (node (lf 127005875298467) (lf 139652943691934) (lf 1490998) (lf 6493920523659648335884)) (node (lf 837769598262853778) (lf 17114718415) (lf 9150449851752004452406) (lf 972859988789952534))) (node (node (lf 2214731789) (lf 12027736546106405347394) (lf 3195149) (lf 138003608223776)) (node (lf 18143888187405) (lf 119311307415701) (lf 3424627) (lf 675614715057192968)) (node (lf 1417261) (lf 15369789603) (lf 123158187999296) (lf 7969687071156861091852)) (node (lf 136902151184567) (lf 2056419) (lf 9150593972437638709312) (lf 972859988790198294)))) (node (node (node (node (lf 1597603) (lf 130854232637472) (lf 1597603) (lf 1597603)) (lf 864795044787617948) (lf 8523800631) (lf 138001058430984)) (node (lf 14161240211) (lf 14564270279) (lf 3244337) (lf 138002266718256)) (node (lf 4362346525) (lf 53332287332425) (lf 94568469331996) (lf 828755799051681800)) (node (lf 4228243499) (lf 61029808136231) (lf 125356808634426) (lf 7969687075554907602964))) (node (node (node (lf 13221798021) (lf 111061815328806) (lf 13221798021) (lf 13221798021)) (lf 1597507) (lf 136905573990584) (lf 1130488178931875862)) (node (lf 12215107735) (lf 7449731143) (lf 3473749) (lf 122059347632222)) (node (lf 15235113123) (lf 14832803997) (lf 136349911810076) (lf 909835985507368968)) (node (lf 11879702701) (lf 24294309930) (lf 125359358771296) (lf 909835986312675348))) (node (node (node (lf 94568470126724) (lf 7969885260326791331908) (lf 94568470126724) (lf 94568470126724)) (lf 125908377182403) (lf 140204511772910) (lf 1130511268944838682)) (node (lf 102815008792731) (lf 1843345) (lf 3375461) (lf 6493920521460625080328)) (node (lf 126456052433063) (lf 1585320401457315872) (lf 1736788) (lf 7305577262904345001996)) (node (lf 34638307581975) (lf 1958065) (lf 9150620988537844842550) (lf 7969732112650693017622))) (node (node (lf 3288604689) (lf 126457663258823) (lf 3244303) (lf 138002266619940)) (node (lf 990895282651873428) (lf 9002984002601856041108) (lf 3424633) (lf 8191029983444245594120)) (node (lf 26941055082509) (lf 57731139018789) (lf 125358553464916) (lf 972854491231813644)) (node (lf 16644513974) (lf 1859763) (lf 9150539933640156676168) (lf 891795196571336726)))) (node (node (node (node (lf 4630585349) (lf 108858631045152) (lf 4630585349) (lf 4630585349)) (lf 69823216705591) (lf 16712130791) (lf 1130525561388253192)) (node (lf 117108525670547) (lf 119310502109321) (lf 3244351) (lf 138001863180350)) (node (lf 87046201075363972919820304) (lf 136904298930377) (lf 105563585773596) (lf 765686710423339016)) (node (lf 7449600047) (lf 1108016365720846534) (lf 136352327729216) (lf 882786895388737556))) (node (node (node (lf 109960827576452) (lf 122058139484222) (lf 109960827576452) (lf 109960827576452)) (lf 15235326147) (lf 2056429) (lf 1130496975025029142)) (node (lf 5972877333) (lf 1827023) (lf 3424599) (lf 1130534363252768862)) (node (lf 125905692565637) (lf 8523620447) (lf 9150485866255372320796) (lf 972852293282758664)) (node (lf 864788446912544912) (lf 15906676909) (lf 136354743648356) (lf 999910177883537428))) (node (node (node (lf 1433745) (lf 111063962812486) (lf 1433745) (lf 1433745)) (lf 125908377182341) (lf 3252619) (lf 137999715434528)) (node (lf 86871888846994) (lf 116562394103954) (lf 3359083) (lf 7969660047360073564168)) (node (lf 3959791659) (lf 15101305049) (lf 2031736) (lf 666609717644263436)) (node (lf 101717107957927) (lf 1666396741098553394) (lf 9150449853951027707962) (lf 7969759134248457289750))) (node (node (lf 11879456905) (lf 57729259987013) (lf 3195163) (lf 137999849865254)) (node (lf 1302559) (lf 6375923735) (lf 3375485) (lf 7969687068957837836296)) (node (lf 97318390243469) (lf 125909316706469) (lf 139653412798566) (lf 675621310113693716)) (node (lf 1414164371814629418) (lf 958565) (lf 9150621005030519259220) (lf 8781623039076013375510))))) (node (node (node (node (node (lf 286739) (lf 972862188887408666) (lf 286739) (lf 286739)) (lf 1126002723126591642) (lf 2023543) (lf 1130484879457419272)) (node (lf 1812127763) (lf 57730333745221) (lf 3293473) (lf 138000118300714)) (node (lf 4228112411) (lf 5973385289) (lf 3506557) (lf 111059801473032)) (node (lf 8707709976289488486540) (lf 1099008066820014244) (lf 9150485875051465343020) (lf 7969669061156398088212))) (node (node (node (lf 11074084997) (lf 101166210334758) (lf 11074084997) (lf 11074084997)) (lf 35738356162593) (lf 2039929) (lf 137998104789004)) (node (lf 116558232961156) (lf 1663170) (lf 3547567) (lf 138004682096702)) (node (lf 11476967587) (lf 136354476007624) (lf 100066027552796) (lf 972878683709308936)) (node (lf 16040452267) (lf 9076870067985174806694) (lf 136352864600136) (lf 6272631656766815633428))) (node (node (node (lf 1155085) (lf 1071965575314260038) (lf 1155085) (lf 1155085)) (lf 8338874188302428700867) (lf 1810621) (lf 1130525562327777302)) (node (lf 5972959253) (lf 14966972615) (lf 3473755) (lf 6272523563778688778248)) (node (lf 1324087980348203042) (lf 139653010940110) (lf 1409068) (lf 6051198665889813790732)) (node (lf 12282388627) (lf 17114718439) (lf 8486340043499488362550) (lf 7969687076654419230742))) (node (node (node (lf 113261375897744) (lf 130855440597096) (lf 113261375897744) (lf 113261375897744)) (lf 1026937276696404100) (lf 3227913) (lf 138001997414432)) (node (lf 18143888236565) (lf 117112149942421) (lf 3309935) (lf 6051207670890045292552)) (node (lf 102266259734699) (lf 843875) (lf 139650191573046) (lf 7969669056758351577100)) (node (lf 1107986675685277862) (lf 2023651) (lf 9150485886046581620800) (lf 972878684648833046)))) (node (node (node (node (lf 1597573) (lf 118759604551712) (lf 1597573) (lf 1597573)) (lf 12953559213) (lf 8121147447) (lf 1130494775062216712)) (node (lf 10403111059) (lf 13490512069) (lf 3195179) (lf 1130525563669954602)) (node (lf 14966579355) (lf 794713) (lf 3441023) (lf 6493992579054663139336)) (node (lf 3288719399) (lf 61029942616103) (lf 136351656640566) (lf 7231817312605183361044))) (node (node (node (lf 13221601413) (lf 101166210678822) (lf 13221601413) (lf 13221601413)) (lf 12953551032) (lf 136905708437720) (lf 137998641659924)) (node (lf 100066162565266) (lf 22280699916) (lf 3490125) (lf 1130525565549002822)) (node (lf 12013854883) (lf 2834458) (lf 123155772080156) (lf 909834885995724808)) (node (lf 1369121227842879504) (lf 7449894955) (lf 126458065109076) (lf 891813891221798932))) (node (node (node (lf 85771571798148) (lf 122058139566174) (lf 85771571798148) (lf 85771571798148)) (lf 6778691653) (lf 1720444884563509310) (lf 1130494776270176282)) (node (lf 1269787) (lf 1843407) (lf 3408225) (lf 5682263782215928414216)) (node (lf 100067236438178) (lf 1843297) (lf 1523770) (lf 828743704692031500)) (node (lf 1499191) (lf 17114718383) (lf 9371810780636921724982) (lf 82470351667222))) (node (node (lf 3288473613) (lf 113263121064130) (lf 3260685) (lf 138004682096672)) (node (lf 86322065875085) (lf 121510330671253) (lf 3506547) (lf 7305586267904576503816)) (node (lf 26941055131685) (lf 15504007363) (lf 116561655005256) (lf 882782497342226444)) (node (lf 12886417590) (lf 2056403) (lf 9150620994035402981440) (lf 7969876227838769135638)))) (node (node (node (node (lf 106663500726404) (lf 891820483057057824) (lf 106663500726404) (lf 106663500726404)) (lf 35738356244535) (lf 974951) (lf 1130512367248523272)) (node (lf 7748434236364146507923) (lf 13490512009) (lf 3309873) (lf 1130525564072607792)) (node (lf 6509830173) (lf 123709622493385) (lf 1277980) (lf 7305676339897124077576)) (node (lf 7449468971) (lf 131407143526567) (lf 136351925076026) (lf 8191048004439824875540))) (node (node (node (lf 1122313) (lf 1071967773129556006) (lf 1122313) (lf 1122313)) (lf 13356277955) (lf 2089211) (lf 137998775877654)) (node (lf 100066162565266) (lf 7449862223) (lf 3490133) (lf 138003609108574)) (node (lf 8338730055520019054755) (lf 123160135106716) (lf 139648446742556) (lf 7969885227341442498568)) (node (lf 12953460911) (lf 24294211626) (lf 136354475212896) (lf 7969885233938512265236))) (node (node (node (lf 385055) (lf 891820485338775620) (lf 385055) (lf 385055)) (lf 125908377215173) (lf 140204511772894) (lf 1130512368456482842)) (node (lf 102814874558611) (lf 123159128375440) (lf 3424613) (lf 828743704423596040)) (node (lf 1035927981531652258) (lf 193520556769312) (lf 1835104) (lf 909808497984700428)) (node (lf 65425170161703) (lf 1941681) (lf 9371981917422762115126) (lf 7969741119849947774998))) (node (node (lf 9731940489) (lf 126457663250626) (lf 3260687) (lf 1130525563267301412)) (node (lf 990895282651873420) (lf 9003002017000365523092) (lf 3449251) (lf 675614717875765256)) (node (lf 97318390292645) (lf 13134604255219359170628) (lf 139652204838996) (lf 7969885229540465754124)) (node (lf 16644571321) (lf 1728691) (lf 9150593976835685220424) (lf 972888580253483030)))) (node (node (node (node (lf 1409392645) (lf 122059347443744) (lf 1409392645) (lf 1409392645)) (lf 96111964126363120197550110) (lf 16712130743) (lf 137997836943368)) (node (lf 117108525670533) (lf 14564270217) (lf 3277119) (lf 138001997414462)) (node (lf 1335331) (lf 1117015867454554312) (lf 109961632350236) (lf 7969786148149640167432)) (node (lf 11879702699) (lf 1108016365720846502) (lf 139650862661696) (lf 891794094777696276))) (node (node (node (lf 109960827576452) (lf 12348883006) (lf 109960827576452) (lf 109960827576452)) (lf 13624729795) (lf 2056413) (lf 137998776123414)) (node (lf 2214780937) (lf 1958095) (lf 3490135) (lf 5460866824533992112136)) (node (lf 94569074278532) (lf 8523620447) (lf 8486511165991677591580) (lf 999873891047030792)) (node (lf 1466419) (lf 1957999) (lf 139653278580836) (lf 111060607369236))) (node (node (node (lf 1695889) (lf 1071967775277039686) (lf 1695889) (lf 1695889)) (lf 1026937276696404162) (lf 3318163) (lf 137999849668640)) (node (lf 102265185861787) (lf 1531287650886656068) (lf 3391851) (lf 8191020976244990836744)) (node (lf 10994520702001000833058) (lf 123709958095064) (lf 2080894) (lf 8781316788803793485836)) (node (lf 101717107957911) (lf 2056437) (lf 9371810782835944980538) (lf 7305703369191469744150))) (node (node (lf 1187977) (lf 40136939708425) (lf 3178785) (lf 1130512369261789222)) (node (lf 2214846491) (lf 1540295950055702598) (lf 3391869) (lf 693629116385280008)) (node (lf 103915728511117) (lf 130307497435301) (lf 100067101294636) (lf 6124994653782087483412)) (node (lf 1126003273486450858) (lf 958549) (lf 9371972933313251541088) (lf 882790193923620890))))) (node (node (node (node (node (lf 548899) (lf 12348538912) (lf 548899) (lf 548899)) (lf 12953559227) (lf 8523817079) (lf 1130485978969063432)) (node (lf 10134659219) (lf 48933166948361) (lf 3162407) (lf 1130511270018580522)) (node (lf 6375596059) (lf 8120901717) (lf 3359103) (lf 972852292208558088)) (node (lf 8707709976289488437388) (lf 1892455) (lf 9372062976718496792620) (lf 8191029990041315360788))) (node (node (node (lf 13221568645) (lf 891813892429758502) (lf 13221568645) (lf 13221568645)) (lf 175926223028256) (lf 13872496543863466164312) (lf 1130512367516958732)) (node (lf 116558702747780) (lf 13826089154) (lf 3227975) (lf 138002266882116)) (node (lf 12013838499) (lf 2834526) (lf 105563585773596) (lf 999900281473581064)) (node (lf 16040452263) (lf 66527500755045) (lf 139651399532616) (lf 6493992585651732906004))) (node (node (node (lf 3020136461) (lf 13557497960) (lf 3020136461) (lf 3020136461)) (lf 1613893) (lf 1126034063100707004) (lf 137998776467478)) (node (lf 5972860937) (lf 16040714439) (lf 3490139) (lf 6493884492663606050824)) (node (lf 1324114368627269666) (lf 123160269275294) (lf 100067101294636) (lf 6124985642184786214924)) (node (lf 12550824099) (lf 16040911055) (lf 9150422830154240180278) (lf 101165136347158))) (node (node (lf 1187857) (lf 1630279) (lf 3326217) (lf 16845979680)) (node (lf 18143888236557) (lf 121510599237829) (lf 3482023) (lf 6493929528659879837704)) (node (lf 102266125508770) (lf 15504023779) (lf 105565599039546) (lf 7231817308207136849932)) (node (lf 1107986675685277846) (lf 2023635) (lf 9150539929242110165056) (lf 999900282413105174)))) (node (node (node (node (lf 1335443) (lf 122058139484192) (lf 1335443) (lf 1335443)) (lf 12953559197) (lf 8523800679) (lf 1130496974085505032)) (node (lf 12013723795) (lf 119310502125765) (lf 3178801) (lf 1130534359763107882)) (node (lf 14966579351) (lf 729161) (lf 3506559) (lf 7969732104954111623176)) (node (lf 4228259887) (lf 65427989127207) (lf 139650191573046) (lf 7305604288900155785236))) (node (node (node (lf 11074183301) (lf 1071957877524906022) (lf 11074183301) (lf 11074183301)) (lf 12953551024) (lf 136905708437688) (lf 1130512368053829652)) (node (lf 10604437650) (lf 1695823) (lf 3375445) (lf 1130534361642156102)) (node (lf 15235080355) (lf 15101305045) (lf 125354795368476) (lf 7969876220142187741192)) (node (lf 11215908654132681342992) (lf 24294309986) (lf 136353669906516) (lf 111063023648788))) (node (node (node (lf 94567664820356) (lf 130854232637544) (lf 94567664820356) (lf 94567664820356)) (lf 117111478853827) (lf 140204310388959) (lf 1130500273828397082)) (node (lf 3959660571) (lf 1843401) (lf 3490145) (lf 666607513789169672)) (node (lf 126455515504802) (lf 53332690018337) (lf 1572928) (lf 666609714825691148)) (node (lf 34638307680295) (lf 1144045712428351662) (lf 9150485880549023481910) (lf 6272631657866327261206))) (node (node (lf 2214731785) (lf 1035941177416278210) (lf 3162383) (lf 137999715647524)) (node (lf 846763051944411276) (lf 9003002018649834406084) (lf 3252619) (lf 909809597227909128)) (node (lf 26941055131661) (lf 15504007331) (lf 125357748158536) (lf 891789696731185164)) (node (lf 136352328261814) (lf 2056371) (lf 9371981922920320254016) (lf 909835986446893078)))) (node (node (node (node (lf 872488965) (lf 107759119400992) (lf 872488965) (lf 872488965)) (lf 69823350956091) (lf 974903) (lf 138002266390536)) (node (lf 1220629) (lf 14564270277) (lf 3424567) (lf 16845832254)) (node (lf 53330676293661) (lf 136904298930389) (lf 100066027552796) (lf 909820592344350728)) (node (lf 4228243495) (lf 135805726941351) (lf 116561118134336) (lf 747678904554356756))) (node (node (node (lf 1188989885118226436) (lf 111062083420202) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 13624713411) (lf 2056379) (lf 1130493676490096662)) (node (lf 2214780949) (lf 1695947) (lf 3539285) (lf 16845979752)) (node (lf 1351717) (lf 1826911) (lf 8486367050803601473564) (lf 891787499989942280)) (node (lf 12953460909) (lf 1941733) (lf 139653010145376) (lf 891794097059708948))) (node (node (node (lf 1216014783430770704) (lf 972885278631592004) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 117111478853765) (lf 140204511707358) (lf 138002266538010)) (node (lf 102815008776339) (lf 14295916739) (lf 3506533) (lf 7305577260705321746440)) (node (lf 1400875) (lf 15101321437) (lf 1867876) (lf 7969660049559096819724)) (node (lf 65425170161687) (lf 15973843120) (lf 9372062982216054931510) (lf 6494019608349008805910))) (node (node (lf 11879456909) (lf 1646665) (lf 3293455) (lf 1130496976098770982)) (node (lf 8117414155484147122316) (lf 6376071239) (lf 3187075) (lf 693629111553441800)) (node (lf 97318390292621) (lf 13134604255219359170596) (lf 136354475212896) (lf 111060070498316)) (node (lf 1531963) (lf 9224480056518695862450) (lf 9372062992111659581512) (lf 111060741586966)))) (node (node (node (node (lf 2483134469) (lf 13556842528) (lf 2483134469) (lf 2483134469)) (lf 96114251527134608856825886) (lf 17114783975) (lf 1103463281961631756)) (node (lf 85771907383428) (lf 972888033719779464) (lf 3350935) (lf 16845979710)) (node (lf 2885984291) (lf 123159866671304) (lf 123155772080156) (lf 101164197068808)) (node (lf 11879702695) (lf 1071983720075411622) (lf 116561655005256) (lf 111060606779412))) (node (node (node (lf 13422895236) (lf 972886383511928902) (lf 13422895236) (lf 13422895236)) (lf 14161600707) (lf 2056381) (lf 1130512368188047382)) (node (lf 5972959255) (lf 13893198023) (lf 3359067) (lf 5682227753418909384712)) (node (lf 125355869642914) (lf 1040479) (lf 9371954881531346681884) (lf 5534689831825006821388)) (node (lf 3959873587) (lf 8523735143) (lf 136354877866086) (lf 1071967771921596436))) (node (node (node (lf 1433759) (lf 972886378143219782) (lf 1433759) (lf 1433759)) (lf 954873085387358340) (lf 3449251) (lf 138000118136864)) (node (lf 102265051635858) (lf 1531287650886656020) (lf 3441003) (lf 666607518621007880)) (node (lf 102816082665643) (lf 1859683) (lf 102266795671606) (lf 6051207673089068548108)) (node (lf 101717107859607) (lf 2007267) (lf 8486529196882861523002) (lf 7969786155846221561878))) (node (node (lf 1450129) (lf 57730333745223) (lf 3211553) (lf 138002266636326)) (node (lf 2214846487) (lf 1540295950055702550) (lf 3416479) (lf 101164196823048)) (node (lf 6936768500368374268044) (lf 1099008066820260036) (lf 109962706092076) (lf 6493929535256949604372)) (node (lf 1126003273486450842) (lf 2040053) (lf 9371981940512506298464) (lf 891797393312579610))))))
set_option maxRecDepth 524288 in
private def p14472 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x474090816911c1051e0a3848709ee0f4c24786450d251936316806100be10d423483cf070e243c07d86630cb61a8403788b90562192e34f88870d3918b6234862d032e06341e986908c5b11a433d818f11a911a6234862d0332066c33d462d8d06065c352446988d2018445e44699226243c23486810c5a0acc31ac8cf0d6918b607d806100ae11cc27784a70d6a221c15386ad046608dc1c986350d5111a648980fb056a11a4316805708e613bc25386870cfe192c02f8437023a05a4345464b856a03ec45c83930c9a192c333464d870e018402f84370d3a1a140b4801304e9192e32582250d25192e15a88810d2518b623482b5000603ec48b864d0ca2192c3278225110111a615a8913000603ec03084690cae015c44382a708e6236c32a8233046e13bc32984a70c6911a615a8913121603ec02f843700ae11cc2778489122e11a432e865f02d2003c48a81cd016111a615a891301f6015c23984ef094e245c343846f09ee11a402f84370d1605940bb816b0c5a18a2343c06100be10dc1538013046608dc0b486870cee24644704917856a244c07d805708ea138c24e80610546245a48cc3930c69245e07d869f089207e411083ad0cfe180c0eac1d5039f073c43748b99172051a485c9171215243e48b810f12152426159890c91e705ac0b24881833201c448741b1831a018402f8435079e0e1c0a38881036123c60b4865e8abf085c2af48e982d6057245dc1b7045d196e02f8437023a0484474462d802e039c02440ed80c20a8a001c8bb00c2017c21a8909116223fc00180ed017a197a076c003028603ec21b891311e202f433180ed0c5a064c00b808900ae037c23780e309ee11a4024816b02e223cc32d46258326062c34840ed8c4a03b4316491380de236433348f3824623cc09e490980060434489490787320f3a45dc8bb000602f432e48d587a619e2458c2b5056222c41e7839905461aaa347c19b0d1d191611281b08c73017c456463584fa09aa001c143021a1914484863d117618e447f863b032618d403780fb00ae11dc26484e508e613bc253846f09ee118c030805f0006192432082a700262354323c387029d000e030805f086a0f3c1cc83870c7e191c141800291ab11241e148bb821a050c07d8907122e18d431e864500de065c484805708e613bc244805f086e22ec0a288d50c75245e03080bd1191245602f84371176051446a865e922702f43354911856a22c2486c667110e1992483c9071219243e02b846f09ee123c0d8490d8286242e03082a30c8124261588641110e18fa483c1d3017a198a482c0871207043c05748fd824a06120bbc43702ee0592478c0b911f919a64788668920307e406843c7878e0fac1f1890091e710fc21e8437001200bc01588f292030ae41cd48ff886e23ea47ec0c30c6905ee15c823504d9012e03b817b009523ee09581a302d123e60cf814c91ef10e427884ff09f923d6004802111e703e406f48f191e218d4064860691e3030405f860a8cd3190c33480bd0c31125602c849491df021c05844c189fe1302279c4f509e523b623b805691d70aec1a544bd897a134428744b189fe12c2474c1690d091136208833d0899050e085814281db10dc04480ed01bd239e15e80648c1f02f4307467d856219f2459c0591165239603e88e3852a0102470c68b110e1a2246fc4ef08c919f633f88870cf9237603980710c1522d633f83930d5511ae27c846a835b22d40d648db8c9a195c1c988870ca921be1ed843910de13a2230c4610899012e015804a80770a5401d48d1858a234207bc43f087a008401180f691b30adc151445b88e6015a22cc05708de11cc22c845b08c6129c001c003006d235e27784a691ab04740b448d38242051a468c4350695233e44386ac919b01240d5846b09f2124224ac0230071117622e84948007000c13548cb824600ac09e48c98546199a463c079009d231627c847a918710dc06e48c180b206ea45fc0750071122e22e848a89bb142c27f84dc917b0a8c35c48b98916015c22e8476828710dc45c413f827e002c0a1429b853600fa45dc121028922e604680e0916f06ac45ac057091e13dc23748b38052012a458c2b10d5f1abc457c8870d7122b6091814c915708d413848a9801a004c09e4507804e0a62230c50708c213ee27d8438914f10dc070412f878a114a096c12d025e0fda216c3ff063210b2218c41d07fe07ac21848a590f60052451c413089910a61fc842883b302a40ec44eb89d60f6a450c4350832114a257c4af097f142425f489f888608ba44ec3ff0859117e22f849703b1226e17e84b9895e142425c4899886e07fc10081c702c506e60dc81b500c9225e20b830d112b02a417f4893841e111a448c1a302c5223e1f283df062e10b2446c40106fe1104177488b8012004412f4889824e04941014887857e221611e82a69107027c00781409103121c27b848e840710dc101487f80b201741a3487d841a111a43dc12702520fda43cc2bf04d921de216841b04e910ce14e803a8117022c16d434987fe10ca150c237054109be15c828d046a09ba1a2c34900c20d1214cc07d053200ea150c2b7054121d615c829504d921ce1938871887212fc437c50909f521b6284850690d7024c06d486987f2103421442d785ae0b6400a486786720c9a213c3f9084d) (ReplayFast.packedGroup 6 0x150400d80f4828707a432081d30b8a17540fc82170d1606542e44003886e000c0ce8169028605120aec07f057601920a1c07b001600e2001c0030cae041434f40038d160f4c32b819903420514001869f11a2099c32b88af0cce18d4488815d052a015c0a1806b0c51068634f843503f21ae405684490341066634583d305760ae434f86b50d7207e422480ac828b000430b4143804201ec01e4043804e010a001c0030326064433d400383321a12000c143110e000c0008437035a051432a41ad800210dc0d681450006000421a8633056e0bec1a58658835b000415b82a7002202ba0a2c14501c106861a586b48287000421b81ad0286038404481a0835b000c32b41a18c8202e43184199832e19da038c2af00e106560db816482ef0674032414580220a92001c003086a00041a582bb0005047e0cf8064810b0fac1f1843503420212083c2c1054503b60c781970cf101c60d280ec806b0b241a5400391b2000a00dc19d02ed000e35a88d90d3e047c34580030312006c35c86031222041c00081f908920eb40a2819f0d2601c402b847509c6127411081cd006a06520a2c01b0d72112408f868b03f2000c0c48107000219fc0908145039a074c0cac0b30c810516110849b09de12240a2415d8cfe11240fc83ad0c06041c23a84e3093a0754110411f80362444083800303120674349807111fe19fc35c869f0892012c1c686b68097015c23b84c909ca0f0a001c0010096000c34f806500fe0572001c01b0d72012c34581951222041c001805700de199a001c01b00961a2c000869f08ea138c24e82b90d561ae40ca810703f2112411080030223073405940ad8d720fac1f18435086e02b2025c04b00e201a434981770c5102b61d288b50bc1012e00d86b91222041c000843711fe05a433f800f023a066402b847309de12240a281cd015a19040e9869e8037012c35a8107023e06240d081a70036192c348867b02221a8a00dc11f00c6041c15181a5034e06840c486030d161a4c33f807102420f2435b81110d5609bc353801b051200dc23184f7090e234c0a2838f0712073a088c07105620e44088411f823e0af41518001057a0f4c076806502bb1a4c345843f087610dc03c8667045e051e314818502de06b2076c43f087610dc0b2816900ca0494076411f80961a7a076c079030d02161d083ce80970b0c151400591be00da001c4930d690006489800301da000432a888709210006076814700c2017c002810f009600040428887035e190405e811e810b043c076815c8097012c0c981950d3a06bc352404b91fe1a1434481af08b100060008005021e03b40a388ff01f6015c23884f908f6012c44381d101a2021432041d1800a074419b81f903ad07460a388ff08ca197a025c63f0d121a74042890080030014087800103a2012c08fc9090cd9012e03082a3017a1902000c005021e051c47f821f000211641194001800a033c076800101f6015c23884f9091a11a408f88870cce033c071810f0002051c47f80e501ce02f431586230096087208fc0e30cca0394073862f0c4e012c459811f0ce111a60a388ff01da238210fc0ed028e018402f81af02bb199405e863e800b051c00080ed0b0623fc47080fb0c9607e40c9805708d211c427c847b091a0744068800502ba05ac31a80fb00ae11d4271849d01da000402c805f0d5e1124253821e8b070f4c488863488d3051c47f80ed11c2192c0c980fb00ae11d4271849d03a218d4325819303f21abc224821f02262432119c685032a1a920ebc4690cc503b6076869f028e23fc0eb80fb01da07443528685032a015c030805f054e08cc11b869a843b18ec31186371166047e08f88e881db051c47f80ed0d1607440768491028e23fc0eb80fb08b2015c23884f9091a07e42c1815d02d608722c1c1d1028e099c02f811d07d60f8c1cd814e843b0744076849103f2051c47f81d701f6116402b847509c61274133800100b2017c1f583e30736054c0dd81cd04460872253c2230375124e17d86408923000c32b448f80b20132232c14711fe043c05e863a88b3064c347423388e613bc2538233002609f4323826a83af074415982b10d76043c33680bd0c9107461e98001800201841518692835f10d4483411185061162000c0610002232201ac1d703a221ba000c43b07ae0444000816b006a05b40b781ae873311bc02b41af828e06bc08786750c4a1a620d7c0bd0c46232c31b4035828e044447f80350d1a043c307863a8003051c47f88d90d16236400186570316051c46c806100be10d41e78399022211a411281f9035e124c24884ef09f21adc3558465091a0a0c0ae8001006d11a6350810f017a18f20d6c22503f2160a088c14700c2017c21a88b1066e000c0a388ff01f604442348057035a11bc27b848f0c8a1a5c312c1df0c7111a6312818f0d0906b602b81ad08de13dc24786450d0a05b4337414781f6243c31681470cba19ec340867d00de015c23784f7091e11a4322867888d30f4c234414780be11a448784370c9a051c335806f07a61a5411281b1023a04840b4868c8c9f048445c41478c5a018402f843508d20f3c1c380fb028e193c32888b905622432328c07107a61982327c05f086e047409088f0828f1934316806100be10d423483cf070e0fac1f1843700de0e841338887028e)) (q (ReplayFast.packedGroup 6 0xa1c144885e8c6309f4141828110ad09e639b82790e6118be0e081fe86ef0d8c1bb43a386ce0b021cfc3a307ca0e7a316c62d0ffe03a43b7462d81d603943b4462b880213a2314c6290d9e1af407386cc8c5318a436080e90ded18a607580e50d7d189e1db821e8c4b10740f581d48c4702dc384461d8e4a02fc374461b816e1ba2288c511017a030c3c045118f3202e43e344ef817a203a265c4ef09950f761ee85108c33081c1174617841e08ba30ac3670741184e1e988a08c2308240ff410b821602ba03ac33303f9008601080748537009c14d460f8842098a0c8c12d029905260c8814880eb01d401e460d869e0e941d744c5874a1312305c0af03d1109e20c889c881310dc1038446878b0f1420f8232853f1024213418383060a7a304c023007d135e210822488f7110c22080f5071f11ec079437586ce087a1b0c3a906c20dd415483ad09ad0ab61a7838f0559181e19d83268c0b094412c801481db002407646038432089a2efc02d00a5177604c850c825f107c09745cd88320752278c41b03a90f06280835285e70bcc1e082dc88530d1c14c430b86fe13c418584288b870dfc278840b0851076620b81d88a1b0c2416f41d382b620dc3ec81d31045131e26383b088bf117c28644e389c60b722c1c0e90ee515ce0d1812b029d15b60cf8538826715cc125856c826304c409983f68a83130426683528a73048c0a74509918e0844026437986c60de2282c8f710d1140e3ab80c10e7d14061e4838089ff0ee402744fd8066005227cc36d08460fda27bc10b011a02d227ac1c1036113be436844a89db0f2428744eb883a0752053c08901b1028e0538009014513a61db844689cf0ffc132c2110772111a12ec25d001a0992272c89d07ca0b02271c3c1070113861a783a50769136e1f882c1043e00cc11c825e89530e2425444d9899a0d4226ac255111913461b583690029133e104844689930a64255c3cd079612aa183c3070969131e1d2834e89770e3c26244b591ee10a2256c2bb09570b4c03244a786c60ed222dc8d708b51296004813c894708d4147826c893f00b4026449d866203e224dc49b0e0a01a43b8449b80de01ac3644497853a010224ac359068d124e19984468923090411f83f6891b08ec12f4489879608ca243c00f013d120e115844688f700a4027447987aa111a23bc06305a90b16162827488eb0b14139447384c2004c0a04471857209b2237c2b905a911a611a825e88cb0ffc2234463911204f222cc02b0099060e15c827482ff060c221817e847708ec11c83f688af0e041e4835080db01b400f8173119911561ff887688a700bc4414451805e04f21bcc3fb06f10b7e1fe82de85bb0ff416e437587f60dd21bbc3fb06ed10e627a84ea886713d425d442f89ea125a1f1c4f509a90dfe27f837e873313dc1cc43dd894a128a1edc4a508f10f2626884ce8787134426343c189a212d21d6c4d109590e9627384e0871f139c25542f18a120bc21c4c50909b50e1624f84d88707138c24143818a0a10e21bfc4fd08710d3e281843885eb140421c42f389da0f6a178c4e907b5020e07e808285df106c216412f886a04ba160c40107010a6621a845684c710d422941ff886e07fa119c43508a1089621a84548443100c178421f88020dfa10ec4010709081620083828403100c17941fd88060bba0ebc40305e907561ff842e83a310dc10241cf886e08020d8c43703f906be20d889c835b08f443c40018002186a0d0c0010c3106660008614832b000430541478002181a0a1c0010c090476000860881e3000430e40838106039406840ef81e21114077405780da05cc00f80488007000c00080570c2d021611781ec80af0474042843f087a00e445f805900ad04760448495114d03b60088262815b00043094085804610fc21e843711e9015e07c88c28007195c34f843f01da08bc00188ff0002185c34986670d16021411281f9015a008402b40f780b201741a5405780fa10d402b40ed8d3e0f4c001819f11fe00041ee83eb07c610ec21b86170d161ae40fc80ed0d560e6c35b814f0716002c09182990ce60e0435383730bbd015e02b803c81db01ec47140038cae000c34f4071834a0f3a02bc2cf068900ee012803c800700ec00180ed020a10fc1f783e3086a10dc117807100be19fc34986b90cce089403980570d6a043c0f4864103a6170c2e681f907821a2c47988b680e310fc001822f007603b421a86930cce0894039805711d61ad202bc0010c2e199c35c8105087e10f421a84371222112402b85dd08de033c27b853908fa03dc07a811b00ea0d3c21986b08077000c0a181a5086e05a408e800b07d60f8c21a807100b201841e7814700760004306860b11ba08940d84147802600041f583e30c2221d41d04071887610fc0d2843702ca05a40928187001605ac03880ed020a051c45f80010c16237411288b6828f0004308807511cd050e00181430cfe1a2c09086930cce089403981b0807700ec1d0414380061a2c0fc8693087e10d41178667044a00d4056c437086a177419f86b4810b1a2c349843f087610dc0a3401b804222fa001c65700060004472861680071a7c1f1800300c202141f583a500be0fbc21a84370cfe1ae445a814300c2021435c88b507c60fac1d2843f087a10d408786b5089202b40fc80cf0d16) (q (ReplayFast.packedGroup 6 0x7c60f88245038e0cc41ae8405059a0d2a122c0cd038e07c418b83fb0caa17020f8c0cd0806071c198820b086e111c12281f107d20a8a0f8c437038e0cc4201820b088e109c303829f0d520a8c1f381fd03e2141c35542a387a2098a122c1c7066203341058315062e1a240f882f307d204bc112847506820a8c12280f900421ebc39180c3101509161f983f5013a0bac12286a085e7071c185835909910bc61b183ae85570cfc44a4203838e0cc41058437065103361788203038206f4066836307f60934155857d081a0bca178c203038203341fd86b68407112c10180cd07f6101c2d842038896080c14fc4210d1d080e066820b07f614141c082f5069e0f0c27983a5053e129c2e88157078a0cac10140cd85e203342db85ae895707b40ea40cd838e082c198843707c20334194c479045d033606681c1037a0fec1b183290956104412682f289570fec2c7824d0cf50ca606681c1065103360e3836304160cc40e485a3019a22841de832c86530fec2cb85890b62104433642f185e20ca2225c20b095d0ca626e80cd08960cfc1fd83288897082c2578574880b082c069869285ff104417f844a86f3106c1bc430b8416034c0ff42f18616106420f840507f6082c25785fb097e13ec06682f08617071c10581ff01a603341fd8329066e0c2a194c87106510c2e2558232838f12f40e385b309960fe418544cb838e12f42a0436d86da18ea25ec4cb0aa90bfe25e82fe8a8315042dd467b882e0bca2dbc2ab0b0112d61fd84b4897712ec15445418b6e15040e385b28b6f1504105869f0b6e0fec32ac33f10e5181e10586a28593194c16483468b9b0c7c21345a983da17322d3c0a90a9515060e384cb0b4e0d142de833d0c0e236435944cb87f61a6a262c54110cd0d4e265835287630d8c1d842c991420b24329432d865a12ce26283ae87831a5c1e044af849a0b7425784b3019a0e9433d82028b4f082c34f45a381e603d401480a48b43069c0c84307843e00cc09e41c7838e082c34f830689d3018416a4091812202c2271c43310cd138605b835288c70fe420343ad899a138a0e3c3ad09d2118c10585a907fa071a1d6c3ad09d216c41fe869a875b0c1c19d84e9075a138432a83450d650eb62d083e907e622743138301075916861fe867c89bb082c0ff446388c60c1a25bc1190781118e274820b096e16842d48249060a118c25744b789ba168c25b867e8b470c4c35a44dd8b4e0cec26e84b70b451a7618f834888c7033423144b7876e106c31984b707451a5e19b86528d0b0ce444b44b78066136c34e813c85b7003c00982da88c712dc1db8697058200cc231430789d20c1c2da86590d350c1e27486590d360c1a1d6c247075919f61c083c30d09138630385b0860f13a418385a8838f0e041e1832d019a0edc0ff8697038e072430242f186ca138417881570cf90c1e20583068d730edc1d1432b866e0caa35bc8f710d2162235ac24907591ac61db821c8d0b082c342832c8d5f002c009825e8d5b1a840d846ab8fca1c9405e880c8d5313dc34980b48d3f106411288a105921a7c1a346a78d4207fa352c0a90fe91a8e06a81fe8d13082c31780d5041618bc34480d3015d1a860e381c900291a7e08686928d130704210868903d112fe27d84bf06591a762008437038e0dac1fb469b89f612fc43344d98672136443344e98666082c200843709d11a661f382e311391a5e25b821e8d2b0e841ce82c704d91a4e02f88988c0f13ec25f86068d2321ec09e468f841607fc0d880d301aa17e430544c3822a0f0217ec2fd086710cc26144cf8772133a331c2b70cc51a360cf83d68d170ee410f46898bf206c2343c3f909691a1606681fe846f0edc11b468387fe10dc0e0841d07ed19fe2d885a90b5a0cec26e46378382074226ec63709ba19fa32ac3b70ca91a0612683ac8cff0efc207844a8cfb06f4101467b82ae129a318c33d0895138e19e8350896f0fcc0ff43e3883a0f6e18f889c875b0ff427140cb815212dc1ed80ca86f30c6c44e42ab849a0ff41c082f50c620eb41f182ab02e20de233cc34f074a18da32ac2a5046f004c00682368c6f0d941df83ae874f058c0ce8654846f090c11b8636853f0e9c14f46778432113233ac209036119ce11b80148cc7198c1534671886e070427c432b819a0caa336c2190cd918361b1860c899f10dc267466f882219b619f846089db13b41a8466b87f20fec2dd430b88160c2a26cc4c109b1199e008800d01491996262832c8cc7090c11b821e8cc30d9c32fc41b073513861b284e08cbb106424444af865a12bc16e465b801a050226fc43909bd19661fc83fd0b5d195e1fd86308cab06941eb465388320892318c36309c1101e20384b486c3092c1b042878c620a1a27fc07909fd042e046810a8ca30864451450980f21422326c20703fd037621b80df00220374325c0610c930a9c0014647821a21aa322c2c9034a0192320c3e7113918fe0cf81528b07048c0a8414987e60e82090c12102910de61268378894312842c188008c7b0cbc11040a7821a029a31dc36f002917e6095889084cb0cc4132450186120c3418885f886ab14041aa463986b6111a31bc13d0409128607580e50ed508a611483550792128231ac2fb028d18ce1db83748517082c06d428584fe0a143954287850e214c1458854850f) (ReplayFast.packedGroup 6 0x37641c8391104903462f785d904361722034c069006d029e0d2816881070ae4139408187ba180a035c3171139015e02b883310b60e4c432405780ae20c41c5883480af0e441c6885c80ab015407480e50ed901563b380eb0ff90096012875280931d5c3c980e70f4100963ce80e70f1d007e0128690800b141c00282eb01060cbc00f86690806083c036811d045d007e283800505d6020c334832f01ba088c1a6840300aa05ac43e83bb003e114c02b401f80d6007c024846d0706046c08080ff0dd603243f5406d8316187202ac05501ba0b3c29440558a0e00141758083065e0d7406e834d080609dc036817b00a901b6334803100d6088c23c811d040e027c053800f0102152407e811b08fe2314068818b0ace1c4c0fc871e80ab056413b835d04460d34071810300aa015e0c780c90c350156035805700da11b402a83830235038e018806b04461024053809f0a92003c07e811b090a11740b380e302c105660ac80bd017e1c720b0c161019202f43ed418f8e1e02fc372418b819202f43f241618e321c5413f871a82a7054c0a781e1025905663ef86e705021f72081c03106fa11ca041c32f000a0bac482835c803b083c07a40058a0e0cbc00280c5003a0d740d58540803b0d6418a800500d6141c06e834d044602dc0c5832f080605ec00e86f3028e1bb428881030562046c23e83990dd6063c08e8536803b0c540bd82e3000a01ac28380dd003a0d34111818b08060a8411680fd023611fc23e88c508d6020c02481610732056439141618e720ac4399415982d607dc0a2818902b21c5c0b0800f0262078c058422d8a0e042c37c818b81860016283857f0c46001407e81030316042c3ca400580d6141c06e822d0afe005c111834d023600142404623817a0d640d580c90f09168e05f86ca8aff0a8436c443b8c461b2a116c27702f608b41fcc2a10f6508b628382a10f7a0a0c36c41ab865e0d64087822105b202ba0c5c10301fe1e1a071c16f031606aa06ec3f90a0e0cbc06e822d040e10ec175835d01c6029c175827701ce05ec2d188028877037428380e701d615fa06ec32f01ba0d7428383f905d609dc0bd843b021603ac32386d7017a1e0a323c67f0c8e1b2a33fc2830cfb02f43c44647817a188e17d86dc8877039c07582a10f2103761fc827701d6039c0718507065e0d6406e822102f6191c3c786cd05021e4a06ec403065e141c07180e701ba04741178207014e038c201832f07f2141c07380dd023a08bc018820d08860d64311809f094a0b0421d836704dd10ee043843a8c4700c413b82610022027a2d1c5a3050209fc37e45a38df60a0c402443b887602f405f86fa88771b843e282810f850476115847881bb037408e43f987f2110c11783f9088610ec197840308f10a36146817a87f30cbc1fc82eb06ba00c407185070806102405380e701c6027c04385498a92032405f86e08a931bec05e87c487f303ac283832f0806050c311863d062a1524311863d062a0c041fc85a28c47141c07580e701c60cbc171835d0c8e1b3406487928b4703ac07380e3065e168c18b843106ba088429e82390c8e11c43c7877905f21e4a2d1c3b9008e161222dc00908b515fe288810b0f15152643e80470afd14f608780b28a6f188c2d186d2892f011c2a4445b802209820e5c0130022072a15fc07d092d068e29e81190a6d04ae09581a3029909ae05980b100b2002401e423d857e08f413a400788b609ac00388b88cf7069c0a94673829604f20fec2d703f919b610688ba8783109c18083c08cab1a9c04680148c970e4c1c688428c770a7403e83590865188e06180bd0efd186e05e87d288bf104422f844c844f0f741134607909620fc1c8882a86430c842a044ef8fce13bc39345fb84aa189a2f9c0b90c45178e1dc81b707ad176e12a83748baf10d43154139877604e22e8c3fb06fd0286018888b0141008e011803c8b970d7419783310145171e018825e8b8700b401880ee895f0a1c39784af0e7516de1b48253043d118610b84608b47030c05b86e683cf0fcc1f281e6872f0e5c1fb449d841e12722cbc4230741163e16c80e082730dac09c82c08afb071407044bd897a17c20cec55b06220672288c5110dfe186c36a4203886e082c1014575821a03ba231c553049215420cec19d0b820fe61fc85c2833b118c2ad403f804a00fa0b2c19d02c908de11b82a68377018c0dd4567833a05822b0c027007d13a602c84e888ef017c4604307876e0b020ddc05d0375049e1f98127060d016e02d8476894b003c252455f8066087a265c0f501f2132c04480310ce6000a2a0c5050f421b6c05e87848a0b13ec37880c30f9513ee05b80b90e0d13ce225858089bb236400144cb8026003c32580e0899300ac46344bf918e00ac10e44bd8bc608542eb4227842e089a25ac2a5000512be13d8734878b108c0e183f685e70bcc1e2440d881a157c2b0444b82b616520e1c1c30895129e01688c68897071400a443385760b52206c2190436159a203c1a7029d101616a82bd07ad0f162ed821b0b950f0e14b83af913a0e061a4841d03d90cae19982d7002a026c11041cb839608ea194c03101490bce10c82170b8d0a8e134884084070cc422341f186120c3c2f940cd819a100c10181f0853f105c19f82ab08660c9a122c2cf038d07c60f8840b0969)))) (q (q (ReplayFast.packedGroup 6 0xf841f744918aea0d1a22cc0b10a210ad628386b0830b0edc200889280970ad40254181830a0602206c5d703390e76206855c86f70db41ce42c588020dec22c40fb821603ec0f4423385ba0b14119448b88420e5426b448986ce185411a8694890b0f3430742d784a60b5a240c331112511ce220821e85af0d9c12d82d68807002412d8473080511fe35884a508e716dc200821f07e20fac1f2847283bb077424640ab815607a2024c10b009106de0db8616880f053c203868c88fb044c0d1445985c60fda04fc087013e00bc201418588b2061223dc03f00d9100e10e82c1071f096c268412787e6049a01fc03f0ac20872093c1270581054e0cf8152849f093c195422184420a5c0eb401d871e007216bc40305ae0f12165c2cb05a20192239c10903ad08f615c823c88db18bc08581e88297052c2cb4049810e0122039c1c1021e043403981e88117116c045446b856e071a188c40b06221a1a1c4c4d307120ec2233c1cb04c103ce08580f288bf0f4c14c4231841e08c222ec06b062e0f9c31e411b8776046a229c0f30a1203ba226c21103010fbe1f983e907de0fd41d085a103f10f7e29e865287bb0f941f3831909a9048e1b5812305810dce44f83d685cb0cfc2a1408b85ae075a01bc3f106e50066172808a802f00dc00b8019000d044608881d087330cfc2fe4397840e06c21cac90303d10e4e427864b105907f60fe8006870f0c4418685f487070eec1c181390c090cb6067832c82ff053c2b9819f02fd0e0e1c1821e85030a042d8438389a204ec10e437d8a6602642d74373812a0db21a9c7a30be61f3218ac3fd0aa50bf62d9852f022e166217cc2fd064d030619c80c0831f0ccc0c742f3882218c20c9c43705e501a61ef8192802f005c03442f780f2127a179c43f09950aae20882aa817702ec27d41f1862207c211fc235047e075a084c02f1149012e08484490095064e1f283f307d6064a161c09d01360db2121c243030d08a608b8228856f0ee408d42b3829e15b41b582c0856302a415342af8836198430a83a3034e22b2153c21b037e117a040c11701010a761dc887c852b0c5c1ae417b883205ea0f0c1e10e3d05b640987e9017a1ca2022c04502da1d82149c03105d6222c052428b862e0d22126c2170899082e19980f901de082c2c74243827e05041dc88fc808b01140b687cf02e61f5a11ec49104d904ce099823d049215ba11ec24d026506b629880990b5900a607a802901e5065e03881b08113022406d4193892209c20c7c18f065e0c042bc8115067213120c7c32f0a7e0c0426c418d86760d4a0c4c33f0c01056e1dc847a8243090c1524111851606c2082c011001a027a07dc1c10af90366107820701b1030625d832680db01b406040e582b60392027c04f01dd02fe10584370806124a049c8c7001a0a92033c1230629001e0338007015e02fa047c12d029d01be013803880cf024c3ac806f0ea6019c39f800705760be4047409380ce1cfc03782fb0ea5023e24a8756811b0aec24a406f8572019c008826d05260a5428186bc80cf019c031806e80cf1d3c033806f05861d52037c011054e1d52033c00700de019c03282b70ea901be3ae8189011a1d04037810501261d1c0c688ed0916023c1c6875a811f024c3a3808f011a003c00380fb0e920444090418d856608f20c4c387011a1d0408280930e8e023c037800f01f61d243aa864f00220abc15340fb82d218440b1409385e6003c0a6406f80de0df43ae406f8312003c03781690e92064c3a7406f831201bc0088009001e188430f86a10126053c1ca83968127004400486a100de024c039c6110bf20742037c1970e8d00f603e8040800f001c3a5806f0d7a09fc03786bd053a0a543ab875305ee0e62003c75b00de1af43a183730e8e03ec0c68073007a09dc14e82950eae1d4c1c8800705620e6201ec75b00de1af402c8507007a00ec3a8818f001a1ac42b7827b10ea1d4a037c75b035a01bc3a141ad87060dcc3a380fb035a1d4c1c88283000e065e0cb874e835b1d540d68293072504c60988168870701841c1875905621d4c44287548707043c1c1873e87670a4c0414373817e017c1b9874c817f1cfc05f83830d7902fe39f8743017e0afc3ab43998eb2043c17c873e87271d5c0648742870b0cbc0eb437383be0dca1c1c0bd0e850df60cd874e86e7053400780b0847b1d5411e8752862b08ec27e42f383be1d3210ac2bb0911034606885e1042a17520b8c0d10432085c2e240c1901a1bfc06087c682df0bcc25e40c78182031c064877a82db05bc0b8816d0ec505be3af816f0fa10b7616382748503026429a407b80f6046408a851a80f715ac089851e808701ec021427f80f60102139c699063d0126250804881030204328422d89660c9a0fec17102de1e9a0fdc3fb0c1907e61f483f3073507de00b83ab00d2078e1c2846683c3201c05e87e0804b18b4012416782ce0784361816d0d8d07860b781710e1906ae1db83d6834b0ee4104818482930fa40a4418f8e8a0dcc3a8418b883605ee1ac889c82d7081c0e741678d8a1c2c0b9871082c30ee4232407780ee01320acc6650765047633d863f07ad046e20182110925014e01480150136014a081c3bb0581040608681fe81ff110422180f481fb0ccc0fe40e991360b72072c21b037e07ea071c33303ad) (q (ReplayFast.packedGroup 6 0x216c17d87f6809700b424d80af021602c42e1865303be093c02b81ad0f761ec402587be802f126c02680550506005c0f183aa80ab206405e87ee809b1ce439982fb0ddd00d6002801d0ca60edc2008005043a18cc10f83e503aa0b3c169889d07d618e401a83d7077a0d6c16683f306be020c01d824f079e01c40d3809f03d203ec05780870c6e0024229804d065a0154050c1c50a45027e00283b7043e0f9444e835b07d6100404f829d0955027e1db821d099210040028633043e0f940ea82cf113a0fac31c803507ae093c05982cd079e069c03883bd06b604841b5835f010600ec22884ab094a120420480d904f20cb414381d2806b0f941f583f102f208ac2528477095602bc0a9400580760b3c00e83b70cc60014198819d081a083c10884d706ba07d4391880b006a02f414987e3043a087c043802f09a100d628884f708a603bc2e184be800b0edc3318311059e00141be81f101ed001601d83b70cc6027c3828723028a00d41698311059e100419785b7080611c402687330d92028413d872d000a07d2050c53b0226011c2f284c50b09027e01a83b70cc60c44167801d013e028440e80c90b6e11c440c8283067e17da064c0a306fa1e7a050c01d059e0c4401a83b70cc6030c06485a505120a0c07b832f0b6e0d74238885101421eca07bc0a306461ee204fc3b70cc603dc40580c3017a1ebc04f87e281ef007407b4035803a040c07b811f02060edc3318107003a218c16983110cda014401a8776823f07d40814107807603c41db8401090207d2081c3b70cc6211a07bc4d703e5033e2af82c080770b3c01d82b4806b0b9402384ca803b09bc00e817b0cda007408383b711d601840018035049e11ec1eb4035876e100435c8633035e106c1bc84f1072a04ec244831703b6123200ec035031600741db803502f60ff4475824f07ad00d61888103066e0674097822d0b7d007600e82cf023e041c1db840106ae0f5c475810f06b2000c236401d823e00d408680f7076e093c35c812502d60074188810306b206bc067411f86860d041b983cd09590236046842682070ef40d58311097a06d423d82cf059a0b4c081811f059a0b3c1a5812f08d216fc23a81ef0715040e1ab840108f20edc087834308ee05e4104817d020604e435c820507e2054c0bf816e88f70edc20088a106ae0d6423c88eb09ca05e423b41b5835610041db84bd036a0b3c0ae835906ae043c236c48308f50d061a08343037106ae1de81aa88d30d0c269426f8622156a102c27104de0812109c2130c5508161208204872719e42e0438b87160e4a092c125074d11362aa81170a9d10be250876481eb1e241c8877c805303d401484fe872b0d9c10f84a3055d05de0dd847702ed00ce1ba83a3055e00cc234421b87ca12aa0b7c1ef0b7e05bc06ec0dd1079025608680950029076646c882882b7056c23241bf88420e5432940e5837e039410d8499085e0762179c5290132167a135c33d09da0bca04ac3f107e602520e6c1cd015209aa211c277010509ae13b80830fe623bc135881b0f6e030c39b41fd877211320b9c3fb03f9058e19b84d6808b01140b981628017002c243424d86ce106c34a88ad00c6069c1368660844f089c12643c9876e082409c841d080e11b216bc423080210dc16b81c10919079e0f6841d03e9054e1f283f302a6079a181c62706d20a9217fc5550232153a0d1c1a308fa04542f440c7897209ec1448702818b0c0c19e82f305fe142c28784b10792138428640018c6a000205dc541018e136405d80c50dc5136606385a30d9d12e640a82830e01112e43f8432817302e406d81fe865b15a4196851c83a7146428981d30a2d103e13480470ee903a62f285e70bd617b407485f087fb11dc0dd834a819f14cc2c085950896033a116c36504590e3e21186330d721224019867285bf12e416f431380d222ac10f409d871e0272105c20b01c507f61fe85aa82e7001c0fe81730f5108fe082823e81d30c4c2078269067a03a2127c05f00c20f3a07ec24f01f90f76009865a838b0cfc11640ab838a02aa0cdc3dd0859027e04f80a28097066c025447d844611f20a9c15303d10f561ea822e89ab21fc322446d838211b204ec3f1013a038a269c48509590076198820f003912be15e8070882f0f941314415888a061a032c10d00c90e262b981b0815710840554377857a0aec14c435387120dda0acc63f0c2d033e0678158806f0fcc01b4321882e10542e9407f80fe0b52143c025050618a20b3c0b10a020c820b1c1fd0f4902e602f81630361029e47d80a6808b011405c816684f309e426986de80770b4c01d428586720cfc2ff418986720622050c2eb014109e61a980c30cf9039e2578287050a09e202ac0250c5209f402a800709aa039c3c644d58f3609f43ce44d38be61bd2265c33f0b0d0e1e1878386898b0cbc43e438b87160e341c888448717209c1c5882e84f30a1c13c43c589f20db41e244bd820e000a25dc0210c1203e204ec09d01361342259c2970d61013e05984f711de0164027446b822612ca159c435056d08e621b846a803308e400c4193887a064a0cfc19f056512ce08c852c814f029c1cf44a1816223bc16c863c892b0f4c131449384aa1ac210cc2190a950fbe0ba867482e3082400880090d5a1a9c0af80d700c903460b880d087c3) (ReplayFast.packedGroup 6 0x1dc24983d7079a17ec1f983f10bb6019c00c84350802129429c802f003e07d40f2845880ef0114000844b044901b6022849480cf01141db842d0002184c20280590591011620f801906220f942fd8001076e16dc1608271083e10642df842103de160c1c581d9089e020403b4019876e00641f282c1083e108400080a904aa106425284e9016a112c455832503e60e1c42487e505f620fa021c0450a890066054825500020edc00c825304b610d42008263044a0f2c43f8347080a043c02180f1060e0dac04a82ed05d6120c0364019876e10d420083f107ea1a6416c80190582019c2458507012207cc288402f805e03c2054c3b701da0f4c054847e81e310d434840ed882e189a075c05f01cf018c1e684288183000406040df82f6194a06ec13105b605a2046c08d0ca5030e16a84330cb902fe18f80e681770c5c00d40a9888a08ba052c06b03ce0a2a040c3390aed01de42683911081019615d8064808f14cc023858080eb000419a406f80021552029c53b0b9e17942fb80810be9013e21a8335042501262aa8039822a145200ec0a9054e164a00dc01b061a013c2aa401b807210c400d88ef020a0a94352854a8037007410680a5007201dc03a80a50862006c07b401d8862152c218803900ea029400e8049003702a43c287cb01760454075801b085e1552024c091016201242ef8200803b088c218834900ea029447780390016041402980f700de15440d7801c80df0bbc2ac88ef0152002c17781510faa041404b806f07220e343f882dd0ff5014e04b81af033615441388053017e151c2078562817f02a406e84970ec9029601c851480eb00e401f80a3086201d42a5851501521e1405880a5016501de21880b100ee0122052c0490012123a03ac3090aa500e601c830d0aaa00e4027c30f059e154201cc20f0072013c199819b01be0612027c039035e083c218854b0ab2154c054815900ea22741f2804f0ff202943ea878507220e3433387f10ff60b1c22a40a58ff21f2c04b85050186006c05f847301f1013e218804e80eb1544124842304d2214c3f8888b016101be3fc88ef0f8100e601c80f5001a10c402782a50fe900e60768431009e00e403a832904ba02ec168806e80eb03d42188349009e190c0d7815904460adc09f889d07d20f9400e855101fa09140788134807303b407a8431009e1fb401c864100e900e60528133007202ea076c431009e06bc07a800f0012004419580ed0fda04cc0c1803985a200e2027c0b10cda013a07bc4310a95013e004804e81eb10c42d340f182ca185a03bc0b1045e002403b40df887a12ec0d040dd815209a418784230fe223bc3da40c9847e09b2063c3fb0aad030621082090c5e13d426b810d09aa098a05fc6f10faa0a441c887f0817306cc1e683d6814309cc44e403f8aa6026428a401d8a9e155c2ac81eb075209a40e6854a802b00740648015062a153c2ae811907810056064801d076e0c642a880c10626005408e803f00f613a405985a90af6159413480a0807f02fc2d4857b073a02e200ac319076e0304189803f0aa2007400a821d043e0fc41f5836b018e0adc22880e2818f01ec019c0c700650056064855d019203041db80dd06d6101c12d85b7002a02ac16440dd85c6096c20e8319076e0c4c01f85510b6e0ffc18380dd086a070c16240dd8af6070c134819907ed030631982470181032619e8301075a130419340bd8436087a05cc31903da0c4c06e401d8c4a00742a540a181521f2204fc36f0295021e205832080d30edc31986b9055e08d412640578cea01560ba84af07ad0136173825c809712141c180ab059500ee20e842c806b06bc1db8633055e0a3c11a824d074500ce40d881704fa1c2200ec4e30d09005e1de826a800b16fc32c839280030b3c00e83b7000a00d41508017019e00cc000832f052900ce001803280030edc0028017006a0b3c35784070002100415080cf009a015c025803b003a0154034843b050615c2034c39101ea1e5c05e86d080030b3c0028035076e005c06782a108020004026c00300990006025803b003a0004025808704d20b3c0028035076e005c06780330d5e0c1c03481ac810f0b3c0028035076e005c06786af060e0bcc034c33109ce04f202bc3b7002e033c01a800500760b3c20080f100aa117413c804d911602c4275841d03b9012e1db8017019e00d4150800500760b3c02580f10066020c42d4033876e100427881af08360c5c244848d03b600ca025c3b7002e033c002803505420b3c200804b09e206bc20d83170912136c019888b03b6000c1e2404b800a005c18383b7006a00ec167801d0106015422e804d11161abc02b835d05a6109c44e82cd088a0cc424f83e905e6012c14380df0172065c1f783d6809706b41b2804a80af0b3c1db8083007606642008639002e100416783b7000a00ec041819900aa117426d804d006a222c35780cf060e007428480570d0604f432982650502037c0d683bf0c5a0d940504057876e005c0678401059e001401d80830332015422e804d006a015c215825f0396081c255405780762024061872080ab00d4167801d0526172a026c2cf01060fe401a404b835a0a041df80a0802f001416783e503aa00d4447840107d60fcc246802d11160da42e3836700d20a84212803b003a0dc4025801710c6))) (q (ReplayFast.packedGroup 6 0x9429a829f0a490096314804f004901b6186826a80cb09bc0328035806a02842ac4065852e10b400d8380808f02ec0524005800203040028047059e00ac156405184fa1542027c2830aa100a613485508033110c2208028800b005400280b7015619b400c866b0172085c3374019800a000400c86590cda032a00cc0010cda155405b80ab017200640548117044d001600280c10cd60d8c1a783a5009e055c1da404f802a19ac06082f506c602ac10481b1037a070405a8413087101160eb8441080900ae1258550802b00540158035800e155a019c0330aa1005600a80d50aa900561fd8035002a1084015889d06020112015c04f006a02f401586570181013e01580c1009e0ee41eb83bd03f500ae01a8015005601b2027c035002a108424a4035825e035402780510412001401a830b0472034c0db81bd07d207040b981cf04c6055c1de85a9017e03041b2808709be0ec201ac0510412013c06a803509d201941e9849505320fa4080406584120ee40028059025e0f5c0c083bd02ae01cc329806480e70ef4097844f085a019605f866b06ca131a01ac0d500a20cd401a4051809e09bc3298051083201cc0ea861903d9014602783d30532098c1f4805900be01940e8864d02ed013e06a80e7025e03541658551018601441dc804f006a035c20283d700f20ef40d2809102ae04dc04680bf01820ea41a940d782ba117a061c61906ee06e2028c26f00a203540e3851480a3001c06a80c7089a0f042aa401584de10640ea81ed01aa09bc00a865310fe106421680d501850056137801501ae006a00ac26f01aa03ac20c8435002a036402c866d044a22841e98007027e006c1ef86170146014431d804281b3035407582ca81af0c7c06ac0df059e04bc05f800101820d842a840cf8772090a065c0b90156155405b8411067a1182060c3110b75011e1888046817f0c442df40bd862213ca05cc3110b3502de1888594816b0c442c640ab86221702054c3110a6502861d48550813b0c6c00d4099860a154204ac0990bba0c24065408b801e022a048c4410829006600c819c802b005406e408f802a119a042c0150479020600a820280ef00543384075802a04b2038c015032101be00a847880d3005411d4067802a111a02dc01507ed01560ed814880a70ae4064404b873a078201ac4cf002b0c441ff855a800f001c00a801a800f00d4003804b076e014c0cf8123071e0dd435c82590279014e01a841d00960edc093800708ee014c252860a80a700d420e889d000e012c0dd8001096601fa01ac3b7017a001c02581bb000207b41a4829700fd001e003801f80360eba003c04b003e0edc1eb82bd08020afc093803504ee0c6414b821d0c66087c18188a9094a132403883f107d60f94094824f021202bc0ea840703d207b41cb8053041e0364003405380960edc09383d7003e00d414b8633043a087c094840707ca093c25280af03d202140ea4035806a012c1c78052806b00d4029c04b003e0edc1eb82bd0002016a025c04b07ca005444e404b80a60eec160804b02f21a2c21f866d00aa019c0678001080210741f183f70b6e070a033c3d7057a000403485a900b7016c1e7405580020f9c05040538d1619b41e1404b80a6012c0008335077613742324053877616dc02984b508c9014e34582e7113a19b41c0404b8776033c34581390a0e012c2db819b0656046c1998293028603cc0a380b70329012e000866d0d16012c0f68349052e1a72025c0010d1610741f18297113900ae01584d6805f0aec1a3402b80020d14097802b0002112a015c139077602e40a7866d009600ba002c005009e00041a24005800a1a2c015805300aa122402bc41b04dd0156002802b00a60eec160804f041219b4000831300ae0c4403385b700de01540d883e9095501be0f7831d0a02181c2df406784120eec06782c100aa1ab202bc1c107760014160804f00ad014e104813900a605440e0838880a70eec067868b0412014c09581b10d5a08d41f040538776033c345813905ad00ae002868b04a20eec06782090d4e1ab41c1815f01ae0b2a002c04f07760fcc1b3867500aa019c1b380530622013c249802b0009014e02783f306ce019c037866d07ca0da421b840107e219d40af808f0622014c1e484aa80a719b4104813900020eec029813b043a091c12d802d01d214040c381a904521482029c5bf04e2082432a81e9031207bc151805280cf0fcc30883e5009e000406a8383013a0f6c0ce404f818219b4017c5a904dd005600080150aa9006615980188057082421b807502c1007e00f8019000200ac20c889d052e1732015c12f00da021c00080190a021a1c2ad401f825e0edc10e88a9043e0f94119801f0032000403b83b7043a087c25284d1005610041f883e5005e08540928127003200040338081009e0894088810d03a10206248822480cf154400080eb076e049c10e8125072e087c1f28215046e1294268802b08020fc4017801f00ce01b400c82d105960894032810f01de001e0e980ef00020dc4314816704f200fc21281f7000d01de13b80be803f0edc283821f07ca10d4200821d043e0fc400f406d80320edc000848500da0f8c0338127059602ac0df406d800200642808311000216d400c86590089019e1db8123025e101a022c16308ad00661db804500da) (q (ReplayFast.packedGroup 6 0xe016800102e600542ae80030ab20efc1678001002a15742a980c50aa9000e02a80150aba01bc018855506020cf425b4001800e002402b8069007e00b4005804d00060004004805700d600fc00c807d04fe0112001c009007e015c035800b00d200540c7802d0882006c180800504ce0ae403f83d7077a000c0398411031a0e6417c4003801200fc0158002800b002401f805700d6002c0348015005a013400d80048017002402b803f000200b4034801903ae141c22d80af009d000600d80010112001e004803f00ae01ac2744001801200fc304800900ae006c03482eb007e0ba400080c90066006c004805700d6001a000c00900ae01a41758001088600fc00d800b020a01ac02e8061004611c400882bd001e0e7c202800d11f10006004805700d20ba401f801b002e0324000843700ce00241e88012802f006c004803f020a000423882bd002707e40ff4009803a004c00b800900fa0b52009c0170026002600b8083003e00841508009103d008600a8345000208e4016801700ea01cc02580290142218200fc001047200540168017001e00cc03a80a100e5006e000801f008e08e200cc3e700d20b84031806b004e005400c801b00a60016007800d0009001e235800680370f9c0358239000100661f3806900c600f2009c05d00810046017801a8003005400b8000801f0d14025886110b2014439e400d80ca01ac01e8009009200ca000c001000a019403585548003001400f800f00260c04032803d0072065401983b308e20214008800d00020dec1de80250ab9004e007834d001201241a6834510420cec2ae400f91b2007c007834d0026042c00c804301c613a42c74019813600d2009c34d0666007c00781450026084400c802101de129c03b80328043007c17580208027004c0334021803e003c00c8033069a01da00cc01f069a0c0414684710022090401a8019043e1574063833b004100d627480e08003076c000402586aa0f640c6402188ae1552002c0050001006e15e8298801f008414d80410c1201641054001804a00b401b800f0b72006c01a806d006e00540078285001e006c01a8001016202cc03080590a7a01b401b8015060220ec407807100ea05c4066400f800202c400780370166017c0aa8061002209d400a83cf071500d600a855d007600dc01a883c8003000400a802d018e15741bf850b0aaa152c33b80548003006c15f801b008e000405185108003006c15f801b01aa15741ac81e109de0004224808107a205b2003c00700b5012e19c855480030004025407780020bfa03ac001034501ce00082fc80e30004068406b80d609ba037c37904dd01b618d826e80d322741374065883a09ba031c31904dd016e000852680ab00042a74047862e09ba01fc2ef04dd00ee00082190a9d0096275826e80370d24137400784de000400d80150b3a00742aa80070b7a0c3408b83fb06a9006e00d801d04de001c2aa830d067a01b41a883bf099a17442dc401d808e09ba00dc26f000e000413781af06020c5c2aa807b018e0d5200bc26f007609bc18c8349000b07b4000c26f000202742aa8005002a001c31285bd00aa162c00b81c7003900161378001013a1554002801b06020fec01280150b620cf400b84c30c4a14ac2c481c70562164200bc26f000202742aa801b0602005c2f1402584de006c1808680800309bc01f81eb000a006c18f800101be154c2ae80250a9500fe1378005007e028c00d831f0002016c3d5800508c5016e1378005007e028c00d831f000213c42ac88ab00521eb201fc26f000a006c18f820f0662016c118803f00dd016e137800500360c7c0f581b701be0c0400385570a8a152c2ae80cd01ca153202ac26f013a155400285ab0a5e045404a86250b15004e13780ff00f2056a002c26f000a006c18c805500250016137800503d602cc137801b063202ec27440558ac2013e1758043801209e2002c013001209bc00280bb00922042009c26f00360afc137801b0632004c002844500a600cc05d8048802709bc00d804f05d2110405d83190c4a00b427480b300aa11c415c846f002600341ee807f00f2033c1d3804280ab09bc00d8319006609bc05d80050091013e13784dd07aa1192002c4dd0666083c0024035806a09ba01fc4bb015900de278826e803f007c1374031835e09ba016c00704dd009618482df0555000e15484a905e100060018001007d000e1988097041e06dc24e80930c2e000c0374001812e0cbc3368001093a083c253838507da00160378616800302ec000866b00090026137800704de019420d806b00120094199802d09e210b411c828d013e01540a080a70062129c130819300d100c627381fd078e01fa016c26f004e019420d828d005a018c15e865f073e0fac038402d804a0024013833300ca00b41b682c30442022a016c26f004e019420d839b0742069c0a680130c9201d2013c69904dd00961378065083610b41378065083601ac01284e908b6036a012c26f00ca106c03584e904de019420d85070542051414684f100120094130808f00aa01a2012c26f00ca106c00a889d0a0e0a840a2828d05d60c0434c82f700120094059803700b60724027402580ee0982004c26f00ca106c035800904ae009c018802d09d20a3403980db004a1452039c0090b8608e4070404f81b6) (ReplayFast.packedGroup 0 0x802d0006154c2ab80990d01)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14472 : (runProg 6 (evenMask 217) (s14472,get4 s14472 0) p14472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h43 h64 h76 h80 h84 h90 h95 h102 h104 h107 h109 h116 h117 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4125 u20 20) u26 26) u84 84) u90 90)
  have u67 := (R (R (R (R Z4126 u20 20) u26 26) u84 84) u90 90)
  have u5 := (R (R (R (R Z4127 u20 20) u26 26) u84 84) u90 90)
  have u69 := (R (R (R (R Z4128 u20 20) u26 26) u84 84) u90 90)
  have u12 := (R (R (R (R (R Z4752 u20 20) u26 26) u76 76) u84 84) u90 90)
  have u38 := (R (R (R (R (R Z5077 u20 20) u26 26) u84 84) u90 90) u102 102)
  have u45 := (R (R (R (R (R Z5080 u20 20) u26 26) u84 84) u90 90) u109 109)
  have u53 := (R (R (R (R (R Z5084 u20 20) u26 26) u84 84) u90 90) u117 117)
  have u37 := (R u53 (R u45 (R u38 Z1879 38) 45) 53)
  have u41 := (R u57 (R u45 (R u43 Z2095 43) 45) 57)
  have u46 := (R u62 (R u45 (R u38 Z2356 38) 45) 62)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s14472 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7303 u80 80),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1497 u95 95),(R u126 (R u121 Z2996 121) 126),Z5852⟩,⟨Z387,Z1827,Z3471,Z6440⟩,⟨(R u7 Z713 7),Z2242,Z3876,(R Z6785 u80 80)⟩,⟨Z1124,(R Z2608 u116 116),(R (R Z5206 u26 26) u90 90),(R Z7043 u28 28)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7486 u80 80) u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1579,(R u121 Z3057 121),Z6032⟩,⟨(R Z488 u76 76),(R (R (R Z1919 u69 69) u102 102) u109 109),Z3618,(R Z6592 u95 95)⟩,⟨(R u1 Z823 1),(R (R Z2291 u76 76) u107 107),(R (R Z4919 u20 20) u84 84),(R Z6841 u28 28)⟩,⟨(R u71 Z1165 71),(R Z2663 u116 116),(R (R Z5356 u26 26) u90 90),(R Z7078 u80 80)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z7751 u28 28),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,(R u65 Z1701 65),(R u126 Z3207 126),(R Z6212 u37 37)⟩,⟨(R u12 Z555 12),(R u71 Z2018 71),Z3735,(R Z6716 u80 80)⟩,⟨(R (R Z914 u84 84) u90 90),Z2435,Z5050,Z6885⟩,⟨(R u121 Z1274 121),(R u53 Z2839 53),(R (R Z5417 u26 26) u90 90),(R Z7168 u116 116)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z7830 u116 116),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1761 u102 102),Z3341,(R Z6308 u80 80)⟩,⟨(R (R Z651 u69 69) u109 109),Z2163,Z3806,Z6748⟩,⟨(R Z1070 u69 69),(R u57 Z2509 57),(R (R Z5089 u20 20) u84 84),Z6905⟩,⟨Z1376,(R u121 Z2953 121),Z5580,(R (R Z7248 u28 28) u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7446 u28 28) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u126 Z1535 126),(R u57 Z3020 57),Z5968⟩,⟨(R u65 Z418 65),Z1834,Z3501,Z6468⟩,⟨(R u7 Z725 7),(R u43 (R u12 Z2246 12) 43),Z3881,(R (R Z6791 u80 80) u116 116)⟩,⟨Z1129,Z2617,(R (R Z5317 u26 26) u90 90),(R Z7051 u116 116)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7591 u28 28) u37 37),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z3094 u28 28) u64 64),(R Z6080 u37 37)⟩,⟨(R u43 (R u12 Z503 12) 43),(R (R (R (R u38 (R Z1945 u37 37) 38) u40 40) u46 46) u54 54),Z3671,Z6620⟩,⟨(R u65 Z847 65),(R (R (R u45 (R Z2318 u41 41) 45) u46 46) u61 61),(R (R Z4940 u26 26) u90 90),(R Z6847 u28 28)⟩,⟨Z1182,Z2669,(R (R Z5375 u26 26) u90 90),Z7107⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z7763 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u38 Z1723 38),Z3231,Z6232⟩,⟨(R u12 Z564 12),(R u71 Z2023 71),Z3756,(R Z6725 u37 37)⟩,⟨(R Z943 u3 3),(R (R Z2450 u107 107) u109 109),(R (R Z5068 u20 20) u84 84),Z6889⟩,⟨(R u121 Z1280 121),(R u120 Z2858 120),Z5438,(R Z7195 u80 80)⟩⟩,⟨⟨(R u7 Z335 7),(R u43 Z1773 43),Z3372,(R Z6336 u80 80)⟩,⟨Z657,Z2175,Z3833,(R Z6754 u28 28)⟩,⟨(R (R Z1075 u69 69) u117 117),(R u121 Z2541 121),(R (R Z5103 u20 20) u84 84),Z6925⟩,⟨(R Z1393 u95 95),(R u121 Z2957 121),Z5633,(R Z7256 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u126 Z1546 126),(R u57 (R u43 Z3030 43) 57),Z5988⟩,⟨(R u65 Z428 65),Z1848,Z3546,(R Z6500 u95 95)⟩,⟨(R (R Z754 u80 80) u95 95),(R u43 (R u12 Z2252 12) 43),Z3886,Z6818⟩,⟨(R u7 Z1141 7),Z2623,(R (R Z5330 u26 26) u90 90),(R Z7062 u37 37)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7612 u37 37),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1658 u80 80) u128 128),(R Z3120 u128 128),(R Z6148 u37 37)⟩,⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R u7 Z1995 7),Z3708,(R Z6660 u37 37)⟩,⟨(R u65 Z854 65),(R u126 Z2390 126),(R (R Z4947 u26 26) u90 90),(R Z6861 u116 116)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R u53 Z2741 53) u54 54) u61 61),(R (R Z5381 u26 26) u90 90),(R (R Z7139 u37 37) u95 95)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z7797 u37 37),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1741,(R Z3258 u128 128),(R Z6260 u95 95)⟩,⟨(R Z620 u5 5),(R u120 (R u104 Z2075 104) 120),Z3763,Z6735⟩,⟨(R (R Z967 u67 67) u84 84),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R (R Z5076 u20 20) u26 26) u84 84) u90 90),Z6893⟩,⟨Z1353,(R u120 (R u104 Z2907 104) 120),Z5468,Z7204⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1815 u67 67) u107 107),Z3384,Z6376⟩,⟨(R Z700 u80 80),Z2185,Z3859,Z6760⟩,⟨Z1082,Z2560,(R (R Z5133 u20 20) u84 84),(R (R Z6940 u37 37) u80 80)⟩,⟨(R (R Z1443 u76 76) u90 90),(R u121 Z2961 121),Z5652,Z7274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7468 u37 37) u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1560,(R u121 Z3045 121),Z6016⟩,⟨(R u12 Z453 12),(R u104 Z1857 104),Z3593,(R Z6560 u28 28)⟩,⟨(R u12 Z777 12),Z2282,(R (R Z4907 u20 20) u84 84),Z6825⟩,⟨(R u7 Z1148 7),Z2658,(R (R Z5346 u26 26) u90 90),(R (R Z7072 u28 28) u80 80)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z7734 u28 28) u95 95),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,(R u65 Z1694 65),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6184⟩,⟨(R u12 Z548 12),(R u104 (R u71 Z2010 71) 104),Z3716,(R Z6672 u37 37)⟩,⟨Z897,(R u45 (R u43 Z2402 43) 45),Z4990,(R Z6871 u37 37)⟩,⟨(R u120 Z1228 120),(R u126 (R u120 Z2813 120) 126),(R (R Z5403 u26 26) u90 90),(R Z7159 u37 37)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7815 u116 116),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1754,Z3318,Z6284⟩,⟨(R Z646 u69 69),(R u121 Z2119 121),Z3800,(R Z6742 u37 37)⟩,⟨Z1025,(R u104 Z2485 104),(R (R (R (R Z5083 u20 20) u26 26) u84 84) u90 90),Z6898⟩,⟨(R Z1364 u28 28),(R u57 Z2933 57),Z5516,(R Z7232 u37 37)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z1820,Z3439,Z6408⟩,⟨(R Z704 u80 80),(R u43 Z2198 43),Z3868,(R Z6773 u37 37)⟩,⟨Z1113,(R Z2585 u54 54),(R (R Z5177 u20 20) u84 84),Z7037⟩,⟨Z1461,(R u62 (R u57 Z2966 57) 62),Z5772,(R Z7288 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z7355 u28 28),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1498,(R u126 (R u121 Z2997 121) 126),(R Z5930 u37 37)⟩,⟨(R u1 Z392 1),Z1828,Z3472,Z6448⟩,⟨(R u7 Z714 7),(R u43 Z2243 43),Z3877,(R Z6786 u80 80)⟩,⟨Z1125,Z2611,Z5222,Z7046⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7572 u37 37),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1606,(R u121 Z3059 121),Z6036⟩,⟨(R (R Z489 u76 76) u90 90),(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117),Z3619,(R (R Z6596 u95 95) u116 116)⟩,⟨(R u65 Z840 65),(R (R Z2292 u76 76) u107 107),(R (R Z4920 u20 20) u84 84),(R (R Z6842 u28 28) u37 37)⟩,⟨(R u71 Z1167 71),(R Z2664 u116 116),(R (R Z5358 u26 26) u90 90),(R (R Z7080 u80 80) u116 116)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z7752 u28 28) u116 116),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,(R u65 Z1704 65),(R u126 Z3208 126),Z6220⟩,⟨(R u12 Z557 12),(R u71 Z2019 71),Z3737,Z6717⟩,⟨(R (R Z916 u84 84) u90 90),Z2437,Z5056,(R Z6886 u80 80)⟩,⟨(R u121 Z1276 121),(R Z2850 u56 56),Z5418,Z7181⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z7840 u37 37) u116 116),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1763 u102 102),Z3351,(R (R Z6316 u80 80) u95 95)⟩,⟨Z652,Z2164,Z3823,(R Z6749 u80 80)⟩,⟨(R (R Z1072 u69 69) u117 117),(R u57 (R u53 Z2512 53) 57),(R (R Z5097 u20 20) u84 84),Z6906⟩,⟨Z1377,(R u121 Z2954 121),Z5586,(R (R Z7251 u28 28) u37 37)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z7447 u28 28) u37 37) u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u126 Z1536 126),(R u57 (R u43 Z3021 43) 57),(R Z5972 u80 80)⟩,⟨(R u65 Z422 65),Z1838,Z3505,(R Z6472 u37 37)⟩,⟨(R u71 Z742 71),(R u43 Z2248 43),Z3882,Z6794⟩,⟨(R u7 Z1132 7),Z2619,(R (R Z5321 u26 26) u90 90),(R Z7058 u28 28)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7593 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1643,Z3107,Z6104⟩,⟨Z531,(R (R (R u38 (R Z1949 u37 37) 38) u46 46) u54 54),Z3675,(R Z6632 u37 37)⟩,⟨(R u65 Z849 65),(R (R (R u45 (R Z2319 u37 37) 45) u46 46) u61 61),(R (R Z4942 u26 26) u90 90),Z6856⟩,⟨(R Z1203 u20 20),(R (R Z2692 u20 20) u56 56),(R (R Z5376 u26 26) u90 90),(R Z7129 u28 28)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z7764 u28 28) u116 116),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u38 Z1724 38),(R (R Z3232 u61 61) u64 64),(R Z6236 u80 80)⟩,⟨(R (R u12 Z569 12) u28 28),(R u120 (R u104 Z2062 104) 120),Z3758,Z6731⟩,⟨Z958,(R (R Z2453 u107 107) u109 109),(R (R (R (R Z5073 u20 20) u26 26) u84 84) u90 90),Z6890⟩,⟨(R Z1282 u90 90),(R u120 Z2859 120),Z5441,(R Z7198 u80 80)⟩⟩,⟨⟨(R u7 Z336 7),(R Z1788 u3 3),Z3373,(R Z6340 u80 80)⟩,⟨Z663,Z2177,Z3837,(R Z6755 u95 95)⟩,⟨Z1076,(R u121 Z2542 121),(R (R Z5120 u20 20) u84 84),Z6928⟩,⟨Z1427,(R u121 Z2958 121),Z5636,(R Z7261 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z7452 u28 28) u80 80),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1547 u90 90),(R u57 Z3031 57),(R Z5992 u28 28)⟩,⟨(R u65 Z431 65),(R u104 Z1849 104),Z3547,(R Z6512 u37 37)⟩,⟨(R u12 Z770 12),Z2253,(R (R Z4904 u20 20) u84 84),(R Z6819 u28 28)⟩,⟨(R u7 Z1143 7),Z2632,(R (R Z5334 u26 26) u90 90),Z7064⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7621 u37 37) u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1659,(R (R Z3123 u116 116) u128 128),Z6172⟩,⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R u7 Z1996 7),Z3712,(R Z6661 u37 37)⟩,⟨(R u65 Z856 65),(R u126 Z2393 126),(R (R Z4950 u26 26) u90 90),(R Z6863 u37 37)⟩,⟨(R u120 Z1212 120),(R (R (R u53 (R Z2743 u37 37) 53) u54 54) u61 61),(R (R Z5397 u26 26) u90 90),(R Z7152 u37 37)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z7799,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1746,(R (R Z3259 u95 95) u128 128),Z6264⟩,⟨Z628,(R u120 (R u104 Z2076 104) 120),Z3775,Z6737⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z2477 u46 46) u64 64),(R (R (R (R Z5078 u20 20) u26 26) u84 84) u90 90),Z6894⟩,⟨Z1358,(R u120 (R u104 Z2914 104) 120),Z5501,Z7211⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1816 u67 67) u107 107),Z3385,(R Z6380 u37 37)⟩,⟨(R Z701 u80 80),Z2186,Z3860,Z6761⟩,⟨Z1088,Z2576,(R (R Z5151 u20 20) u84 84),(R Z6942 u80 80)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R u121 Z2962 121),Z5670,(R Z7276 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7472 u80 80) u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1566,(R u121 Z3046 121),Z6020⟩,⟨Z473,Z1859,Z3609,(R Z6572 u95 95)⟩,⟨Z782,Z2285,(R (R Z4908 u20 20) u84 84),(R Z6827 u116 116)⟩,⟨(R u7 Z1149 7),(R Z2660 u116 116),(R (R Z5350 u26 26) u90 90),(R Z7074 u80 80)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z7738 u28 28) u95 95),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u65 Z1695 65),(R u126 Z3197 126),Z6188⟩,⟨(R u12 Z550 12),(R u104 (R u71 Z2012 71) 104),Z3719,Z6708⟩,⟨Z909,(R u45 Z2404 45),Z5000,(R Z6879 u116 116)⟩,⟨(R Z1229 u84 84),(R u126 Z2816 126),(R (R Z5406 u26 26) u90 90),(R Z7160 u37 37)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z7821 u37 37) u116 116),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1758,Z3322,(R Z6296 u80 80)⟩,⟨(R (R Z647 u69 69) u109 109),(R (R Z2131 u107 107) u109 109),Z3801,Z6744⟩,⟨(R u53 Z1032 53),(R u104 Z2491 104),(R (R (R (R Z5086 u20 20) u26 26) u84 84) u90 90),(R Z6899 u116 116)⟩,⟨Z1369,(R (R u57 (R Z2948 u41 41) 57) u61 61),Z5519,Z7234⟩⟩,⟨⟨(R u71 Z366 71),Z1821,Z3443,(R Z6416 u95 95)⟩,⟨Z705,(R u43 Z2207 43),Z3873,Z6775⟩,⟨Z1114,Z2596,(R (R Z5186 u20 20) u84 84),(R Z7038 u80 80)⟩,⟨(R (R Z1469 u30 30) u61 61),(R u62 (R u57 Z2970 57) 62),Z5781,Z7289⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z7393 u116 116),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1499 u95 95),Z3018,Z5960⟩,⟨(R u1 Z398 1),Z1832,Z3473,(R Z6460 u95 95)⟩,⟨(R u7 Z719 7),(R u43 Z2244 43),Z3878,(R (R Z6787 u37 37) u80 80)⟩,⟨Z1126,(R Z2612 u116 116),Z5256,Z7049⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7588 u28 28) u95 95),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1614,Z3071,(R Z6044 u80 80)⟩,⟨(R (R Z490 u76 76) u90 90),(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117),Z3620,(R Z6600 u95 95)⟩,⟨(R u65 Z843 65),(R (R Z2293 u76 76) u107 107),(R (R Z4937 u26 26) u90 90),(R Z6844 u28 28)⟩,⟨(R u71 Z1171 71),Z2665,(R (R Z5361 u26 26) u90 90),Z7083⟩⟩,⟨⟨⟨Z247,(R Z7753 u28 28),Z247,Z247⟩,Z1706,(R u126 Z3209 126),Z6224⟩,⟨(R u12 Z559 12),(R u71 Z2021 71),Z3738,Z6719⟩,⟨(R (R Z938 u3 3) u20 20),(R (R Z2448 u107 107) u109 109),(R (R (R (R Z5057 u20 20) u26 26) u84 84) u90 90),Z6887⟩,⟨(R u121 Z1277 121),(R u120 Z2856 120),Z5426,Z7184⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z7842 u37 37) u116 116),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R Z1764 u102 102),Z3353,(R Z6324 u80 80)⟩,⟨Z653,Z2171,Z3824,Z6750⟩,⟨(R (R Z1073 u69 69) u117 117),(R u57 (R u53 Z2518 53) 57),(R (R Z5101 u20 20) u84 84),Z6913⟩,⟨(R Z1389 u95 95),(R u121 Z2955 121),Z5596,(R Z7253 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7449 u28 28) u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u126 Z1541 126),(R u57 Z3022 57),Z5980⟩,⟨(R u65 Z424 65),(R u104 Z1845 104),Z3519,Z6484⟩,⟨(R u71 Z746 71),(R u43 (R u12 Z2249 12) 43),Z3883,Z6795⟩,⟨(R u7 Z1135 7),Z2620,(R (R Z5325 u26 26) u90 90),Z7060⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7595 u28 28) u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z3118 u116 116) u128 128),(R Z6112 u80 80)⟩,⟨(R (R Z540 u67 67) u76 76),(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54),Z3677,Z6644⟩,⟨(R u65 Z851 65),(R (R (R u45 (R (R Z2320 u37 37) u41 41) 45) u46 46) u61 61),(R (R Z4945 u26 26) u90 90),(R Z6857 u37 37)⟩,⟨(R (R Z1205 u20 20) u56 56),(R u53 Z2732 53),(R (R Z5377 u26 26) u90 90),(R Z7130 u28 28)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z7766 u28 28) u116 116),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u38 Z1729 38),(R (R Z3234 u61 61) u64 64),Z6244⟩,⟨Z599,(R u120 (R u104 Z2064 104) 120),Z3759,Z6732⟩,⟨(R (R Z964 u67 67) u84 84),Z2454,(R (R (R (R Z5074 u20 20) u26 26) u84 84) u90 90),(R Z6891 u28 28)⟩,⟨Z1341,(R u120 Z2860 120),Z5442,(R (R Z7200 u80 80) u116 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z1813 u67 67) u107 107),Z3376,(R Z6348 u80 80)⟩,⟨Z683,Z2180,Z3840,Z6757⟩,⟨Z1077,(R u121 Z2547 121),(R (R Z5128 u20 20) u84 84),(R Z6938 u80 80)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R u121 Z2959 121),Z5645,Z7268⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z7461 u80 80),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1554,(R u57 (R u43 Z3032 43) 57),Z6004⟩,⟨Z436,(R u104 Z1851 104),Z3550,Z6524⟩,⟨(R u12 Z771 12),Z2279,(R (R (R (R Z4905 u20 20) u26 26) u84 84) u90 90),Z6822⟩,⟨(R u7 Z1145 7),Z2652,(R (R Z5338 u26 26) u90 90),Z7065⟩⟩,⟨⟨⟨Z141,(R Z7622 u37 37),Z141,Z141⟩,(R u65 Z1689 65),(R u126 (R u121 Z3151 121) 126),(R Z6176 u80 80)⟩,⟨(R (R Z545 u67 67) u107 107),(R u7 Z1997 7),Z3713,(R Z6664 u37 37)⟩,⟨Z859,(R (R Z2396 u102 102) u109 109),(R (R Z4951 u26 26) u90 90),Z6865⟩,⟨(R u120 Z1217 120),(R (R (R u53 (R Z2744 u37 37) 53) u54 54) u61 61),(R (R Z5401 u26 26) u90 90),Z7154⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z7801 u116 116),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1752,(R (R Z3260 u95 95) u128 128),Z6268⟩,⟨Z631,(R u104 (R Z2078 u102 102) 104),Z3778,(R Z6738 u28 28)⟩,⟨(R Z969 u67 67),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R (R Z5081 u20 20) u26 26) u84 84) u90 90),(R Z6895 u37 37)⟩,⟨Z1359,(R u120 (R u104 Z2920 104) 120),Z5502,Z7223⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z1817 u67 67) u107 107),Z3386,Z6392⟩,⟨(R Z702 u80 80),Z2187,Z3861,(R Z6762 u116 116)⟩,⟨Z1103,(R Z2581 u54 54),(R (R Z5156 u20 20) u84 84),Z7018⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R u121 Z2963 121),Z5691,(R Z7279 u37 37)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z7476 u37 37) u80 80),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1574,(R u121 Z3048 121),(R Z6024 u116 116)⟩,⟨Z484,(R u104 Z1862 104),Z3610,(R Z6576 u95 95)⟩,⟨Z811,(R Z2289 u107 107),(R (R Z4909 u20 20) u84 84),Z6835⟩,⟨(R u71 Z1158 71),(R Z2661 u116 116),(R (R Z5351 u26 26) u90 90),(R Z7075 u80 80)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R Z7739 u28 28) u95 95) u116 116),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R u65 Z1698 65),(R u126 Z3198 126),(R Z6200 u95 95)⟩,⟨(R u12 Z551 12),(R u104 (R u71 Z2013 71) 104),Z3722,Z6713⟩,⟨(R (R Z911 u84 84) u90 90),(R u43 Z2407 43),Z5037,(R Z6881 u116 116)⟩,⟨Z1235,Z2825,(R (R Z5407 u26 26) u90 90),(R (R Z7161 u37 37) u116 116)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7822 u37 37),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1759 u102 102),Z3326,(R Z6300 u80 80)⟩,⟨(R (R Z649 u69 69) u109 109),(R (R Z2157 u41 41) u46 46),Z3803,Z6745⟩,⟨(R Z1044 u5 5),(R (R Z2503 u80 80) u128 128),(R (R (R (R Z5087 u20 20) u26 26) u84 84) u90 90),Z6900⟩,⟨Z1370,(R u121 Z2950 121),Z5520,Z7241⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z1822,Z3469,Z6424⟩,⟨(R u7 Z707 7),(R u43 (R Z2210 u41 41) 43),Z3874,(R Z6777 u116 116)⟩,⟨Z1116,Z2605,(R (R Z5193 u26 26) u90 90),Z7040⟩,⟨(R Z1495 u95 95),(R u62 (R u57 Z2971 57) 62),Z5842,(R Z7299 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z7444 u28 28) u80 80) u95 95),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u126 Z1530 126),(R u57 Z3019 57),Z5964⟩,⟨(R u65 Z415 65),Z1833,Z3498,Z6464⟩,⟨(R u7 Z720 7),(R u43 Z2245 43),Z3880,(R Z6789 u80 80)⟩,⟨Z1128,Z2613,Z5312,Z7050⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7590 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z3092 u64 64),Z6076⟩,⟨(R (R Z492 u76 76) u90 90),(R (R (R Z1923 u69 69) u109 109) u117 117),Z3645,(R Z6608 u37 37)⟩,⟨(R u65 Z845 65),(R (R (R u45 (R (R Z2316 u37 37) u41 41) 45) u46 46) u61 61),(R (R Z4939 u26 26) u90 90),(R Z6845 u28 28)⟩,⟨(R u71 Z1174 71),Z2668,(R (R Z5362 u26 26) u90 90),Z7084⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R (R Z7757 u28 28) u37 37) u116 116),(R u38 Z267 38),(R u38 Z267 38)⟩,Z1712,(R (R u126 Z3210 126) u128 128),(R Z6228 u116 116)⟩,⟨(R u12 Z561 12),(R u71 Z2022 71),Z3739,Z6720⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z2449 u107 107) u109 109),(R (R Z5058 u20 20) u84 84),Z6888⟩,⟨(R u121 Z1279 121),(R u120 Z2857 120),Z5429,(R (R Z7192 u28 28) u80 80)⟩⟩,⟨⟨Z334,Z1765,Z3359,(R (R Z6328 u37 37) u80 80)⟩,⟨Z654,Z2173,Z3830,Z6753⟩,⟨(R (R Z1074 u69 69) u117 117),(R u121 Z2535 121),(R (R Z5102 u20 20) u84 84),Z6924⟩,⟨(R Z1390 u95 95),(R u121 Z2956 121),Z5615,(R Z7254 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7450 u28 28) u80 80),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u126 Z1542 126),(R u57 Z3029 57),Z5984⟩,⟨(R u65 Z427 65),Z1846,Z3545,Z6492⟩,⟨(R u71 Z749 71),(R u43 (R u12 Z2251 12) 43),Z3885,Z6802⟩,⟨(R u7 Z1137 7),Z2622,(R (R Z5326 u26 26) u90 90),Z7061⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7596 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z3119 u116 116) u128 128),Z6144⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z1977,Z3707,Z6652⟩,⟨(R u65 Z853 65),(R u126 Z2386 126),(R (R Z4946 u26 26) u90 90),Z6859⟩,⟨(R Z1206 u56 56),(R (R (R u53 (R Z2740 u37 37) 53) u54 54) u61 61),(R (R Z5380 u26 26) u90 90),(R (R Z7131 u28 28) u37 37)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z7768 u28 28) u116 116),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1740,Z3254,Z6252⟩,⟨(R u45 Z609 45),(R u120 (R u104 Z2073 104) 120),Z3762,(R Z6733 u80 80)⟩,⟨(R (R Z966 u67 67) u84 84),Z2461,(R (R (R (R Z5075 u20 20) u26 26) u84 84) u90 90),(R Z6892 u95 95)⟩,⟨Z1352,(R Z2877 u117 117),Z5452,Z7203⟩⟩,⟨⟨(R u7 Z339 7),(R Z1814 u67 67),Z3382,(R Z6368 u95 95)⟩,⟨(R Z699 u80 80),Z2183,Z3854,(R Z6758 u37 37)⟩,⟨Z1079,(R u121 Z2548 121),(R (R Z5132 u20 20) u84 84),(R Z6939 u80 80)⟩,⟨(R (R Z1442 u84 84) u90 90),(R u121 Z2960 121),Z5646,(R Z7272 u37 37)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7466 u80 80) u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1557,(R u57 (R u43 Z3034 43) 57),(R Z6008 u37 37)⟩,⟨Z440,(R u104 Z1855 104),Z3575,(R (R Z6536 u28 28) u95 95)⟩,⟨Z774,Z2280,(R (R Z4906 u20 20) u84 84),(R Z6823 u37 37)⟩,⟨(R u7 Z1146 7),Z2657,(R (R Z5342 u26 26) u90 90),(R Z7069 u80 80)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z7654 u37 37) u95 95),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u65 Z1692 65),(R u126 (R u121 Z3157 121) 126),Z6180⟩,⟨(R u12 Z547 12),(R u104 (R u71 Z2007 71) 104),Z3715,(R (R Z6668 u37 37) u116 116)⟩,⟨Z864,Z2401,Z4986,(R Z6867 u116 116)⟩,⟨(R u120 Z1223 120),(R u126 (R u120 Z2809 120) 126),(R (R Z5402 u26 26) u90 90),(R Z7156 u116 116)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z7813 u116 116),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1753,(R (R Z3261 u95 95) u128 128),(R Z6272 u37 37)⟩,⟨Z637,(R u121 Z2117 121),Z3782,Z6741⟩,⟨Z1023,(R u104 Z2482 104),(R (R (R (R Z5082 u20 20) u26 26) u84 84) u90 90),Z6897⟩,⟨Z1360,(R (R u120 (R Z2926 u116 116) 120) u128 128),Z5508,Z7227⟩⟩,⟨⟨(R u71 Z363 71),Z1818,Z3388,Z6404⟩,⟨Z703,(R u43 Z2194 43),Z3866,(R Z6764 u80 80)⟩,⟨Z1105,(R Z2582 u54 54),(R (R Z5176 u20 20) u84 84),(R (R Z7025 u37 37) u116 116)⟩,⟨Z1447,(R u121 Z2964 121),Z5707,(R (R Z7281 u37 37) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z7477 u37 37) u80 80) u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1577,(R u121 Z3055 121),Z6030⟩,⟨(R (R Z487 u76 76) u90 90),(R Z1868 u116 116),Z3613,(R (R Z6580 u37 37) u95 95)⟩,⟨(R u1 Z817 1),(R (R Z2290 u76 76) u107 107),(R (R Z4914 u20 20) u84 84),(R (R Z6839 u28 28) u95 95)⟩,⟨(R u71 Z1161 71),(R Z2662 u116 116),(R (R Z5353 u26 26) u90 90),(R (R Z7076 u37 37) u80 80)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z7750 u28 28),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,(R u65 Z1700 65),(R u126 Z3199 126),Z6208⟩,⟨(R u12 Z553 12),(R u71 Z2016 71),Z3733,Z6715⟩,⟨(R (R Z912 u84 84) u90 90),(R u45 (R u43 Z2413 43) 45),Z5041,Z6884⟩,⟨(R u57 Z1248 57),(R u53 Z2836 53),(R (R Z5410 u26 26) u90 90),(R Z7162 u37 37)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7828 u116 116),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1760 u102 102),Z3333,(R Z6304 u80 80)⟩,⟨(R (R Z650 u69 69) u109 109),(R (R Z2159 u41 41) u46 46),Z3805,(R Z6746 u116 116)⟩,⟨Z1051,Z2507,(R (R Z5088 u20 20) u84 84),Z6903⟩,⟨Z1375,(R u121 Z2951 121),Z5572,Z7244⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z1826,Z3470,(R Z6428 u37 37)⟩,⟨(R u7 Z710 7),(R u43 (R Z2212 u41 41) 43),Z3875,(R (R Z6783 u28 28) u80 80)⟩,⟨Z1123,(R Z2607 u116 116),(R (R Z5196 u26 26) u90 90),Z7042⟩,⟨(R Z1496 u95 95),(R u126 (R u121 Z2992 121) 126),Z5846,(R Z7300 u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14472 ok14472)
