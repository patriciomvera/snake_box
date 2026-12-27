import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s22590 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035944471588290644) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 1117012562409242714) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396644407632502259728) (lf 747682203089240090) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16510730462)) (node (node (lf 352267) (lf 7379562415175108132908) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 134702523695130) (lf 1450033) (lf 1450033)) (lf 52232909840411) (lf 3424565)) (node (node (lf 46732801187861) (lf 7379562420672666271798) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356211743) (lf 7231790284410349322248) (lf 35738356211743) (lf 35738356211743)) (lf 55531981545509) (lf 3162479)) (node (node (lf 1302559) (lf 8486511185782886891584) (lf 1302559) (lf 1302559)) (node (lf 127007083520195) (lf 6124985642184786214924) (lf 127007083520195) (lf 127007083520195)) (lf 16040960177) (lf 9329000500))) (node (node (node (lf 1204359) (lf 9150359765465805717532) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 1103473177297993736) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981901281160872082) (lf 855775192826560544) (lf 981901281160872082) (lf 981901281160872082)) (lf 3260681)) (node (node (lf 81605370723245044590002182) (lf 8486457131592242069548) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 1103492970386636836) (lf 12282388627) (lf 12282388627)) (lf 6510321693) (lf 3350935)) (node (node (lf 12282159251) (lf 954863183674900534) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028256) (lf 6125057697579801018376) (lf 175926223028256) (lf 175926223028256)) (lf 7449927719) (lf 3539321)) (node (node (lf 14966579351) (lf 9150539933640156676168) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964745) (lf 828747003226963980) (lf 48933166964745) (lf 48933166964745)) (lf 2023651) (lf 1116992772206690358))) (node (node (node (lf 2483134469) (lf 8486403079600620503068) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 1103466580496564236) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834291348) (lf 101166076264484) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227925)) (node (node (lf 1187857) (lf 136347495383092) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 134703329247300) (lf 105015777091735) (lf 105015777091735)) (lf 14967070927) (lf 3162443)) (node (node (lf 118759605059732) (lf 1008916274136809530) (lf 118759605059732) (lf 118759605059732)) (node (lf 6644359235) (lf 8781397851398063046664) (lf 6644359235) (lf 6644359235)) (lf 1108016365720617126) (lf 774704906874748956)) (node (node (lf 11476967587) (lf 125358553464916) (lf 11476967587) (lf 11476967587)) (node (lf 118760746303684) (lf 828755799320117260) (lf 118760746303684) (lf 118760746303684)) (lf 991351) (lf 954868683179196480))) (node (node (node (lf 1105927) (lf 1116978477548781596) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 1103489670777962516) (lf 3154468903) (lf 3154468903)) (node (lf 8120967257) (lf 7969885243834116915238) (lf 8120967257) (lf 8120967257)) (lf 3244321)) (node (node (lf 1812111379) (lf 1008922871206674484) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184567) (lf 134705073340496) (lf 136902151184567) (lf 136902151184567)) (lf 15101313240) (lf 3424599)) (node (node (lf 981870491076804746) (lf 109964048269376) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125907571876035) (lf 855758701360300040) (lf 125907571876035) (lf 125907571876035)) (lf 7315742765) (lf 900814492534374444)) (node (node (lf 125905692565637) (lf 15435907174) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 6493992585651732906004) (lf 6376005711) (lf 6376005711)) (lf 1121531563521802424) (lf 14228217940)))) (node (node (node (node (lf 155655) (lf 1117012563684425818) (lf 155655) (lf 155655)) (node (lf 2617548809) (lf 9150621011627589025888) (lf 2617548809) (lf 2617548809)) (node (lf 1513262256791027728) (lf 882790193923620890) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 3162371)) (node (node (lf 1400971) (lf 7822320301741961707564) (lf 1400971) (lf 1400971)) (node (lf 11879702701) (lf 134703328296992) (lf 11879702701) (lf 11879702701)) (lf 122610245066907) (lf 3359031)) (node (node (lf 10537312403) (lf 9150449851752004452406) (lf 10537312403) (lf 10537312403)) (node (lf 11732412989545260630046) (lf 6272568599774962565128) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 107598678076771388835266596) (lf 3482023)) (node (node (lf 6375612447) (lf 1116998268758081600) (lf 6375612447) (lf 6375612447)) (node (lf 1035937878814244998) (lf 7010429357724455305228) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1949872) (lf 864791193073483830))) (node (node (node (lf 1335435) (lf 7379517370382741323804) (lf 1335435) (lf 1335435)) (node (lf 95668988559498) (lf 1103486371437723656) (lf 95668988559498) (lf 95668988559498)) (node (lf 102762974726248130400632852) (lf 101166478606368) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3244301)) (node (node (lf 1433745) (lf 9150611975841031946284) (lf 1433745) (lf 1433745)) (node (lf 11363716796102272647188) (lf 1103512761596231716) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 14832853149) (lf 3522881)) (node (node (lf 10134659209) (lf 9150593966940080570422) (lf 10134659209) (lf 10134659209)) (node (lf 106115691389105) (lf 7305649318299359805448) (lf 106115691389105) (lf 106115691389105)) (lf 61029808136231) (lf 3391869)) (node (node (lf 53330676293661) (lf 8412724213885960978504) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120437257) (lf 738667307118886924) (lf 44535120437257) (lf 44535120437257)) (lf 1859763) (lf 1105978))) (node (node (node (lf 4630814725) (lf 123155772080156) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 134702523580428) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376022087) (lf 7305703377987562766374) (lf 6376022087) (lf 6376022087)) (lf 3227927)) (node (node (lf 5435957261) (lf 1035933474257109044) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841239) (lf 134704671424600) (lf 105015642841239) (lf 105015642841239)) (lf 53332690018385) (lf 3178833)) (node (node (lf 1269787) (lf 14227767354) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 828759097586614280) (lf 15235326147) (lf 15235326147)) (lf 8121016393) (lf 819740903416971292)) (node (node (lf 12013854883) (lf 123159932829786) (lf 12013854883) (lf 12013854883)) (node (lf 118760746287240) (lf 828747003763834900) (lf 118760746287240) (lf 118760746287240)) (lf 974903) (lf 1116998269764829248))) (node (node (node (lf 581639) (lf 1035922479140732972) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 1103503964429336596) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930389) (lf 108863999836230) (lf 136904298930389) (lf 136904298930389)) (lf 3309863)) (node (node (lf 10134659219) (lf 1117012562409111604) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 630578716770140168) (lf 34638576050203) (lf 34638576050203)) (lf 7181475939) (lf 3440987)) (node (node (lf 18143888236557) (lf 8486403099391829803072) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571875973) (lf 7453376393276635529224) (lf 125907571875973) (lf 125907571875973)) (lf 15906676909) (lf 1035922481355735084)) (node (node (lf 125355399856260) (lf 8412724220483030745172) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731147) (lf 7305658332095684329492) (lf 7449731147) (lf 7449731147)) (lf 1007709) (lf 15033524320)))) (node (node (node (node (lf 548883) (lf 1035953267681312868) (lf 548883) (lf 548883)) (node (lf 319497) (lf 1103458883646619656) (lf 319497) (lf 319497)) (node (lf 745555) (lf 828753601236353050) (lf 745555) (lf 745555)) (lf 3285391)) (node (node (lf 9887580933094851559428) (lf 900814490588217388) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879686289) (lf 118755510911008) (lf 11879686289) (lf 11879686289)) (lf 999920078253801626) (lf 3391803)) (node (node (lf 14295408773) (lf 900819988146356278) (lf 14295408773) (lf 14295408773)) (node (lf 12953575599) (lf 693629111553441800) (lf 12953575599) (lf 12953575599)) (lf 1099008066820260004) (lf 3506547)) (node (node (lf 4228112407) (lf 125357748158536) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 666609716033650700) (lf 44535120453701) (lf 44535120453701)) (lf 974899) (lf 954863185621057590))) (node (node (node (lf 1597603) (lf 864776894657544220) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 891787501265010696) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112149942421) (lf 828753601907441700) (lf 117112149942421) (lf 117112149942421)) (lf 3162383)) (node (node (lf 1695883) (lf 900819985864507444) (lf 1695883) (lf 1695883)) (node (lf 30239992635415) (lf 1103490771497566246) (lf 30239992635415) (lf 30239992635415)) (lf 1008927827197329564) (lf 3227973)) (node (node (lf 14563860617) (lf 1116992771199942710) (lf 14563860617) (lf 14563860617)) (node (lf 106115624272048) (lf 6272640657369000624136) (lf 106115624272048) (lf 106115624272048)) (lf 127008828350631) (lf 3506557)) (node (node (lf 10625756967207516225552) (lf 8486529204579442917448) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5973352521) (lf 855760899175350284) (lf 5973352521) (lf 5973352521)) (lf 958565) (lf 119855827861562))) (node (node (node (lf 13221568645) (lf 8412670146501176623132) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488486540) (lf 134699570298892) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12618104422856315781190) (lf 891813892429758502) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 3162395)) (node (node (lf 5436088337) (lf 1008916274136809524) (lf 5436088337) (lf 5436088337)) (node (lf 135801968320663) (lf 1103500669115629636) (lf 135801968320663) (lf 135801968320663)) (lf 53332287299617) (lf 3293521)) (node (node (lf 85232590957989897410068490) (lf 1117009263874179130) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 8781442887394336833544) (lf 14161633475) (lf 14161633475)) (lf 827465) (lf 10470088732)) (node (node (lf 1351717) (lf 136354072559706) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 738671705165398036) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023655) (lf 981894678989979720))) (node (node (node (lf 1630343) (lf 7379517379178834346028) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 747680009770287126) (lf 12819243183) (lf 12819243183)) (node (lf 16711885013) (lf 891820483728162884) (lf 16711885013) (lf 16711885013)) (lf 3260715)) (node (node (lf 10403111059) (lf 136347495776308) (lf 10403111059) (lf 10403111059)) (node (lf 12953559213) (lf 6493884492663606050824) (lf 12953559213) (lf 12953559213)) (lf 6913024035) (lf 3490145)) (node (node (lf 103914386186381) (lf 123158187999296) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026930679425286276) (lf 8781541966586139164680) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1648378493627121710) (lf 105562176487476)) (node (node (lf 30239724199971) (lf 1026937270387376212) (lf 30239724199971) (lf 30239724199971)) (node (lf 13893198023) (lf 828747003898052630) (lf 13893198023) (lf 13893198023)) (lf 2007261) (lf 15436177510)))) (node (node (node (node (lf 1204357) (lf 126453166194790) (lf 1204357) (lf 1204357)) (node (lf 401417) (lf 1103466580228128776) (lf 401417) (lf 401417)) (node (lf 14295916739) (lf 765702099425329184) (lf 14295916739) (lf 14295916739)) (lf 3383707)) (node (node (lf 774698310208405636) (lf 125355869110316) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959857203) (lf 134702523777060) (lf 3959857203) (lf 3959857203)) (lf 6510321755) (lf 3211583)) (node (node (lf 3691175955) (lf 125356540198966) (lf 3691175955) (lf 3691175955)) (node (lf 864796144030826654) (lf 747672307484590088) (lf 864796144030826654) (lf 864796144030826654)) (lf 1892455) (lf 3408249)) (node (node (lf 10671579287) (lf 8265096218100487585864) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852103) (lf 5682272791614206427148) (lf 48933703852103) (lf 48933703852103)) (lf 2023669) (lf 1008906381418037302))) (node (node (node (lf 1409359877) (lf 8412580074508629049372) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 1103503963624030216) (lf 59926403915789) (lf 59926403915789)) (node (lf 9003002018649834406084) (lf 6494019616045590200356) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293455)) (node (node (lf 1433759) (lf 1116992771199516724) (lf 1433759) (lf 1433759)) (node (lf 11437512780695877238806) (lf 134702523826218) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 6510338079) (lf 3211591)) (node (node (lf 14564139157) (lf 105560230330426) (lf 14564139157) (lf 14564139157)) (node (lf 5033730115) (lf 7305658325498614562824) (lf 5033730115) (lf 5033730115)) (lf 1108016365720846534) (lf 9060171787)) (node (node (lf 2886000675) (lf 9150620998433449492552) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125765) (lf 6272631652368769122316) (lf 119310502125765) (lf 119310502125765)) (lf 2007269) (lf 136348502523962))) (node (node (node (lf 11074183301) (lf 8486529180390187106332) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 1103464382010146836) (lf 3288719403) (lf 3288719403)) (node (lf 6510288981) (lf 999900283486847014) (lf 6510288981) (lf 6510288981)) (lf 3326235)) (node (node (lf 11879456905) (lf 14227767348) (lf 11879456905) (lf 11879456905)) (node (lf 9076626847213796245654) (lf 1103503967784779846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12986944727638820388896) (lf 3490133)) (node (node (lf 120407194820755) (lf 125351439925306) (lf 120407194820755) (lf 120407194820755)) (node (lf 11953868501719538221060) (lf 909828288926007304) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 58830516477995) (lf 1026906486007955484)) (node (node (lf 3557072901) (lf 136354475212896) (lf 3557072901) (lf 3557072901)) (node (lf 981897982089117834) (lf 855765297221861396) (lf 981897982089117834) (lf 981897982089117834)) (lf 1693419988264583256) (lf 1035937874786959432))) (node (node (node (lf 13490069641) (lf 9150404810258172526636) (lf 13490069641) (lf 13490069641)) (node (lf 16040452267) (lf 1103500666028621846) (lf 16040452267) (lf 16040452267)) (lf 16711885001) (lf 3178801)) (node (node (lf 14161240211) (lf 1008906378532044854) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 666607513789169672) (lf 1564735) (lf 1564735)) (lf 15504007363) (lf 3457383)) (node (node (lf 990895282651873428) (lf 8265096213702441074752) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 6912811079) (lf 5534689831825006821388) (lf 6912811079) (lf 6912811079)) (lf 16040911023) (lf 116557292929076)) (node (node (lf 127005875298467) (lf 1026940568922259546) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040714439) (lf 7305658333195195957270) (lf 16040714439) (lf 16040714439)) (lf 1810621) (lf 16644137080))))) (node (node (node (node (node (lf 90117) (lf 1117009264881107028) (lf 90117) (lf 90117)) (node (lf 1035927981531652230) (lf 8486529217773582450784) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1513254010252492816) (lf 765696601867157530) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 16510730430)) (node (node (lf 614411) (lf 8486367059599694495788) (lf 614411) (lf 614411)) (node (lf 4362477615) (lf 1103500666297057306) (lf 4362477615) (lf 4362477615)) (lf 104576584825608357357961290) (lf 3473717)) (node (node (lf 46732801122309) (lf 7822284278442500816950) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638576148527) (lf 7305577260705321746440) (lf 34638576148527) (lf 34638576148527)) (lf 7315693637) (lf 3285391)) (node (node (lf 2214846491) (lf 9150593972437638709312) (lf 2214846491) (lf 2214846491)) (node (lf 127007486189767) (lf 6272559594774731063308) (lf 127007486189767) (lf 127007486189767)) (lf 1949932) (lf 136348502523956))) (node (node (node (lf 1335431) (lf 819740897712701468) (lf 1335431) (lf 1335431)) (node (lf 783720904639398026) (lf 1103475376321282056) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1744981) (lf 891803990382395424) (lf 1744981) (lf 1744981)) (lf 3326217)) (node (node (lf 1187979) (lf 9150539918246993887276) (lf 1187979) (lf 1187979)) (node (lf 100067571941522) (lf 134701180911652) (lf 100067571941522) (lf 100067571941522)) (lf 6241820701) (lf 3375425)) (node (node (lf 12282224791) (lf 9150539923744552026166) (lf 12282224791) (lf 12282224791)) (node (lf 175926222913568) (lf 6272631650169745866760) (lf 175926222913568) (lf 175926222913568)) (lf 6912794663) (lf 3187075)) (node (node (lf 14966841503) (lf 8486484168583169130568) (lf 14966841503) (lf 14966841503)) (node (lf 4899528713) (lf 7010456379322219577356) (lf 4899528713) (lf 4899528713)) (lf 2023635) (lf 1116992772475125814))) (node (node (node (lf 4630618117) (lf 9150485866255372320796) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511141) (lf 134699569905676) (lf 103915728511141) (lf 103915728511141)) (node (lf 6376071239) (lf 999900283352629284) (lf 6376071239) (lf 6376071239)) (lf 3277077)) (node (node (lf 1140957193) (lf 900825483422728244) (lf 1140957193) (lf 1140957193)) (node (lf 101717107859607) (lf 134703463465030) (lf 101717107859607) (lf 101717107859607)) (lf 14967070879) (lf 3195211)) (node (node (lf 972878684649324680) (lf 1035937872303685690) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 13356277955) (lf 6494019600652427411464) (lf 13356277955) (lf 13356277955)) (lf 8121016421) (lf 85770967089180)) (node (node (lf 12013838499) (lf 126458065109076) (lf 12013838499) (lf 12013838499)) (node (lf 110514207752328) (lf 6051225691885624573972) (lf 110514207752328) (lf 110514207752328)) (lf 8121147447) (lf 981890280943468608))) (node (node (node (lf 73735) (lf 819749693805723692) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 1103490770289606676) (lf 4228243499) (lf 4228243499)) (node (lf 8120901705) (lf 891817192172601406) (lf 8120901705) (lf 8120901705)) (lf 3277089)) (node (node (lf 3422724115) (lf 1026937269984591924) (lf 3422724115) (lf 3422724115)) (node (lf 16711622839) (lf 1103503968992739416) (lf 16711622839) (lf 16711622839)) (lf 15101296856) (lf 3490135)) (node (node (lf 981871590588432522) (lf 7822320312737077985344) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182403) (lf 7305793433487435923464) (lf 125908377182403) (lf 125908377182403)) (lf 7315693613) (lf 11543830572)) (node (node (lf 94569074278532) (lf 136354877866086) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 6494001592850987663380) (lf 7449747535) (lf 7449747535)) (lf 1007723) (lf 14630838362)))) (node (node (node (node (lf 155659) (lf 1035951068658057312) (lf 155659) (lf 155659)) (node (lf 319525) (lf 1117015860944126048) (lf 319525) (lf 319525)) (node (lf 1728595) (lf 891797393312579610) (lf 1728595) (lf 1728595)) (lf 3187075)) (node (node (lf 1663115) (lf 8043681230626878980140) (lf 1663115) (lf 1663115)) (node (lf 12953460911) (lf 134703462531104) (lf 12953460911) (lf 12953460911)) (lf 122610245001371) (lf 3408183)) (node (node (lf 14295408787) (lf 109963377180726) (lf 14295408787) (lf 14295408787)) (node (lf 106115691372719) (lf 6493929528659879837704) (lf 106115691372719) (lf 106115691372719)) (lf 125909316706469) (lf 3359091)) (node (node (lf 2080595991) (lf 116561655005256) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177416278150) (lf 7231790286609372577804) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1933488) (lf 900819990092513334))) (node (node (node (lf 1597579) (lf 8043600157037493141532) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 1103489669972656136) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400518164) (lf 972886377069330464) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3260685)) (node (node (lf 1695889) (lf 1035922479409578028) (lf 1695889) (lf 1695889)) (node (lf 1387172460461588500) (lf 101166210785318) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 15101305045) (lf 3547567)) (node (node (lf 12416376981) (lf 9150611981338590085174) (lf 12416376981) (lf 12416376981)) (node (lf 106115557171377) (lf 738665111048454152) (lf 106115557171377) (lf 106115557171377)) (lf 108203214782563297027211302) (lf 3416479)) (node (node (lf 53330676293649) (lf 8486511190180933402696) (lf 53330676293649) (lf 53330676293649)) (node (lf 5973286981) (lf 747674506507845644) (lf 5973286981) (lf 5973286981)) (lf 1728691) (lf 1138746))) (node (node (node (lf 9463472261) (lf 125354795368476) (lf 9463472261) (lf 9463472261)) (node (lf 6936768500368374268044) (lf 1103489670241091596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6376022039) (lf 8191147093527231856678) (lf 6376022039) (lf 6376022039)) (lf 3277079)) (node (node (lf 2214731785) (lf 13422362676) (lf 2214731785) (lf 2214731785)) (node (lf 105015642742935) (lf 134705074077790) (lf 105015642742935) (lf 105015642742935)) (lf 53332690018337) (lf 3211601)) (node (node (lf 50031738724379) (lf 15033172026) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 7305703361494888349704) (lf 13624729795) (lf 13624729795)) (lf 991335) (lf 85771235573788)) (node (node (lf 15235080355) (lf 125358956118106) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 7010456383720266088468) (lf 1663051) (lf 1663051)) (lf 2040055) (lf 1116998270033264704))) (node (node (node (lf 1122439) (lf 1116987273641361452) (lf 1122439) (lf 1122439)) (node (lf 7449600047) (lf 134700240994326) (lf 7449600047) (lf 7449600047)) (node (lf 15101272277) (lf 999907981276201030) (lf 15101272277) (lf 15101272277)) (lf 3408169)) (node (node (lf 10403094675) (lf 1117015860944044084) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 6051162634893771505672) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 6778806307) (lf 3318163)) (node (node (lf 15944730714125) (lf 900825485704495168) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182341) (lf 891787498379329544) (lf 125908377182341) (lf 125908377182341)) (lf 1957999) (lf 1116987274916986924)) (node (node (lf 1026915284114751620) (lf 8486511196778003169364) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989319) (lf 101165002522644) (lf 6375989319) (lf 6375989319)) (lf 893021) (lf 15301959780)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035953267949748324) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288637449) (lf 1103463281693196296) (lf 3288637449) (lf 3288637449)) (node (lf 680003) (lf 8191102050933888303130) (lf 680003) (lf 680003)) (lf 3318163)) (node (node (lf 9887652990688889487364) (lf 9150485875051465343020) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12953460881) (lf 134705073340448) (lf 12953460881) (lf 12953460881)) (lf 990912328639266970) (lf 3440955)) (node (node (lf 954848892909928580) (lf 9150485880549023481910) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575583) (lf 6051225685288554807304) (lf 12953575583) (lf 12953575583)) (lf 1099004218327990436) (lf 3539315)) (node (node (lf 6375596055) (lf 126457259802696) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 7969660049559096819724) (lf 48933166964805) (lf 48933166964805)) (lf 1007667) (lf 954863185889493046))) (node (node (node (lf 7158066364012550996100) (lf 10469457948) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 134699301863432) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510599237829) (lf 7305658340891777351716) (lf 121510599237829) (lf 121510599237829)) (lf 3211535)) (node (node (lf 1302663) (lf 954863182198259764) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 1103500667102363686) (lf 34638307581975) (lf 34638307581975)) (lf 1826911) (lf 3260741)) (node (node (lf 14564139159) (lf 900825483422728250) (lf 14564139159) (lf 14564139159)) (node (lf 106115490054320) (lf 6494001586253917896712) (lf 106115490054320) (lf 106115490054320)) (lf 135805726941383) (lf 3539325)) (node (node (lf 1335331) (lf 1026930673317609544) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 882782497342226444) (lf 48933703852041) (lf 48933703852041)) (lf 958549) (lf 126452897726522))) (node (node (node (lf 10000375941) (lf 9150566931048665137180) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 1103500665357533196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12618104422856315781142) (lf 909828290939273254) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3195163)) (node (node (lf 5436219409) (lf 1026930672914726964) (lf 5436219409) (lf 5436219409)) (node (lf 7010591510958326464662) (lf 134703462613062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 12986944728738600517712) (lf 3342673)) (node (node (lf 87421711769747) (lf 1117012562409111610) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235375299) (lf 855785093397463048) (lf 15235375299) (lf 15235375299)) (lf 991305) (lf 10470121500)) (node (node (lf 3557072931) (lf 125359358771296) (lf 3557072931) (lf 3557072931)) (node (lf 113263322349706) (lf 747678904554356756) (lf 113263322349706) (lf 113263322349706)) (lf 2023607) (lf 1008916276754251848))) (node (node (node (lf 1122313) (lf 7822239236948668891180) (lf 1122313) (lf 1122313)) (node (lf 16040468655) (lf 134702523662358) (lf 16040468655) (lf 16040468655)) (node (lf 136904298930377) (lf 7969885260326791331908) (lf 136904298930377) (lf 136904298930377)) (lf 3391789)) (node (node (lf 12013723795) (lf 864791188308705334) (lf 12013723795) (lf 12013723795)) (node (lf 12953559197) (lf 7010393326728413020168) (lf 12953559197) (lf 12953559197)) (lf 15504023779) (lf 3514795)) (node (node (lf 121506572181645) (lf 126456722931776) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412670170696942895236) (lf 909801896888844296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1648378493358686254) (lf 109960223064116)) (node (node (lf 56628540137507) (lf 9150611997831264501844) (lf 56628540137507) (lf 56628540137507)) (node (lf 14966972619) (lf 972859988789952534) (lf 14966972619) (lf 14966972619)) (lf 2007229) (lf 1106026)))) (node (node (node (node (lf 1335429) (lf 1117019160485757030) (lf 1335429) (lf 1335429)) (node (lf 1333091880531165192) (lf 134699301470216) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 14295916691) (lf 101166075904032) (lf 14295916691) (lf 14295916691)) (lf 3178761)) (node (node (lf 774704907479523466) (lf 126455380754476) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3557187619) (lf 1103486373316771876) (lf 3557187619) (lf 3557187619)) (lf 6241869909) (lf 3244351)) (node (node (lf 3691241495) (lf 126456051843126) (lf 3691241495) (lf 3691241495)) (node (lf 1581121) (lf 765686706262507528) (lf 1581121) (lf 1581121)) (lf 6913024071) (lf 3424633)) (node (node (lf 12819095707) (lf 8412670170690432434248) (lf 12819095707) (lf 12819095707)) (node (lf 5436416071) (lf 6051225687487578062860) (lf 5436416071) (lf 5436416071)) (lf 2007267) (lf 1035927978913873974))) (node (node (node (lf 2483101701) (lf 109961632350236) (lf 2483101701) (lf 2483101701)) (node (lf 11068532859376786292772) (lf 1103512759717183496) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9003002018649834406036) (lf 7010528450110397169700) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326223)) (node (node (lf 1695903) (lf 109955995090996) (lf 1695903) (lf 1695903)) (node (lf 105015777091763) (lf 1103489672254357546) (lf 105015777091763) (lf 105015777091763)) (lf 15101321435) (lf 3227975)) (node (node (lf 14564139145) (lf 13422362682) (lf 14564139145) (lf 14564139145)) (node (lf 5570601027) (lf 7453232278088559411208) (lf 5570601027) (lf 5570601027)) (lf 1108016365720846502) (lf 109960223064075)) (node (node (lf 3422871587) (lf 1117002666804592712) (lf 3422871587) (lf 3422871587)) (node (lf 110514274869385) (lf 6272640659568023879692) (lf 110514274869385) (lf 110514274869385)) (lf 2007253) (lf 136348770959418))) (node (node (node (lf 13221666949) (lf 1026906484061798428) (lf 13221666949) (lf 13221666949)) (node (lf 3288719399) (lf 1103472078591655956) (lf 3288719399) (lf 3288719399)) (node (lf 5973385289) (lf 1071957877524906022) (lf 5973385289) (lf 5973385289)) (lf 3490079)) (node (node (lf 96766755176584) (lf 15033172020) (lf 96766755176584) (lf 96766755176584)) (node (lf 9076653869361651826838) (lf 1103512763877933126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123710025212121) (lf 3539285)) (node (node (lf 711654513434574986) (lf 1117018059967332410) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 11953940559313576148996) (lf 101164197216264) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 109412288176133265261609002) (lf 1035913685531148316)) (node (node (lf 6778429477) (lf 126459138850916) (lf 6778429477) (lf 6778429477)) (node (lf 1695823) (lf 882786895388737556) (lf 1695823) (lf 1695823)) (lf 136905775325369) (lf 109960223342664))) (node (node (node (lf 900799099506311300) (lf 900814488306401324) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226791) (lf 1103503964563554326) (lf 12819226791) (lf 12819226791)) (lf 1117015867454554312) (lf 3309873)) (node (node (lf 7748434236364146507923) (lf 1035927976698921014) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244535) (lf 6051198663690790535176) (lf 35738356244535) (lf 35738356244535)) (lf 15504007331) (lf 3228009)) (node (node (lf 990895282651873420) (lf 8412670166292385923136) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 6912794691) (lf 5682263784414951669772) (lf 6912794691) (lf 6912794691)) (lf 1958095) (lf 119855827861556)) (node (node (lf 127005875364007) (lf 9150612001129799385178) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040845519) (lf 855785094336987158) (lf 16040845519) (lf 16040845519)) (lf 134156258083004) (lf 981901276059746388))))) (node (node (node (node (node (lf 155653) (lf 1026940570868416602) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 9150612004428334268512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1513262256791076880) (lf 101165404782618) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16510599358)) (node (node (lf 1155211) (lf 9150449846254446313516) (lf 1155211) (lf 1155211)) (node (lf 4362477613) (lf 134701180551200) (lf 4362477613) (lf 4362477613)) (lf 104576584825608357357961242) (lf 3506485)) (node (node (lf 10182836931262867980292) (lf 8486367065097252634678) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11732417495893935505438) (lf 666607517010395144) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 6778560549) (lf 3309935)) (node (node (lf 2214846487) (lf 8486529200181396406336) (lf 2214846487) (lf 2214846487)) (node (lf 927851487757353094) (lf 6493920523659648335884) (lf 927851487757353094) (lf 927851487757353094)) (lf 15973843120) (lf 136348770959412))) (node (node (node (lf 1597575) (lf 900805692213329948) (lf 1597575) (lf 1597575)) (node (lf 95669055742090) (lf 1103478674856214536) (lf 95669055742090) (lf 95669055742090)) (node (lf 48933972254741) (lf 91264834125856) (lf 48933972254741) (lf 48933972254741)) (lf 3178765)) (node (node (lf 1187975) (lf 9150566939844758159404) (lf 1187975) (lf 1187975)) (node (lf 1387172460461703204) (lf 1103500666968145956) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 15101305051) (lf 3408193)) (node (node (lf 100615985488019) (lf 9150566945342316298294) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115691421881) (lf 6493992579054663139336) (lf 106115691421881) (lf 106115691421881)) (lf 61029808365639) (lf 3219847)) (node (node (lf 999903581552459926) (lf 981894677043822664) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933703852101) (lf 7231817308207136849932) (lf 48933703852101) (lf 48933703852101)) (lf 2023603) (lf 105562176487482))) (node (node (node (lf 2483200005) (lf 116558702215196) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 1103472078054785036) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376071191) (lf 828755801064947750) (lf 6376071191) (lf 6376071191)) (lf 3162391)) (node (node (lf 2214731789) (lf 12885426228) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669479) (lf 134703731900490) (lf 135802102669479) (lf 135802102669479)) (lf 1008928926708908190) (lf 3244363)) (node (node (lf 118759605059720) (lf 109958276907066) (lf 118759605059720) (lf 118759605059720)) (node (lf 13624713411) (lf 828755799051681800) (lf 13624713411) (lf 13624713411)) (lf 6913040457) (lf 85771235524636)) (node (node (lf 15235063971) (lf 14227947604) (lf 15235063971) (lf 15235063971)) (node (lf 972888033719779464) (lf 6125012668180596998164) (lf 972888033719779464) (lf 972888033719779464)) (lf 974951) (lf 1026926277217255488))) (node (node (node (lf 188423) (lf 900814488306352172) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 134700107169812) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769429) (lf 891820490707484740) (lf 66526963769429) (lf 66526963769429)) (lf 3326241)) (node (node (lf 5570207763) (lf 1035944469373550644) (lf 5570207763) (lf 5570207763)) (node (lf 16711688377) (lf 5460866824533992112136) (lf 16711688377) (lf 16711688377)) (lf 1859683) (lf 3359067)) (node (node (lf 1286173) (lf 8265042170506912530496) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 882780299124572168) (lf 125908377215173) (lf 125908377215173)) (lf 1941733) (lf 11543863340)) (node (node (lf 125355869642914) (lf 16643981418) (lf 125355869642914) (lf 125355869642914)) (node (lf 5302214727) (lf 828753600833699860) (lf 5302214727) (lf 5302214727)) (lf 1007707) (lf 14630871130)))) (node (node (node (node (lf 548875) (lf 1035951068926492768) (lf 548875) (lf 548875)) (node (lf 3288653833) (lf 9150621013826612281444) (lf 3288653833) (lf 3288653833)) (node (lf 696403) (lf 6272631660065350516762) (lf 696403) (lf 696403)) (lf 3195139)) (node (node (lf 1155085) (lf 8412616112101741101100) (lf 1155085) (lf 1155085)) (node (lf 106114751766673) (lf 16442327072) (lf 106114751766673) (lf 106114751766673)) (lf 999920078253867210) (lf 3522871)) (node (node (lf 10537312389) (lf 8265042165009354391606) (lf 10537312389) (lf 10537312389)) (node (lf 106115691372703) (lf 7305586267904576503816) (lf 106115691372703) (lf 106115691372703)) (lf 130307497435301) (lf 3391859)) (node (node (lf 4228112411) (lf 119860189937736) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177349128326) (lf 7305577262904345001996) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1007735) (lf 12214919222))) (node (node (node (lf 1335443) (lf 8486322014807327686684) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 891787500862357512) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 6272640672762163413028) (lf 119311307530437) (lf 119311307530437)) (lf 3293453)) (node (node (lf 1302667) (lf 100059450884148) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 134702523793446) (lf 1499191) (lf 1499191)) (lf 15101304989) (lf 3178821)) (node (node (lf 14563860629) (lf 1035927976967716918) (lf 14563860629) (lf 14563860629)) (node (lf 106115624304824) (lf 8191093033839028895752) (lf 106115624304824) (lf 106115624304824)) (lf 131407143526599) (lf 3441021)) (node (node (lf 10625612834976808796176) (lf 1008916274808094792) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166948361) (lf 765688905285763084) (lf 48933166948361) (lf 48933166948361)) (lf 1108019663920054450) (lf 116557292929082))) (node (node (node (lf 10000343173) (lf 136349911810076) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486564) (lf 1103490769752735756) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5570617367) (lf 855785095410728998) (lf 5570617367) (lf 5570617367)) (lf 3293463)) (node (node (lf 5435957257) (lf 954873077803057204) (lf 5435957257) (lf 5435957257)) (node (lf 135802505322663) (lf 1103500668712976446) (lf 135802505322663) (lf 135802505322663)) (lf 53332689952801) (lf 3244369)) (node (node (lf 85231410240267290920763402) (lf 15435874362) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161600707) (lf 792708306576998408) (lf 14161600707) (lf 14161600707)) (lf 843849) (lf 864776899690758172)) (node (node (lf 12013887651) (lf 126458467762266) (lf 12013887651) (lf 12013887651)) (node (lf 12175256455500754599946) (lf 7231817312605183361044) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712130791) (lf 13422878792))) (node (node (node (lf 1237127) (lf 819749694074175532) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 1103472078725873686) (lf 11879702699) (lf 11879702699)) (node (lf 136903762026697) (lf 1071965575314260038) (lf 136903762026697) (lf 136903762026697)) (lf 3457321)) (node (node (lf 12013707411) (lf 1035953265466703924) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 6124949611188743929864) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 7181492323) (lf 3408225)) (node (node (lf 18143888187405) (lf 9150485886046581620800) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276696404162) (lf 7969885227341442498568) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1648378493627318350) (lf 100064618266676)) (node (node (lf 125355869642884) (lf 9150593983432754987092) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731143) (lf 7305793440084505690132) (lf 7449731143) (lf 7449731143)) (lf 1711434936395595868) (lf 15436144742)))) (node (node (node (node (lf 1106053) (lf 1117018060974129252) (lf 1106053) (lf 1106053)) (node (lf 401445) (lf 1103464381204840456) (lf 401445) (lf 401445)) (node (lf 679955) (lf 828755800259641370) (lf 679955) (lf 679955)) (lf 3350935)) (node (node (lf 6346382602072256233604) (lf 116559775957036) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 1103473179177041956) (lf 864788446912544912) (lf 864788446912544912)) (lf 999919527894007962) (lf 3473723)) (node (node (lf 1237015) (lf 116560447045686) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 6125012661583527231496) (lf 12819292335) (lf 12819292335)) (lf 9003074083391570215076) (lf 3252619)) (node (node (lf 6375858207) (lf 13422641224) (lf 6375858207) (lf 6375858207)) (node (lf 4899528773) (lf 8191020978444014092300) (lf 4899528773) (lf 4899528773)) (lf 679987) (lf 981884783385329718))) (node (node (node (lf 1089541) (lf 1116978477548388380) (lf 1089541) (lf 1089541)) (node (lf 59926403964941) (lf 1103500665089097736) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311307415701) (lf 747687703466000420) (lf 119311307415701) (lf 119311307415701)) (lf 3244303)) (node (node (lf 1433735) (lf 1026920777309929524) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578662) (lf 1103503965637296166) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6510338139) (lf 3342661)) (node (node (lf 12416360585) (lf 954868679756480570) (lf 12416360585) (lf 12416360585)) (node (lf 1597507) (lf 828753600028393480) (lf 1597507) (lf 1597507)) (lf 135805726941351) (lf 3383707)) (node (node (lf 2617548835) (lf 9150611991234194735176) (lf 2617548835) (lf 2617548835)) (node (lf 5436416009) (lf 891789696731185164) (lf 5436416009) (lf 5436416009)) (lf 958517) (lf 126453166161978))) (node (node (node (lf 11074117765) (lf 8412724189696705167388) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488437388) (lf 1103503963892465676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12618104419557378146326) (lf 101166210482214) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3244315)) (node (node (lf 9731940489) (lf 1035937872303685684) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 1103500669249847366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12986944728738600517664) (lf 3375445)) (node (node (lf 120407194837147) (lf 1117015860944044090) (lf 120407194837147) (lf 120407194837147)) (node (lf 1613893) (lf 882806691161735176) (lf 1613893) (lf 1613893)) (lf 1621361843396968520) (lf 954848892238331932)) (node (node (lf 3557138469) (lf 126458870415456) (lf 3557138469) (lf 3557138469)) (node (lf 119860593516682) (lf 765693303332274196) (lf 119860593516682) (lf 119860593516682)) (lf 16577781943) (lf 1026930675263766600))) (node (node (node (lf 9740205138888510980100) (lf 8412535047308448284716) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 1103490770423824406) (lf 11745452199) (lf 11745452199)) (node (lf 15101272265) (lf 972885277557784644) (lf 15101272265) (lf 15101272265)) (lf 3457325)) (node (node (lf 14161207443) (lf 900819985864540214) (lf 14161207443) (lf 14161207443)) (node (lf 12684992669) (lf 630578719991365640) (lf 12684992669) (lf 12684992669)) (lf 15369789635) (lf 3539297)) (node (node (lf 846763051944411276) (lf 12885770304) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026937276495052932) (lf 972852292208951304) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1958119) (lf 1105972)) (node (node (lf 56628540203047) (lf 1117009263874359380) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714443) (lf 6272631657866327261206) (lf 16040714443) (lf 16040714443)) (lf 1941725) (lf 1138794)))) (node (node (node (node (lf 1597573) (lf 1117019160754192486) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1103472077786349576) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 765703198936973344) (lf 14698569923) (lf 14698569923)) (lf 3211529)) (node (node (lf 647199) (lf 11543593004) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 1103489671851704356) (lf 3959873587) (lf 3959873587)) (lf 6241869853) (lf 3277119)) (node (node (lf 10256632915856606773254) (lf 136351656640566) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356162593) (lf 891787497707929608) (lf 35738356162593) (lf 35738356162593)) (lf 6913024039) (lf 3449251)) (node (node (lf 14966579355) (lf 8486457146985404858440) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 6125012663782550487052) (lf 44535120453641) (lf 44535120453641)) (lf 2007251) (lf 100064618692662))) (node (node (node (lf 4630585349) (lf 8265042150715703230492) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 1103463281961631756) (lf 97318390292645) (lf 97318390292645)) (node (lf 9002984002601856041108) (lf 828759099465662500) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178773)) (node (node (lf 1695919) (lf 126450682773556) (lf 1695919) (lf 1695919)) (node (lf 101717107957927) (lf 1103500667370799146) (lf 101717107957927) (lf 101717107957927)) (lf 15101321423) (lf 3260743)) (node (node (lf 101165137297544) (lf 954873077803057210) (lf 101165137297544) (lf 101165137297544)) (node (lf 6644342851) (lf 747672310303211528) (lf 6644342851) (lf 6644342851)) (lf 1071983720075411622) (lf 1105931)) (node (node (lf 6644097059) (lf 119860995244116) (lf 6644097059) (lf 6644097059)) (node (lf 119310502125705) (lf 828753600296828940) (lf 119310502125705) (lf 119310502125705)) (lf 2023543) (lf 900825487650652224))) (node (node (node (lf 13221798021) (lf 9150611967044938924060) (lf 13221798021) (lf 13221798021)) (node (lf 4228259887) (lf 1103473178103300116) (lf 4228259887) (lf 4228259887)) (node (lf 8120901717) (lf 7305766428382346068006) (lf 8120901717) (lf 8120901717)) (lf 3178785)) (node (node (lf 1204243) (lf 868404) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 134704670638160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123709958095064) (lf 3359063)) (node (node (lf 8043492070650799079562) (lf 126450951569466) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11953940565910847266820) (lf 1071957875511640072) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1941613) (lf 1116978478555529244)) (node (node (lf 55528894341157) (lf 15301689444) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465227) (lf 891794094777696276) (lf 5436465227) (lf 5436465227)) (lf 136905708437720) (lf 1117002667811340360))) (node (node (node (lf 106507) (lf 1035922479140782124) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 1103472078994309146) (lf 16040452263) (lf 16040452263)) (lf 1794139) (lf 3375413)) (node (node (lf 1220629) (lf 100062672142390) (lf 1220629) (lf 1220629)) (node (lf 35738356244527) (lf 6124985639985762959368) (lf 35738356244527) (lf 35738356244527)) (lf 1035953273856082082) (lf 3359083)) (node (node (lf 8117414155484147122316) (lf 8486457142587358347328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6912860231) (lf 666609712812425228) (lf 6912860231) (lf 6912860231)) (lf 1958063) (lf 119856096297012)) (node (node (lf 819750800901554310) (lf 1035947768177016922) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53331750412361) (lf 891813891356016662) (lf 53331750412361) (lf 53331750412361)) (lf 16577847519) (lf 1008922873824018516))))) (node (node (node (node (node (lf 548869) (lf 1035947770123173978) (lf 548869) (lf 548869)) (node (lf 3288653861) (lf 1035951066711900256) (lf 3288653861) (lf 3288653861)) (node (lf 12396644407632502259728) (lf 855768595756744730) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 15973728446)) (node (node (lf 1269899) (lf 109962706092076) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681342992) (lf 16443179040) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 122610245066955) (lf 3522869)) (node (node (lf 10182981046450943836164) (lf 864791191127326774) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11732417495893667069982) (lf 6124994647185017716744) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 59930162274341) (lf 3342703)) (node (node (lf 4228128799) (lf 1035933474525855808) (lf 4228128799) (lf 4228128799)) (node (lf 8486430125394151096454) (lf 828743704692031500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15973843120) (lf 100064618299446))) (node (node (node (lf 1204363) (lf 1116978477548339228) (lf 1204363) (lf 1204363)) (node (lf 94569476931722) (lf 134702523547656) (lf 94569476931722) (lf 94569476931722)) (node (lf 102762974726248130400632900) (lf 972868784883023904) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3195149)) (node (node (lf 1302673) (lf 9150593961442522431532) (lf 1302673) (lf 1302673)) (node (lf 1387172460461703188) (lf 1103503965503078436) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 14832853205) (lf 3440961)) (node (node (lf 819742003734659206) (lf 8486511180285328752694) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691421873) (lf 828752500516749320) (lf 106115691421873) (lf 106115691421873)) (lf 56631493189671) (lf 3375485)) (node (node (lf 53330676293663) (lf 9150566955237920948296) (lf 53330676293663) (lf 53330676293663)) (node (lf 5436416069) (lf 7305604284502109274124) (lf 5436416069) (lf 5436416069)) (lf 1859795) (lf 109960223064122))) (node (node (node (lf 4630683653) (lf 119857237147676) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511117) (lf 1103473177566429196) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973270551) (lf 828759099599880230) (lf 5973270551) (lf 5973270551)) (lf 3211543)) (node (node (lf 3288473613) (lf 1026926274868150324) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841255) (lf 16443179088) (lf 105015642841255) (lf 105015642841255)) (lf 1843297) (lf 3342667)) (node (node (lf 118759605043336) (lf 1117002666804314170) (lf 118759605043336) (lf 118759605043336)) (node (lf 14161584323) (lf 7010528434717234380808) (lf 14161584323) (lf 14161584323)) (lf 843877) (lf 819740903148535836)) (node (node (lf 11476983971) (lf 136353669906516) (lf 11476983971) (lf 11476983971)) (node (lf 118760746303624) (lf 6272586620770541846548) (lf 118760746303624) (lf 118760746303624)) (lf 7986798647) (lf 1035933476740448320))) (node (node (node (lf 319495) (lf 11543150636) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 1103500665894404116) (lf 4228243495) (lf 4228243495)) (node (lf 123709622493385) (lf 107764488208452) (lf 123709622493385) (lf 123709622493385)) (lf 3227943)) (node (node (lf 1812127763) (lf 1117009263874179124) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 5682227753418909384712) (lf 136352328261814) (lf 136352328261814)) (lf 6913040483) (lf 3391835)) (node (node (lf 18143888236565) (lf 8412616123096857378880) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853765) (lf 7969876220142187741192) (lf 117111478853765) (lf 117111478853765)) (lf 1941677) (lf 954857688062918700)) (node (node (lf 1026915284114751620) (lf 9150566961834990714964) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 7010510426915794632724) (lf 6375989323) (lf 6375989323)) (lf 1007675) (lf 15033491552)))) (node (node (node (node (lf 286739) (lf 1117015861950873696) (lf 286739) (lf 286739)) (node (lf 401447) (lf 1117018059967381604) (lf 401447) (lf 401447)) (node (lf 6107603027) (lf 6272640667264605274138) (lf 6107603027) (lf 6107603027)) (lf 3227907)) (node (node (lf 80999653353768227677749252) (lf 8486403088396713525292) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953460909) (lf 134704670638112) (lf 12953460909) (lf 12953460909)) (lf 999920078253867162) (lf 3359035)) (node (node (lf 14295474325) (lf 8486403093894271664182) (lf 14295474325) (lf 14295474325)) (node (lf 12953575607) (lf 675614716265152520) (lf 12953575607) (lf 12953575607)) (lf 1099008066820260036) (lf 3424627)) (node (node (lf 6375596059) (lf 123158724870216) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 7453151215494289850380) (lf 1646665) (lf 1646665)) (lf 974931) (lf 12214951990))) (node (node (node (lf 1597587) (lf 9150404801462079504412) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 1103490769484300296) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330785989) (lf 6494001601647080685604) (lf 121510330785989) (lf 121510330785989)) (lf 3326221)) (node (node (lf 1433739) (lf 864791188308672564) (lf 1433739) (lf 1433739)) (node (lf 34638307680279) (lf 101166210834470) (lf 34638307680279) (lf 34638307680279)) (lf 14832803997) (lf 3195205)) (node (node (lf 12416376969) (lf 9150620988537844842550) (lf 12416376969) (lf 12416376969)) (node (lf 106115624304816) (lf 8781388844198808289288) (lf 106115624304816) (lf 106115624304816)) (lf 131407143526567) (lf 3473789)) (node (node (lf 10625756950164884652048) (lf 9150593976835685220424) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4899512329) (lf 101164465258508) (lf 4899512329) (lf 4899512329)) (lf 991349) (lf 116557561364538))) (node (node (node (lf 11074084997) (lf 8265096193911231774748) (lf 11074084997) (lf 11074084997)) (node (lf 8707655931444491223180) (lf 1103492968776024076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375923735) (lf 882806693175001126) (lf 6375923735) (lf 6375923735)) (lf 3326231)) (node (node (lf 3288604689) (lf 981894675969933364) (lf 3288604689) (lf 3288604689)) (node (lf 135802505322647) (lf 134703328395332) (lf 135802505322647) (lf 135802505322647)) (lf 53332555735073) (lf 3260753)) (node (node (lf 85232590831888008332066826) (lf 16643981370) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235342531) (lf 8191147077034557440008) (lf 15235342531) (lf 15235342531)) (lf 991333) (lf 900805696709787676)) (node (node (lf 15235113123) (lf 14630600794) (lf 15235113123) (lf 15235113123)) (node (lf 12175328513094792527882) (lf 7305604288900155785236) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16712130743) (lf 954873081225707592))) (node (node (node (lf 1368199) (lf 7084369473998944649260) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 1103473178237517846) (lf 11879702695) (lf 11879702695)) (node (lf 14564368585) (lf 891817185193279550) (lf 14564368585) (lf 14564368585)) (lf 3195179)) (node (node (lf 14161191059) (lf 1117018059967332404) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 6272523563778688778248) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 6913024067) (lf 3440993)) (node (node (lf 86322065875085) (lf 116561118134336) (lf 86322065875085) (lf 86322065875085)) (node (lf 954873085387358340) (lf 8191246156226359771144) (lf 954873085387358340) (lf 954873085387358340)) (lf 13503516619794991923246) (lf 9328607284)) (node (node (lf 6912663591) (lf 8486529211176512684116) (lf 6912663591) (lf 6912663591)) (node (lf 7449862223) (lf 891794095449096212) (lf 7449862223) (lf 7449862223)) (lf 2007277) (lf 15435874315)))) (node (node (node (node (lf 1138821) (lf 1117018061242564708) (lf 1138821) (lf 1138821)) (node (lf 303113) (lf 675614719150833672) (lf 303113) (lf 303113)) (node (lf 14698586323) (lf 747687700647411744) (lf 14698586323) (lf 14698586323)) (lf 3547567)) (node (node (lf 702640716170477700) (lf 123156845821996) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3691421747) (lf 1103475378200330276) (lf 3691421747) (lf 3691421747)) (lf 1810525) (lf 3522875)) (node (node (lf 2080563219) (lf 123157516910646) (lf 2080563219) (lf 2080563219)) (node (lf 12819292319) (lf 738665108095631368) (lf 12819292319) (lf 12819292319)) (lf 1099008066820014244) (lf 3375481)) (node (node (lf 86441664369572614550798358) (lf 136352864600136) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 40136939708425) (lf 8781316788803793485836) (lf 40136939708425) (lf 40136939708425)) (lf 111830139851395718072385586) (lf 981884783653765174))) (node (node (node (lf 872488965) (lf 105563585773596) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 972852294557827080) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330671253) (lf 8191102056431446442020) (lf 121510330671253) (lf 121510330671253)) (lf 3260687)) (node (node (lf 1695879) (lf 1035927976698888244) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578646) (lf 1103512761730449446) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6510338127) (lf 3162439)) (node (node (lf 14563844233) (lf 1035933474257109050) (lf 14563844233) (lf 14563844233)) (node (lf 4765294659) (lf 7010510420318724866056) (lf 4765294659) (lf 4765294659)) (lf 131407143297191) (lf 100064618266635)) (node (node (lf 2885984291) (lf 1035937872572366920) (lf 2885984291) (lf 2885984291)) (node (lf 5973286921) (lf 6125057699778824273932) (lf 5973286921) (lf 5973286921)) (lf 2040053) (lf 9060565050))) (node (node (node (lf 13221601413) (lf 9150593952646429409308) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 1103512759985618956) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 972878685722574886) (lf 1777753) (lf 1777753)) (lf 3277083)) (node (node (lf 11879456909) (lf 1117002666804314164) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 972886379418288198) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12986944728738332016672) (lf 3391829)) (node (node (lf 120407060603027) (lf 1035953265466703930) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042054213) (lf 891813890416492552) (lf 55531042054213) (lf 55531042054213)) (lf 61030076604459) (lf 981870489734168604)) (node (node (lf 6778363941) (lf 15033253984) (lf 6778363941) (lf 6778363941)) (node (lf 119860392116362) (lf 101165002129428) (lf 119860392116362) (lf 119860392116362)) (lf 2039929) (lf 1035937874518523976))) (node (node (node (lf 13490004101) (lf 8486322023603420708908) (lf 13490004101) (lf 13490004101)) (node (lf 12819226795) (lf 134700241387542) (lf 12819226795) (lf 12819226795)) (node (lf 16711950553) (lf 972886377069412422) (lf 16711950553) (lf 16711950553)) (lf 3522861)) (node (node (lf 12013756563) (lf 954863182198292534) (lf 12013756563) (lf 12013756563)) (node (lf 105565801250972) (lf 5682263782215928414216) (lf 105565801250972) (lf 105565801250972)) (lf 15369789603) (lf 3424613)) (node (node (lf 990878240020267148) (lf 136352327729216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276696404100) (lf 999873890375827464) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16040911055) (lf 1138740)) (node (node (lf 88859811120685952352403462) (lf 9150593986731289870426) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972615) (lf 828753600967917590) (lf 14966972615) (lf 14966972615)) (lf 1941693) (lf 16644104312)))) (node (node (node (node (lf 1138823) (lf 136348770959466) (lf 1138823) (lf 1138823)) (node (lf 58827831877675) (lf 738665113934135304) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569875) (lf 101166210138144) (lf 14698569875) (lf 14698569875)) (lf 3227913)) (node (node (lf 647215) (lf 136350985551916) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 1103490771363348516) (lf 12282388643) (lf 12282388643)) (lf 6510321749) (lf 3309887)) (node (node (lf 10671546515) (lf 8486457137089800208438) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028272) (lf 74772159660040) (lf 175926223028272) (lf 175926223028272)) (lf 7449927751) (lf 3506553)) (node (node (lf 12819095703) (lf 954873079279550536) (lf 12819095703) (lf 12819095703)) (node (lf 5973286983) (lf 6272586616372495335436) (lf 5973286983) (lf 5973286983)) (lf 2007219) (lf 100064887128118))) (node (node (node (lf 1409392645) (lf 8412616103305648078876) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 1103464381473275916) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002017000365523092) (lf 8781442902787499622436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195157)) (node (node (lf 7600842271574581133446) (lf 7114014772) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091751) (lf 134702926594110) (lf 105015777091751) (lf 105015777091751)) (lf 15101321375) (lf 3342663)) (node (node (lf 118757323341960) (lf 981894675969933370) (lf 118757323341960) (lf 118757323341960)) (node (lf 5033746499) (lf 8191102041038283653128) (lf 5033746499) (lf 5033746499)) (lf 1108012517094375590) (lf 136348502523915)) (node (node (lf 11208532131) (lf 123159530176596) (lf 11208532131) (lf 11208532131)) (node (lf 119310502109321) (lf 7010510422517748121612) (lf 119310502109321) (lf 119310502109321)) (lf 8121147495) (lf 900825483422728203))) (node (node (node (lf 7231862348606289805445) (lf 9150620974244193681436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449485359) (lf 134702523645972) (lf 7449485359) (lf 7449485359)) (node (lf 6510288969) (lf 891803991053746214) (lf 6510288969) (lf 6510288969)) (lf 3211553)) (node (node (lf 1543675923) (lf 16643981364) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 118755510911056) (lf 12953526455) (lf 12953526455)) (lf 15101313244) (lf 3408215)) (node (node (lf 981871590655615114) (lf 136347495776314) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 117111478853827) (lf 7305766411889671651336) (lf 117111478853827) (lf 117111478853827)) (lf 7315742821) (lf 94567328546860)) (node (node (lf 125905692565667) (lf 136354743648356) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465223) (lf 6125057704176870785044) (lf 5436465223) (lf 5436465223)) (lf 136905708437688) (lf 14228185172))) (node (node (node (lf 221195) (lf 1116987273641410604) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 765696606900404250) (lf 16040583343) (lf 16040583343)) (lf 52232909905947) (lf 3391797)) (node (node (lf 46732801122323) (lf 1116992771199549494) (lf 46732801122323) (lf 46732801122323)) (node (lf 35738356211759) (lf 6493920521460625080328) (lf 35738356211759) (lf 35738356211759)) (lf 1876069) (lf 3457387)) (node (node (lf 990895282651824268) (lf 9150539929242110165056) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 98531217785703672605851654) (lf 6051198665889813790732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911055) (lf 126453166161972)) (node (node (lf 1035923583015338118) (lf 9150621008329054142554) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750363153) (lf 738675003700281370) (lf 53331750363153) (lf 53331750363153)) (lf 16040845503) (lf 1026937272333533268))))))
set_option maxRecDepth 524288 in
private def p22590 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fc0a7415180fe05421bfc06906fd023e03e808e879f020c1e741f780ce07da08ec06502390f3604183cc812301f404842a98b6a0aa2153c5b5054d0aae2da82aa885716cc21544298b6610a2152c5b505490bae2f382ea890b179424242ef8bce0bba176c5e705d9109e2d984268dc31c7437047018e561c4a339c72b0ce5004e38a80128df71c5437d46418e2a1902379c7231a2d182639186088d831c8c38046ab8e461b02354c6ab0d511a5e35586968d0f1aac34346778d5619da0cbc6f3032d1bc637986f08dc71bcc37146d98de61b6237fc7090dfd1be638486f88c1f1cd430746fd8e6a1bf2350c6a10e0d1b4e35086d28d6b1a8435a46eb8dd61c12331c7030cc51836392860c8d5f1c9435745ed8e6617b2394c7310bd91c4e39485ec8e231cbc2f6470b8e5a17b22cbc7130b2d196e38885968c1f1c2c2cb41978cb6065a009c60f0025183630680128c1318240094ce781ce01946734675830619d267dc06f19f533d62da8cf49a0717946814caf811232ba288c5b90a2107f603781fc87a7022c1e943d781160f5a102c06f04090806037820083ff01bc0ff420380de080a114c0890451088e0448222844b0224112443b8b7610ea1c3c071070d049e0368126812b021404a409b810a026a287c5b90a1d145e2dc85168a2716e428945158b721452220c5bb088110f62dd843c887316ec21c443f8b7610fa03dc06b00f5177e2db85de8bc316dc2f0415d810e05720adc08702b505860438160871301c41c4438b80e20e2a6a1c5cd197532561a58c949913013c6444d418cc206b233ac07f01c2059c0a641778d061c2433a417582ee17e40ba4d3f863a0a1a69ec6c9080934ee12e8286871b01c41c6469b8cf61a6a34fc6eb0d3d1b1e35086c68ca31c8c3284d3981be047269bc02f06e934d626884009a6700c41ba4d31837e07a2697c12101f532060448c808c6f01ac027807a814318dc0504d1d825e0b72324c47509c5190e38186428c6b018c05080630c6a1c543248d1d023934b635b861a8c2b018c04186150c610f4619f83d09a571b2420346c38e4a1b0a694c08904da02fa693c291017d349606b8d2287b3022c1ec4d2380de09bc05f4d2187521002318c3dd00c60cfc3184d1f80c618c61ce837e8c17028430586308c7718ec05043d18aae0f4268ec2ad03f9346e2668c869a33187c3664d178c620282386c72b0e1a165a68ac4c7080d344e1a1843506dd3446147832e9a1f018c01e83af00e9343626684068d3b1c0c34e4ce380260284671860c844f070411346b18e2a1ac2685c1c104a11afe35086be8c6718cc0504ce585d20284672814c990f02842038c870c61342613985828c7f00e403180cb02ce01d431f810499fb022467e4227811208f41134d0799e606b2674c1bf19d1341603180c3011e01d430f862884430ba41104d038932104425a848499af01bc66b46918e561a42680c6d30d4218ba67fc0d7048a0a52676c08501ae09146764cfd838e09d41144cfb84de07f267cc5ed0e321cac394466d8e1219b266bc26f19ad32b665684d48dcf1cac373471b8e3a1c6a31cc639014133de16f832c8daf1cac36b49598b6a0a64153468f8a86256230cc31f0c321a3a67ac299054918fe31f87250c3933c62da829919e1199e38a866699e7198430fc7150c3d33c615281cb05d933be39a868e87ab022c1ea4099810a0262313c7250c4d320e2cb85ed19061c2a676c055012919be392866e8c2b1afc05086150c7533ae31a80a08d771c5435d46118c22028233dc7150c91184630886368c27184c33d46458e46191266cc0a119b2186a674c27b0caf01bc15f81fc8c971c0c32b46118c22192c08e4097810a025a673c18b0239194e39286528d6f1c8c35b4ce58ca6338e392863299c319740d7415f810e057a66fc0a70529337632287230c35336e32f87250c7d07b604481ec8cd3184c33441ed84ee08920f2c1e5003607b20b1c08701e2058a66cc7230c61335e0df81fc99ab01c41a1838899a70074668c03103c51c9e39385ec9987021c0b1468d8aea180a30bc6170d19072e661868e839307240e585ac8bbb16dc23685dc999f03f409f4cbd997a1a3a33fc72b0cfd182e30586c9080533362e2837908a1332e2db82e30bc133260e280328c3318643514cc786420adc35186898e6a1a22662c4791975330e39a867c992f0a9c340c5ed192e1a022ecc5af0bb1330614b81ef056932fe2e586028dcb1cd43724cbd8e6a1c5a65dc5b70bb91c3e2cb86e90e3a1c3a65cc451196f1b5436ec7350db913f627e85ac996b1c743404cb385260a2c05f44fd805a00bc27e4cb185e617ea657c275044532b638d871d0ddd32ae2dc850f0bea10e2654c5b308b610342134ca7803200bc1b74ca581160fc41a583d89947271c2a789c0994332845ba839b16d932861d8839f16d5327e05380ab098932761fb81a109890e16038838499371c0c3254c99816202dc01946f78bda1bdc64bc71d0e5907160e181c50b59325603883f10709324e2c1858b04e632461fd80be991f03bc2104c8d87ba1012645c5b70b961782644c06b01b201ea643c7230d9132162f6831f0e521cac3524c838e6a1c9a640c279044931fe2d785c30bb1106620c841b006531f62d785d90b220a9263dc5e7053a0bec1754c798932179425a84110905) (ReplayFast.packedGroup 6 0x8e41198bc08eef0a742d785e7010a021c179817b02ea125c07e8777054e1a1c61d85ec8f27131c2d785e7010a021c3cf874905e61e5c70d8793093e1ca436c817b02ea12a407e8e228f2f0bcc5a3475f8eca16bc2f384a10ebe30e43cf87930e4e387437287971c1b052c6814c398eca170c25085af0bce30ec5ebc7010e3211842ec475f8eca1fa4250846517ae1b6421181650bce021401380170ebe040408984290b1e17645c38e0d0e311d7e23284a10b5e179c3af878e980715ac17c86028ebf31fc38c875f0e012f5e2d785e70e3e1ca463f879e97932f5c5e48169170d1fa63f48c02985b040460cc2a7181b1a1c39085d898072e8c3b24bb98ad6180a3f2c49d0fc92eb60428017011200a40f4825297470bc40428089051e300a5cfc297054d1fa63f487aa968f0214043817d895e043c0be4b1b85e63862584cbd102d22dfa3f4c2e50ff2345c3f48bad005208ac00b81e3161202bc01481fd011230b458d820f18712c6e0438089181a02bc01481fd06522ee2584c0af005207f404481d517462e7c584821716612c260428089041230645848aef06522d1c58d82b302d21d225cfc135173e1d125d1c089010e082c6074b9997322e741598ba2983308241038b4297ab1a0467a4bb997ea2ee43a44bad843e1fd25cfc089173e2eb40b4816b17a92eb65cf808501122e0c0b38bac977302140448bb902d230626e0c49f0b5e1194394870b0db2370261dc5610fe91fa61798085010e38640ba817b01fa043c24b84a90eee256434286d90fd21f8471287e497eb30ec5fa82b31859389620784289c4710a420787969c3b022c04384a71c39388621482a71c3f1a1c36d4e1d882e124a70bc0170052078a68bc0ad004e049a53fc085010e30045e2816d17390bbe2f38089010e0bbc53f8d169c1736841294c038ace09425e3c561043e0bbc2ad86958dfe1a525cfc0850112021c5cf8c0302da2f1a3c0c253002e00a40f447118e22156a3afc75f0ac21e025ecc5e71c152f2e042808717632ec45e546178b86185a5d8ce1717b205ac5d84c078d221a2a5e5cbcb180d185e15b85d90c2e1c823cfc5610f3d1fa63f484650fc1386e3c984650f3138660428087095a05ea3b7c1010edd373e6e7842697972f2c0b68ba29c2f059c0b48b889c2b09d40e381fe9c27343c708ccdd0239383e1378e069c1b16d433f870104720aaa705c561043e1c9c67782ea9c1307340e785ac9c0f06fc0ff4e0580ce06d43044e0381ae08fc04c4e0187f20e2a6ffc26d044537f611e8dae98fb1a94353867f0e3631f26fdc037012137e613882949bef34642014df58de21ca239ac0470e6937ce0448277017d37c613d81fc9bdf037c0738b7a9bdb01740194deb87da147c1bf4de9817a02ac0ff801b00f5379e0cc80f1024d379665a86a69bc7103422c84289bc3173c2ef4ddf81d6056a6eec4170871376e2b2858a9bb315942fd4dd78b6e0dde17a85670bf50db61b6801d06ed375665d85a10a21374e36d8dd1852e1a1c1524dcf8db21ca26e6c49909a9372e25384170875372620b843e9b8f169c288850f00ba0d1c1b746938d2632d44ac4dc588ba37142144cab86ca32aa6e2c6d90e3e17626e1c7190bb1370638d84290b1e17626dfc4f709ea00ca6dec417091936ee2d1848c9a4f0a246934db98afa02fa6dbc10f087536d622e8cf88e231bfc388458d8bda16342ec4db3851e161a6d8c29905dd36be0e0822299f333e42ec46e99a061ba438d85d89b5b00640f14dab86860ee41c24d53835a354c0474da980ae025a184c2e90611369e02c81e89b4b00fc03280c51b461c1c32286249b4705b40474da18b7207a2696c03d072e0dfc69680749b3f11d42704d9d811e354c0d74d9b83220acc08e4d998192010c0494d9780ae02626cac5810bf5364e23e84c49b23149c3864d8f805e03b4077838d0a5b14b429985ac9b1b17dc2c14d8b895e17ea6c4c34f069a16b2672c08104c633926c3c34906dd36162bd86009b07192c31580909b030f843794d6f806e35ba6bfc06d033e02fa6bec329052935ee19585fa9af300dc1d48d649aef0ecc6bac0751ae7188c6b8c6d3080d35be0b480909adb014c04c4d6b86520c626b4c19f04e20ca416083189acf09cc14a4d659a9201d26b1c26519d5358602980969abf035c02a8245013135760d1827e9ab703a40934d5980ba0dba6abc519070d35560d780911aa7189c32f4c9187ee0e3213fc27f192135461fb838a9a9f19043144d4d8686352e1fb83849a93187431380909a8f0a641754d458da610220e5ccf503960baa689c05b1a2534e6152867f1a431a9418f4d1f89a206ba68bccef0e4d34361a183849a0b0d0c1b74cf18bee162a670c6f319c11cd621281068e571cac18c473386860e32398c055012d07ae0e281ea8e5f0fe41a183868e5b183c33e472b84fe180237bc33706fd093e02580968497093c2fb824a8a131bdc284472588a21b8e371865a8e4717b4354832086930d241a385ac8e3b3374673469987c6100a16dc66f0d310b4e16985a505b518d603786348c2b0f9430a42218102088238ac0cd1a411c4e1f08d0c87a3020c1e8463f81c218fa384c07d1a091c1e0c28d388e0b0f7c68f47038bce33c203ac06300e9156e2f1855a8907179424145098b6214220a6c07f0299024e03e8092829f)) (q (ReplayFast.packedGroup 6 0x202e70d880a9607111422f8c66960301c40358a1f976a2d8c1d38b6a8a832fb450f807100d615046ec8b568a832fb42a0807100d62c0409c8b02976b0e6c5da4b01943e2fb42a0806b072a04e45804bed875e2fb2632c23701252fb61d18a1f0a8201c4632813917d92fbe2b28792943f15045f783a300d60e3c012801506de10d450f4bef80e233345f7807100d60ed45814e258da61012666cccd02721502666c38f004a00541b78541086a2dbe036806b027928c6012801508660dba516c5c10bb115062a08071145a01c403583a3194128b6605807100da01ac5b68445161915061c78b6f0a8228b47128ccd073a0e5c1d084e3146231d2666cb6f0a8228b4712838f00e2390c1d683b3199a31c2721c071071e31dc1d48ccd18e53896516854116de0e3c038806b1c4a2db45b583a5199a2d8a712c06b071e38945ba8391199a2d9a712c06b071e0e641c98b65199b28c42714b55804a00542dd85b906e528c60128015086e0dba516cb6f0a8228b46668a31027211ac1c8806b16aa0e3c7214d3d8de634f2518cb6f145a01ac5184ccd945a33345b74b6989363892516cb6f16d20ea41aa8071027228b25b4c54116de0e3c038813908d6390c5b44c0d981a2562721c025002a0dba6ecc39516a915062a081d30a93203c70d854910153336038806b02722d5a633c1d308c6203a605c3b5076e31da5b7c07100d62dbc58183b517dd2dbe1d18b6e97d7009400a81bd88d60dba0ddc1bd0376183a5b7c06b143f287c582454180d6131c1348541160a131c5b74bb5872a2d925d3c4f30a212dbe2a08b6e96e31d740d487c896df09a40358b6f08be2dd25b7c06b04d228c609c8b5a8a831504518826900e20e8c1db813918ed15061d1807100de08445f4453d8a82168429e4a3184d22fac036806b028a0e3c0e9847b086a28c25b4c3a318c928c60388269145b31a41cb8c6684d309a4038839b00d61cf61da8b568ae3041c211847a84d30ed413443ff82da33321fec3fd181605ac5da43fd82da059c5d342b18b723762134c45f073601ac0388b6f0e7a28b40378b39146201b458683fd07fe02dc0598061004a2db409c8b03163a037c0c284c508fa09a430886330c760ac415986c30d422d7c2ff8b710ae215cc2768d6d08260f341e98b6884d301bc038806b167209a41338b710bfe2d7a70dc5d11c3538fe05b802507a5353e19f83cc9a5b044c09e4b118e3219fc1524af983b633d257bc09715cd2ba65738af915ca05a457b4ae795ce2ba40b58b1095cf05b40b38ae6999b02446a78106996f103465b8ccc943f01c4035839b16051fa624f84d48fa701c4036806b07362c323aac07100d60e6c58e41d383a6172c3aa47618a9a202a3aace1b0a9a1fb2342c2950b1519b62da829703aa15843aa41d38472390471584570fd2176c23c847105c61ef43e987cf0f161dcc2d9849f052e10340e98761054a1a1436c86f1084e135433e80d10ee60a5c15286830cda172439d807100de01ac030801500461a2436e845108a60f7c08d83371c7e1f5c696853f1c1613940f48a1f0c1d38fe0f782b505fe0c74379821b0c36343a3b0c1d103b607543ea8e210ec1074e3e7840d0b920a5c24f873b08ae0184012801506aa0dcc2138e0b0daa1b6c36b8e3f0d121b7434386ed03de114422982a5054e135415a83df06f6046c08c804503a6034417f8ce29c830b9411c4e3f88f21f5a71ec5650a1d38ee2068ccc85c3173c17085de9c7307a471bc5690bf538d620684269a730a5c69c4e338b9a382a718c3371a591fa63f48e2a9c5f20040f787909c5b1abc1ac4e2b8b9632ea711ce051c461bca62fc07100de0e8c1088c5e9c53083c5924e27898a181265bccb7084d30d661a821116553866106820918791fa62e585df08e211e42e5845700e201bc1718e190fd21f5c40588010f36127c20685c909a61bb437786d70dc2109c1ca84509c470bfc15a47e98a9a1f4c3e7849f09a6103437686ef0cfe1b5c3708427199a0d543c58773052e0a940e881db03aa1f543f48e218ad2145a70dc07100de38662ba85409c1701c40378df589e614fa6b6c5c50dc6333269bc5f31c15331e0c5818d198d345e1fc83869877174c3014c398912330a614c1c903f93056240815097e30294051834500b600ca5eac48b19492f0613081f6968f03d40934b1b81aa01ea3fac3f506a60f4a37ec6fd0cf91fa63b48ccd0ec11f962ba87e18ba218023d5c58f0b2238823cfc4ad09bd1e662e9830f0c091e5e6b681788f2713cc287478f86c20da4019477d803234da3bbc5b517a91d966228c530aae316a3afcba302f91d563858cb5054905f60be87aa8d1b171c2768c8285df1744346417d82fa0bbc3fc47538b9a177a32dc02903f90bbe3f482398b96177a11acdf509a905f63c78d170fd21d940be82390b860bbc3a98235187638743be87e50b5e179c2f687010d0e1c644ac85d901fa115c0a042358b5e02bc04280890052021c24e814b053a179c60a8ba117e208d42f6869705da0acc0fe8c1085df1d940be87e904721d4c3fa87e1043e158414e80850112128c1778bc102d230a211ccb1b0eee1e62119c65b0db2109a0bec765010a021c3af823304720bcc0be42398ebe1d4a119c7930eee1fa43c985c30b5e179c04280890eaa127c23287450bb21c6433f870119ea) (q (ReplayFast.packedGroup 6 0x86459a48ad83de22b277ac47b027d3bce20e83d29de30054012806b00e20dd41e24eef88ee32ea763c3b514391c9e76387269ddb274424d89c69dd70d5c4cb4ee9897a181a773c4771c55270624f89c097af16bc5eb4ee599660cca5aac4f916a93b8e36986648dd311843744ee19a02100276fc0d308053b762ba85829db70bbc43b4dc38b86370a76cc357131d3b567288ed509893b5e274855a93f317942f189f89dab32fc1fd8e509da70fcc2624e5f88e238aa44ece5f11393b466c4838c9d9f143c766c05d03c53b2e23c8e2a8dd317043744ec987f61312763c6e50909273e2f285e3139d3a8623c8ea09d8b12cc0e94ec38f1e143a668c05d19a20dba760c2e30bbd3afe01680310841236624f88d89d7b0fcc1e94ebb8af6160a289c4f30a2536d62e08db49d1b15945d349c993923a3275cc5650a2d219e43388dc9d6f006c018836e99f3163434382a50b26164467c47cd837a1f324f6c285063d26be2e982e688c7118c22c84611d6d118e231845d135d118e4f68463133126be22d89ae9d6f117c4d04c978b6a325a75ac5e50bc628022c6c7210b193ace1a283d29d6327942b0889e888312bc087846f08813abe087817e9d5b0754152453f8a7e14ec755c3f907093aa607e8c189d4f07140f14ea583aa3a021ebc34507ad3a8e02980949d430b9464544838822120a74fc26f0b093a764e8849913b1382e2578e0a9d3717d42c14e998b5e33e21cfc3b107560e7c6384cad995a176274bc84d0942276274ac46f08753a4e4e984a110952d5e2ea8b569d23129c20b805d00b210fa6aac5651aa93a3e2b285829d1b3a344de4db38ace36ca746c499137d27362b385828a8b15144e64dc3852e1c346e149c98936127c4e44e8b8b32166c29c4e89881a183a732c01b19f53426684858a973f39945cf4de185c637826e7c5b31b9d2c465888c7e9d0f172c3004e858ad60a042c44e8383ba3a0614b82a493bb27741e94e5f8abe3a026aac031003a35524eec0bd0156397a433c56110cd22764ee856311393a062b088989cbf0a5472f4d5586a60d146aa4e7f88ca39f608085949093212442284a1137d212624f84a310911eae0d487228b2b1eac2ca4e7b87a60fd42c14e799cbe0f4a72ec1011cb939de2e986049ceb11944e94e7386960fc41e94e7185ce04f2588c297162139be2d785b111dd39b60de87dc8f7b06f43de47db837a1f6a735c5af0b6a1e0a5ebc5c117ad39a61a983450a1d073e0e781c10a211cb614b872d173d399e0cc80f102b916562ec87190cfe1b5c2ca4e659c3e10a2731c4f31cc5394e72984289cc7173429c4de5820206a45cf8de5064539862cc85fa9cbf0fd42c34dc5881a3712633cc6702891a362f182970d1937162e08dc49cbb1a1c5cf4e5b83c2145272cc5af0b66239a3b9c1bd0ee5395e0a083bf02793956080842b1ca7387c15547cf837a1f3a728c5cb0c09393e07581128b2b10a42ca82a6917f179c2f188be9c9b0b9c5644d9d818a3672725c1a1024d33960c68ce496ef03345bb41f1818a07c269bc5ef1a6d363e06581ae8613098c1844c6587f2363a30ac0cd0c2909fe042827e982b0104632418f831e3052724c0c90121368e01f8da29af303246bc422184c60882389c0d10e250f461f283d08e1300dc3844b1f87ba2c7a723c19d1bb11d5606b8754961b00fc5864de3893e378a383c0650e0d2fae0ce8bea9637012c58d4e4580fe02046d84e4387f609e405f4e2587ee36aa705c10f087d356e0df81fc99bb0c3c61d4ccd84de080a657c02d003207a2650c1bf0401321e66e807498cf356c0a34bc183722f0261cc0590225211e24d84a3108d302e6058ca0907f234c4cd8101107d302e1d18c0a97d703e461c427f80d6035413f4b77876634d2127c0d5049d2dce20b848e96af16b41a48b5589f600ca58fc33907992c0e0e38cae960301241d3850506b52bd62b3829486ef12b41bb497995ea25e422e898295eb1164230897e90170bcc19647fd84de07fa3e9c25d01a6321a3aac23f00ae02522a4c07f01ce062c671454188ba11843fe41bd80da01ac0de854907462c3c0de87d284d3126c207842683e300fc58141bd98ce2c041c78025002a06f41348c67160233342a085491c7e1d540f842698a8215246338ccd160238fc0f8826906f2202a518c1af0ae3389433241f1871e009400a837101be0e3c037806b00c2009400a8a3100fa00fc5b98b3d163e0f9419f818502da03141b7842308d611c408385710c7a191430481f10e0d28c60358af5071e01ac2278b7717d628c45aa80b70166029400a84c503a611ec216849301322d5c71b4dd9891605726aac1e30a2915c606f86f30c7a15c26a9c0c51aa52c065808ccd87461522654c4210b59319e2a080fd0bb5317e2d185ab05b9050e036814297db0ebc1da8c70976b029400a80988a932ed41da854884d3131c1344bb598be15225b7c0fd16dd2d5e059802102e2056a58ece1f195109a62668268961b05b406280908a9301ac0388b6b0a920ec45b647619b960dba2a4c54908d61d82581c16d1aa91d861c78025002a0dbc58043ff807e03141ff45db80d601b409f454980d601c45ab806d161a2c0c5b68b1d071e009400a8b6b176a13342a485db08e22c041b98e0b0ec11526035807116d62c745da84cd0a912ed60e982690a91) (ReplayFast.packedGroup 6 0x378c60c82970f211406036806b08de0d043a3813f052e3aa224cc7e7037616f4036806b0ee21e243de829709321f042378ccf183112662eb85d90e321b5c22ac06d00d6378c225c0fd1ce10d062578db6854b3aa46e541bb837617f41528582856f179c2f187b6854b06ec7be8775068202cc05b84c5054a17d42d180b70166009401083d302b6124a152c59905e612a42fd85bd0bb21c642d18e3f092605243d486911b62159c3f9821f0ec506ee7be87e70eea0d0415285a303760adc71f8efc856f06ec2d180b3014a008400a815b091e17d42fc84a7012e16f42e982b717f21d1c6168790856f0a5c5888c1903a20754793876702021d020ddc5bd0ba6176438c86e7014a005415b82f105e602540dd87950f0e38343a341bb837a16f42ec871f0de2115426a84d301a202cc0108cc30e2e1b7418d82971622306402281bb05f2061c24c87570822114c159844a893301bc036816702da2e6222ac49909421d5a0ddc5bd0ba2174c2ec87170d121c7c37887190d3a126426980d103750ade2de85d10ba6176438f86f10e2e1a2438c85af08aa0be428084d309aa034434e81bb0bca1b9c34885bd0f0e104463c82991a8e1c342ac879c8377179436e86890dce1a4433f85af00c20a5c15a82b703de1ecc2088c791a06256467a8d4708a206ec19f83e5008a09842a4469d8f2a3304403445588aa140624c87e288ab3444303832f0b7a17442d080150046078c2c0851108aa179c44e8e9888ab152c3d9444b80de01ac59f8c1300ea059c683434188c21f9a152c7750fce3df415285bd0ba2174c23085d90e321b5c33f844b096a12cc2d785a106821e6c40387b31ef6179c67a88011b86074424f8e350a022f5c1aa88110aba14521a0c5bd08c2176438c844b096a16bc1a0849f096611547bd87de868316f42e984610bb21c6433f844b089e12d40c984b30b5e16841a084551ef61e443d682970bce33d43868bd703a2139c2ae85110ffd11560de867f0b7a168c22a87d10ff6179c14c895908de1c3407e84e7087a0d9440244b9895e043c74a43418dae11846f1810109720d0230bce450e710d062cc87950e8e12a417985fb0f0e15741a044b9837a0c6c038806f16de07bc5f48c6088ab12d43d8444985320bb21a0c5e717ad0c162378dca854b174c2e884b30eea1f9c7be85af0b7a118425c84b5096e11243cd8807052e28b430b87190e2e19fc34482b9054a10347bd8800854b0c6c15282670dba06f4036806b08aa183c1a0837f0d7a1a741828cf51e2a08241038769051e2c2a152c06d00d60a92224c7e71efa11843ba85bd0892176438b8689142e0a5c0f782b8942f16f423085d90e2e1b7422a87190cfe16bc5fc8a710b7a285a538c06f00da29c428d860e942f01b403585270c1e0a9650b820905492fe62e982990f0d11263f384b50ba61744259807100de01b4206844917f23e047bd8e2e9f0301c4036806f17f2174c0f787949ef7168c7bd4f7f853a0ad2611c0fd02792fa6038806b00de2ce409c8be91846040408181ad819606b467980749efb172c3fb4f7b894e38fc2464f79895e32c27bbc3651c793dd6179815a995b127c2328cac9ee7179c14c860e9ee30a7417d82b48f270d943c9480f8a82200c22c880e9edf09e47b6ce0904513b5e29b858e861306341844c158abe3b5a13fc1a304fd031e0638c149b4703146d141578952055a7a4c5691e9137762538ddc9cdf16d4737461180ca1842663c183198d3dae1d4803d00e93da60278cc89ec312947b04f6789f20e127b2c5f70b0d3d8e02d836e9b7315ec6dc431186260c4405f4f618976137a7afc1a9094213527aec0870116124a7adc12105b13d662d185a501f53d5e06a80989eab13d41b1850e9e173c2c28b4f538b52168416b4f518ca618727a7c1751bce04f27a6c5350b593d2e4c5849f131d3d2627b81df0a21073e0e782289e8f15e41144f459816265a7a1c4f71e613d061d1870896a731341088b529e7f094c12a828904513cf610f823a89bb11ac26e46fd843e3c5437e855a9e7706740ba41d983b233d24bac56112e93ce64e3849f13b13cae0458f2a9e6f127c4b74efb814602bc14a415782ae3bea79acd5507a53b3e05e8ece9e67087c1754cd18aca2fbc6688ba699bf02e466f4f318aca1442767c0ab052939260218e48838716a40e18ece9e5f066c6614dad805a36b2796c05d0a1d3cae1a280329e53002c3794f27851e0952460c8c110d53c960f18f23851e162a23fc6910e1a11fc1764e598b6a3962790c2d502660b7278fc27b03fd3266254841f02ae326478ecebd092532662548efd091e0f4c0ab8c989e37104420689e69e3309142c54f178baa3c3c2d64e4b807201d270cce4b02792d265a48b271c3230c278ac1d519e923c620685611b9d2306460821f11e11cf61cd873c9e2711ac2714f0f853e3c3a788c1a102893c261738121027d2d267848b489e1f0a840194c4b848a376a5a7cb4f1896086459f4b4f841e08445a7458f84fa07fa213c58f084d3c360a981789e170dbc27a85109e13084c1038b349e0f054c08481749e0b16ac16a4b49988e38645a44f0385460d22780c5ff03420b4a077c0ed01de16b277ccef9188e08445a44eff998605d277ec4a9091923e614c829711f128260f78a089df7107c2474d3985f634e277cc20f1def)))) (q (q (ReplayFast.packedGroup 6 0x2c823ecc65710ba02bc01482050116022447787d9167623845a0851f103123be47787d98a46204c40e8e2b0a4611e42a887d891df009c05680af005208144778127160d23be0578029040a022c59d83e5010a2bb40438b1501122cc403480e7089e2cfc2ff8b37167a2c64064816919c923865988557168122660b481ae903f1aec1bf465785de195c11c881f011602245a28b590aea155c5ae46578aea02bc01486570a79218e5778b23046e2d0a42ec8630ff217342ef82e3015e00a40fe8b39002e217243ac547102d218e0578017005207fc59c885d841607a459448518942127c42848558ad20dac72d481b8b6e16ec23148159c5a1872408c1db13e5201e2dc85bb13d2076c47048058c4e2c32400c5f10b3a32746f3846d09251fce2dc85b70fe621723ffc0cd1ed51fce2dc85bb10a2119442a47e98be2138a3e8c5f10b3a02c43e4cf5d09891f16223844515b11f0e2ea82dc8f83112c66685848f7b128c64b47b78b760bd46c547b384f630a23d7c351090e0f62381c14b0e051ea613d82bf18511e9e2b485108f4b3c3c5ab479d83de3dfa3cdc883130e087c49b478d8bea17dc0bd4789837e369a3b8c30f06611dbe2dd84a70bf51da625284ad02b91d8e0258f568dbf38d42068cb88d7b1d8c35e86de8ecf12bc21f476382da1b7a3abc16d02ce2e723a3cc630a4631323a1c5a31e091cfe0c380d10c7509e613c82288e77171c0f78f708c3331ec17d86188e731ce410a820b188d1ce661e820f18611bd618886048ddf1bbc0b5816717651bbe5d2816d18111b9e3738b8c8dc31b845c046ed8ede1eba373cbdd02d22f3a370cbc502d22f4a36fcbaf02ce2e8235ec16b18091ad60ea81d711dd1a7634e88b503aa21d234ec1db03ae218a32dc04f1d4d18f632d80be8c2f00ec03a460f840607fc16281c88bbb039c0a745bd85e605ea2cbce09044515660c281ac8a9300dc03a452b83422d1a293c29d05d9141e018802f1e0514062558f1289df1ad431744d9809e07a40f184d78ad2143a26ac0d11a3d132e6578126896f071c13a81fc8933280c4f78465141911b61f8834b071911561cc8d3488a30d1475e444d894a12ec247444b84fa080a209c101094616521bec4b51b990dee2da8dc286a715d429c430186020c8e44f854b0a9e226c44c83218aca3b72182c3dd08050c061808ecb110e15342a8889b19a22262180c30108da350c2ee889b0b4616842a38cab11310c0644384710a9a350c44d42fd83f2078a11ac4a104690ae62d3848f09260d4c75e42a785e234420fac03901c2059c065814f1ea201d20f9c3ad1ac9074e26581891b1d06ee0788e46835710941ac411b8a56046c15c41a7894e2dca0cbc9591c3e378a0cac0cb0e0e00e4643411b889a183a081c06d00d6051207fc07100d60f1a030c5cb0376018422b806d00d626bc0a24061837603fc08d81d31cd61e0c0ca81d30b4616f43f381030ba2206c2e98e6d0f420a5c0cb8803081a127c1bd837d0e7e1684037806b00c20a9c0d381ab05fa1a2c36f830103ea114c08c81f283eb074c2e987a10b7a3dc43dc41f3852e07d40f9852719c6165c11980491ba10bf633f86d71d0238d417e87010603179c3dc42fd86aa07442ae85070a2a2052153c40d0fd21bb437786f50cfe1b843548e8108a60c8c19082b304262c620cbc1d30fce01bc036846f06823a5c5b88bf309aa309c548844d1b221bb20cac0ff0236074c0dd8e6d0b46065407f811b03a61e0c2e987a1052e06ec2de806d00d6200c20684510dbe19fc22582a68237172c07f85d30376174440d82e7023506563f3807108de0d045b88c2a82371e8405a80b300e201bc036811b17fa314415983190601046e037806d089e07bc5fb41038b961f2207fc1bb01fe1dc408d87e70b7a168408185d30f121ef458881d10bb21c6436b82971622306407e8195060a1f020cac49f1c6a0d543d285e717ae157428385150f89040e3f384b50f8503fe08d87e7096a03fc3ba85d30b7a175c0dd81970f2903fe0dd80ff094e12a42eb8021002a044c036806b135e04f207fc7e702361dd42de81bb0b4612cc2478149032a06240d581a901fe0a5c60c80fd055a1a7207fc7e70b4616f42ec87190d22185c33f81bd0b5e018425b84550ba6104c28087870f2215242f38299089233d417e8db1081a03fc0818ceb036e1c342778012832b06542e9878c88ab174c3c5419582361f9c3ba81950942127c2de85d90e421aa419081bd055a0bec2ac87a70eea16f42d18500882717443cd41958b7a1f9c2ec87210d520c8c38f86f109b2034c030832104ba06541f087190d22185c0de860a860301c40368bfb089e318a08dc5d30ba2046a0cbc06d00d60a5c2258c1882371f9c2de85d90e3e1bc424c8f5f0e2e1b7434487190cfe06f42eb806d00d611543b9878b0fae1cec14b8e81183203f420a811b032e104c2118ef4832f1c84354871f0de206ac26b80d30645046e0d3811b0602331c0cb441581be10542294413808a06f4038806f00d60184083863d0c86188403a86bd08a22ce42098e048d7b0df41bd8e2288ab1f9c2de85d90e3e1bc424c8f5f0e321b5c0dd85a30d7a1d0c22a84b90ef111562eb84548d7b1f9c2de84990b4606ec2ec871f0de23d7c280854901fa1a762eb806d00d639c22acc2fb0f5915262ec87190dae) (q (ReplayFast.packedGroup 6 0xab41b98a6d14fa2a1467380cb1936188442e8549012e29121b9c409100e042400c829106e6032c061809714850dce0da8807027217c41b984e30f850dce14785b7036a0b9c1568807027203ac07484091506217453c871d0c2d06d620481b501962a1a0dac80701d210242dc8caf153206d401080271a4e0f6c039802f003216dc2dd8145158e2adc1b98ac115220ea456941b5900e03a453980eb150216e46578a99081200b42f8859d051223840d18acb091e2a1c065877d15822a444d7861b036a19145568ce7055a33ea3bec5b90b761df24d7c409100e03a42dc8caf153203ac5408a87019629cc03f803b00c60374548861b0c12113c19c8ac3194a2b12470c5990b3e0b5c0fe8ab0900f102403985b9195e03742db828f135e060408f813d05ce0ab44038a5b14da2a1401c811d0196326c310885d00e9201e204803b135e167c2ce811f01f60a3c2db840900e604f417382ad033a060440380dd0be216ec50b84df08f60e3c47080751c2229da56aced70b0523864d7859f0b3a047c07d8409033a17cc2f88f0d05220e3c47049af900e10242dc8caf005a0a244d78121026607f454c8ab184122ab24d7c5b9195e10244038021004e349c50b83db005e00644d78aa314b600e455883db0b7216dc2dd8373153a0ea45698f6a935f10244038021004e349c50b83db0b6e16ec01d89af156e217403a8ad38c461b4c68a847a956f102401d83db15630e3c6fb8074935f00840138d270522159c53b8ab115a6113c4d78ae095630fe42c14a9190ba185a50bc0cd01962a32403c807081216e46578217154928162db8e4c900f102414784570be2138c40349e9819a35da403c073100d20463e18a98900f115c2dc8caf0b6e1f0c7848a988f8b1f0c5368447153d1f0e2db85bb0f861f1422c846111cd1f163e185b713d2201a3e1c5b90b6e1f0c403845d03b628123e1c5b90b6e16ec22c8461102110261488409051e16e46578021004e16dc14485670b06285c2bb80bf023e1f143e182e71532082c55647c58b06047c01685990b3e14dc67d8a9115620b5c09a89af0f8a29ec53c844f15c529ee223844314f52ac60168cfb0042009c6ae82bf14e12a4608f85990b3e167409d813705ae066c07d47c38b32167c2ce87c305b2066c09a80fa8f8b29d43e28ad4942f159c2c1802f142e29fe1fc838c942f0a442048567142e04ec0988137135e29c65658a73089e2b0a50bc2910032102403d85b90b761df41e0481d903a14842918ada903b2adc28f8ab0881328cc40e8a1b051e28ac15680dd142e03a40758a151432062c08e864f0da61022515c5b705ce289a204c0d10812134451a8139144d285e14782910ace26bc5098a1b01a217c426f8a390e26133436686cf0cf6198c0c48019035e059c50b8a81144e03c403d8a730282113c1de8ac2942f16e465785b705ce0ab4090870714da2854403813b020229e44f4c45d11d523862dc8caf13d200ec47049e9819a16e46578019045627a403a861d0c46189c3698a171526368c04b8a54942f0f8420149e9842e296a4d7c021004e167c2ce8c930342067407d49598c3e01d2477cd010805238601c8a5a90eb3854707825290bb217440e838f0b7216ec1b68ace90bb0ebc40e885d1465218e018801d1a6d217640e838f052201ec0288acf103a0eac56e813b158d20761d3838f0b7216ec1b683b5076228ac568813b1581206640c821104162c9a40ccc31042e2cd240bc7f11027305c1088b168fe3085c1058b188fd703dc0ad47c78f8e085410b820b16651f1e3ad88188f7b03643d5c05100f502c61d38c76803f007c05883210fe1007e2a5801e8eff16bc642474d895a19221a9c5a70b460d4a3a5c40d08ba10a23a4c1010f791d1663f8cbd18f5119e23384e28163007c2a787ea803f1fe400f80b100561d141c6474784c618423a2c0b10056007c1c285cd19891bb60428027002e021c0bd81128c7b16942d48538894312843d542db87462fb200fc2db003e1fe20b5cb09178502be5d48bff02d62f4200fcde104721dfc1088219042e38ac05780ad0632007c05880a30c7a02140438471027205d4376874d0e961d2469c87448ddb02140438747179629fc37082e90dd91e8e2278c508eff0b843af475b8422086410b8c2e8e9f10442424747810a02240438c0f177605a460e42db85b637843fc46e782d62eaa16dc2db0dce02c405780ad003e028c31e8df50b9a1fe2373c75f0eb61d1c37385cb010a021c65d85df198a04e40ba8ae90e9d1d1e3a380a3002e01ec5d18ecb0dcf0b9c3734747815e028c3af82948dcf02bc0568319005208143d187cb0f76207417d874687fb0ff4373422d90c61dfc575822d15e11dfe117823116491d6e6ed82da8e9f1d6c2a6874e85b70b6c3bf87c68fb302bc05688128f8f1f1c40b85470fb1204e0be83188fb3207405880af015a007c051863d0aea14f23e3c0a3002e3b2c03d47b596fe14145c5477f85b61fe42e780a3002e01ec23c8cca8caf38ac09d823885b71f6432b885d0efe21d428f8523055a02bc0428017011200a4043823903fe07a45908b31162a2bb45a081b704621ed459b830905b608823dac2c10bfe2c1c2278b3e8eff02bc00b80890052021c409881d0f6a0b843e381ff03d21dfc0ed8cf516262c8c590867f05d2083c69048199c52) (ReplayFast.packedGroup 6 0x368c31786d30c56198c0b6803f018a16dc17385bb030a367426a84c7140a11ec1de838f1586048e1ef8402808b0a3c2db8077055a0b9c52f8409145601ac2f882910ace08fc1228b1b00962ae454c8649010206dc3e18045140a04c41de83bf14e61bb45638ac3158201940c280df157e03441ef833704c6338a03bc409051e08ac11e806f024604ac5158a33142a03440c28077027a284c15f8da501be1c1c5148a110c8e08fc122866f144628740db874704420f6c1f08a1906e6067451c4077851e10240958123142a28cc5158077047a01bc0da85990b3e17cc14882890ace04e416b87810f8a21d40ff878900620f6c1c647c583f22b523c0c5990b3e048c1478409025628ac03b813905ae2854519823d00de06d42f982910ace28bc1ef878910ea07e43c080591b411e0611e828f081204ac51585670be621d40fc87808f13061406885bb010a08fc3be816f1446059450c808101ce339c308867b04ca198451d81af1aba133451c412b80ee04dc11e812b00ee04ec09185f30ace1e2425b8cfb14e62a6452f8253157206cc03280df0e0e011458d80810c8e0ef41df860d15860cdc5604789847a04ac03b813b024601bc2cc859f0be60a44144856705ae1bb400d804b03fe1e063c482528ddb04ec2f8807b0c920ef42c18a711aba068c3e8412b809e1bb2091c077081204c409540778be2138c3c08123047a2b2440d80770dda20423c4cf470b05048e09181448f0308f420481b50b7216dc14782e705860afc3c08a15027e28a43c48a1d0f8a16ec115823f0efa288c0b781b711c228623e2c5f30ace33f41294781826a08f414785b705ce0b0c3c087c514cd1e0609a85b7051e08f417382bf058601bc11587e914f22904566818501be1c1c11f82451636191c3278abd154a0e3c33786d3036e08845418add01a21c4c3a3878115c51fa614785b705ce0b0c3e2c5670be216dc2dd84e308c601dc37687c50b0616761fc859c8ddb16e4698459d9dae14dc018838c847b10242cc859f0b6e0a3c2b3822b047a28842ce8ab3155a0b9c09a812f05ba29745378da5088a291c55a827f0b05167609d8aac847b10242ce823d024604ae0998a26824701b414784091456048c1b983db0b6e16ec1158a350fd2118c1c78a3301a213442038a270d9604ac3138a131b461f0c5088245143908f62ce8129025e297c2ce828f025204c43f4812f05122b242f885f304561f0c54c8cff047a05fc5248ab902da368c3f986290cce151c5e0459d84562564427859d0dda04ec5398da5026e04ec52f46ed827629222cec84f0dda2564147822b10ae26bc50b859d149a29d46d28a628b3b034422a86cb0c4e111c2ce49af826a29cc2238ac290af16642cf8a05148204d416c484f8dda256420485990b3e0a3c1158a2b142a28bc50882d91b4a284c09c8447146911561ef84548ddb256420485f10b32167c2f985b70b760a441478567045601c44d782e705ba213c50a8a111b4a284c3768139146a160c6ae84451471213e2cf8599051e16dc4ac89af05ce0b7409a813b109d0e1e00e8386909f08ac52085f10be605fc2db85bb09c6285c26889cd147e29640b6884f08ba215a4e6c0710522159c1158583003e35744e64a4194a629e46d28a66942f29445328da514ed27364e68da5088a29524e6c44514d126be20485f10b32167c148828f04560b645158a4914e6369452f804d026e01ec5648649158e134448b4959848a26bc4ac859f0b3216dc14782e705ba159c1488409048a082c0388085143a29b458d83bd154a160c2228d5d154d26be2cf8245081216642db828f139a256417382dd0416287454f813b04fe29ec552495984162a62470c8e119cd1d1e040874691c3191c431c66f0441102610b840890bb0f8426489e88efb014c089471d860a155c384c6cb0d860f3a204c289051e102406580c3150a33fc521440990ba1c742dc85bb05120a3c2048aa3159e33fc11e805d10c60dd2204c71d036a16ec11584090efa23845448a4b0e1205940b68c3914c1238611e88630b7216ec02e83748f030f6c0ce83728efb16ec5428a9d148a1c240b2816d14b6196602d811288131c742dc85bb048a2a7402b8409068a0dd2204c71d048a2a7402b823f152e02045428063036a16e42dd828915420f743c08075000a00e452d811302de059453e8ce508120dd40c18a9b06861df432c863b029e09942408aa90bfe2a9a3beca9f0d7e1df23c0c3dd0c36188c35b86d30e262ddc5538aa51c4a102454f877d8c62146429181ff15291c76144828f045600f43be871d048a2a8c1d480750c3e188c3668781060a2a823c0c245154606d43698713154e0fcc1ea847d09161e0453e48078a462a523c0c1830b7601d40fa861b0c42296c328866300a6044c0b284d5029e2a94073812d14d91c76115828f05121df401e81b50be217cc2dd871d14a229141d4823d10c601d431186d30e2629543c083fb060a293c1ec847d091629040bd818303ea30e451e47818d32295a38ec1b50456217401e87810e3a2a8a3c0c03d0b7601d4384861d02ca05b43138c391b3229923bec03d150a2a3467f83a914861c766cc89590c51167652c8da3147d10262dc85bb003634ca1b9c5b90be60a442b38d271a5202143c041b58b7216dc148828f003232bc204880701d203ac0da82e70212))) (q (ReplayFast.packedGroup 6 0x1c12384c44f16f11c1613082570042009c016800f017e08a45c18263171228444ac452f8a5e3d32130cb8104c22e0c12b802d0451155e1f18b8f0c62155c19c87088d7f06244e64287830a2df2005c2631705001e0c8806504b6001c35f861b0c3e1adc322811d001600443e88b970b3a2e341ef870510ae146414346bf84b600ee1da8074800f0644032825b0006001c002803b023a2dfc327867b1c1e1afc28c8705171a14dc5cb87d187c609ac67547c5971a147c5c6833707be0e3c3c4c37f0d761b34389448784b6121c22a8b8c890f0e3c24387131729121e1a5838f09a2115c51e83c90e8e0f8c5cb87f5194a08542438b7f14fe14cc0e284d88c63096c5c7861587ba10022c3c3f9001e09cc00f88e0896f032c03a43ef896e138a08bc00f04ae097c4708b84801f1e24572800f071e2e440538b8702762e4c3d583a5171502e61de8c94801f2e4400783ef171a0f74318400f801e2e240cf81a316f22e5405c8445172502e63c48586801f2e4412d80b90f122b9430a8b7d022e2e04033818104ce003c5bc81a1139a2e52007c1171702019c5c8825b0c2a06041338ceb0cce0acc0fb800f0c2118561f78b8d0176020c03f8b8f16f60d2c0cc819d16f22e542228385077a2e4a12dc0d116f902e628c83ef171a2e443c48ae516fa1f141dd83bd17162e4c268861507de2e342368b91022e2e04033818101722e3c19c84010d9a1b2435886f31602098412d8b7f170637f45c247c587de2e3405d838a8f13045c4274615810618521f7cb91022e2e04033818107de2de40cf819903422e245bd8b9516fa099c03f80d10f122b941ce89cc8f130fbc5bc813107de2de40d08b9508862e4a1f7cb9107be045c5c0818116fa03442278b95034606745c48b7b1bde099c15983ee8e7f0dcc572461588da2e3a25bc5f50b15089e3498b88822f045c5bc8373044d045e08b8615044d045e25b8b83010202e40fe80310036080c03280a7044e01ec5be838f0f8a14dc3c48117172e2e4c5c88b8904ca0f8c06884d11ae21cfa3e2c227171a2e1c09d8447172518563e280a703f2288c5c28215170e2dfc027863703d204ec2798b9309b20eec30a47c5814e02e470381ff04062dfc10a8b87170a04ec16f829517261f4430ac4471719089e57280b9042e2dfc5c38d5b05862de41138b7c887f12ac21f43ef80fe1842113cae5019602e41138b9707de085c5bf8d5b1c1e1f141568519171a0e8c2278b95033a2dec673864f19361afc3108075000e1c145c843ef858a2b92113cae5044e0b1610c8b84844f2b94065861516f606745ca83ef044e060405c80b3015a018c51e821716fe2e1c0df8d5b089e383c15682c5057a2e3429885ad01f2206c5c58d0f1c263ca430d47c5817214dc703461595ca18541138ae5135e039c03f8181017218d2113cae504ca097c5c18b85044e071a35cc2ad03f918c67398b8e822f14dc08b8ae50c2b06fc0e3c21716fd045e0df827b006200a400d807b022e2e343c483831afe05043f48d7d0f89045e0e38b83172e099404081f9037e09ec28c802d14662de408b844f03462e5208bcb7f16f2111c5c9844f172a06cc0148023017e0fcc5c88b8f022e161e2c38ae4822f0cfc034803b0c62185435c81170c1928ce0cf812694570fcc5ca4a2384de07fc50dc26f170e036416f8af51db90f3e19c83ce943309d45c1808104de2e1413e8b9700ca095c06983e30c761a842b94a17830a061c5bc82cb1711284605580a70152028c10b8ae511c21eba502c4c7036127361f08d1a935f0f8c5c84959970e33a45bf48e180d6036405f48758916058a431c18704ba1bca42bc08104c633aa427c2111701206e1a48dec9023034c1c886cd06091fce6c98b1e8e0f0e64323424b838e06fc1258b9107be01a41158b7d01a21fcc17882530bea05fc3838329170d1c1e0e38b83010206cc0168b890e0e098c0ad863310c62dea3f9c1c7037e092c01480d91a4609bc57a8eba8fd3071c0df824b170e1f4419482a68fa70f8c5cb47d1838e06fc12580d904de2bd42ce8d8d04a51f163d78b7e8f8703643d7c21517091e261de8781870a02ac03d474781a6101a383c18716f91bb61618b868d83399403d46bd87e61eba349c2bf170d19e61dd87aa8c8f2e4c2c3c13b170d132e24583d488130f7c5c84403819e2df2143ce15170500361ef80690736083c10a8b8717022dfc6748b7d1712061c1438deb066a003419f87d3171e133420142878812161c10a8b7f170e2df41078b8119d22e240c380d304be0a1c11583df00d21aec67580810995161e1078215170e2e045bf8ce916fa0c745c444cb96062e0a204c51f04be0f7c33c86c10ae5100e75e8b9486e704bc5c3423d8d2611220dbcdb90b0d06d60da8b67073a31d20dac391072e2dd2095c29d17b101de35e8bc8808b10240228a1b008a16dc147807705ce2a1a03bc06b008a16642cf812b027604bc5478a6b0fd2111c22282dd15162a4c0d1807682570114543407787ee0dca022c409036a16dc2dd8291051e01dc15682e714560114026812900f6044c09b8a73071e05945028185158e034426884d50cca1b4c22a840715860f747398ac4808b0a3c2db8077055a0b9c52f822b008a29246d1862b0cc605b42048a2b0be216e4563812b14e604c450284e3102213540c084ca8257) (q (ReplayFast.packedGroup 6 0x9c5c786cd067e207a005c0dd0a3202845c6800d172e007c035800b147a02a406c8b8517220f7c1cd80f9170214d410a8b7f170e013c6ad81bf057a00cc297881b066a0d445c5837f171e1aec40840f9815602a400f818e81bb007c07c8b8101ba02a4055818e81bb02845c680f91702148c0068b97003e2df4035800f07d22e1413980dd172202fc5c783df07360fec19f8789172903e60508b8d001a2e5c00f8b7d00d6003c13e844b1c2a163c7038a171706006c5bf87c3017e01ec1c7824b16fa00345cb8b9107f62e54266825b07b602040508b8d00d2101c4e686cf04b2198c5c281b106363b3a050c0f9001a2e5c05083f900f20e2a07cc00d172e161c5c2853707d102860068b970b0e2e141fc801f00d6003c05f827d07d1003600f806b0016003428c85210a3e2e045c68e1517062e4412d83e301f22dfc02781bf1c0e00cc0548335069602845c7838f0e3903e63e1800d0a32147c5c68b910a422e0470a8b83003e2df400780a1071e0eec1de8b8b172613442ab83f11a461eba050c07b1bd20e1a006c00d1721019e12f8cea801b191c00687ef00ce2e341cd825b07da01a400f8b7d08aa1b3436986bb06fe0cfc2218447171e2e545bc80a107e6045c31d400d80ce2e340068b8501b20e6c12d83ed0ad6007c5be800f0a7a348c07c815117160efc5c984550d9a1aec1bf833f088628ac5c7415180ce2e342b5853d01f2007c007800d170a0364691839b04b62df401d87c50d762e5436683f3060a2e3a07cc00d170a036450d86c080cf019c0558b911d0a2e1407c838319121eac5c585130f6a0e9c4c840f98ad6019c5c88b7d07ee2e5426689d51d36137a033c01f00d6002c0338b85041e08545c08b7f009e06fc0198343069e1362033c01f022e2df4035800f01b234a44708d23170609c45c0808103720dcc5c4806716f2061c1598b9103ee096c33387d081bb0fd413988e081432df4007818903062e5443a8b7a80770f7c1c886f6804f2df41ef83fb172a1c1c2668746800f2e1c15682c3057e2de40038b88801700bc0138b8d00762dec00583db07d60f940a88b94801709840508b79050e09b40508b7901f22e0410280dd1712064c5ca8065001618ec35081ef0bfe15cc5cb40dd81422de407c8b8100160374159818a840b02845bc800b01ba062e136861082a3062c5c740f983262e5407c8275170609f45cb8081001609bc5c2840301422de4032827b1712064431d86c702a21bcc32e80bd001e2df418e8191140a13120a8c03b16f6009c5c6847d09160f445c740f99722098401d8b7b01f203dc0508b79001603740168a3d044e2b945be818505d22e5c2978151040a0ab430842e9804e2e3401681fd144600345c2422781422de4130800b01ba00b4136863503222e24016822684db064c5ca803b16f600bc0418b8f04430fcc0c5c48b07b105460168081044100ee0a88b9700762e040508b79031601fc0138b8d001603741308b9107be113c3088b95056617fc5c44193804e2e34050870882a309840508b7900762e040138b8d07da062c005807f00ca18e437585290ae500ee016803b02a2100c3fe8b8482a300ec136802d02a2064a136c02708122e3201dc02d007609ec113c69303f9064e0508b7900fe062c06e800b0c2100ee5c48027171a10240508027029200ec13e826116f2062c03f8065001618e434f8227061233f45c1403b9eb218f429c85a701f5009e0c98b8101422de401d82b31712009c572826d055a003c5c382e91ad62e12174c027041a2b92136c271041a2e120c9c02715ca00ec156802d19f60b12013c1930a3200ec15680a116f200b45be8185004e09b45c4402785d2064c0108027001e0e0c03c80bf04e209ec5c283e9841e2e02174c02f00321e02165c0ab070909b61598b8103fa28645c84193805e0e345c8825b01422de403283db07ee2e540c9800b07e22e3c04186f30c3600bc222838917260ee41de8b8b1ed62b9201dc03b07ee2e540508b7907b6064c5c8825b01ba002c1f88b8f0106184201dc02f070a09b457282e917020b14016803b04de0b2a174c26d05a30844572426d84da193c369838f07760ef45be8b91172613443188487170a00ec2c387d284db02845bc828701422de406e811c807702845bc80dd007609cc137827104da2e5c5c08b89170614845e086690c9a366a01dc0a116f2002c06e8021004e003c05f88e101822e445728b7d030a04743088c9b0006188401d42cb935e2e5c29b81fe844f00b435c4151855a0802050c0a1044e2e1413781511701089e1b9818d84322b92050c0a11712089c5c0820f170a35a45c3415184221cfa050c0f116f6037401681510142192c16583fb07ea06345ca42cb844e2e04013818f801e083c1088b8511c22b920c6cb8f031e0ba411040a182a209840788b7b031a089c5c0806700fe03d4079800b147a02845c883df07ba2e345c7852d08d905460a8826184b62e42110c229170505465cb80f116f606341138b8100ce00b41148b8303720ba40a88221170e08ac0978ae5041236b45bf415180fe002c06e86710cde192c319815107da0fa423e8b8d194a2e3a113c6ed005a07f2005c26104ae00b40fe826100162e5c135822680171c141fc83fb171a2e54384802d04c2095c2bf8205147a03d416882cb17123dbc005457f8afe) (ReplayFast.packedGroup 6 0x1c4037806d00d635ec1948a291426288450a8a2f0322099c15980df07be1cdc308422d816a02cc052806b00420054011820d02b60c1c111c09504462b9c1168740860f02cc010815b0bee0294035801507d22bdc3ac42b782f60a3e036806b0042005469641e982f607a2124c17b00420054089806f00da01ac09e8213167a06f418d806d00d62c145878b2b030a037c1038b4d06522d8413382b31b361a6c18341e980da01ac01080150e6905ee3fb84ab042605ec2a081e902720a3c124806f00d61f1a147c1bd05e62ed40bf4249851e06f20f4c1bd05e607a43c485fa84270054011879d03c507a6037806b002a008c6d08a3515660824552417b837a12ac0f482f30fce01bc036806b002a008c0a2880b027a115c17c80fd0e5605ec2fd8da115322ac4513417b837a0bcc199855d0426092415b817b029211246e087908e571e0c3958802889331fc38c86911b821de422487ac842701bc03580150046078c40c420d80de01ac106821315fa081c57f42138412084c5f147598eba153c3ac479d837a0bc400a80231b4238e2106c06f00d62f7c57d820d17c11e2e1bb80988f131594778478196d21f8a3b9c4a71b911cfe037806b102d1cee2b487b68c9f0bd412644798bc632120dec1bd03d307a42ca82e30fed07a670d854b0fd906f623c81bd0c9e1f743b980b5014a01bc035801503d21f1c57a873b03b61f543938f0a8e7706f423c878b0c9e1f742e48773052e16d4740867d1c3638ac3eb84710fb61f3c2f184ed1d1107a60de878b0ee60a5c00a802303a207a47408e330cfa1f5c34485c703de0ad417c85cb1ca23bbc7624735822604fa23cc59500e201ac1738479078d193e32785958b2a1cd439d873f0b821504036806b027a03f43a5c779181a1eb239fc7cd00da01ac23781448e771f34255c47509551cd611c87f68b2b08e42ca87830e6a1f9c3e6847502051cd6206849f08ca28b438c86d716de10a22cac06d00d6308c11c87cd0206115c39a8595093e11d43f3473588ea1f9c395c1970f7112ae07f87cc88cf12ac23345518b3e28342a889b88b3f15342a389b4828701ac0a1427784ee167a393c56508e237520c6c46f031910c62dd80ef0862144a38bc4f7037e1442386c2990cfe33d438681d109ca3cc2384c1a30fc1104e42d841313e105ae209897a815f02bc0b543958bde160a057c0af02da059c5cd42cb86860eec16540b1872a02c2049c3dd080234040494707822210f226cc5ad083e1074019404f809e07a427984d88ae7211442688470ae51c161218cf08def0f8c20346ed8862323a28acc390cb21452363c3f507a51b060448e428d7324341bc89268d4305d40bf84a91e5d1a7e040825919d5199e2b486671e921e3a34ac5a50b5214ea349c2f510991a06121858a8ce317e4324445f88be104425a8d6c8cdf0a8469745278a4e301c39d466988ca2da2333c50f1b7e078428b464f8bae0b9a31ec63d1269193665386588a4f0bec29344fd8fd613f40ad4235835208d2325c5a905423b0a323c96f118a104c41b426384ce098c622463d882620c2154ce1f0551167e2d2859f0b563db231dc0f3146518d617584928223042c08880328c6304843d243a183060e820fac18303e9115606884548bc3158479e45cf87c63b7a29ac02d0a6916361f28d4e87db11bc1f6426d8b3609b22c3c0851a49152606185488a5f159c2974199894e36f20b1c19902c511fe2f3847e8aff01ac7b445738b6636d2119c5b30465156e2b38f3e8aaf16d467c45378b5e163229ac019193114be1788f268a53128c73f41938916064a289c05919910e86062889886e3015c1a28370836b066c6f9418f831e06d41d0839907262d920c7c18f0a260eb41d28b6a8a2731c41d98b62831f063c639426d8b4216a4136420384f6080a277c5670f6d13762e3879c89a70a4c6ed44b98aea3372243c4c11b09114e2e68e631bea2e9c13e8d5a884f10342e08465093e176465687190e2e1c7c36b86dd0de21d2c71a8453082a134c0238185020a03443208d4088130f2439983c68807105c25c43ed82220d9c21e43eb893a052c39343e98b7238da1ecc4ab09b9063e0c78c7683d73a440f543d18b6216cc4cd438b8392163a1c4c5e7053a1c321c3c04306b213bc048437382420b721a8ccb301f10d3e018853e866b06140d743098b520a8414f878f1c790bae0ad8161033a1232174cd8907090b462518e54858b109c2ec42c38e56181215ec4d519b61cd2143c55b0d2a0baa13ac0eb02b909b66c4838884c3010c06281691b06053a12dc1a305dd092e2da8c84844f089c409824b099a30d2125cc3704222cb2113c7f1042e082c59f84cd167908162e785e083ef159c791417985ea05e20e3c4ab09c506e62b3858a83270674769418f836a0ea45b640dd80de03720c6c365087a169c71e418b8c82041a0a8c6811d49045e2d485a105a9019e067806681f30bcc19740a1833605d2007c0d11b01002e02b8f2a800f002c572884f001e2e14003800b15ca335c0e3400781422e040058ae51722001c16240dd837e206a003c00b000e2b92050c00b05a1009e1c78c94801f002c0c6400d839207fa005c00f00d6007c0068b9701ba002c0138b8504e615dc05f40279722002c06e851901422e340068b97003e01ac00783df07360fa413e80bf07ea))))) (q (q (q (ReplayFast.packedGroup 6 0x24e22dec5910b7e0bb449b4315862a15f461d45958b52168479083c8864b0c942fd45878bc61c042b0830088830d9422043ed8b0e152c1f645878a9627522b1c1ff0b1e3a7a29dc57f02860f0a147c36508de0a3a298c45d08c213ea294c31f0c8d045e27b81ff022d13ee2a589ea85af007c16b812103ad13e66ac851089b31cc412843ef8aca16a41f7428f9eaa007c28785a709ee0a3a16bc5a905ad12e62a9854b1325070e2d481c28933159438b858f1b66078a1f7c4f705ba163c707858485af168416b41c38386144216bc2d907de0b5a21dc4f7022109be137860e87df1c5c78f43ed893e270a1c0c6a907dd0df62a5849886cf152c4c241e7806200740f3405f80be0b1e2a782c686a3069c1f981f8858f152c4ed42498a9e3a4a0fdc54b1405055617984a902aa07ea109c54f0aa60d4202fc4b900bd07ee3cb85bc83f3105c25381e98c6a03ac249416b8526162a086c5bb082e16b202fc10d06f60bbc3f28575003e068c23785d502d6162402f8edd0a7217d421d416b803e11bc0b585890b76175423f853b11c2169c27d84f907920fb412484d882d7175400f81fb04e214ec1be843a80bf07e40fd8381070614c408880ff0b0e23840b581e506ce017a0bfc01f01fe06e20b5c5bb00da07a2086c575003e0dec0bf81fb0fca0bbc0d182c705f217546c68589072a0a0476e855d0bea159c57a86491d9e035c2b184c502d617d43c6810d17d616b20bfc5750fca0bbc0d182f906f611fc2ea801f0a7636342c4828104e201c476e80d70aba17d43248563098a04340b5c8490a6e1aa4343831f0a5205ac0ed8cf50c79043627c817f0a6a0434109416b8a5205ac41c45779a3a0b52209c41311b9158e2eb8ca30a9e39d22a0c31500e114f62f7858a8a53153c463451386863aaa21dc4fb08751366088813e8877169c27c8111087512ae29e853b07ee3d9a1bdc55306f5126e0228cde87df0c7c14083ee88ff15dc1c1853c83d7105c0f54465834601c2226c79907f63372224c2a11eb510de1878cf683d716ec0f5442998fa0c7a186c30d00e10aa62068101055210a2218c9ef11da14a442c437d8bea1612030c37d1cbe0182037c2fb00dd109e26282c288330c3c15343d18b763de21e2c5d30f320b7c24384c301661dc21bec99706f7153c4c843518a9626c2199c21f18290c265f583090c090c4618787d903210c260cc8f2e860f0b0c050860485e312fc1978293016605ec774409b81ae026a00ac01508610b9600a86c0856f005426c428f802a1c1a143c0150a25044600a811084cf00543334249802a18c2116c0150c9506d600a81b4844700541844213802a2d52106c01506a1002e00a800a840f005440d41b7802a06da0f4c0151e2d075e00a8dbe837b005437a4191802a0c420bdc0151b71056e00a8f0e828700543c74103802a37ca07fc0151a4d02fe00a8d5c8167005465940a5802a324a038c015017d00ce00a803280db005420c406b8ace3b72030c98b132201ac24b817b00c224ea035c06b127602cc0368991014a01c40bd806187a20182052c5cb090e16dc25d86050fca02940cd815b083e13f2052c4bb089a3bcc248406d80d602cc2e5848712760f442548dd700da266c05284a91bae22242b1802112c603fc7a585ed0cee267c0eb82850bc101b6059806b0952375c2e5848700da0296172880b014a0c3c0be40a5802a0bcc172880b06263b92036c0b300d612a449d83d101fe029407f898f0952375c0368887093e00843858cb511963a0c6f0890a816f11646e740a59bae00844b389a9111a127c4d985610bda19dc14280a50bc102ce4c580b3016e040c0a1817b8abe26520a1c0b31276232c14c80210e9220ea081c9b5107e371205bc4a3107502ce081899102863d2c23180b3016d050e0358103132212a42b382f50bf60db4231847b01662b42081c06b01ff12ec3cf40b7910e158c010840d1b9d02ce7a58021004a3b642818bd6814b075446940718946127c41e406f843e0a1a036c5630abe2242035c3d1131a24ec4c58991132a157c24d806180421c2c65a8af9119500964d08eeb1369008e2388cba8043179c49d4015837a00541728594802b1f3425580150042129c407849700da06f416f84a900461e843c1880301fe1d72011c7df0eea39f43a84021895601b40de82df002a1f9c18d802300421e0c3bc876d0ef6119463f87190e3e1b5c37886690dd212d41be8167084d008e038806b08de02942ed40218fee12ac00a85f11cd601b40de82df00de01840128021004612cc2a086050842170417c82a30bb216b438c84e501661794081829908fd02ce3ca87fb0f6210341c4406f837a12ac0368061016e02cc037806b098a18141948b4e82071eb43c3840d06f501b600a84ab00da1fda07fc40d02022e7a036c0ff020611bc2e085d90e321b5c036806b051e04f425480fd0f021d2a07fc07100d6115c2a08143014b10dc1e24015802a11bc07f4015802a06f403782b704260294195875a814b0adc0de84ab0426018400a806f0eb6084410b8329152a029205acc1b188613346204015842612ac0f4817b037a0adc16f813900c21cfc12480d1002a17bc2fb822d065202966ca8602802b01bc0358191041a00542fd8a1d144a081c5104015837a02d405980a500d6008400a802305e23dd41114191837a) (q (ReplayFast.packedGroup 6 0x3b8c389455b810e022c24843e985ea0fa2086c36306d638740ad831903ae0432049c0c90125155e07f8dda86f70dec6e58ddd068a07e2184c5a306110e760108a3715ae0e7456f41258ba604922a8c2db078601822a7c079081114e62ba85388a830c5c2a04125862e049416e454b849e0b6a2a1c49f11290b1e5ec8c03058d14e62e887e10c0614e40d18556893b213424e89d08a6b17242e2892e8a63049c26184948a53116449143579bc627da012c357004914262d88508873f0e7c50745218bfa066227dc2fb10fd13662f385e312bd07b664081ed0c05057e0af819b08cf067430243fd869232a21dbce010b050ebe7888c66873f256c10f88a8856f0074018808b056e0f52058c39f016231d41cd8c7286af0ebc4f9835713bd0ebe1ab89c6872f123c24a85f51cf50e063978c0a815f02bc574420984120edc1d583b116c9001e1fe8ae9072e1bbc003838102d22f321c0cbdb072e2f72104c467074e0ebc5ba40af815e08241c0447f88fe2cd225cc4b90a42148c63644b998a2147c62d447f98a20e7462a446798ea0ed45b3446199f637c4197418f86da063a0d8c0cb036111066a88e011d0d0fa625483e88613106c1844431882e0fb41a284928857271424f89d684a70224042825288532c6c59a44138ace2eb207ac5eb01e90fb620b8f1d034d0fae0f788c883e7030c0f9437d8b6a3dca1b3c54b0b3d084e109855081a7034c37b43518336057a1a3c3470dd90c66017853485930b2431d42d78bce0faa163c5e30e210a3e1ee871c83e7010c0f940cf819e218a007c189001d07ee2f3877683f307e41e980bb1bbe0d420bfc5e70bc623f20aac0a702a903d642380f5093a26f207ac5e90ae5017e07a82d700be159c14781fa82a70d9475c411f8b561694614869480bf03d42b38ebb00be0b5c07a801f03f6099c0fb856702fe162c684811f02a60bd41588f491e62156c0b9819e83f70c64163419f8b4e16a42d080fb0342067c302411f99fe3c1a02fc0f500be029c055817e80bf03d42b38ebb01ea0b5c0db81fb03220df416b80f5003e099c01783d307060d9c07a8567003e0b5c133811f0b16017c07a85671dba170429885d90e421aa438f86f10e321b5c2eb82e70502090c75c8f310b420fb417c852887db0d544e4853105ae18142598e5701fa10ac27d896f1ebe21120c8c01f03220a9a0fdc0f5036e0b5c0fd837d897e367a0fdc0f50ace3b740fd4367803e099c158802f07a60e0c25841b78ace007c07f81b683f7152c0fd854f08610bc679d84c4854b13b45e342498986066207ac0f506320b5c1248441058d092616b80f508ce0a9418c81fb08c20922152c565051d092618c80f504920b5c237842906ce170c2c985e305e20a9446e4367849211fa178c5e50bc627e42a189fc81eb0b5c07a83670aca0bc475d83190c1e11d420442f185ae0bc407ac31900be0df4298854b01e90e0e20f84c302b212521c0c6e10eae1b9c600437d86ce0e042ca84a9092e0c642e085310a96273c1be4381863214c42a588490b820e0a1bec5bf1d310d9e16b83670e9a0c641be83190b820e0444e83ed1d310e062f385e30d1e12621b3c41309720c6416b82f106ce22742d7847509b20e042de460f803e162c6848cdf11c10e062f382fb070217b2178c01f0c9219c42fa8d9f0b0617fc1784413863222740fd860f06fa104c214460f8a9e21422dfc3010ac227822dec54f0a96255a2bbc9c113a512e62eb857686cf153c1b34429913a12e21bec54f0bae0df21c1c42913c107ee2a781fa86330b5c02f8383063116562b285b91961161e46c88da8aa7245c24f8914863315d41778709063209c42c4447f913a154a1c1c01f0ba23b742ba82ef062617bc2c480b3070611fc1a987b28aef153c65184a31095155e1c184c48aa73a642e184b88827170c2a78e990bc6104a26cc05f0a9e246225cc05f0a9e1a742ab88b48933179c2f1895c81eb278448d889b12e603d44a644298b5e17642c3871885af152c2a982d713250fbe26c824c86f707e46e54373910e15844ca42db85b6287a176c73d16b60e8c63442d786420dea07ac21f0e89017e07a805f0aca0a3c25c42c585ea0fa2111ca7f192218020a1cdad19a6078c21081c48243174c16f82d4822f13cc6fa83430a7d03d602f85650b0615ec18a801f0642174c2dc812103a2045c1aa850b00ba12e411183610b5a050c07a82f9062e162c0bf828111c236b4204842108ae3d841f682d7117e219c16242d7885216f42ab40f58b72174c285801f044616b42b285830af60c5419082d701ea03742bb8f2108110b5e70382dc8287007c11185650b0615ec19084990b21045e090805f0aca160c2bd8315003e0c842e985b91c7a16a476884b9022e0c5c2c588e10785045e2b28e3d09ee158c08b83ef025e1652090c05f0ba6007c19083151e62159427b85631d7212e40a18ebb06e6160c2ff858b062e01c406c817f05f20da46cf805f0aca3aec00f83210812115c2c582810b5213dc2b185910b4e0fb416b8139024203ec0a482ec8b230c542e984d3061e1e64038853783420b721b9c5a906e512e602f832109710b162d787290e023a6436c87190b7e0b1447242ed8a6e16f418f86a50d4e1a4438d85d90b2216fc176894c8b7b25d418045378a6e1aa434b831f0b7a3a642edc5e70bc6) (ReplayFast.packedGroup 6 0x311c62a83df00c6033c30d808c815701cc0318c1f00020e6c62a80c1014e0b240798127189a0a7c0558be5028e00e4712807518a2186c1ef823701ae002c6238c530106033a055c001014e03cc093829f0592313460f839b18aa028c02d812d17e2056c62b8c5301060f7405581650cb20d7c1b180608157061c62a84d501561984623842b01ae2ef2117c47d04b1072e00085a50b5602a4556822b045e072a12ccb1f18a5072e2cb8c44811b2cd41cd8549011902ae03180cf039502360558bbc8003036c60f8259166a00dc0468c5700020e6c62a84d1096e187431186270da60e6c62a80c1014e2c34048840117ca0f741d3426185c22f9212cc08d18ae00041cd8c550182029c06a8bbd183e134412c8c4f04c205940b6816917ca304417082750597314c23e83dd0b5e2c7a130c0d5177a315412c8c4f011a315c60f84d1073603047248d450c5d096612c82cb18a1096662a8c1f01aa2ef40468c5708aa1b2c3138b0d17ca0906223812917ed07060b4847d018f09d4608408d80023154060808d18a201a41ef81c1177a09040638c4f04b2313430786cd0d7600ec2ff84b884b3307c06c8c4700fa0e6c62a80c104ba061c30540c78482036462381c1177a31540468c5107be0e6c0608259186223bc063425984820efc06c839b00c214342c5424183822ef40468c51166a31541ef839b018237dc2a44237977a2cd401b8c5507be0e6c060842b0c521b143668401098e327c23e80c1014e2c34048858d093d083617c831d019e0cc43df41c181aa2cd406b8219188d023604680db977a0354055c0d71df102360008e2507363154060808d188e036460f8b3501561a6462d80db08da04661828c5281b7313c62a8001073603040538aad0a5a14cc35e8c5307ba10042638c9f047217fc23e848900be0b546088b47123a098408c8bf6815710ac366408d8002023455680ab050207041de80da8383354417485330b11000662a8c590002024e2668c1e800331640008c51041a2ef460f807d00d231541cd84a3048231541f08237166a03646238259188a024c3658627018e30c40e0827888570e6c215424198b6090462380d9166a307c1cd8c550e261b34215c61f0a91090603e806918aa0e6c12f84a3183d08360008c5118b2083462c8c530106307c06b8c4700d231541cd82410c9e3112120c0d701aa02a45a482411b5d083662a83e1073603042038c1f01aa2cd462a839b0182000c06b8c470156097c12c8c5b188a0f4c018827880033164000820d18a60d2c2408bbd01ae10aa240cc5900020834629834b046e2cd406c842b988e097c3638c5a846f31541f0839b018235cc1cd8548841b31541f0839b01261b34365861f0d86189c11b8c4701ae03641068bbc846f315412e8c4d046e2ef42158c4f04320b2c59a442b963e392423e848102ca0d44608423781aa3bda049c39b18aa0304200400198aa31641f08001177a035406b8c4701262cd460f8c5507360304001c0630d9a1b2430f800f000601d2049c39b0e8e3152000cc1f00fa315462c83e1073602a42a1800f00c6000459a80d9188e154c6298093045608dc117842b1861154e0318b3500f232522a1c39b18aa0304695439b98aa02ac1c7839b18ae0e941cc8c4f1a1a314224fcbe5074f0b84629439b98aa02ac1cd83a71b56313a1cdcc550736314224bc13117ed10ae6d78c4485c305940b48c1101d63762106c5491669072e3648b7682ab150c0aa868f0856127c2f0858682ab017c2c38497109216542bb89c91092150c115801f1e720b840aa8553052e127c0e582f9041a32fa0e5c42b0a86077410f81ca8a87150c02f8f388d1f3cdc4b8449f9296127c4a445438a86212424b8dd68bdb116c71d459f80be262449882fb12bd103e20781010b3d0ad614b82b4843b16d42f385ed0d2e07ec0e8824b1a8e0a0410e84588cef12bc158464f84b2128a2e6c0cb19c1063e0c7806087030e0410445b1905e0404491453f807227a207dc5a70b5203ea22cc5670c9d09f62d88458810302046b141db84fa1ad40ed886a84fb1ad445440bd89e6173429f8d5b017a09f41c28e628ce3158437e45e1850a0de2037c56100dd0de60ea81778bc205dc78a420f86f2083a0efc1e103be00ca16ec5a10b520b747a946698aca160c3fa83f51d6638f2107c6690432083c59c4669969608446244667815e20bc41088271086217c0ea837903de30ca325c5651cd20f4c75e83f50c0d191e06884068c7b01a404183e519d518ee02e80571e7d18d64ff81ef124918c668b85828c230f7438a460f8722048a2fac03d00ea1ffc0658c248bd73afc0e245e99b12088a2ecc3b507362d7a2eacd511c02180221dce570a1d0bf62e286de80db169c42a806c854b237c4a789e3113e279414c82a4831b15947bb818d1eaa10ea08bc5d517de3a3408b805d05f9175e2d985b51199170e1368cd50a1d17060ff8ebf001911662d985b511c50aa622c82a8886320f4468894108622662226c44d098a1e6222fc29908bd16fe20685c50465150e2a188968b7b0fdc1fc86068b5f1aac695443185320aa21f6c4a708610a8625383ec824b0a84092459f8b6a1cb222fc5e508bd128e06886be851f0ce4147420d8af60832090c30f02410aa625182a8845b0a7c11642618306098216ec26f05b9164e12f8d3c8ae7))) (q (ReplayFast.packedGroup 6 0x1384073805b87763532021c043018a307a021c0050086315c02d8bf7026e05942638b35183e0cd40d3866080b7016c021c0c117ee010c06d814d9822001426383ad0a921884331809d8742307a021c0c117ee059404e8c510726010c03e80da813b307c043804302ca001426380010122189431586ab0cc606bc04e8189030e316462683f717aa06d405f8c530eca0f3a060c0050086059426380910c56198c19a8c1e80fb15240618d4880b704b462b400f966a152477c881919da2ef2002cc55000a003c0608c56800b01f4627800f18ae016c00283bb01cf04a4628809f888e2fda002cc55183e03440738c59001e016c1c78b35000a027c5de8549024e051431181a10da60b8430a8c52800b2cd462a8c1f001e016c1c78165024e2ef40028144824f03442a4861d0c4e37ea002c165166a039c62c800f18ae315402d838f02de30440c184d50cc2197c30f8653096e00140a7847d193a0f1a073c00f18ae315402d80e702ca049c5fb8129166a307c1c7857303a5049e007844518ad039e60f800f00fa313c02d80e717ee05141dd87a281cf31540078c570992016c1c78129018f2cd4001c7130312034436686cf0006187c33185490c2e06c45de8283186233b4623407d801e315c62a807d18b213241f0844517ee04a459a808d8ffe188c369871480fb307c1aa800f00b601f45fb8129079101f662a800f18ae1344068805b071e01f40468c1101d6067472382cb02b9023603e808d18aa003c62b84d107422ef404fc0011ac1023662a805b001e315c26880d1071e3514332407d830a31540078c5700fa059426a86610cbe19ec3298627088e39246288bbd07ee05bc60880e719ce05342ee8c8b08fa13140d18c4d10160bec4bc400f98aa016c1c78457026e04b460f8b3517ee023462883b9189e1ffc30d86ab018e316404f8c11001e3be2063c7ff0c461b4c26683e10e29027e1fb8193033a1fcc629400f8ffe1874357861b0c8a007c01e8c51030a018c0688001155a2aac557807f01ce339c2e4809f001e1bcc62c83e307ba316c62980bf18ca0d2c62682af018e18340d9803300b22c0461840c786760cf4392409f8ffe186c3228ce70c461b4c01e800104ae027c0638c4d0c8e133462c83f708c9031e00082ff04c615640b28169177a08fc751408d983e04b45fb8185026e2cd40318c5501a2016c1c783df089e316400f80c7182201fc08c862919d6019c623808d1ade2ef2033c00100ce097462d80bf1899023609b808c82332cd430f8118818f2cd402d838f0326067462980c70c3e15245de8ef9103205bc67640c7803e0004366863d04ae01c41fd80c6824735845de41198a922ef477c808d9abe206202dcc1f024e04dc59a805b189e31540468c4f18aa1ffc31186d30196048c6288c950231069e30f8d0e824f315c03e8c8b08c5016e02d8c51024e315c0d3844318b1069e093807d18ae118c02d8c51048208141d7412780fa08e423d405b80fa016c68240f7888a352c62c40db82522cd206ac455183d01f603e8c8b00fa315c62a8c1f09a2017c4ec40c78d32316a060c4d1183d02ae64a8c52811b0ea409b8b3480fb11bc21a8c4f18aa108c03e8c51026e325459a8c53075200f43ff8339102901f621a8c4f18aa108c1c88337026e2cd401e88150ffd010606488ef0121000606d804118b2307c0c48c55099a0f841cd80c108021b3c33181af00fa2f9460f8001014e05940b480c680fb31540208c59183e13341f0839b018200fc0b68ee10121000603e808d182200045de808f82d2307a000c041000202340d38c1100fa059460f816717ca03b43be408d80fa059400080a70fd501f660f804118b2062462a84cd018206bc0208c5918aa0e6c2b9404180020e6c62a80c1183e056c0208c4f00fa2cd42fa803d0c36187431086510c4e198c0468c11011e39240d681af177a131c06b8c9f188e11f418e814f189a039c055408f811e036a046c041189e0e6c03e8b350bea186c355808d0002315405380f702ba391c117408f8082313c1cd807d166a17d430d86ab011a307c0008c55014e05a40938c1118a603dc0ae847d163d01f60468041183e000405380d5177a01f40b4816d18222f9407b815d009a044c09b8ddc811b05940208c4f18aa023459a8d7901b502360b2807d8082313c60f839b18aa030406c80d5188e2ef472481cb0c5a18bc30986d30b9e316c2ff8c4d063a34ea020c001183e056c1cd8c550182023459a80d901aa01446238bbd00fa010462b8e25077e314403483df039a04dc5f2803f0396023c312820d0de6313412f85ff18b507360b2816902da30445f284351c9d01060468b3501aa2ef40008c1f014e01040b281690fd63042020c08d166a000460f815b18aa135433286d3039a01041a1845518a1073662a8c1f0002056c26a865f0c4e023459a80d5177a0304048415b830e061462680ab85922fda020c0d5177a00042d285ab01462ab4020803f18622f94076857e811b01cc055808d0289049e0b68260811b307c0558bf7030a01cc031800118aa03047128c5107be08dc06b8c47011a187c34f8c45039a049c041807f18a6304407b800a824f00040398c1f1c4a314411b80d7188e018c0558bf7030a31541ef80c1011a187c34f8c45024e09dc626408d80e60232093c073183e3894628823701ae) (q (ReplayFast.packedGroup 6 0x4e0018c530016314419f8011189e004c3658c5501a20c12009c00f17ca011c357835b09fe0182008c01308ea0042009c38f0006314c0058c51067e0f940348083001e2f9400083bf18aa2cd4068803900ea007c08c861b0caa1adc322837f097202fc6268187019e215c62282e5033a06846088bf701c2059c33a85590c320472008c00b189e000c6298c5501a20e3c62880111822067430786cd0d961aec361803b163e12e423e8ec88023000c6298c5501a2003c5f28aab155e183c0b3818301c20344023833f00d2020c36686cb0d9e1aec32086b10026194c331803b020a0d6c14d84eb029e10442e28503035e133c641400b8006314c7128c4f18aa0344005838f077a2cd43ff86230da60c12005c00f1c4a0fdc1c2834d001610fc01b400b9aa21d4c1fb8385069a0074000800f1c4a11ec3b98767098a025c0ce8bbd00ee0042001c00f17ca307c001808d1779000e60f800b189e3154068800307e20fcc6288c5900a60e440c484cd035e059412780c68007000c62a8c1f004e003c5f2803f005e31446528c9517aa11f41de8c1103ea2cd2017c003004e003c03e8b35049e1d8c03f84db005e05e203fc07d166a1d8c1278003001e064c0bc84a907a901f662a83df0016313c19b8069007e000c2598c1f01a2003c5f2804707962aac55787ff1c62186c32885c500fa131c2678193182201fc070818302ce18fc0a786750c12120c208829909e21c3a03ecc550016313c3ff86210cc60f7c0348003183e0344045800f17ca0004024807104ae01f42658c1080fb01fc0c181670b99000e60f8c5501a2002c6278c590312133402981af02ca093c59a83a90005014e0058c4f004e198430f87ff166a014c05c8c5080a7002c62786610c3e1ffc59a804f18b100fe0058c4f071e0e4464a8c508017003c5f2800b01262ef2005c345004e015c01f800b08de0dd2005c0011b2e3d240058eb300ae000404b83f302ae0f5a01fc0570002025c6cb834506de1cec1b84027801e02745de807d0096014c0138c4f077600fa013c027013a2ef403e804b0002025a029c05318b2315c2218c5080fb014c03e8c5880a7014c00e8ebc80a71144627809d177a000404b802782ca307c0078be518ae009c60880e103060af462a402798ae009c62c848b01222fdc2238052813f1b3422a4091804e024462c402798aa315c264809f183e062406881af0cca1b4c0138712813f02745de807d02ca093a017c48b033a08840178cc2813b003c5f28093811a307a048c48b02c5023e0078be5011b05b4008407d98ae003c5f28b350072217462a404180ba0f1c1b7403f868a1d8465240278732009c628401198aa03240078be5007e01f462b8041189e0e942128e49070e18a4008818a808301f462b8c55001e2f9401f808d18a60f741d88040811b02340138c55183e049c59a83bb1929023603e8c5718aa003c5f2803f18a20e641ef804080fb01f462a80c9001e2f9401f808d18a20ef464a8c5307ba0244312862f0d561b4c202808f1c4a024a047c4c7077a32546298c55189e2c7c23e808f0127024c62c408f9aa20fdc12d84c4811b31540078be5007e0f7c0468c4f07220102046c07d00020efc3d54053994a3142027c443089e125c62b404d9bb632247984037800200dc33c80370686131c62a800f17ca2cd401c80cd009a0e141ed83b51ae9013662a8b35019a003c5f28039098e00041c783b900ea1884311801f0cc61b4c026840707b60f8c39980710af2316a026c4c709c201260078be5034206745fb8c1f1822059c19a4037806e313c2638c55183e012459a804318a611d464a4049877a325424b8c5518a60f7406884c7001e2f940c281f1177a093c0b285710669010e3ff8d190c2100de6278c57001e2f942128c8b005b017c4e3400f800a010c029800f17ee03a462a81c702522cd4046809c801f010c00284c7000201340758c11013e00b400786210cc6358460f83a1177900b6026809f000a014c01b802f005a023c6288c4f18ae2ab460f8c5509c203446328c9118b61464027869918621b3402485050d621bec1ae845d0aa9027e01b8c4f00a60eac62b404d822a010c002809f166a01342808112813f014c0398144813b1df45de403d807a12da047c05318ae00dc6278393008600046b08bbd011e314c04e8bf702522cd40f985490c36110c3558c590b1a307c0d081c0813b014c2238c56811f00040218d61177a014c62b809f00a6315c01b8c4f008604a459a844318b206ec0a6403798aa00dc628805318ae010c0008399011e1b3430f8d61177a15241208b34811f00dc628805301aa315a01bc05318ae0d0c01b8b35077604a407b8bf6806f315406d8bbd006e02360298c570766152431186d30c42198c0618043000a131c20083e107ba31646298e47013a304201bc0430002048c0758c11068602341dd8b3518aa023c01b408d81d22fdc02980f718ad014e060808d00a6344c627405398aa02340608137166a014c1ee80aa81b700040218d60818304dc59a8c5118aa11fc1ef8053189e03340218005098e00046d48bbd1ae61522046c4750009014e00284c70119010e556800500862ef400080530f15010e00281650086313c0608b35183e315409384ad09c61e7c712847e80fb2cd462a8037806e0ed403e40c1800a010c627813718ae) (ReplayFast.packedGroup 6 0x19407e846b0aca016c78581d108ee115c78d8eed0076394c4e3403b80ca11dc46f400780ca11ac2b2805b003216e42d48d8709e609b427b84f509ca371c23b8063003e00cc337805f1d6a14d401d800711ad00ee00389a1134e210c2078912800f152c003884c803300ec00c80570aca145c02c805500ba058401f860509e6159402d826d00c6162c19482db00ee20ea01dc06300ca11dc02b85650a2e0784279805d03a2016c136846b007e03d44e7858b05020b6c1b989610c0a0be43bf803a80bb00fc3cf4057807e1e7c032847709e6017402f805709ea016c2358f63003209b427b80630aca01f403a816100d101d602f84f309ee159403a407d80ca11dc279805d00be015c27a805b08d63d8c27b80630aca01f403ac13d1cce01d203ec05d00be015c27a805b00ca11ac7b1801909e615946e3847700c600fc2dc813309be162c173826f05ba2134057819b0ed101d62b180af109901a629782df0ac6199a033cf2d0a21019601f84e080c7016c01f85650b72018c2888eb90b52168402883d91b0d018e02d85651912162a02dc03f1b3d011e1058aec807f011c01f8565097a12fc07f858a808f3b9c023805f12ee237c4f2889f0bc2253a023c03f0aca016c2c5403f9d1e02b402380a3007d011e05180170aca16e4715823909b611a423985fb1d1e162c785832b008d016e25e84bf0165014e48f88e51d4a2282027c5b11171012e4a389bb1126235c024c4ed0ce1011e1218d6680870bdc158403f82f600f602f87f88077210c4a388d70e06269a01ccdad1e6100de0ed8a98805f0b3400640278b6616d4459401d8a9a2412009c5d918de0e8c5b0401183de0002007c5b502a1002e4c18a0b114e25542f088ea80131f1c1c5800904320854597400996a2085c61f4003815a067407d80328003307c0478bbd0002000c03184288007002462a84cd01a2000c62983e70312020c69e808f177a002c62780010012315426680d10006314c1f38189003a2fdc013800f0a26316c12f8265188e31143aa81651461003e62a8c51001e11fc1cc8010801f187c62a80d1001e2f940098e4b1669009e0048c55099a03440018c530d9a323200ec01d188e002c6278001011e2ef40048c55099a03440018c5307ce062420286d10d9e1bac3318445089e06bc62b8c5102ca36ac66a875507f2146462d87650ad900760058c4f0002002462a84cd01a2000c62983e70312020c2c98c5b089e144c628400b8002023c5de800918aa13340018c53008610a2000c00918aa1334068800318a60f9c0078be5071e00746288001189e011c19c804308022cd436683bd0d6206ac62b4001803a31441c7808f177a002462a84cd0312003c5f2800107762cd4013800a803b00240178c4f003a110c62b402f8006314c0048c55099a010c0098b34803b0e3c0478bbd0012315426680d1031200041df81190cc2009c0d74013809e0022008c13118ad002e01c84b719e6363a004c00318a600241ee8c548013002c62c8011003a316c0098c4d030e002c62b8c590006314c041800f17ca00040048b350072032c25b80370c42098c33182e50092134462a4009803a316c0098c4d001631640078001005e002401e826305ca06840a040098016315c62c800f17ca0194004806917ee314402d8c4f084a00ea01ecc59003a316c1fd8013189a061c0058c570006314c041800f17ca000431c8613011e2ef4042804b007a05940b38095182208ac0ce807104e634fc623403d830e000c62980830de6197426a8c54803b00740478bbc806f018c01b401d8016316400e80118022315200ec013189a09ac0c3800318a6020c0078be5003a2cd40318039019600de66c84b6803b00746278013189a09ac0058c5718b2016c628806918aa061c0018c530106000406884d119c2009e0b28da8803b004c626826b030e002c62b800318a6020c0078be5084a007459a802700ca00245fb83ff177a00dc01dc00318a60ce40078be5008e0d6435686b30d56190c1e6810708fa05940b38e671821009e0018c530106002c62b8013189a061c135801d166a003c5f28027006e2ef406288050c6500de1c78b1a804f002c62b8013189a009c017c0d118a9009e0018c530106061c1358339001e2f94212804719d61ac41ac401d80c60eb40658cd90079004e0058c57001e2f9462a84d1002614fc59a40138016315c62a800118b2023c5de8085017e316c00880d109a2004c628800318a60cfc6f586bb013d004e0008085017e316c0d1800318a60fdc01380710206095c1388c45188e034c368828f0dd6313c2b783430776355a008cc57071e0e941cc8c4f1a9a3142005cc5900160044009808f003a11fa013c003000209fc0d181030ec9007658d8bbc8027003c5f28c59003a2cd401c80cb00ea186c32886450c3e004c0018c53001631441f280690106023c5de8057005e2fdc06f8185023a1bcc013819d0346304462683030ce900be62c8013011e2ef402b8085001631440018c5307ca0cfc0078be5003a2cd401c80cb00ea186c35b837f0b8a187c0348457010600045568aab155e0684013818302b6061c6088c4d01e2379c05f82cf18b60d2429280330366182407180e50dc61052013c0850006314c1f2806901060004379825700ce01c462383fb18b602047018c44803b004c00880010f55)))) (q (q (ReplayFast.packedGroup 6 0x337c1608e268193012c01140a58b720342025c5d10076017c2d08f77000e15947aa85110c62012c047c5d10b96278c2e982e7194212e400085fd00af032c064404b8b423ddc2e885651eaa18c428880670b9600ec2e9805f13c638743b78083006606fc17389dd0a4212e201dc0a506ca00ec2d0804d0aca00ec2e880a506ca33542e585b900be160c2b5804b011e0bb42198d7b0b1500ee052803b0aca0f441b1800700ae03f4253876f0542121c07d82eb02b202cc2c540fd8aca001c02b80fd062605ac0bd858281fb0294003805700760d8c1b585b90c0618142bd84c503423a9c79884f703ae042c00140579c3a015a01dc3650aca001c2dc85a70b5600ec20d842f068e10b4288805701ba04840268147027e0c94295860481f7159473c83270c9502962b283d1014a129c20b877303d235540fc405980b23a9a052c007014a15ec02b80fb062602cc6ed40fb800e015c0c6800717de159407d8605193e029402b856b0b72380407e8eb91b5a334c28782db0b4e0a1c21e847100be012a07ec5650c6e145a07dc5650b42143a052ce3d0b421804301831319ba05f40038565193e029207cc821104e20d41bc886081ef329c75b82a281eb279444f821f129d03c62fb85111d1a13dc2b140e99df61f1a073c8e5117a21a42d9812a803300641c780e701d203ae2e585b705de1d4c13880e10f520afc72f8ebf03f903a62a2801881cf006404e854480df0a7403740e584b61f92071c19b033a3942070c5cb0fca15d425540d59eda3afc114401980be00640308ecb13a102de02f801900c23b2c4fd8edd013f151c4f140198032263406a809f000e03842d085cb1c7a3ddc78d89f71d6a3ac474e8355016e279a070ccc513a103567658808813f001c04f856501aa1f0476589e305ce004449240df9e9215940e782790512161206acf490aca3aec2b180648033037c06a800700ae159475d84d30622006407c82811d4223a44528a0106f2254a00cc18d01c2001c04f801909ca331447489e310a6254c4f38f1b0b8a04041be86d506ad00662b285b900323cc2070c0070b42174c2e58f311eee23a44fb8853124a07444f382970551037e46783211d1e268c2b581f7134a222c024893e81b710842dc85eb0a7503562b28ebb09a60642068c1c51d9901ce08081971bc623fc72e86da8083174c196875f054e0cbc14980d30c0e15ac0bd8041026606940a485cb0ba2013e02f82a480830a9c2cc832f052617442e9875f01a6181c6ca84a902f616042b5828b065a168c13782810b96168402f89e301a23ac406a81d103ca334c2878a7f008201cc027866b043607bc45c8879126223fc28e8670809f19cc33f804f10d6230411d404f9d02013c15540d58b421444303857b0ba2168c06a81a5092a04bc2368eb30792063a06ac5cb03b617444f185d31bce08940668bf50a8e0e7a069c4c1098602ca068c5a306820dea067c5d30b46379c29840cd93c6151c49540cb8c6a12d403440c98a4631aa031c4d30cd203240bd803f065a130c03140c98c0e1304261832d01663d92063c05f132d0316185830c818721344bb81a913b1030603b884c817f342c12a40bd85ce278c05cc0111239010e25880428157239c4518951009227d2025c04b13c5027e2798538813b15d42c4409598c208445b64047808e2bac1088bb6808f085c02340938b6e172c2f44091915a22f2047cc0b19aa0822046c2890afa1612041c31905ed01fe38b856280fb374c71a40758ad23b2c03a8bef1d1a114c1a180bc80eb252c03e81f711b601d41738569076e01fc041808d1cbe249c2e481f7101a26fc22d840d0b9638ac72882c30272066c0478e211c7a07840cf81d6811f26fc0aa894b0bce236c47c85690b720d54283823309ca13e2046c1f711b601d4173807d12961534041c5e70b6a24344d585c709ba1a2c33f80830e1901fe4a5807d03ee236c03a82e70b6a01fc48689ab135a171c26e84ed0d1619fc1c4808399ea10340e88727137d01fe0fb807505ce01f4715813b1d1e17fc009407d83ee236c03a82e71e920be403e8e211c7a07440f085a109ea32ec6628457026611c409c89bf1ca212cc0018ed507d2252c2188cf50cfa1b7471d892705f6260203ec35505f207dc46d807505ce397c7658e2b1ca205544df8457096601f44938a07052e178c2e48e35081a1b6c119868709ca3a040e88f3080fb01f403f82fb1295020627685be80ff1ae417e407d8a9a259203acf490402000402f823900d32824494406584ce04942ab40638bf236ea02ec33318063cca02dc87909f6221202bc0ad089a1d7a01fc57b02f6130c0de401980ce050a003c007094a192400c8007094a159401d84bb091900662b28e69003100ee20b8dc68033001c2528ebd09bd001e02f85b9000e15942d0851100ca11ac02d850f1d6e019c0f1837708ee0d540e8845711be213416889c6800f016c2b2806508d6001c28780671d6e015c032805b0aca001c00c803b08d6371c23b85b90b5a0aec173403b807e181200cc03f0c0a1594003850f00ca11ac02d85111b8e016c65380630b72017461c813d059216b2003c06508d6016c2b284f700323c2c00384ad058a078a003c4f309ee15942b1805b00ca0064031803b000e399c09e80570b5211dc17383511e41015e23585651e4a3c2a01dc01900be) (q (ReplayFast.packedGroup 6 0x24b42f088b6804332fc2b5815500421264037807f00c621f433688bc80ff0bec009406f911e26dc4a185e111a9008603782970a9a008403f8063010224f203fc2fb0a4e2cdc61081f517cd01be46e84ed0a9a22ec037886480e7007403988c30a9a2322039c07311061e6c4c3893706f208645984073852e176c2a6896b0102258a00ec01d1201016e65f856b02aa016c0398077120a21bc4798049120d01de0f7829712d2220c4be8b1d1d5901ce1f588ae80b73944259815500b62374048806903de0bec0734069916222dc65b88b280b73944259815500b6018c03488f711f632dc47a40698bc607bc336887c80c725142a6895c80b73944259815500b6018c14281d51e2a19f436e8d39122224b42f6892080c722442a688aa80b70a642f385e100b207bc17d8013111d016643980811db5015602f82e713c62d4c000859f00b607bc45c89090bc223fa027c4571c560b9c02a80008083010401f805f001e15940e183210076001c2dc8dad19a6142c1fe808f0b7a0e32020c03f000e159479885a10c0618142be8c9f0d0900fe72083210aca160c2b5805f007e0524152403f8aca003c02080590b0615ac01d8ebb09a6012c188875f1a1201c4190805f13c602ac00381811bb60a0422b836901323cd43998361009e0c6c1aa80050106055401f80b71e3609a436a86db0dca1a1c0348063034901a6099812d101601dc07c403f870600fc26180cf0349018e25985fd11be121404d894f0296205c0238f1503b2354a02cc0410aca3aec1908005081101564f1806903de14a2020c03b1cb2013c00280830642012c2b280070b86118c23d80950042017c4f188d71126244c291851b0a3e0754020404f9c820c842b2838f0b86001401d800708f6302a021cebb00e205ec2c282710c05003e00785650a2e385c2878dad03ae01542dc85a70b42016475d804b0076001c027804300a20284213405185e21812027c00f0aca145c70b850f1b5a075c02a85b90b4e168402c804f05e63bfc0ba86a108cd013e2b28517000e143c2d0800f1b5a16e42d38059000a012c01d84b10562376c193832b1c321812007c5650a1e168475d8f350642145c66982231c2e36b40eb80550b72169c02c84e503a20014041804b0076001c6ed858307860b6c140856b06e600842eb800f0c0a125477e82f9033602cc01c88cb00a2240448684a11051003e1b985830ad60a040aa84b301a600f465d8457009e05d40a4800e809f175c0108039009e240402888c2809f0084027890b00a307bc020404f8042236c11a88248083171414b8e810d0619f437c8689023500e6487884111aa26744d58de512d1003e01c8041001e235444783791285010644088c306f224ca007c021008223d445d800f10f5010629388710bc222c201cc945122226dc293896a800b1594002850f0b4201fa002c04b0aca34246ed858301b215ec14a83110ebe001401c80630656010201cc5651a12376c06c8295000a160c2fe857b00960c443af88e10ad6195c1908039025e013c0d240398aca34246ed80d9052a00142d0803b0072160c2bd83110ec60a0432b880b0a2a058403b805f01f100166ed85651a12160c2bd80d9052a012c188875f11c21ef41dd83610ad60144140865701060c8401d80070c0a00fc0d0809b1e62017c7a1800303ae278c09a8109000a03e446f80ab00e601a204dcdad01b501fe2dc85170a1e169c32d404b9bc201fc025407b862e14dc73b404b8136028c2b2809b00f6174c75d804a814701ec0038117007616e4064407b8106005c0518e1700f602a4798409b8106007c04d8565045a3aec2c8409b8aca160c19085651d76376c2a78d668107159438b83210ac501fe190856500fe16e4003803b064211ec06080c90ba6159411685e91d760c5479083171bb6160c47085ff07860da4041805f0136002c753822681070c842e9803b000e11ec2b280c1045a3c842c1856b062e376c04185b90192010c065813902ea013e0a4804e81970b64224812d1dfd032618a85d3078a1e6466e82df0b823c0422640c1864215940148e170ac6145c79883bf015316a409080e881370c84054805f1d62026a054cecb0aca1f0401e409b8b7216ac2d185650b4e144470b83210bd2107c71e80dd06aa102c01d8007062a026c17c83171bb60a0447083c708ae136472c8155190a373c4bf409b98be1d0c0978133078d012e02f80070aca012c01d847b0642175404d86030afa376c4708f4481373ac4025846308f6055417c809b0152162c14088e1073a302c4b6824b11ad026e6fc858a8097337c2c5403b8076376a01ec05f017900ee02585651eaa00ec3c98365044611bc1e0403b807a026c2b2804b00763bec00acf55022213dc00a403d821e00f200acf31002a143a01ec565010600f40ba40839abe035c6cb8516807b012c06485651d763d541e98d09010600f404d86770182058c184813d0f7a382a060c4af082e124c124877302e223840868f4e813700ec2b2809b05ee1dba04dc0c90106012c04d805f02be0302041c5650106029664487bd0a2d020e2b28f5501920c84318808305b6031a041c0cb0642032402580a500be3cc421982b10b7210b4137836b0076001c17380e91d9e337c18a81d700e2020c64f82270015029621680a4819700ec064804b000e372c09f82e71d9e) (ReplayFast.packedGroup 6 0x13c274855f1cde014c03b8299058d00b67b080191dce00b420884b3007a015c003805f009e157c73782d700a500b601e8f611dce015c02d801900e20be4029814b008a0f6401640719dce1f94039803d1ec201c402d800700be013c2af80191cde39dc03084110d1901fe17c807d990a016203ac05900ea1c8a03dc54700e5017e02f89de800b017c002407780be03d203ac05f0185002e02f800a80e7017c4f1407180be1272037c05f09b101b602f869280d3017c776406780be3a72032c05f0f09018e02f87ca80c3017c48e405b80be237a02cc05f12ed015e02f884c80ab017c3b5405380be253a028c05f0f75013e02f89e48083150401f80708073004c68b80b0806b172c3a980e105de1f942ba827b057e00d4020835307ee00e2026c3ed0ee5011e2f284110e9e17143874045820208f200ec01d01a9002600e8008805f0074017400d803a0032021c01d056d010600e811e807b00741bb403b803a13f201cc01d05d100de00e8d94806b00743d44033803a0722011c01d0b5900660118019001e272a00cc0190045009600a803a8047017c4e8401d8a7a00740228300803b16e411581e5004608ac00e80130b7216dc02f81db148a2a8c58d8ec6804708ac011801d0b72166c2cc85b7042637fc581834e804700742dc85bb06da008c00e85b90b6e16ec02f802480472a741188aba803b00740428017011200a469b8efb02fa0b7c00b80890052021469b805f006900761c7802300be00dc06c83c7052600cc15680450b7216dc0f281db006a287454281390266007201bc03900be008c2dc85b70bde01140f281db153e00f405d80371dba16dc2f789e30f82201a01ec5990bde010a01cc05f004616dc24d80451d9e359c6918e8b103a278a01bc5f305be00d414680c50659008e02f85f10b7216642f985b70bde008c02282930c9207940ed8ebb086e0c442c18edd0c0a200454d859d14da2a5415980cc8047008c06c85b90b6e01141ca81e503b6167454a82111439008e011849b0b3201c413882730c0500d62dc85b703ca00da019c0450b6e0b9c2dc81e51532009e02f81da80470fe41ca401d94da065452d4013818e003c030400180be0002002c4e709da283a000c0130b96174c00080048027004c2e589de8027172c2e8809e801f00140118013000615a46ed80a5001e3d242798563044e0072009c0230b423312007c00f1bb6091401180030b42177c65d81f71bc204e4183400f804616840078ddb04860ac465d800708e212c2007c0230b4215a42d3800f0b160a440018013010e009c0ac8042801f008c2d385f9001e156c247848d1d1e376c1fa80e301fd008e2b485110d023784011856909ae3b2c03385b906de172c28340238ad200cc73080228067135c2198e2a804f13d47a4856903be00cc31d8516803b001c6f08074802b000400185690ba639dc00f831700860a446ed400183ee000c3f280150001004e1cb8e69092900060fb82e700be000c7a480071d1a1e9c4f182010b4e168427a80010c0a0b0c111819b072e015a001c32101be003c2b480030026094c1268ebb01fd004e2b48f190ad2037c00782510522000c75d81b680073d242b48563001e0ac400981f7015a02ec26181a10346010402f801d03c2312c01384f5000602f471581390471009e7a481f7000e16e426b8733011e081c2d680ef00da0144258401d8342029c7a485690f4e145c79f84f50c7636a40b98002801f15a400e87a70b42001c0fb85f91d1a169c27a8c9101e20bd40098d8d19e217fc1408291048e00e40c084c3033a010400786570079003e0fb805f001e397c0a982e705da265a007c0070ad2145c3d384e51d1a07dc115803d1d9601d4785864d006a02bc40b8047001e354c41982fb004e208c415882908be20b201ccebb0f92010a00ec5690d01004e2b485a90a221c14009401580be013a009c01f002a007c00985691d7606842ab40159e9216a42b4808d064207fc75d81f70cae013403282e700a5004e2d484d7003e0c842b485a51d761ccc00380550026005407b8de108f6302c06340138b52135c1588007027a04fc219847b05c603da007c01d00262ec4414803903de003a02acf490ad2023419081ff1d7607dc0328ecb04ce0b9c076813c80a716a42b4826701da03cc21d404f93c6328417380b88083174c03d403f898639da010c3ef04f2006c04b80be803b2efc1088af2801f2cdc7a08c5c800b012c01f805f01060c8401d8007009e014c01082f9000e00fc00783550106012c01d8155000a19fc36b8e35003a009c48188730082248200ec1ef00020b9c765854d119a3a94444400580a6171401082f9009600fc02f80050aca070c04183210d161a9400e81ef198200041738ecb0a9a21944f688c2803b01540498ecb003a0c7c4f68281041e21c202ac87913da2422029c02105f2012c01f805f000e003c1aa8321007605544f18e2b1d96115c029868b0d4a015448289ed10ed01560aa85c900aa232403b82b480ab0c7c4f6821510d201f445040538cfe1b5c71a805280830a142b084788043001c01d804b0642020c01f8041001e0d5400285650386017c027847d02aa01542e582391c56024c7658e5103da04e4259805b00e600840bf806300de01a402c88f711e221b2037c911196e248202cc2990bc20162031c8fb10ee))) (q (ReplayFast.packedGroup 5 0x3aec00280070989002600080150095000e0028019000200b414080090aca003c025800303ee3aec039804f052239dc27682f90a82018c0288065063e10442e2837d0d45002e19180530022016a004c02b00be00b403d400580020c542e9802d090e001420b84a71c3a007c0538009002e002c47080b3052200dc00682f7002600a200bc00f0049002e0dc80010ba60c540028417005a003400584a7002e0fb40268493087204b423682d3026a154200bc0010ba60c540028417005a003470e801f014e07ac01d873900270b8c039840306cd002e00085d3000a00242438007061e17fc0cc83d30fea010c15d800a8013162400085d3000a38742c185650ace17dc301801f014e129c20b8487062a00b447080d7005e00a415d802305723abc01d40058002174c243800702aa005c2ae856504fa006c00f80a7005601bc00282810b0202cc03f8602800b162400b8565005a00ac039800500de000400d801f0ace15742e980070ad6004c7008a7f03ce107400480790065002601880088027017c003815500260d5401385088027154401883c10162004a018c07908f500ae6f08000803f174c24383150081006e2b285670002174c760804f00be0154028801100c9005e00085d3090e0c5401685830b16005c025801f0056130c47080350b1e167400d803106ea154201ac001002e012c016803500e6151c02f40358002174c2c580170096007c243802b09860c5447082e3005100ae00085d3002e012c00387991cee002c15f802a801707942ef800b004e02d2015c58b00020c542e98487003e39dc18b88e1002e0004025802905c6000402581e5000e1e64113800a8053079440c40178b16160c00085d3090e0c540168039010e00a400b802b011607fc1c6803d0922124c00185ff0e86317c1ba8133006900f62fc8413001e005201cc2910ba6121c2a0803f01fd00ce016857b006500d61e08038806710241c08012800300042e58cc50002172c65d800108e200042e585df1976003c1b6802d088204ec2a8401183ba33d4341867d0dfe33bc14c805c800300b4039805b00a60184019801105ce07dc1918ea50cfa1a2426e82f9009e00045dc8048806700b422582030002180a016c09d0ba200b4662806b009e0c841408027006500b614080e50fca007c190802d098203fc01a8027009e00ce02d832302ee014a016c01f06420a0417782f901ca001c00c85e51dba157401680b3006a00f2016c7e51dba17dc2ae82ef06420a0417c85d10aea001c1fb84ab06a600cc01680eb0032179401ec0671cde01f2016c2ef061e1182003c5011dce3d840348001000e017c02d802d0646) (q (ReplayFast.packedGroup 2 0xc2b38585001239bc027802d00e613b400280190002001c00782f91cee12cc033800d014e014c14c8011004201b40a580468023001c002804f0006000402980670012017c2af83150ba613bc00e81fb03a21162007c005000e019c0008419009e002402f855f1cde00642f2805300b2087403a400d8ace) (ReplayFast.packedGroup 0 0x42e98ec1000600042e98009009e002c02f400380b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22590 : (runProg 6 (evenMask 217) (s22590,get4 s22590 0) p22590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h43 h52 h64 h76 h80 h84 h90 h93 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s22590 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4570,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z967 u84 84),(R Z5833 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2052 u38 38),(R Z7294 u80 80),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5235,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z6254 u28 28),Z1182,Z1182⟩,Z2310,Z3566⟩,⟨⟨Z459,Z5431,Z459,Z459⟩,⟨Z1559,Z6740,Z1559,Z1559⟩,Z2570,Z3818⟩,⟨⟨Z705,Z5633,Z705,Z705⟩,⟨Z1794,Z6888,Z1794,Z1794⟩,(R u120 Z2908 120),(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4935,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,Z5978,Z1044,Z1044⟩,⟨(R Z2131 u107 107),(R Z7414 u80 80),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3355⟩,⟨⟨(R u7 Z317 7),Z5272,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),Z6378,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 Z2364 62),Z3613⟩,⟨⟨(R u76 Z522 76),(R Z5469 u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6793,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u52 Z2620 52),Z3864⟩,⟨⟨(R u71 Z749 71),Z5670,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1827,(R Z6922 u28 28),Z1827,Z1827⟩,(R u121 Z2955 121),Z4362⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4997,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,Z6038,Z1108,Z1108⟩,⟨Z2188,(R (R Z7526 u28 28) u104 104),Z2188,Z2188⟩,Z3415⟩,⟨⟨Z334,(R (R Z5338 u90 90) u93 93),Z334,Z334⟩,⟨Z1373,(R Z6538 u28 28),Z1373,Z1373⟩,(R u127 Z2441 127),Z3661⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5525 u93 93),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u1 Z1675 1),Z6817,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R Z2664 u116 116),Z4054⟩,⟨⟨(R u65 Z843 65),(R (R Z5711 u38 38) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6972 u28 28),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u57 (R u43 Z3021 43) 57),Z4430⟩⟩,⟨⟨⟨Z88,(R Z5052 u117 117),Z88,Z88⟩,⟨(R u7 Z1141 7),Z6138,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2248 43),Z7614,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3471⟩,⟨⟨(R u1 Z392 1),(R Z5375 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1427,(R Z6678 u104 104),Z1427,Z1427⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),Z3719⟩,⟨⟨(R Z650 u93 93),(R (R Z5587 u38 38) u102 102),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1741,(R Z6851 u104 104),Z1741,Z1741⟩,(R u62 Z2781 62),Z4206⟩,⟨⟨Z909,(R (R (R Z5743 u38 38) u102 102) u117 117),Z909,Z909⟩,⟨(R u7 Z1986 7),Z7084,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3120 u128 128),(R (R Z4516 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4644,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z973 20),Z5845,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z7299 u80 80),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,Z3317⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5248,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1212 120),(R Z6318 u80 80),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2334,Z3572⟩,⟨⟨(R u76 Z467 76),Z5441,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1579 u63 63),Z6752,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2585,Z3830⟩,⟨⟨(R u7 Z714 7),(R Z5648 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1815 u107 107),Z6892,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z4318⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4954,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5994,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2159,(R (R Z7424 u28 28) u80 80),Z2159,Z2159⟩,Z3375⟩,⟨⟨(R u71 Z321 71),Z5301,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1312 u28 28),Z6398,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u126 Z2384 126),Z3619⟩,⟨⟨(R u76 Z574 76),Z5492,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1637,Z6799,Z1637,Z1637⟩,Z2632,Z3874⟩,⟨⟨Z774,Z5687,Z774,Z774⟩,⟨Z1831,(R Z6932 u80 80),Z1831,Z1831⟩,(R u121 Z2962 121),(R (R (R Z4378 u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5005 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,(R Z6062 u28 28),Z1118,Z1118⟩,⟨(R u43 Z2200 43),Z7581,(R u43 Z2200 43),(R u43 Z2200 43)⟩,Z3425⟩,⟨⟨(R u7 Z338 7),(R Z5347 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1379,(R Z6554 u28 28),Z1379,Z1379⟩,Z2459,Z3689⟩,⟨⟨Z599,(R (R (R Z5532 u38 38) u93 93) u102 102),Z599,Z599⟩,⟨(R u65 Z1695 65),(R Z6829 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u52 Z2674 52),Z4064⟩,⟨⟨(R u65 Z851 65),(R (R Z5725 u38 38) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z7058 u28 28),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R u57 (R u43 Z3034 43) 57),Z4462⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5203 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),Z6158,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2280,(R (R Z7749 u28 28) u104 104),Z2280,Z2280⟩,Z3505⟩,⟨⟨(R u65 Z415 65),(R Z5395 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R Z6716 u80 80),Z1461,Z1461⟩,(R u57 Z2512 57),Z3737⟩,⟨⟨Z654,Z5593,Z654,Z654⟩,⟨Z1754,Z6863,Z1754,Z1754⟩,(R u126 Z2816 126),Z4234⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5768,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z7100,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 Z3182 62),(R (R Z4528 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4674,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u52 (R u20 Z980 20) 52),Z5954,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7322 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3324⟩,⟨⟨(R Z269 u38 38),(R Z5254 u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u120 Z1224 120),(R Z6335 u80 80),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R Z2345 u125 125),Z3591⟩,⟨⟨(R u76 Z481 76),(R Z5450 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u127 Z1588 127),(R Z6764 u80 80),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R Z2608 u116 116),Z3840⟩,⟨⟨(R u7 Z722 7),(R (R Z5657 u38 38) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,(R Z6896 u104 104),Z1819,Z1819⟩,(R u57 Z2941 57),Z4330⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4966 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,Z6003,Z1082,Z1082⟩,⟨Z2171,(R Z7491 u28 28),Z2171,Z2171⟩,Z3382⟩,⟨⟨(R u71 Z326 71),(R Z5315 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1355,Z6422,Z1355,Z1355⟩,(R Z2396 u102 102),Z3635⟩,⟨⟨(R u76 Z581 76),(R Z5504 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6806,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,Z2655,Z3878⟩,⟨⟨(R Z783 u12 12),Z5693,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u52 Z1835 52),(R Z6937 u80 80),(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4390 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5015,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1126,(R Z6082 u104 104),Z1126,Z1126⟩,⟨(R u43 Z2210 43),(R Z7590 u28 28),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3441⟩,⟨⟨(R u7 Z343 7),(R Z5356 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1387,Z6614,Z1387,Z1387⟩,Z2472,Z3694⟩,⟨⟨Z625,(R Z5549 u93 93),Z625,Z625⟩,⟨(R u65 Z1703 65),Z6838,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u52 (R u20 Z2682 20) 52),(R (R Z4078 u38 38) u102 102)⟩,⟨⟨Z864,(R (R Z5730 u38 38) u102 102),Z864,Z864⟩,⟨Z1897,(R Z7068 u80 80),Z1897,Z1897⟩,(R u127 (R u121 Z3055 121) 127),Z4482⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5210,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),Z6183,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u76 Z2284 76),(R Z7798 u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3522⟩,⟨⟨(R u65 Z424 65),(R (R Z5413 u90 90) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1541 126),Z6720,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z2522 57),Z3762⟩,⟨⟨Z686,(R (R Z5601 u38 38) u102 102),Z686,Z686⟩,⟨(R Z1761 u102 102),Z6868,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R Z2849 u56 56) u63 63),(R Z4262 u90 90)⟩,⟨⟨Z928,(R Z5775 u117 117),Z928,Z928⟩,⟨(R u71 Z2016 71),(R Z7178 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3205 126),(R (R Z4536 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4696 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 (R u20 Z989 20) 52),Z5966,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u121 Z2117 121),(R Z7399 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3341⟩,⟨⟨(R Z296 u102 102),(R (R Z5262 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u57 Z1242 57),(R Z6362 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u62 Z2351 62),Z3608⟩,⟨⟨(R u43 Z509 43),(R (R Z5458 u38 38) u102 102),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R Z1600 u93 93),(R Z6780 u80 80),(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2613,Z3859⟩,⟨⟨(R u71 Z742 71),Z5665,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1823,Z6901,Z1823,Z1823⟩,(R u121 Z2949 121),Z4344⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4985,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,Z6018,Z1095,Z1095⟩,⟨Z2183,Z7501,Z2183,Z2183⟩,Z3388⟩,⟨⟨(R u71 Z330 71),(R Z5325 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),(R Z6454 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u43 Z2408 43),Z3644⟩,⟨⟨(R u76 Z588 76),(R (R Z5517 u93 93) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1666 1),Z6811,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2660 u116 116),(R Z3919 u93 93)⟩,⟨⟨(R u1 Z823 1),Z5700,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1846,Z6947,Z1846,Z1846⟩,(R u126 (R u121 Z2996 121) 126),(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5042,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),Z6102,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2243 43),(R Z7594 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3449⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5363 u38 38) u90 90) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1391,Z6642,Z1391,Z1391⟩,(R Z2480 u64 64),Z3713⟩,⟨⟨Z638,(R (R Z5573 u93 93) u117 117),Z638,Z638⟩,⟨(R Z1734 u38 38),(R Z6842 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2738,Z4098⟩,⟨⟨(R u20 Z878 20),(R (R Z5736 u38 38) u102 102),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1923 u117 117),(R Z7073 u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R Z3094 u28 28) u64 64),Z4496⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5220,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u71 Z1171 71),Z6218,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u76 Z2288 76),Z3545⟩,⟨⟨(R u65 Z431 65),(R Z5424 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,(R Z6733 u80 80),Z1553,Z1553⟩,(R u121 Z2547 121),Z3789⟩,⟨⟨(R Z701 u80 80),Z5610,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u43 Z1773 43),Z6884,(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u120 Z2858 120),(R Z4274 u90 90)⟩,⟨⟨Z958,(R Z5824 u117 117),Z958,Z958⟩,⟨(R u71 Z2022 71),Z7220,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3209 126),(R (R Z4548 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4582,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z968 u84 84),Z5838,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z7295 u80 80),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5242,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1187 20),Z6278,(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2316,Z3568⟩,⟨⟨Z460,Z5433,Z460,Z460⟩,⟨Z1564,Z6741,Z1564,Z1564⟩,(R u52 Z2572 52),Z3823⟩,⟨⟨(R u7 Z707 7),Z5636,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1797,Z6889,Z1797,Z1797⟩,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4937 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u117 117),Z5982,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2136,(R Z7416 u80 80),Z2136,Z2136⟩,Z3359⟩,⟨⟨(R u71 Z318 71),Z5275,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z6382 u104 104),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u62 Z2367 62),Z3614⟩,⟨⟨(R u76 Z525 76),Z5471,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6794,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u52 Z2623 52),Z3866⟩,⟨⟨(R u71 Z751 71),Z5682,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u52 Z1828 52),Z6923,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u121 Z2956 121),Z4364⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5000,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1113,(R Z6042 u80 80),Z1113,Z1113⟩,⟨(R u43 Z2194 43),(R Z7528 u28 28),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3417⟩,⟨⟨(R u7 Z335 7),(R Z5340 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1375,(R Z6542 u28 28),Z1375,Z1375⟩,(R u127 Z2443 127),Z3663⟩,⟨⟨(R u76 Z596 76),(R Z5527 u93 93),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1689 65),Z6818,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u52 Z2668 52),(R Z4058 u90 90)⟩,⟨⟨(R u65 Z845 65),(R (R Z5712 u38 38) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1867 u104 104) u116 116),Z7054,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u57 Z3022 57),Z4438⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5193 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),Z6142,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2250 43),(R Z7734 u28 28),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3472⟩,⟨⟨(R u1 Z395 1),(R Z5376 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u76 Z1430 76),Z6690,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),Z3722⟩,⟨⟨(R Z651 u93 93),Z5588,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1746,Z6856,Z1746,Z1746⟩,(R u62 Z2790 62),(R (R Z4210 u38 38) u102 102)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5745 u38 38) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z7096,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4522 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4654,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z5848 u117 117),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z2083,(R Z7300 u80 80),Z2083,Z2083⟩,Z3318⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5250,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1217 120),(R Z6322 u80 80),(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2336,Z3574⟩,⟨⟨(R u76 Z470 76),(R (R Z5443 u38 38) u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1584,Z6753,Z1584,Z1584⟩,Z2596,Z3833⟩,⟨⟨(R u7 Z716 7),(R (R Z5653 u38 38) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1816 u107 107),Z6893,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z4322⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4958,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,Z5998,Z1076,Z1076⟩,⟨Z2162,(R Z7470 u80 80),Z2162,Z2162⟩,Z3376⟩,⟨⟨(R u71 Z322 71),(R Z5303 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6409 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u126 Z2386 126),Z3620⟩,⟨⟨(R u76 Z575 76),Z5497,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1643,(R Z6801 u104 104),Z1643,Z1643⟩,Z2639,Z3875⟩,⟨⟨Z778,Z5688,Z778,Z778⟩,⟨(R u52 Z1832 52),(R Z6933 u80 80),(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u121 Z2963 121),(R (R (R Z4380 u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5006 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1123,Z6070,Z1123,Z1123⟩,⟨(R u43 Z2202 43),Z7585,(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3427⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5352 u38 38) u90 90) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1384,(R Z6558 u28 28),Z1384,Z1384⟩,Z2461,Z3690⟩,⟨⟨Z609,(R (R (R Z5535 u38 38) u93 93) u102 102),Z609,Z609⟩,⟨(R u65 Z1698 65),Z6832,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u52 (R u20 Z2675 20) 52),(R Z4068 u93 93)⟩,⟨⟨(R u65 Z853 65),(R (R Z5726 u38 38) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z7059,Z1871,Z1871⟩,(R u127 (R u121 Z3045 121) 127),Z4464⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5206 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1149 7),(R Z6174 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2281 76),(R Z7751 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3509⟩,⟨⟨(R u65 Z418 65),(R Z5401 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),Z6717,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u57 Z2516 57),Z3756⟩,⟨⟨Z657,(R Z5594 u117 117),Z657,Z657⟩,⟨Z1758,(R Z6864 u104 104),Z1758,Z1758⟩,Z2825,Z4248⟩,⟨⟨(R Z915 u90 90),Z5769,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1995 7),(R (R Z7132 u28 28) u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 Z3191 62),(R (R Z4532 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4676,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z982 20),Z5958,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z7329,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,Z3326⟩,⟨⟨(R Z270 u38 38),Z5256,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u120 Z1228 120),(R Z6338 u80 80),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R Z2346 u125 125),Z3593⟩,⟨⟨(R Z491 u90 90),Z5452,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u127 Z1589 127),Z6765,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R Z2610 u116 116),Z3841⟩,⟨⟨(R u7 Z723 7),(R (R Z5658 u38 38) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,Z6897,Z1820,Z1820⟩,(R u57 Z2944 57),Z4332⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1083,(R Z6010 u104 104),Z1083,Z1083⟩,⟨Z2173,Z7494,Z2173,Z2173⟩,Z3384⟩,⟨⟨(R u71 Z327 71),(R Z5317 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,Z6434,Z1358,Z1358⟩,Z2401,Z3637⟩,⟨⟨(R u76 Z582 76),(R Z5509 u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6807,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,Z2656,Z3879⟩,⟨⟨Z811,(R Z5694 u117 117),Z811,Z811⟩,⟨Z1836,(R Z6938 u80 80),Z1836,Z1836⟩,(R u62 (R u57 Z2971 57) 62),(R Z4402 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5034,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,Z6086,Z1127,Z1127⟩,⟨(R u43 Z2212 43),(R Z7591 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3443⟩,⟨⟨(R u7 Z344 7),(R Z5357 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1388,(R Z6634 u104 104),Z1388,Z1388⟩,(R Z2475 u64 64),Z3696⟩,⟨⟨Z626,(R Z5564 u93 93),Z626,Z626⟩,⟨(R u65 Z1704 65),(R Z6839 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u52 (R u20 Z2686 20) 52),(R (R Z4080 u38 38) u102 102)⟩,⟨⟨(R u20 Z866 20),(R (R Z5732 u38 38) u102 102),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z7069 u80 80),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,(R u127 (R u121 Z3057 121) 127),Z4486⟩⟩,⟨⟨⟨Z141,Z5212,Z141,Z141⟩,⟨(R u71 Z1165 71),(R Z6194 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2285,Z7799,Z2285,Z2285⟩,Z3528⟩,⟨⟨(R u65 Z427 65),(R Z5418 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1542 126),Z6722,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 Z2535 121),Z3763⟩,⟨⟨Z696,(R (R Z5603 u38 38) u102 102),Z696,Z696⟩,⟨Z1762,(R Z6869 u104 104),Z1762,Z1762⟩,(R (R Z2850 u56 56) u63 63),(R Z4266 u90 90)⟩,⟨⟨Z932,Z5777,Z932,Z932⟩,⟨(R u71 Z2018 71),(R Z7198 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3206 126),(R (R (R Z4538 u38 38) u102 102) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4702,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u20 Z991 20) u28 28),(R Z5970 u80 80),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨(R u121 Z2119 121),(R (R Z7401 u28 28) u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3351⟩,⟨⟨(R Z297 u102 102),(R (R Z5263 u38 38) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u57 Z1244 57),Z6366,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u62 Z2354 62),Z3609⟩,⟨⟨(R u43 Z512 43),(R (R Z5459 u38 38) u102 102),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1606,(R Z6781 u80 80),Z1606,Z1606⟩,(R u52 Z2616 52),Z3860⟩,⟨⟨(R u71 Z745 71),Z5666,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u52 Z1824 52),Z6918,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u121 Z2951 121),Z4350⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4991 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1098 u30 30),Z6026,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2185,Z7503,Z2185,Z2185⟩,Z3390⟩,⟨⟨(R u71 Z331 71),(R (R Z5328 u90 90) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1368,Z6462,Z1368,Z1368⟩,(R u127 Z2430 127),Z3645⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1668 1),Z6812,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2661 u116 116),Z3927⟩,⟨⟨(R u1 Z825 1),(R Z5703 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1848,Z6959,Z1848,Z1848⟩,(R u126 (R u121 Z2997 121) 126),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5043 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),Z6114,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2244 43),(R Z7596 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3465⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R Z5366 u38 38) u90 90) u102 102),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1392,Z6650,Z1392,Z1392⟩,Z2481,Z3715⟩,⟨⟨(R Z646 u93 93),(R Z5575 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1735 u38 38),(R (R Z6843 u28 28) u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2741,Z4104⟩,⟨⟨(R u20 Z879 20),(R (R Z5738 u38 38) u102 102),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1977,(R Z7074 u80 80),Z1977,Z1977⟩,Z3107,(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5223 u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1172 71),Z6222,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2289 u107 107),Z3550⟩,⟨⟨Z436,(R Z5426 u93 93),Z436,Z436⟩,⟨Z1554,Z6734,Z1554,Z1554⟩,(R u121 Z2548 121),Z3795⟩,⟨⟨(R Z702 u80 80),Z5611,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u43 Z1779 43),Z6885,(R u43 Z1779 43),(R u43 Z1779 43)⟩,(R u127 (R u120 Z2859 120) 127),(R Z4282 u90 90)⟩,⟨⟨Z961,Z5826,Z961,Z961⟩,⟨(R u71 Z2023 71),(R Z7248 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),Z4558⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4626,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,Z5841,Z969,Z969⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z7297 u28 28) u80 80),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5245,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z1193 20),(R Z6294 u80 80),(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2318,Z3569⟩,⟨⟨(R Z461 u12 12),Z5438,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1577 u63 63),(R Z6743 u104 104),(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u52 Z2576 52),Z3824⟩,⟨⟨(R u7 Z710 7),Z5638,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1813 u107 107),Z6890,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4940 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5986,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2151,(R (R Z7418 u80 80) u104 104),Z2151,Z2151⟩,Z3372⟩,⟨⟨(R u71 Z319 71),Z5290,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6386,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u126 Z2377 126),Z3615⟩,⟨⟨Z531,Z5486,Z531,Z531⟩,⟨Z1633,Z6795,Z1633,Z1633⟩,Z2625,Z3868⟩,⟨⟨(R Z754 u80 80),(R Z5683 u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1829,Z6924,Z1829,Z1829⟩,(R u121 Z2957 121),(R Z4370 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5002 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,Z6046,Z1114,Z1114⟩,⟨(R u43 Z2196 43),(R Z7568 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3422⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5341 u38 38) u90 90) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1376,(R Z6546 u28 28),Z1376,Z1376⟩,(R Z2449 u107 107),Z3665⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5528 u93 93) u117 117),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u65 Z1692 65),(R Z6819 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u52 Z2669 52),(R Z4060 u90 90)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5713 u38 38) u102 102) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1868 u116 116),Z7055,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u57 (R u43 Z3032 43) 57),Z4446⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5196 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R Z6150 u104 104),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2254,(R Z7741 u28 28),Z2254,Z2254⟩,Z3475⟩,⟨⟨(R u1 Z396 1),(R Z5377 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u76 Z1439 76),Z6713,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2507,Z3733⟩,⟨⟨Z652,Z5591,Z652,Z652⟩,⟨Z1752,(R Z6858 u104 104),Z1752,Z1752⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z4212 u38 38) u102 102)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5748 u38 38) u102 102) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z7097 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4524 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4656,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z976 20),Z5855,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7308,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3319⟩,⟨⟨Z247,Z5252,Z247,Z247⟩,⟨Z1222,(R (R Z6330 u80 80) u104 104),Z1222,Z1222⟩,(R Z2342 u125 125),Z3579⟩,⟨⟨(R u76 Z477 76),Z5447,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1585,Z6757,Z1585,Z1585⟩,Z2605,Z3835⟩,⟨⟨(R u7 Z719 7),(R (R Z5655 u38 38) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1817 u107 107),Z6894,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2938 57),(R (R Z4326 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4961,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,Z6001,Z1077,Z1077⟩,⟨Z2164,Z7489,Z2164,Z2164⟩,Z3378⟩,⟨⟨(R u71 Z324 71),(R (R Z5313 u90 90) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,(R Z6410 u28 28),Z1341,Z1341⟩,(R u126 Z2390 126),Z3632⟩,⟨⟨(R u76 Z576 76),(R Z5499 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6803,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2651,Z3876⟩,⟨⟨(R Z779 u12 12),(R Z5689 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1833,(R Z6934 u80 80),Z1833,Z1833⟩,(R (R u121 Z2964 121) u125 125),(R Z4382 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5010 u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1124,Z6074,Z1124,Z1124⟩,⟨(R u43 Z2204 43),(R Z7588 u28 28),(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3428⟩,⟨⟨(R u7 Z341 7),(R Z5353 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1385,Z6586,Z1385,Z1385⟩,Z2463,Z3691⟩,⟨⟨Z620,(R (R (R Z5537 u38 38) u93 93) u102 102),Z620,Z620⟩,⟨(R u65 Z1700 65),(R Z6834 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u52 (R u20 Z2676 20) 52),Z4072⟩,⟨⟨(R u65 Z854 65),(R (R Z5727 u38 38) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1893 u38 38),Z7060,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z3046 121),(R (R Z4470 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5208 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),Z6178,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2282,(R Z7753 u28 28),Z2282,Z2282⟩,Z3512⟩,⟨⟨(R u65 Z421 65),(R Z5403 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),Z6718,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u57 Z2518 57),Z3759⟩,⟨⟨Z663,Z5596,Z663,Z663⟩,⟨(R Z1759 u102 102),Z6865,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R (R Z2846 u56 56) u63 63),(R Z4254 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5772,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z7145,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4534 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4686,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 (R u20 Z983 20) 52),Z5962,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z7333 u28 28),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,Z3328⟩,⟨⟨Z294,(R (R Z5258 u38 38) u102 102),Z294,Z294⟩,⟨(R Z1229 u84 84),Z6350,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2347 u125 125),Z3594⟩,⟨⟨Z493,(R (R Z5454 u38 38) u102 102),Z493,Z493⟩,⟨(R u127 Z1597 127),Z6766,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2611,Z3854⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5659 u38 38) u102 102) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u52 Z1821 52),Z6898,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u57 Z2947 57),Z4338⟩⟩,⟨⟨⟨Z35,(R Z4977 u93 93),Z35,Z35⟩,⟨Z1086,Z6014,Z1086,Z1086⟩,⟨Z2177,(R Z7496 u104 104),Z2177,Z2177⟩,Z3385⟩,⟨⟨(R u71 Z328 71),(R Z5321 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1363 u28 28),Z6438,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u43 Z2402 43),Z3641⟩,⟨⟨(R u76 Z586 76),(R Z5511 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1659,(R Z6808 u28 28),Z1659,Z1659⟩,Z2657,Z3881⟩,⟨⟨(R u1 Z814 1),Z5696,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1837 52),(R Z6939 u80 80),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5036,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,Z6090,Z1128,Z1128⟩,⟨(R u43 Z2213 43),(R (R Z7592 u28 28) u104 104),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3445⟩,⟨⟨(R u71 Z361 71),(R Z5358 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1389,Z6638,Z1389,Z1389⟩,(R Z2477 u64 64),Z3707⟩,⟨⟨Z629,(R Z5570 u93 93),Z629,Z629⟩,⟨Z1712,(R Z6840 u28 28),Z1712,Z1712⟩,(R (R u52 Z2687 52) u56 56),Z4084⟩,⟨⟨(R u20 Z875 20),(R (R Z5733 u38 38) u102 102),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z7070 u80 80),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,(R u121 Z3059 121),Z4490⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5216,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1167 71),Z6206,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2286 76),(R Z7808 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3531⟩,⟨⟨(R u65 Z428 65),(R Z5419 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1546 126),(R Z6726 u104 104),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2541 121),Z3764⟩,⟨⟨(R Z699 u80 80),(R (R (R Z5604 u38 38) u102 102) u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1763 u102 102),(R Z6874 u104 104),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u127 (R u120 Z2856 120) 127),(R (R (R Z4270 u38 38) u90 90) u102 102)⟩,⟨⟨Z935,(R Z5784 u117 117),Z935,Z935⟩,⟨(R u71 Z2019 71),Z7203,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3207 126),(R (R (R Z4540 u38 38) u102 102) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4704,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z5974,Z1023,Z1023⟩,⟨(R u121 Z2126 121),(R Z7411 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3352⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5264 u38 38) u102 102) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),Z6370,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u62 Z2358 62),Z3610⟩,⟨⟨(R Z514 u12 12),(R (R Z5462 u38 38) u102 102),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1614,(R Z6786 u80 80),Z1614,Z1614⟩,(R u52 Z2617 52),Z3861⟩,⟨⟨(R u71 Z746 71),Z5667,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,Z6919,Z1825,Z1825⟩,(R u121 Z2952 121),(R Z4354 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4995,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,Z6030,Z1103,Z1103⟩,⟨Z2186,(R Z7512 u28 28),Z2186,Z2186⟩,Z3412⟩,⟨⟨(R u71 Z332 71),(R (R Z5335 u90 90) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1369,Z6478,Z1369,Z1369⟩,(R u127 Z2435 127),Z3647⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5522 u93 93),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u1 Z1669 1),(R Z6813 u104 104),(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R Z2662 u116 116),(R (R Z3931 u38 38) u102 102)⟩,⟨⟨(R u1 Z827 1),(R (R Z5709 u38 38) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1853,(R Z6961 u28 28),Z1853,Z1853⟩,Z3018,Z4422⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5045,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),Z6118,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2245 43),Z7598,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3469⟩,⟨⟨Z387,(R (R (R (R Z5369 u38 38) u90 90) u102 102) u117 117),Z387,Z387⟩,⟨Z1393,(R Z6674 u104 104),Z1393,Z1393⟩,(R (R Z2503 u80 80) u128 128),Z3716⟩,⟨⟨Z647,(R (R Z5577 u93 93) u117 117),Z647,Z647⟩,⟨(R Z1738 u38 38),(R Z6847 u28 28),(R Z1738 u38 38),(R Z1738 u38 38)⟩,Z2772,Z4114⟩,⟨⟨Z882,(R (R (R Z5739 u38 38) u102 102) u117 117),Z882,Z882⟩,⟨(R u7 Z1981 7),(R Z7075 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3118 u116 116) u128 128),Z4506⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5230 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),Z6238,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2295,Z3563⟩,⟨⟨Z440,(R (R Z5427 u93 93) u117 117),Z440,Z440⟩,⟨Z1555,Z6735,Z1555,Z1555⟩,(R Z2556 u117 117),Z3801⟩,⟨⟨Z703,Z5612,Z703,Z703⟩,⟨(R u43 Z1782 43),(R Z6886 u80 80),(R u43 Z1782 43),(R u43 Z1782 43)⟩,(R u127 (R u120 Z2860 120) 127),(R Z4284 u90 90)⟩,⟨⟨(R Z964 u84 84),(R Z5828 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2035,(R Z7250 u28 28),Z2035,Z2035⟩,(R u127 Z3254 127),Z4562⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4630,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z971 20),(R Z5843 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z2055 u56 56),(R Z7298 u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5247 u38 38) u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1206 u56 56),(R (R Z6310 u28 28) u80 80),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2332,Z3570⟩,⟨⟨(R Z462 u12 12),(R Z5439 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1578 u63 63),Z6751,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2579,Z3825⟩,⟨⟨(R u7 Z713 7),(R Z5643 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1814,(R Z6891 u28 28),Z1814,Z1814⟩,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z4314 u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4950 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5990 u28 28),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2157,(R Z7419 u80 80),Z2157,Z2157⟩,Z3373⟩,⟨⟨(R u71 Z320 71),Z5296,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6390,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u126 Z2380 126),Z3616⟩,⟨⟨(R Z545 u107 107),Z5489,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1634,(R Z6796 u28 28),Z1634,Z1634⟩,Z2629,Z3873⟩,⟨⟨Z768,Z5685,Z768,Z768⟩,⟨(R u52 Z1830 52),Z6925,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u121 Z2961 121),(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5004 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1116,Z6050,Z1116,Z1116⟩,⟨(R u43 Z2198 43),(R Z7578 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3424⟩,⟨⟨(R u7 Z337 7),(R Z5346 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1378,(R (R Z6550 u28 28) u104 104),Z1378,Z1378⟩,Z2454,Z3670⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5530 u93 93),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u65 Z1694 65),Z6820,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u52 (R u20 Z2670 20) 52),Z4062⟩,⟨⟨(R u65 Z849 65),(R (R Z5715 u38 38) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1869 u104 104) u116 116),Z7056,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R u57 Z3033 57),Z4452⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5197 u38 38) u90 90) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),Z6154,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2279,(R (R Z7743 u28 28) u104 104),Z2279,Z2279⟩,Z3501⟩,⟨⟨(R u1 Z398 1),(R Z5380 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6715,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u57 Z2509 57),Z3735⟩,⟨⟨Z653,Z5592,Z653,Z653⟩,⟨Z1753,Z6859,Z1753,Z1753⟩,(R u126 (R u120 Z2813 120) 126),Z4214⟩,⟨⟨(R Z913 u84 84),Z5766,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1992 7),Z7098,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4526 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4666,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z5858 u117 117),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u57 Z2089 57),Z7320,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3321⟩,⟨⟨Z268,Z5253,Z268,Z268⟩,⟨(R u120 Z1223 120),(R Z6334 u80 80),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R Z2344 u125 125),Z3589⟩,⟨⟨(R u76 Z479 76),Z5449,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u127 Z1586 127),(R Z6759 u104 104),(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R Z2607 u116 116),Z3837⟩,⟨⟨(R u7 Z720 7),(R (R Z5656 u38 38) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,Z6895,Z1818,Z1818⟩,(R u57 Z2940 57),(R (R Z4328 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4964,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,Z6002,Z1079,Z1079⟩,⟨Z2167,Z7490,Z2167,Z2167⟩,Z3380⟩,⟨⟨(R u71 Z325 71),(R Z5314 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1353,(R Z6411 u28 28),Z1353,Z1353⟩,(R u126 Z2393 126),Z3633⟩,⟨⟨(R u76 Z580 76),Z5501,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6805,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2652,Z3877⟩,⟨⟨(R Z780 u12 12),Z5691,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u52 Z1834 52),(R (R Z6936 u28 28) u80 80),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5014,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1125,Z6078,Z1125,Z1125⟩,⟨(R u43 Z2207 43),(R Z7589 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3430⟩,⟨⟨(R u7 Z342 7),(R Z5355 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1386,(R Z6610 u104 104),Z1386,Z1386⟩,Z2469,Z3692⟩,⟨⟨Z621,(R (R (R Z5540 u38 38) u93 93) u102 102),Z621,Z621⟩,⟨(R u65 Z1701 65),Z6836,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u52 (R u20 Z2681 20) 52),Z4076⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5728 u38 38) u102 102) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1894 u38 38),Z7061,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u121 Z3048 121),Z4474⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5209,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),Z6182,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2283 76),(R Z7777 u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3519⟩,⟨⟨(R u65 Z422 65),(R Z5406 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),Z6719,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u57 Z2521 57),Z3760⟩,⟨⟨Z683,(R (R Z5598 u38 38) u102 102),Z683,Z683⟩,⟨(R Z1760 u102 102),Z6866,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R Z2848 u56 56),(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R u20 Z926 20),Z5774,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1997 7),(R Z7153 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3204 126),(R (R Z4535 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4688,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 (R u20 Z986 20) 52),Z5963,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u121 Z2115 121),(R Z7398 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3339⟩,⟨⟨(R Z295 u102 102),(R (R Z5261 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u57 Z1239 57),Z6354,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2348,Z3596⟩,⟨⟨(R u43 Z506 43),(R (R Z5457 u38 38) u102 102),(R u43 Z506 43),(R u43 Z506 43)⟩,⟨(R u127 Z1598 127),(R Z6779 u80 80),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R Z2612 u116 116),Z3858⟩,⟨⟨Z728,(R (R Z5661 u38 38) u102 102),Z728,Z728⟩,⟨Z1822,Z6900,Z1822,Z1822⟩,(R u57 Z2948 57),Z4340⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4980 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,Z6015,Z1088,Z1088⟩,⟨Z2180,Z7498,Z2180,Z2180⟩,Z3386⟩,⟨⟨(R u71 Z329 71),(R Z5322 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),Z6446,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u43 Z2406 43),Z3642⟩,⟨⟨(R u76 Z587 76),(R Z5516 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1663 1),Z6809,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2658,Z3915⟩,⟨⟨(R u1 Z817 1),(R Z5698 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1838 52),Z6946,(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4406 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5040,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,Z6098,Z1129,Z1129⟩,⟨Z2242,(R Z7593 u28 28),Z2242,Z2242⟩,Z3446⟩,⟨⟨(R u71 Z363 71),(R Z5361 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1390,Z6639,Z1390,Z1390⟩,(R Z2479 u64 64),Z3708⟩,⟨⟨Z632,(R Z5572 u93 93),Z632,Z632⟩,⟨Z1726,(R Z6841 u28 28),Z1726,Z1726⟩,Z2735,Z4090⟩,⟨⟨(R u20 Z877 20),(R (R (R Z5734 u38 38) u102 102) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z7072 u28 28) u80 80),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,Z3071,Z4494⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5217,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u71 Z1169 71),(R Z6214 u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z2287 76),(R Z7823 u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3534⟩,⟨⟨(R u65 Z430 65),(R Z5421 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6732,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,(R u121 Z2542 121),Z3778⟩,⟨⟨(R Z700 u80 80),(R (R Z5606 u38 38) u102 102),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1764 u102 102),(R Z6875 u104 104),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u120 Z2857 120),(R (R (R Z4272 u38 38) u90 90) u102 102)⟩,⟨⟨Z943,Z5821,Z943,Z943⟩,⟨(R u71 Z2021 71),(R Z7217 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3208 126),(R (R Z4546 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4716 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1032,Z5975,Z1032,Z1032⟩,⟨(R u121 Z2128 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3353⟩,⟨⟨(R u7 Z316 7),(R (R Z5266 u38 38) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),Z6374,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 Z2360 62),Z3611⟩,⟨⟨(R u76 Z520 76),Z5468,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6788 u80 80) u104 104),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u52 Z2619 52),Z3863⟩,⟨⟨(R u71 Z748 71),(R Z5668 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u52 Z1826 52),Z6920,(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u121 Z2953 121),(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4996,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,Z6034,Z1105,Z1105⟩,⟨Z2187,Z7521,Z2187,Z2187⟩,Z3413⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1372,(R Z6534 u28 28),Z1372,Z1372⟩,(R u127 Z2437 127),Z3651⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5524 u93 93),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u1 Z1672 1),Z6815,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2663 u116 116),Z3967⟩,⟨⟨(R u65 Z840 65),(R (R Z5710 u38 38) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1859,Z6962,Z1859,Z1859⟩,(R u57 Z3020 57),Z4423⟩⟩,⟨⟨⟨Z87,Z5049,Z87,Z87⟩,⟨(R u7 Z1139 7),(R Z6130 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2247 43),(R Z7613 u104 104),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3470⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5371 u38 38) u90 90) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u76 Z1426 76),(R Z6675 u104 104),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),Z3718⟩,⟨⟨(R Z649 u93 93),(R (R Z5582 u93 93) u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1740,Z6849,Z1740,Z1740⟩,(R u62 Z2777 62),(R Z4192 u90 90)⟩,⟨⟨Z897,(R (R Z5741 u38 38) u102 102),Z897,Z897⟩,⟨(R u7 Z1984 7),Z7082,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3119 u116 116) u128 128),(R (R Z4514 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5233 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),Z6245,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2308,Z3564⟩,⟨⟨Z450,(R Z5429 u93 93),Z450,Z450⟩,⟨Z1558,Z6737,Z1558,Z1558⟩,Z2560,Z3806⟩,⟨⟨(R Z704 u80 80),Z5615,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1788,Z6887,Z1788,Z1788⟩,(R u127 Z2868 127),(R Z4296 u90 90)⟩,⟨⟨(R Z966 u84 84),Z5830,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2048,(R Z7293 u80 80),Z2048,Z2048⟩,(R u127 Z3257 127),Z4566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22590 ok22590)
