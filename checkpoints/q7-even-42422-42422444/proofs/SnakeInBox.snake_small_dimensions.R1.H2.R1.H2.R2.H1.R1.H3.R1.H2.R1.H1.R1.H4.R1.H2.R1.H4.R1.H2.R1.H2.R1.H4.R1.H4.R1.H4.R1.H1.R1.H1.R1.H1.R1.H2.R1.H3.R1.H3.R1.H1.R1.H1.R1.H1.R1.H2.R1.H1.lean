import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1053958870097805396) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 1117009263874179124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 134702523547656) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 666609716033650700) (lf 2023603) (lf 2023603))) (node (node (lf 24740152582149) (lf 8486457120597125791768) (lf 24740152582149) (lf 24740152582149)) (node (lf 4228243499) (lf 1053967664244621366) (lf 4228243499) (lf 4228243499)) (node (lf 52232909905947) (lf 1130488178931875862) (lf 52232909905947) (lf 52232909905947)) (node (lf 3318163) (lf 12349341784) (lf 3318163) (lf 3318163))) (node (node (lf 5704687637) (lf 1008916274136809512) (lf 5704687637) (lf 5704687637)) (node (lf 9224227824150620029082) (lf 1026940568519524416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6913040483) (lf 1130534359360454692) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 122052770775128) (lf 3408183) (lf 3408183))) (node (node (lf 1302559) (lf 8412634126500250615852) (lf 1302559) (lf 1302559)) (node (lf 127007486189767) (lf 9150639015030982262860) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407411962059) (lf 138003608223824) (lf 131407411962059) (lf 131407411962059)) (lf 3539307))) (node (node (node (lf 1204359) (lf 83566507917336) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 15435874356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12470404363979179180050) (lf 1103463281961631756) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 8121147495) (lf 855785093665898508) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 837764092583575592) (lf 647215) (lf 647215)) (node (lf 26941189365801) (lf 8043681238323460374586) (lf 26941189365801) (lf 26941189365801)) (node (lf 9224371956933029609626) (lf 1130534358420930582) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211535) (lf 891802893152731172) (lf 3211535) (lf 3211535))) (node (node (lf 10268893331) (lf 1035944469373550632) (lf 10268893331) (lf 10268893331)) (node (lf 105015844126878) (lf 8043699260418551283784) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076773038304280612) (lf 1130512369530224682) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522881)) (node (node (lf 14966841503) (lf 123156845821996) (lf 14966841503) (lf 14966841503)) (node (lf 13490512009) (lf 9150621005030519259220) (lf 13490512009) (lf 13490512009)) (node (lf 15906726117) (lf 666607518621007880) (lf 15906726117) (lf 15906726117)) (lf 3506553))) (node (node (node (lf 11074084997) (lf 8412490000317058220056) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 524342) (lf 1417261) (lf 1417261)) (node (lf 12544308438262711230484) (lf 134702523580428) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1007723) (lf 101165002522644) (lf 1007723) (lf 1007723))) (node (node (lf 5435957261) (lf 126450682724392) (lf 5435957261) (lf 5435957261)) (node (lf 1387172460461703204) (lf 8634058113476532584506) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832853197) (lf 137999716450340) (lf 14832853197) (lf 14832853197)) (node (lf 3391773) (lf 855785096081817648) (lf 3391773) (lf 3391773))) (node (node (lf 88520954912905) (lf 1053968763756265512) (lf 88520954912905) (lf 88520954912905)) (node (lf 14161633475) (lf 8486511190180933402696) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 138001461477438) (lf 127008828350631) (lf 127008828350631)) (lf 3293521)) (node (node (lf 12013838499) (lf 128649974431796) (lf 12013838499) (lf 12013838499)) (node (lf 129207314784459) (lf 136354072559706) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943823) (lf 7305658325498614562824) (lf 16040943823) (lf 16040943823)) (lf 3624206347))) (node (node (node (lf 1122313) (lf 8486340027006813945880) (lf 1122313) (lf 1122313)) (node (lf 103915460059277) (lf 13690830902) (lf 103915460059277) (lf 103915460059277)) (node (lf 1108007568218308758) (lf 1071933685383413772) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2105565) (lf 738678310154043418) (lf 2105565) (lf 2105565))) (node (node (lf 10134659219) (lf 981886979388424232) (lf 10134659219) (lf 10134659219)) (node (lf 16644513944) (lf 1053952271081603136) (lf 16644513944) (lf 16644513944)) (node (lf 1843297) (lf 16845635688) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 12348751952) (lf 3260715) (lf 3260715))) (node (node (lf 102815008776339) (lf 1008900880973873196) (lf 102815008776339) (lf 102815008776339)) (node (lf 15369609349) (lf 8634031101774372962380) (lf 15369609349) (lf 15369609349)) (node (lf 57731273269289) (lf 138001460822078) (lf 57731273269289) (lf 57731273269289)) (lf 3318163)) (node (node (lf 88255274378863047984037892) (lf 1008916274136809524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980237) (lf 128658296356966) (lf 13758980237) (lf 13758980237)) (node (lf 974899) (lf 909801898499457032) (lf 974899) (lf 974899)) (lf 125353386082368)))) (node (node (node (node (lf 548869) (lf 14630838362) (lf 548869) (lf 548869)) (node (lf 26940786663461) (lf 1117012562409111604) (lf 26940786663461) (lf 26940786663461)) (node (lf 1071978770998051014) (lf 1103492968507588616) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1859795) (lf 8781316788803793485836) (lf 1859795) (lf 1859795))) (node (node (lf 95117487743109) (lf 8412724187497681911832) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449600047) (lf 15435874358) (lf 7449600047) (lf 7449600047)) (node (lf 104576584825608357357961242) (lf 1130493676490096662) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3383707) (lf 108862389223494) (lf 3383707) (lf 3383707))) (node (node (lf 954846693886673028) (lf 1117002666804314152) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685107373) (lf 1053965465221333056) (lf 12685107373) (lf 12685107373)) (node (lf 15772459235) (lf 1130507971215212582) (lf 15772459235) (lf 15772459235)) (lf 3391803)) (node (node (lf 4228112407) (lf 112161729380396) (lf 4228112407) (lf 4228112407)) (node (lf 8486430125394151096454) (lf 9150566961834990714964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023324234498250) (lf 138003608223832) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3285391))) (node (node (node (lf 1597587) (lf 918817891967893528) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 102258876825654) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295916691) (lf 1130485979237498892) (lf 14295916691) (lf 14295916691)) (node (lf 2040055) (lf 855760900383555596) (lf 2040055) (lf 2040055))) (node (node (lf 1433745) (lf 1026915279751708712) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681310224) (lf 8043699252721969889338) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6510321755) (lf 1130494776270176282) (lf 6510321755) (lf 6510321755)) (node (lf 3326223) (lf 855785095410728998) (lf 3326223) (lf 3326223))) (node (node (lf 1253401) (lf 1008926169741606952) (lf 1253401) (lf 1253401)) (node (lf 21475369022) (lf 9150503904843137646664) (lf 21475369022) (lf 21475369022)) (node (lf 15369789605) (lf 1130525563669954602) (lf 15369789605) (lf 15369789605)) (lf 3227975)) (node (node (lf 88521290481808) (lf 125355869110316) (lf 88521290481808) (lf 88521290481808)) (node (lf 58829040083011) (lf 136353669906516) (lf 58829040083011) (lf 58829040083011)) (node (lf 1941709) (lf 7305604282303086018568) (lf 1941709) (lf 1941709)) (lf 3375485))) (node (node (node (lf 1155205) (lf 1026904284635496472) (lf 1155205) (lf 1155205)) (node (lf 24741897609229) (lf 1008916274136809526) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967005383) (lf 1130507969470382092) (lf 14967005383) (lf 14967005383)) (node (lf 2056411) (lf 891794097059708948) (lf 2056411) (lf 2056411))) (node (node (lf 9731940489) (lf 109955995058216) (lf 9731940489) (lf 9731940489)) (node (lf 34638307680295) (lf 123157785346106) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826911) (lf 16443179168) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 891817192172601406) (lf 3178789) (lf 3178789))) (node (node (lf 6789122479188201341064) (lf 15704342568) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15369576643) (lf 8486529204579442917448) (lf 15369576643) (lf 15369576643)) (node (lf 135805189808295) (lf 16443179088) (lf 135805189808295) (lf 135805189808295)) (lf 3424597)) (node (node (lf 15235080355) (lf 981886979388424244) (lf 15235080355) (lf 15235080355)) (node (lf 1053955576194228418) (lf 125359358771296) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1076488969238724782) (lf 7305703361494888349704) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 123154362794036))) (node (node (node (lf 79791760605869320014209030) (lf 7527172385566955733016) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 6936768500368374268044) (lf 1053958868151468086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426865737) (lf 1103472078591655956) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007229) (lf 87971265642522) (lf 2007229) (lf 2007229))) (node (node (lf 10403111059) (lf 1116994970222805032) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909034) (lf 1008918473160097856) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401457348688) (lf 101166076616740) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522861) (lf 130854232637528) (lf 3522861) (lf 3522861))) (node (node (lf 102265185853586) (lf 900814488306450476) (lf 102265185853586) (lf 102265185853586)) (node (lf 1026932878649868420) (lf 9150566957436944203852) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 66527500509225) (lf 134703462613062) (lf 66527500509225) (lf 66527500509225)) (lf 3490145)) (node (node (lf 125355869642914) (lf 1117002666804314164) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465227) (lf 138003608412254) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 999873891047030792) (lf 811091) (lf 811091)) (lf 1026930675263766600)))) (node (node (node (node (lf 286739) (lf 15033491552) (lf 286739) (lf 286739)) (node (lf 57727649128487) (lf 1053965465221333044) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750363153) (lf 134699301928968) (lf 53331750363153) (lf 53331750363153)) (node (lf 991349) (lf 855771899526365196) (lf 991349) (lf 991349))) (node (node (lf 94567664820356) (lf 8486529178191163850776) (lf 94567664820356) (lf 94567664820356)) (node (lf 16040468655) (lf 900822184887844922) (lf 16040468655) (lf 16040468655)) (node (lf 121510733439179) (lf 134702523662358) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260681) (lf 10738270296) (lf 3260681) (lf 3260681))) (node (node (lf 116558434312324) (lf 1008918473160097832) (lf 116558434312324) (lf 116558434312324)) (node (lf 35738356211759) (lf 1117018059967332416) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007363) (lf 137999850078246) (lf 15504007363) (lf 15504007363)) (lf 3244351)) (node (node (lf 10805829783) (lf 9150539918246993887276) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453641) (lf 8634085149367948017748) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 5460866824533992112136) (lf 1941613) (lf 1941613)) (lf 3359091))) (node (node (node (lf 872488965) (lf 1026904284635398168) (lf 872488965) (lf 872488965)) (node (lf 129205167038635) (lf 981886979388424246) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698569923) (lf 137999447851020) (lf 14698569923) (lf 14698569923)) (node (lf 13872496543863466164312) (lf 101165808386068) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695879) (lf 11543085096) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 8265096210403906191418) (lf 1466419) (lf 1466419)) (node (lf 6510321749) (lf 1130507970409906202) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 101166210547750) (lf 3277079) (lf 3277079))) (node (node (lf 48929945329673) (lf 1026943867054456872) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033746499) (lf 8486457146985404858440) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 1130507971886301232) (lf 61029942616135) (lf 61029942616135)) (lf 3195211)) (node (node (lf 1008894837821472912) (lf 136350985551916) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99739700883462732043010058) (lf 9150593986731289870426) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 87970057682952) (lf 15906480301) (lf 15906480301)) (lf 3473789))) (node (node (node (lf 73735) (lf 10200973336) (lf 73735) (lf 73735)) (node (lf 59926672416781) (lf 1117002666804314166) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966907031) (lf 134699570298892) (lf 14966907031) (lf 14966907031)) (node (lf 893021) (lf 81370840432660) (lf 893021) (lf 893021))) (node (node (lf 11879456905) (lf 125351036895272) (lf 11879456905) (lf 11879456905)) (node (lf 65425170161687) (lf 126456320278586) (lf 65425170161687) (lf 65425170161687)) (node (lf 1576312102422429726) (lf 138001461280830) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3211559) (lf 999903583229689918) (lf 3211559) (lf 3211559))) (node (node (lf 828750302635278472) (lf 981879282806980652) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 14295867593) (lf 9150620998433449492552) (lf 14295867593) (lf 14295867593)) (node (lf 1108012517094375590) (lf 138004682702958) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3178841)) (node (node (lf 1351717) (lf 112155286831156) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 9150639026026098540640) (lf 1679437) (lf 1679437)) (node (lf 140753462198448) (lf 101164197216264) (lf 140753462198448) (lf 140753462198448)) (lf 1105972))) (node (node (node (lf 900799099506311300) (lf 9150485864056349065240) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 1117012562409111606) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287234073) (lf 101165002874900) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445858999802391134396) (lf 84669375381530) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 14161240211) (lf 125351036977192) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648939) (lf 13690830912) (lf 103916399648939) (lf 103916399648939)) (node (lf 141302345490593) (lf 1130514568150859812) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309873) (lf 8191264204709729747014) (lf 3309873) (lf 3309873))) (node (node (lf 981886983952621714) (lf 7527172396562072010796) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1630279) (lf 8634085144969901506636) (lf 1630279) (lf 1630279)) (node (lf 59930564976683) (lf 134703462809670) (lf 59930564976683) (lf 59930564976683)) (lf 3424613)) (node (node (lf 1368103) (lf 1026932871938015284) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 1103466580228128776) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 6051198665889813790732) (lf 2023669) (lf 2023669)) (lf 13422362635)))) (node (node (node (node (lf 1106053) (lf 1117021359509012586) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 1053967664244621364) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396644407632502259728) (lf 134699302060040) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040053) (lf 738667310608580620) (lf 2040053) (lf 2040053))) (node (node (lf 112161729912964) (lf 128653061865496) (lf 112161729912964) (lf 112161729912964)) (node (lf 12819226791) (lf 1026922976333267002) (lf 12819226791) (lf 12819226791)) (node (lf 122610245001371) (lf 1130514567211335702) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 828759099465662500) (lf 3195149) (lf 3195149))) (node (node (lf 10256524826167014998022) (lf 1117004865827602472) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11732412989545260630046) (lf 1117021358502264896) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8634112179769926238370) (lf 1130500274902138922) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375425)) (node (node (lf 12819095707) (lf 8412724198492798189612) (lf 12819095707) (lf 12819095707)) (node (lf 57730333810761) (lf 8634103163766457532500) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693645) (lf 828743704423596040) (lf 7315693645) (lf 7315693645)) (lf 3408249))) (node (node (node (lf 2483134469) (lf 774702702281457688) (lf 2483134469) (lf 2483134469)) (node (lf 1053937981860438178) (lf 1116994970222805046) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 51133264076821) (lf 1103473177566429196) (lf 51133264076821) (lf 51133264076821)) (node (lf 140754200477940) (lf 999887088139354132) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 927837191354318982) (lf 116553870114856) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3959873587) (lf 9150539925943575281722) (lf 3959873587) (lf 3959873587)) (node (lf 761941) (lf 137999044706330) (lf 761941) (lf 761941)) (node (lf 3244315) (lf 855785095679164458) (lf 3244315) (lf 3244315))) (node (node (lf 101715094462613) (lf 1035953265466703912) (lf 101715094462613) (lf 101715094462613)) (node (lf 1728707) (lf 8265123239698251857992) (lf 1728707) (lf 1728707)) (node (lf 108203214782563847118798886) (lf 138000521166896) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490125)) (node (node (lf 2885984291) (lf 116553870131252) (lf 2885984291) (lf 2885984291)) (node (lf 113813212455107) (lf 125358956118106) (lf 113813212455107) (lf 113813212455107)) (node (lf 1648378493627121710) (lf 828752500516749320) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 83571943735320))) (node (node (node (lf 1122439) (lf 7379535382582227583000) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 1008918473160097846) (lf 97318390292645) (lf 97318390292645)) (node (lf 122059885166742) (lf 999876091345354764) (lf 122059885166742) (lf 122059885166742)) (node (lf 2056413) (lf 828753600967917590) (lf 2056413) (lf 2056413))) (node (node (lf 1543675923) (lf 442408) (lf 1543675923) (lf 1543675923)) (node (lf 1515672) (lf 918844280247222336) (lf 1515672) (lf 1515672)) (node (lf 15101321375) (lf 16845635664) (lf 15101321375) (lf 15101321375)) (node (lf 3326247) (lf 108863999901766) (lf 3326247) (lf 3326247))) (node (node (lf 6107160603) (lf 1116987273641361452) (lf 6107160603) (lf 6107160603)) (node (lf 14295834757) (lf 136352864600136) (lf 14295834757) (lf 14295834757)) (node (lf 57731273498697) (lf 138001460625470) (lf 57731273498697) (lf 57731273498697)) (lf 3490139)) (node (node (lf 55528357437477) (lf 136347495432244) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249124504285802504266) (lf 126459138850916) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 17181802672) (lf 7453376393276635529224) (lf 17181802672) (lf 17181802672)) (lf 136348502523958))) (node (node (node (lf 221195) (lf 8412634115505134338072) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 1053965465221333046) (lf 3288719399) (lf 3288719399)) (node (lf 12691900403601361141784) (lf 1130512368053829652) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3187075) (lf 104465953980478) (lf 3187075) (lf 3187075))) (node (node (lf 3556974613) (lf 524328) (lf 3556974613) (lf 3556974613)) (node (lf 105015911276699) (lf 1053958868151468096) (lf 105015911276699) (lf 105015911276699)) (node (lf 1153045214564941984) (lf 1103503965503078436) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3473717) (lf 108858631192646) (lf 3473717) (lf 3473717))) (node (node (lf 156136825372692) (lf 8633977040986658373676) (lf 156136825372692) (lf 156136825372692)) (node (lf 12027736546106405347334) (lf 9150611993433217990732) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 109412288176133265261609034) (lf 138002265997386) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359079)) (node (node (lf 88859811084653856798556166) (lf 1008922871206674484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731143) (lf 1130493675550572552) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 828743704692031500) (lf 2007219) (lf 2007219)) (lf 981901276059746388))))) (node (node (node (node (node (lf 90117) (lf 1117009264881107028) (lf 90117) (lf 90117)) (node (lf 126455045701766) (lf 14227767348) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966972615) (lf 1130507969201946632) (lf 14966972615) (lf 14966972615)) (node (lf 2056419) (lf 666609716570521612) (lf 2056419) (lf 2056419))) (node (node (lf 5167489029) (lf 8634031073187070640152) (lf 5167489029) (lf 5167489029)) (node (lf 7449468971) (lf 1117018059967332406) (lf 7449468971) (lf 7449468971)) (node (lf 52232909840411) (lf 134700913049622) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326211) (lf 122058140024926) (lf 3326211) (lf 3326211))) (node (node (lf 117108257235091) (lf 1026930672914726952) (lf 117108257235091) (lf 117108257235091)) (node (lf 9224227824150619963546) (lf 1053962166686400576) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7181475939) (lf 1130496976098770982) (lf 7181475939) (lf 7181475939)) (lf 3424567)) (node (node (lf 2080595991) (lf 8486421102795223040044) (lf 2080595991) (lf 2080595991)) (node (lf 15503794375) (lf 128656551526476) (lf 15503794375) (lf 15503794375)) (node (lf 131407411962027) (lf 16442523728) (lf 131407411962027) (lf 131407411962027)) (lf 3162479))) (node (node (node (lf 1335431) (lf 837753097467265048) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 1117021358502264884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1745107) (lf 666609718919331852) (lf 1745107) (lf 1745107)) (node (lf 8121147447) (lf 101164465651724) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 918828887084204072) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 8265042167208377647162) (lf 35737416605737) (lf 35737416605737)) (node (lf 9224362949183415074970) (lf 137999447965722) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244303) (lf 828755801064947750) (lf 3244303) (lf 3244303))) (node (node (lf 10671562903) (lf 1053958868151468072) (lf 10671562903) (lf 10671562903)) (node (lf 12819218590) (lf 8265060189303468556360) (lf 12819218590) (lf 12819218590)) (node (lf 13134604255219359170596) (lf 1130514568553513002) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 8486529189186280128556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490503816) (lf 126458065109076) (lf 13490503816) (lf 13490503816)) (node (lf 15906726093) (lf 828744803935240200) (lf 15906726093) (lf 15906726093)) (lf 3539321))) (node (node (node (lf 1122437) (lf 83567179104280) (lf 1122437) (lf 1122437)) (node (lf 26941055131685) (lf 918844280247222326) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916693) (lf 138001058463756) (lf 14295916693) (lf 14295916693)) (node (lf 1007707) (lf 101165002588180) (lf 1007707) (lf 1007707))) (node (node (lf 3288473609) (lf 128649974415400) (lf 3288473609) (lf 3288473609)) (node (lf 1387172460461703188) (lf 9150566947541339553850) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101305045) (lf 134701315784742) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 101166881636400) (lf 3440925) (lf 3440925))) (node (node (lf 101715631349909) (lf 1117019159478976552) (lf 101715631349909) (lf 101715631349909)) (node (lf 15235375299) (lf 8634085142770878251080) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 134703463465030) (lf 135805726941383) (lf 135805726941383)) (lf 3342673)) (node (node (lf 15235063971) (lf 136347495350324) (lf 15235063971) (lf 15235063971)) (node (lf 129207314800843) (lf 8486529217773582450784) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 747672311913824264) (lf 16040943791) (lf 16040943791)) (lf 116557292929064))) (node (node (node (lf 79790579942186610048679940) (lf 102264782405656) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103915728511141) (lf 981901273039798326) (lf 103915728511141) (lf 103915728511141)) (node (lf 53332287332425) (lf 1130534357749841932) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105533) (lf 101165808435226) (lf 2105533) (lf 2105533))) (node (node (lf 10403094675) (lf 1008908577555300392) (lf 10403094675) (lf 10403094675)) (node (lf 16644513944) (lf 1117002666804314176) (lf 16644513944) (lf 16644513944)) (node (lf 53332690018385) (lf 138004682506350) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309867) (lf 12348883024) (lf 3309867) (lf 3309867))) (node (node (lf 120407194820755) (lf 1026915279751790636) (lf 120407194820755) (lf 120407194820755)) (node (lf 15369674885) (lf 9150539935839179931724) (lf 15369674885) (lf 15369674885)) (node (lf 66527500738633) (lf 1130534361105285182) (lf 66527500738633) (lf 66527500738633)) (lf 3342687)) (node (node (lf 125905692565667) (lf 1026930672914726964) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832738445) (lf 136354877866086) (lf 14832738445) (lf 14832738445)) (node (lf 1007715) (lf 74772696924168) (lf 1007715) (lf 1007715)) (lf 136348502523968)))) (node (node (node (node (lf 155659) (lf 1026943869403299936) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 14630469684) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750412365) (lf 1130514566271811592) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859763) (lf 7453178237092054122508) (lf 1859763) (lf 1859763))) (node (node (lf 112709673787525) (lf 8486511163792654336024) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702699) (lf 1117021358502264886) (lf 11879702699) (lf 11879702699)) (node (lf 104576584816600607743361050) (lf 1130494776001740822) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 108862389289030) (lf 3178761) (lf 3178761))) (node (node (lf 116558434312338) (lf 13422362664) (lf 116558434312338) (lf 116558434312338)) (node (lf 12685099180) (lf 1117015860944044096) (lf 12685099180) (lf 12685099180)) (node (lf 15369789635) (lf 1130512369261789222) (lf 15369789635) (lf 15369789635)) (lf 3440955)) (node (node (lf 6375596055) (lf 8412670155297269645356) (lf 6375596055) (lf 6375596055)) (node (lf 1646665) (lf 119860995244116) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234498218) (lf 138004682096728) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3309935))) (node (node (node (lf 1597603) (lf 954846689523728408) (lf 1597603) (lf 1597603)) (node (lf 129204361732267) (lf 900822184887795766) (lf 129204361732267) (lf 129204361732267)) (node (lf 1794259) (lf 693631316683603980) (lf 1794259) (lf 1794259)) (node (lf 2023655) (lf 855760901994168332) (lf 2023655) (lf 2023655))) (node (node (lf 1695889) (lf 1035922479140667432) (lf 1695889) (lf 1695889)) (node (lf 11879702701) (lf 8633995063081749282874) (lf 11879702701) (lf 11879702701)) (node (lf 6241869909) (lf 1130496975293464602) (lf 6241869909) (lf 6241869909)) (node (lf 3162391) (lf 891813892429758502) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 1053962166686400552) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028272) (lf 112163608428616) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676901) (lf 134701583761450) (lf 15906676901) (lf 15906676901)) (lf 3260743)) (node (node (lf 1008894837821472912) (lf 126455380754476) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 58829979623499) (lf 8412724223781565628506) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941677) (lf 693629116385280008) (lf 1941677) (lf 1941677)) (lf 3391869))) (node (node (node (lf 11074183301) (lf 1035911484024455192) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 1026930672914726966) (lf 59926403964965) (lf 59926403964965)) (node (lf 14967005335) (lf 891789700288266252) (lf 14967005335) (lf 14967005335)) (node (lf 2056379) (lf 909808494495481876) (lf 2056379) (lf 2056379))) (node (node (lf 10805715085) (lf 112155286749224) (lf 10805715085) (lf 10805715085)) (node (lf 34638307680279) (lf 8486529196882861523002) (lf 34638307680279) (lf 34638307680279)) (node (lf 12913153249393756454942) (lf 12349341819) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195173) (lf 909831590682116158) (lf 3195173) (lf 3195173))) (node (node (lf 720660063086346376) (lf 16643981352) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14295867587) (lf 9150611991234194735176) (lf 14295867587) (lf 14295867587)) (node (lf 1108016365720846534) (lf 16443179096) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3473749)) (node (node (lf 12013887651) (lf 1026922976333217844) (lf 12013887651) (lf 12013887651)) (node (lf 1053962173398221003) (lf 8634112177562782056544) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16040960177) (lf 792708308187611144) (lf 16040960177) (lf 16040960177)) (lf 125353386082356))) (node (node (node (lf 110511187435657) (lf 7822320290746845429784) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709976289488486564) (lf 1117009263874179126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933972287513) (lf 738671711003901972) (lf 48933972287513) (lf 48933972287513)) (node (lf 1941725) (lf 828753601236353050) (lf 1941725) (lf 1941725))) (node (node (lf 12013723795) (lf 12482723880) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 1026932871938015296) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457315920) (lf 1103490771363348516) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178801) (lf 130854232637544) (lf 3178801) (lf 3178801))) (node (node (lf 119857371898002) (lf 1053936877918748716) (lf 119857371898002) (lf 119857371898002)) (node (lf 1026937276696379524) (lf 119860458373196) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 1925227) (lf 138001997496390) (lf 1925227) (lf 1925227)) (lf 3514795)) (node (node (lf 1026915284114751620) (lf 13422362676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465223) (lf 1130480481410842632) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 5534689831825006821388) (lf 811059) (lf 811059)) (lf 1053952273028038728)))) (node (node (node (node (lf 548883) (lf 1117018060974129252) (lf 548883) (lf 548883)) (node (lf 57727112241161) (lf 1117015860944044084) (lf 57727112241161) (lf 57727112241161)) (node (lf 101553310987325458780586000) (lf 137997836812296) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958565) (lf 891800696545394700) (lf 958565) (lf 958565))) (node (node (lf 112159850864772) (lf 9150611964845915668504) (lf 112159850864772) (lf 112159850864772)) (node (lf 11745452199) (lf 918836583665762362) (lf 11745452199) (lf 11745452199)) (node (lf 121510733373595) (lf 1130507970141470742) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 6494001601647080685604) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 1026932871938015272) (lf 1237015) (lf 1237015)) (node (lf 35738356211743) (lf 15301640256) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007331) (lf 1130525563401519142) (lf 15504007331) (lf 15504007331)) (lf 3277119)) (node (node (lf 12819112095) (lf 116559775957036) (lf 12819112095) (lf 12819112095)) (node (lf 57730333745223) (lf 9150593983432754987092) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742821) (lf 720652915320127496) (lf 7315742821) (lf 7315742821)) (lf 3391859))) (node (node (node (lf 1409359877) (lf 1035911484024356888) (lf 1409359877) (lf 1409359877)) (node (lf 129205167055019) (lf 1026922976333217846) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698569875) (lf 1103472078054785036) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583272) (lf 855771900063236116) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433759) (lf 3624304680) (lf 1433759) (lf 1433759)) (node (lf 3691421747) (lf 8412670162993851039802) (lf 3691421747) (lf 3691421747)) (node (lf 6510321741) (lf 1103490770692259866) (lf 6510321741) (lf 6510321741)) (node (lf 3293463) (lf 999900283486847014) (lf 3293463) (lf 3293463))) (node (node (lf 1261056275853246472) (lf 1035951066443415592) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 5570617411) (lf 8634031099575349706824) (lf 5570617411) (lf 5570617411)) (node (lf 61029942616103) (lf 1130512369932877872) (lf 61029942616103) (lf 61029942616103)) (lf 3342667)) (node (node (lf 123156108083344) (lf 102258474139700) (lf 123156108083344) (lf 123156108083344)) (node (lf 99740291179273090748661770) (lf 123159932829786) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 87970057748488) (lf 1957999) (lf 1957999)) (lf 3506557))) (node (node (node (lf 188423) (lf 1026904284635512856) (lf 188423) (lf 188423)) (node (lf 59926403915789) (lf 13422362678) (lf 59926403915789) (lf 59926403915789)) (node (lf 16577716375) (lf 137998105182220) (lf 16577716375) (lf 16577716375)) (node (lf 1711434936395595868) (lf 999880487445659668) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 11879587985) (lf 126450682740776) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578662) (lf 9150639005135377612858) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321435) (lf 138001998151750) (lf 15101321435) (lf 15101321435)) (node (lf 3227943) (lf 104465953521726) (lf 3227943) (lf 3227943))) (node (node (lf 828750302635262088) (lf 1008900880973856812) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 15369609417) (lf 126457259802696) (lf 15369609417) (lf 15369609417)) (node (lf 1108016365720617126) (lf 1103490773108179006) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3227993)) (node (node (lf 29139809902627) (lf 116553870213172) (lf 29139809902627) (lf 29139809902627)) (node (lf 44535388921869) (lf 128657893703776) (lf 44535388921869) (lf 44535388921869)) (node (lf 15973843120) (lf 101164197281800) (lf 15973843120) (lf 15973843120)) (lf 102258474139655))) (node (node (node (lf 900803497552822404) (lf 109961363914776) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488437388) (lf 14630469686) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526963769369) (lf 1103486372243030036) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105593) (lf 101166076919844) (lf 2105593) (lf 2105593))) (node (node (lf 7748434236364146507923) (lf 126450682822696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648923) (lf 981901273039798336) (lf 103916399648923) (lf 103916399648923)) (node (lf 140752589668572) (lf 134701180911652) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375413) (lf 909835983359918150) (lf 3375413) (lf 3375413))) (node (node (lf 1812111373) (lf 7822320301741961707564) (lf 1812111373) (lf 1812111373)) (node (lf 12027628456416746422278) (lf 9150593979034708475980) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030076801067) (lf 138001997692998) (lf 61030076801067) (lf 61030076801067)) (lf 3457381)) (node (node (lf 56628540153895) (lf 1053954470104891444) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989323) (lf 1130488177992351752) (lf 6375989323) (lf 6375989323)) (node (lf 2056437) (lf 6124985642184786214924) (lf 2056437) (lf 2056437)) (lf 954875276826345483)))) (node (node (node (node (lf 1204357) (lf 16644104312) (lf 1204357) (lf 1204357)) (node (lf 57727649128457) (lf 1117018059967332404) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728595) (lf 137997836943368) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 828753600296828940) (lf 2007269) (lf 2007269))) (node (node (lf 253969) (lf 136349643374616) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 1116994970222854202) (lf 16040452263) (lf 16040452263)) (node (lf 120410684874907) (lf 137998776270870) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 792723701350400036) (lf 3244301) (lf 3244301))) (node (node (lf 10256632912558071889926) (lf 981901273039798312) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015844126878) (lf 15704342592) (lf 105015844126878) (lf 105015844126878)) (node (lf 1876069) (lf 138001058709546) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 14966579355) (lf 8486511174787770613804) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852041) (lf 9150611997831264501844) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693613) (lf 7305577260705321746440) (lf 7315693613) (lf 7315693613)) (lf 3424633))) (node (node (node (lf 2483200005) (lf 7379472332187444281368) (lf 2483200005) (lf 2483200005)) (node (lf 1053944579064430763) (lf 12482723894) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12544308438262711230546) (lf 1130494775330652172) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1153058410315284664) (lf 828752501322055700) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1187857) (lf 119852807651368) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 116560715481146) (lf 12550824099) (lf 12550824099)) (node (lf 761933) (lf 1130525562596212762) (lf 761933) (lf 761933)) (node (lf 3277083) (lf 101166478983210) (lf 3277083) (lf 3277083))) (node (node (lf 88520954929289) (lf 1053967664244621352) (lf 88520954929289) (lf 88520954929289)) (node (lf 1859779) (lf 8486484168583169130568) (lf 1859779) (lf 1859779)) (node (lf 108203214755541699262988326) (lf 1130525564072607792) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3178833)) (node (node (lf 2886000675) (lf 123151745204276) (lf 2886000675) (lf 2886000675)) (node (lf 120410416455883) (lf 9150621008329054142554) (lf 120410416455883) (lf 120410416455883)) (node (lf 1648378493358686254) (lf 738665112659066888) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 83571943833624))) (node (node (node (lf 1237127) (lf 7527109335172172431384) (lf 1237127) (lf 1237127)) (node (lf 103915728511147) (lf 1026932871938015286) (lf 103915728511147) (lf 103915728511147)) (node (lf 135254830104726) (lf 1130525561656688652) (lf 135254830104726) (lf 135254830104726)) (node (lf 2056381) (lf 828755799991205910) (lf 2056381) (lf 2056381))) (node (node (lf 1812111379) (lf 102258876825640) (lf 1812111379) (lf 1812111379)) (node (lf 2031801) (lf 954873077803057216) (lf 2031801) (lf 2031801)) (node (lf 14967070927) (lf 16442982488) (lf 14967070927) (lf 14967070927)) (node (lf 3162411) (lf 108864000032838) (lf 3162411) (lf 3162411))) (node (node (lf 6107127827) (lf 11543150636) (lf 6107127827) (lf 6107127827)) (node (lf 15369576581) (lf 8265096220299510841420) (lf 15369576581) (lf 15369576581)) (node (lf 57731273498665) (lf 138001460691006) (lf 57731273498665) (lf 57731273498665)) (lf 3162463)) (node (node (lf 55528894308389) (lf 524340) (lf 55528894308389) (lf 55528894308389)) (node (lf 12249124504285601153036) (lf 9150639028225121796196) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1007735) (lf 891787498379329544) (lf 1007735) (lf 1007735)) (lf 1105974))) (node (node (node (lf 352267) (lf 112160387203096) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 1117015860944044086) (lf 4228259887) (lf 4228259887)) (node (lf 1794139) (lf 1130514567077117972) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 108864000491590) (lf 3195139) (lf 3195139))) (node (node (lf 5704458261) (lf 918844280247222312) (lf 5704458261) (lf 5704458261)) (node (lf 105015911211163) (lf 1117009263874179136) (lf 105015911211163) (lf 105015911211163)) (node (lf 140752589668512) (lf 1130525563267301412) (lf 140752589668512) (lf 140752589668512)) (node (lf 3506485) (lf 999910174259544138) (lf 3506485) (lf 3506485))) (node (node (lf 156136825372684) (lf 109962706092076) (lf 156136825372684) (lf 156136825372684)) (node (lf 12027736546106338197510) (lf 125358016593996) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 109412288176133265261609002) (lf 1130525565817438282) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3457383)) (node (node (lf 88859811120685952419553286) (lf 1026937269984591924) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449862223) (lf 1103473177297993736) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 7010429357724455305228) (lf 2056439) (lf 2056439)) (lf 1008922873824018516))))) (node (node (node (node (node (lf 155653) (lf 14227767303) (lf 155653) (lf 155653)) (node (lf 126455515504774) (lf 1008926169741606964) (lf 126455515504774) (lf 126455515504774)) (node (lf 16040714439) (lf 1103490769484300296) (lf 16040714439) (lf 16040714439)) (node (lf 2056403) (lf 8191020978444014092300) (lf 2056403) (lf 2056403))) (node (node (lf 5167751181) (lf 9150539907251877609496) (lf 5167751181) (lf 5167751181)) (node (lf 4228243495) (lf 15301640246) (lf 4228243495) (lf 4228243495)) (node (lf 50033349713947) (lf 137999447932950) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 12349341800) (lf 3449251) (lf 3449251))) (node (node (lf 117108257235077) (lf 1035937872303685672) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224218816401005428890) (lf 1117012562409111616) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7181492323) (lf 134702523793446) (lf 7181492323) (lf 7181492323)) (lf 3522871)) (node (node (lf 4228112411) (lf 8633995055385167888428) (lf 4228112411) (lf 4228112411)) (node (lf 15503777987) (lf 136353133035596) (lf 15503777987) (lf 15503777987)) (node (lf 131407411765419) (lf 16845176912) (lf 131407411765419) (lf 131407411765419)) (lf 3211631))) (node (node (node (lf 1597575) (lf 83567179005976) (lf 1597575) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 15704342580) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698586323) (lf 1130484879725854732) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 101164465717260) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187975) (lf 954857684640038952) (lf 1187975) (lf 1187975)) (node (lf 35737416572945) (lf 8412616119798322495546) (lf 35737416572945) (lf 35737416572945)) (node (lf 9224371956382669815962) (lf 1103472078994309146) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260687) (lf 828759099599880230) (lf 3260687) (lf 3260687))) (node (node (lf 10671546515) (lf 1117009263874179112) (lf 10671546515) (lf 10671546515)) (node (lf 105015844126878) (lf 8486421118188385828936) (lf 105015844126878) (lf 105015844126878)) (node (lf 13134604257418382426148) (lf 138000118448170) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3162439)) (node (node (lf 123705863954585) (lf 8634103141776224976940) (lf 123705863954585) (lf 123705863954585)) (node (lf 1663051) (lf 9150639019429028773972) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 7305586267904576503816) (lf 15906726061) (lf 15906726061)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 918817891967991832) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 954873077803057206) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832803989) (lf 1103486371706159116) (lf 14832803989) (lf 14832803989)) (node (lf 1007675) (lf 101165002719252) (lf 1007675) (lf 1007675))) (node (node (lf 5435957257) (lf 136347495333928) (lf 5435957257) (lf 5435957257)) (node (lf 11363716796102272647188) (lf 119859250413626) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101305037) (lf 137999850668070) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 101166881767472) (lf 3490077) (lf 3490077))) (node (node (lf 101715094446217) (lf 15435874344) (lf 101715094446217) (lf 101715094446217)) (node (lf 13758963907) (lf 9150593976835685220424) (lf 13758963907) (lf 13758963907)) (node (lf 135805726941351) (lf 134703731900490) (lf 135805726941351) (lf 135805726941351)) (lf 3342675)) (node (node (lf 11476983971) (lf 442420) (lf 11476983971) (lf 11476983971)) (node (lf 129207314768067) (lf 8634103170363527299168) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040911055) (lf 6494019600652427411464) (lf 16040911055) (lf 16040911055)) (lf 109960223064116))) (node (node (node (lf 79791760533807327459983364) (lf 954846689523925016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 1008922871206674486) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769429) (lf 134700913033236) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007277) (lf 855771900465889306) (lf 2007277) (lf 2007277))) (node (node (lf 12013707411) (lf 1026922976333217832) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 13422362688) (lf 1531963) (lf 1531963)) (node (lf 53332555800657) (lf 1130500274499485732) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326251) (lf 122058139484248) (lf 3326251) (lf 3326251))) (node (node (lf 120409073901723) (lf 11543167020) (lf 120409073901723) (lf 120409073901723)) (node (lf 1026937276964864194) (lf 116561923440716) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 66527500738601) (lf 1103492972668338246) (lf 66527500738601) (lf 66527500738601)) (lf 3408225)) (node (node (lf 125905692565637) (lf 1035937872303685684) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062970472097464460) (lf 136355146301546) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1007699) (lf 74773770665992) (lf 1007699) (lf 1007699)) (lf 954873081225707592)))) (node (node (node (node (lf 286731) (lf 1053965467167572064) (lf 286731) (lf 286731)) (node (lf 57727112241189) (lf 1026943867054456884) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412361) (lf 134699301863432) (lf 53331750412361) (lf 53331750412361)) (node (lf 1728691) (lf 738678309214519308) (lf 1728691) (lf 1728691))) (node (node (lf 112711552868493) (lf 9150593950447406153752) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 15704342582) (lf 11879702695) (lf 11879702695)) (node (lf 122610379350219) (lf 1130496975025029142) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211529) (lf 108862389420102) (lf 3211529) (lf 3211529))) (node (node (lf 954846693886673028) (lf 954875276826345512) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564735) (lf 15033172032) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 1130514568285077542) (lf 15369789603) (lf 15369789603)) (lf 3506491)) (node (node (lf 6375858207) (lf 8486457131592242069548) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852103) (lf 8412724220483030745172) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224444023324234301610) (lf 138003608305758) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342703))) (node (node (node (lf 873787397950718084) (lf 981868287690604568) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102815948431523) (lf 918836583665713206) (lf 102815948431523) (lf 102815948431523)) (node (lf 1728707) (lf 1130488178260787212) (lf 1728707) (lf 1728707)) (node (lf 2039929) (lf 828744804740546580) (lf 2039929) (lf 2039929))) (node (node (lf 1302663) (lf 1053936877918584872) (lf 1302663) (lf 1302663)) (node (lf 11879686289) (lf 9150503897146556252218) (lf 11879686289) (lf 11879686289)) (node (lf 6241869901) (lf 134702523695130) (lf 6241869901) (lf 6241869901)) (node (lf 3211543) (lf 909828290939273254) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346069) (lf 1117012562409111592) (lf 48929945346069) (lf 48929945346069)) (node (lf 21475369008) (lf 8265096218100487585864) (lf 21475369008) (lf 21475369008)) (node (lf 1099008066820260004) (lf 138000118644778) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293511)) (node (node (lf 123156108132504) (lf 9150638997438796218412) (lf 123156108132504) (lf 123156108132504)) (node (lf 58829979639883) (lf 8486511200076538052698) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676941) (lf 101165808287752) (lf 15906676941) (lf 15906676941)) (lf 3416479))) (node (node (node (lf 1220741) (lf 1053925882802372632) (lf 1220741) (lf 1220741)) (node (lf 26941055082509) (lf 1035937872303685686) (lf 26941055082509) (lf 26941055082509)) (node (lf 14161600663) (lf 1130512367516958732) (lf 14161600663) (lf 14161600663)) (node (lf 1007725) (lf 909808495569223700) (lf 1007725) (lf 1007725))) (node (node (lf 11879456909) (lf 116553870131240) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 125356808634426) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913153249393756454942) (lf 134702926397502) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227941) (lf 104465953325118) (lf 3227941) (lf 3227941))) (node (node (lf 828750302635278484) (lf 94561624293420) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15369609411) (lf 125357748158536) (lf 15369609411) (lf 15369609411)) (node (lf 1108016365720846502) (lf 16443179112) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490133)) (node (node (lf 15235113123) (lf 1053944574500094004) (lf 15235113123) (lf 15235113123)) (node (lf 1053962173263995074) (lf 9150621011627589025888) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 17248936113) (lf 855785093397463048) (lf 17248936113) (lf 17248936113)) (lf 128651921014836))) (node (node (node (lf 684626317392527492) (lf 8265042148516679974936) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8707655931444491223180) (lf 14227767350) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526426865689) (lf 1130496974890811412) (lf 66526426865689) (lf 66526426865689)) (node (lf 1941693) (lf 765696606027989018) (lf 1941693) (lf 1941693))) (node (node (lf 14161207443) (lf 109955995140136) (lf 14161207443) (lf 14161207443)) (node (lf 11585104749883086422042) (lf 1053954470104891456) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401323098192) (lf 1130512369127571492) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3211569) (lf 104460584615998) (lf 3211569) (lf 3211569))) (node (node (lf 119859250970779) (lf 1116987273641459756) (lf 119859250970779) (lf 119859250970779)) (node (lf 1026937276964814980) (lf 8412724216084984234060) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 61030211084331) (lf 138001997561926) (lf 61030211084331) (lf 61030211084331)) (lf 3375461)) (node (node (lf 125355399856260) (lf 954875276826345524) (lf 125355399856260) (lf 125355399856260)) (node (lf 6376005711) (lf 1103463281693196296) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 5682263784414951669772) (lf 679987) (lf 679987)) (lf 13422362631)))) (node (node (node (node (lf 548899) (lf 15436144742) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 15033172020) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396576851988690042896) (lf 1103503963624030216) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958549) (lf 87970326118412) (lf 958549) (lf 958549))) (node (node (lf 918828891648401540) (lf 125354526933016) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819226795) (lf 954865381221597242) (lf 12819226795) (lf 12819226795)) (node (lf 122610245066955) (lf 1103490770423824406) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 828753601907441700) (lf 3326217) (lf 3326217))) (node (node (lf 30238650343447) (lf 1035940071326973992) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638576148527) (lf 1053968763756265536) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772442819) (lf 137999850209318) (lf 15772442819) (lf 15772442819)) (lf 3309887)) (node (node (lf 14966595743) (lf 8634058105779951190060) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964745) (lf 123159530176596) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742797) (lf 7305541231908302716936) (lf 7315742797) (lf 7315742797)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 1116976278524985368) (lf 2483101701) (lf 2483101701)) (node (lf 129205167022243) (lf 1035930175722176566) (lf 129205167022243) (lf 129205167022243)) (node (lf 1744981) (lf 738667312957390860) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583256) (lf 891800697082265620) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695903) (lf 109955995041832) (lf 1695903) (lf 1695903)) (node (lf 3959857203) (lf 8486457139288823463994) (lf 3959857203) (lf 3959857203)) (node (lf 794717) (lf 1130512368456482842) (lf 794717) (lf 794717)) (node (lf 3424537) (lf 101166210678822) (lf 3424537) (lf 3424537))) (node (node (lf 88520954929301) (lf 1117015860944044072) (lf 88520954929301) (lf 88520954929301)) (node (lf 1630403) (lf 9150539933640156676168) (lf 1630403) (lf 1630403)) (node (lf 57731273252903) (lf 1130514568956166192) (lf 57731273252903) (lf 57731273252903)) (lf 3391821)) (node (node (lf 1335331) (lf 109955995058228) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855918090) (lf 8634103167064992415834) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1648378493627318318) (lf 6125057697579801018376) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3539325))) (node (node (node (lf 319495) (lf 1053925882802389016) (lf 319495) (lf 319495)) (node (lf 11068532859376786292772) (lf 954875276826345526) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16577519767) (lf 134699570364428) (lf 16577519767) (lf 16577519767)) (node (lf 2105595) (lf 81370840498196) (lf 2105595) (lf 2105595))) (node (node (lf 792721505079361672) (lf 128649974431784) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11437512784544503578646) (lf 128655343566906) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025195727) (lf 138002266587210) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 1071961177267748926) (lf 3260711) (lf 3260711))) (node (node (lf 1269787) (lf 1026915279751774252) (lf 1269787) (lf 1269787)) (node (lf 13758963845) (lf 9150639012831959007304) (lf 13758963845) (lf 13758963845)) (node (lf 9076870067985174806694) (lf 1130512370872401982) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277145)) (node (node (lf 29140078338083) (lf 125351036977204) (lf 29140078338083) (lf 29140078338083)) (node (lf 59928551710733) (lf 136354475212896) (lf 59928551710733) (lf 59928551710733)) (node (lf 140753462198448) (lf 101164197412872) (lf 140753462198448) (lf 140753462198448)) (lf 112155286749191))) (node (node (node (lf 900803498022609030) (lf 7822338305145354944536) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1433647) (lf 1026943867054456886) (lf 1433647) (lf 1433647)) (node (lf 66526426767385) (lf 1130507970007253012) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249018081) (lf 90170691747876) (lf 17249018081) (lf 17249018081))) (node (node (lf 1220629) (lf 128649974513704) (lf 1220629) (lf 1220629)) (node (lf 103916399583387) (lf 1008922871206674496) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709958095008) (lf 137999715794980) (lf 123709958095008) (lf 123709958095008)) (node (lf 3391797) (lf 108857557385286) (lf 3391797) (lf 3391797))) (node (node (lf 6241345557) (lf 8265042159511796252716) (lf 6241345557) (lf 6241345557)) (node (lf 98531217785703672605851654) (lf 123158993305676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 1130534361642156102) (lf 61030076604459) (lf 61030076604459)) (lf 3506533)) (node (node (lf 56628540203047) (lf 1117004865827602484) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449731147) (lf 134700912934920) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 6272559594774731063308) (lf 2007267) (lf 2007267)) (lf 1008918473160097803)))) (node (node (node (node (lf 1335429) (lf 774702701744554008) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 15301640244) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 1130534357481406472) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 7010510422517748121612) (lf 2007253) (lf 2007253))) (node (node (lf 647185) (lf 94561490010152) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 12482773050) (lf 16040583343) (lf 16040583343)) (node (lf 9224371956933029675210) (lf 1130525562327777302) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326221) (lf 855785095276511268) (lf 3326221) (lf 3326221))) (node (node (lf 10256632915856673923078) (lf 1008922871206674472) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819316910) (lf 16643981376) (lf 12819316910) (lf 12819316910)) (node (lf 59930430971941) (lf 1130507971483648042) (lf 59930430971941) (lf 59930430971941)) (lf 3440961)) (node (node (lf 12819095703) (lf 8634085127377715462188) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874249) (lf 125358553464916) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315497005) (lf 666607517010395144) (lf 7315497005) (lf 7315497005)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 7527046284777389129752) (lf 9463472261) (lf 9463472261)) (node (lf 1053944578930204834) (lf 109955995140150) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 102762974726248130400632852) (lf 765688910721662988) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905708437688) (lf 828753600833699860) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1140957193) (lf 123151745187880) (lf 1140957193) (lf 1140957193)) (node (lf 12550824083) (lf 8265123232001670463546) (lf 12550824083) (lf 12550824083)) (node (lf 15101305051) (lf 1130534358689366042) (lf 15101305051) (lf 15101305051)) (node (lf 3293467) (lf 999900283755282474) (lf 3293467) (lf 3293467))) (node (node (lf 101715631349911) (lf 1117018059967332392) (lf 101715631349911) (lf 101715631349911)) (node (lf 13624729795) (lf 119860189937736) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526599) (lf 134702926594110) (lf 131407143526599) (lf 131407143526599)) (lf 3211601)) (node (node (lf 11208532131) (lf 125351036895284) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 126458467762266) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503516619794991923246) (lf 6494001586253917896712) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 954846692946640920))) (node (node (node (lf 1368199) (lf 7822257240352062128152) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 1053954470104891446) (lf 97318390292621) (lf 97318390292621)) (node (lf 135254024700054) (lf 134699570495500) (lf 135254024700054) (lf 135254024700054)) (node (lf 2105589) (lf 855785094336987158) (lf 2105589) (lf 2105589))) (node (node (lf 5570207763) (lf 900822184887795752) (lf 5570207763) (lf 5570207763)) (node (lf 16644513944) (lf 1008916274136809536) (lf 16644513944) (lf 16644513944)) (node (lf 14967070879) (lf 134705073881182) (lf 14967070879) (lf 14967070879)) (node (lf 3195179) (lf 1071965575314260038) (lf 3195179) (lf 3195179))) (node (node (lf 6107389979) (lf 837764092583657516) (lf 6107389979) (lf 6107389979)) (node (lf 15369674957) (lf 8412670172889455689804) (lf 15369674957) (lf 15369674957)) (node (lf 66527500755017) (lf 1130525565012131902) (lf 66527500755017) (lf 66527500755017)) (lf 3211615)) (node (node (lf 55528894341157) (lf 918844280247222324) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124504285802504204) (lf 128658162139236) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 974947) (lf 891787498916200456) (lf 974947) (lf 974947)) (lf 954865384644313146))) (node (node (node (lf 614411) (lf 8265096191712208519192) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 15033172022) (lf 7449485359) (lf 7449485359)) (node (lf 52233044189211) (lf 134700107169812) (lf 52233044189211) (lf 52233044189211)) (node (lf 3252619) (lf 111063023747146) (lf 3252619) (lf 3252619))) (node (node (lf 46732801155093) (lf 954873077803057192) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816351084699) (lf 14227767360) (lf 102816351084699) (lf 102816351084699)) (node (lf 140752589652128) (lf 134701181108260) (lf 140752589652128) (lf 140752589652128)) (node (lf 3522869) (lf 111057654448202) (lf 3522869) (lf 3522869))) (node (node (lf 1279072873453092876) (lf 7822338316140471222316) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 13490512067) (lf 8634112166567665778764) (lf 13490512067) (lf 13490512067)) (node (lf 109412288176133265261412394) (lf 138002266128458) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3359083)) (node (node (lf 88859811120685952352403462) (lf 1035944469373550644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198023) (lf 1130494775062216712) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 7305577262904345001996) (lf 2023651) (lf 2023651)) (lf 1026937272333533268))))) (node (node (node (node (node (lf 286725) (lf 14228185172) (lf 286725) (lf 286725)) (node (lf 1035923583015338118) (lf 1026940568519524404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 1130512367248523272) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 666609717644263436) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017446539126980612) (lf 116558433779736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 1053968763756265526) (lf 7449468967) (lf 7449468967)) (node (lf 104576584825608357357961290) (lf 1103472078725873686) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3547567) (lf 130854233047150) (lf 3547567) (lf 3547567))) (node (node (lf 83572884127876) (lf 1053952271081603112) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224227823600260169882) (lf 14630469696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15504023779) (lf 138001058676774) (lf 15504023779) (lf 15504023779)) (lf 3359035)) (node (node (lf 6375596059) (lf 9150503889449974857772) (lf 6375596059) (lf 6375596059)) (node (lf 15503843527) (lf 8265123246295321624660) (lf 15503843527) (lf 15503843527)) (node (lf 129207851638955) (lf 138004682096720) (lf 129207851638955) (lf 129207851638955)) (lf 3260783))) (node (node (node (lf 1335443) (lf 900803493189976088) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 16643981364) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295916739) (lf 1103464381473275916) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 7305766414088694906892) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302673) (lf 1008900880973791272) (lf 1302673) (lf 1302673)) (node (lf 11215841098488869093392) (lf 109963645616186) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1810525) (lf 1130493676758532122) (lf 1810525) (lf 1810525)) (node (lf 3293455) (lf 792724800862027814) (lf 3293455) (lf 3293455))) (node (node (lf 711652314142883974) (lf 14227767336) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 175926223028272) (lf 8633995070778330677320) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134604257418583777316) (lf 138000118513706) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3211591)) (node (node (lf 123705863905425) (lf 9150611975841031946284) (lf 123705863905425) (lf 123705863905425)) (node (lf 50032947060803) (lf 128657088397396) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941733) (lf 720660611901636616) (lf 1941733) (lf 1941733)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 954846689523826712) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416811) (lf 981894675969933366) (lf 59926672416811) (lf 59926672416811)) (node (lf 1098999269653364884) (lf 855760903269236748) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056427) (lf 891794095985967124) (lf 2056427) (lf 2056427))) (node (node (lf 5436219409) (lf 426024) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461588500) (lf 8486511182484352008250) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832804045) (lf 138000119103530) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 855780693203468336) (lf 3522845) (lf 3522845))) (node (node (lf 101715631349897) (lf 1117021358502264872) (lf 101715631349897) (lf 101715631349897)) (node (lf 14295834819) (lf 123158724870216) (lf 14295834819) (lf 14295834819)) (node (lf 131407143297191) (lf 138002266783818) (lf 131407143297191) (lf 131407143297191)) (lf 3391829)) (node (node (lf 12013854883) (lf 102258876825652) (lf 12013854883) (lf 12013854883)) (node (lf 981897982156300482) (lf 9150612004428334268512) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16040911023) (lf 828759097586614280) (lf 16040911023) (lf 16040911023)) (lf 116557292929076))) (node (node (node (lf 79791760605864921497911300) (lf 10201071640) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915728511117) (lf 1026937269984591926) (lf 103915728511117) (lf 103915728511117)) (node (lf 53332287332377) (lf 137999447916564) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007261) (lf 891800697484918810) (lf 2007261) (lf 2007261))) (node (node (lf 14161191059) (lf 1035930175722176552) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 954875276826345536) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457348696) (lf 134702523777060) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457325) (lf 12348883032) (lf 3457325) (lf 3457325))) (node (node (lf 120409073868947) (lf 102266124582956) (lf 120409073868947) (lf 120409073868947)) (node (lf 954875284611940484) (lf 8265123241897275113548) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 57731139051561) (lf 1130514570432561222) (lf 57731139051561) (lf 57731139051561)) (lf 3440993)) (node (node (lf 94569074278532) (lf 1053952271081603124) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695823) (lf 138002266234954) (lf 1695823) (lf 1695823)) (node (lf 1007667) (lf 74773770731528) (lf 1007667) (lf 1007667)) (lf 1008916276754251848)))) (node (node (node (node (lf 548875) (lf 1117015861950873696) (lf 548875) (lf 548875)) (node (lf 26940786663433) (lf 1035951066443415604) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750395977) (lf 137997836746760) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056518695862450) (lf 101165808320524) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552835717) (lf 123155503644696) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 16643981366) (lf 12819243183) (lf 12819243183)) (node (lf 122610379350171) (lf 1130500273559961622) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227913) (lf 10738139216) (lf 3227913) (lf 3227913))) (node (node (lf 116558232961156) (lf 981896874993221672) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356244535) (lf 1053967664244621376) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772475619) (lf 137999850012710) (lf 15772475619) (lf 15772475619)) (lf 3522875)) (node (node (lf 10805829787) (lf 8634031084182186917932) (lf 10805829787) (lf 10805829787)) (node (lf 57729796874311) (lf 8486511196778003169364) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224435015574619766954) (lf 1130534363252768862) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3482023))) (node (node (node (lf 1089541) (lf 1008889885857480728) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 954865381221548086) (lf 129204227498147) (lf 129204227498147)) (node (lf 1728659) (lf 134700912967692) (lf 1728659) (lf 1728659)) (node (lf 66528440295513) (lf 738678309751390228) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1433735) (lf 1116987273641295912) (lf 1433735) (lf 1433735)) (node (lf 97318457409680) (lf 112162668904506) (lf 97318457409680) (lf 97318457409680)) (node (lf 761947) (lf 138001058578458) (lf 761947) (lf 761947)) (node (lf 3227927) (lf 101166210482214) (lf 3227927) (lf 3227927))) (node (node (lf 48929945346057) (lf 14630469672) (lf 48929945346057) (lf 48929945346057)) (node (lf 1597507) (lf 8412670170690432434248) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1130534359763107882) (lf 1892455) (lf 1892455)) (lf 3342663)) (node (node (lf 123156108132496) (lf 128654404042796) (lf 123156108132496) (lf 123156108132496)) (node (lf 58829979607107) (lf 8634085152666482901082) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676909) (lf 891800696276959240) (lf 15906676909) (lf 15906676909)) (lf 3441021))) (node (node (node (lf 1351813) (lf 1116976278525083672) (lf 1351813) (lf 1351813)) (node (lf 59926672416805) (lf 1053952271081603126) (lf 59926672416805) (lf 59926672416805)) (node (lf 16577716423) (lf 1130514566540247052) (lf 16577716423) (lf 16577716423)) (node (lf 1007709) (lf 81369766690836) (lf 1007709) (lf 1007709))) (node (node (lf 10805715081) (lf 123151745204264) (lf 10805715081) (lf 10805715081)) (node (lf 65425170161703) (lf 8634112156672061128762) (lf 65425170161703) (lf 65425170161703)) (node (lf 1576312652513787934) (lf 104464343064638) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3162407) (lf 104465953390654) (lf 3162407) (lf 3162407))) (node (node (lf 828746454143238280) (lf 918828887084269612) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15369674947) (lf 8634112164368642523208) (lf 15369674947) (lf 15369674947)) (node (lf 1071983720075411622) (lf 12349038696) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539285)) (node (node (lf 8338730055520019054755) (lf 12482723892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1053962173398212802) (lf 126458870415456) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 17181819116) (lf 891813890416492552) (lf 17181819116) (lf 17181819116)) (lf 136348502523956))) (node (node (node (lf 7379382255801213173892) (lf 8486403077401597247512) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709976289488486540) (lf 1008926169741606966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526963769417) (lf 134702523645972) (lf 66526963769417) (lf 66526963769417)) (node (lf 1810621) (lf 101165405241370) (lf 1810621) (lf 1810621))) (node (node (lf 12013756563) (lf 112155286831144) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559963) (lf 1117004865827602496) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212065) (lf 1103492970386636836) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244337) (lf 909835981749305414) (lf 3244337) (lf 3244337))) (node (node (lf 119859250946194) (lf 11543248940) (lf 119859250946194) (lf 119859250946194)) (node (lf 1026937276964864132) (lf 8486511192379956658252) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 59930565173291) (lf 1130525565549002822) (lf 59930565173291) (lf 59930565173291)) (lf 3391845)) (node (node (lf 125355869642884) (lf 1008918473160097844) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449747535) (lf 1130485978969063432) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 720657313635139596) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 13422878792)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15435874315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 1035953265466703924) (lf 57727649128485) (lf 57727649128485)) (node (lf 12396644407632502292496) (lf 1130525561388253192) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958517) (lf 828752500785184780) (lf 958517) (lf 958517))) (node (node (lf 112161729937549) (lf 9150620972045170425880) (lf 112161729937549) (lf 112161729937549)) (node (lf 16040452267) (lf 981886979388473402) (lf 16040452267) (lf 16040452267)) (node (lf 122610245066907) (lf 1130512368188047382) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 747687705076613156) (lf 3178765) (lf 3178765))) (node (node (lf 84022336846697872777953286) (lf 1053954470104891432) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96111964126363120197550110) (lf 15435874368) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772442787) (lf 1130534359494672422) (lf 15772442787) (lf 15772442787)) (lf 3350935)) (node (node (lf 10671579287) (lf 119858310889516) (lf 10671579287) (lf 10671579287)) (node (lf 57729259986953) (lf 8486529211176512684116) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742765) (lf 720657313366704136) (lf 7315742765) (lf 7315742765)) (lf 3375481))) (node (node (node (lf 1409392645) (lf 10200875032) (lf 1409392645) (lf 1409392645)) (node (lf 837765199746654370) (lf 1053944574500094006) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 48933972369429) (lf 1130493675819008012) (lf 48933972369429) (lf 48933972369429)) (node (lf 1693419988130267224) (lf 87970862989332) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695919) (lf 112155286732840) (lf 1695919) (lf 1695919)) (node (lf 3557187603) (lf 8634031091878768312378) (lf 3557187603) (lf 3557187603)) (node (lf 6241820749) (lf 1130514567479771162) (lf 6241820749) (lf 6241820749)) (node (lf 3195163) (lf 1071957877524906022) (lf 3195163) (lf 3195163))) (node (node (lf 84122774184073) (lf 15033172008) (lf 84122774184073) (lf 84122774184073)) (node (lf 1663171) (lf 116561655005256) (lf 1663171) (lf 1663171)) (node (lf 61029808136231) (lf 138000521101360) (lf 61029808136231) (lf 61029808136231)) (lf 3457357)) (node (node (lf 2617548835) (lf 112155286749236) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 9150612001129799385178) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503516619794991923246) (lf 6493992579054663139336) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3383707))) (node (node (node (lf 581639) (lf 10200989720) (lf 581639) (lf 581639)) (node (lf 11068532859376786243596) (lf 981896874993221686) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 135254830104774) (lf 76974069055500) (lf 135254830104774) (lf 135254830104774)) (node (lf 2056429) (lf 101165808402454) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 136347495350312) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 136351925076026) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321423) (lf 16442982480) (lf 15101321423) (lf 15101321423)) (node (lf 3309863) (lf 108863999836230) (lf 3309863) (lf 3309863))) (node (node (lf 3959676955) (lf 1053936877918650412) (lf 3959676955) (lf 3959676955)) (node (lf 15369674953) (lf 128656283091016) (lf 15369674953) (lf 15369674953)) (node (lf 66527500755045) (lf 1130514569895690302) (lf 66527500755045) (lf 66527500755045)) (lf 3359067)) (node (node (lf 29140078370853) (lf 128649974513716) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928820162573) (lf 9150621013826612281444) (lf 59928820162573) (lf 59928820162573)) (node (lf 17181819056) (lf 7305766411889671651336) (lf 17181819056) (lf 17181819056)) (lf 112155286749195))) (node (node (node (lf 106507) (lf 8043699234030272217112) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 1035951066443415606) (lf 3288719403) (lf 3288719403)) (node (lf 12691792317210304249880) (lf 1103490770289606676) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2105569) (lf 101166211137574) (lf 2105569) (lf 2105569))) (node (node (lf 3556941843) (lf 136347495432232) (lf 3556941843) (lf 3556941843)) (node (lf 105015911276715) (lf 1026937269984591936) (lf 105015911276715) (lf 105015911276715)) (node (lf 1153045214564941984) (lf 134701180977188) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424565) (lf 108858631127110) (lf 3424565) (lf 3424565))) (node (node (lf 156132396138508) (lf 8486403088396713525292) (lf 156132396138508) (lf 156132396138508)) (node (lf 12027736542807803314182) (lf 8634103159368411021388) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 58830516477995) (lf 138002265931850) (lf 58830516477995) (lf 58830516477995)) (lf 3539301)) (node (node (lf 88858040197222780681601030) (lf 13690830900) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989319) (lf 137999447818248) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 6493920523659648335884) (lf 2007251) (lf 2007251)) (lf 1117004866834595916)))) (node (node (node (node (lf 1597573) (lf 83566373699608) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 1117019159478976564) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107586627) (lf 666609718516678668) (lf 6107586627) (lf 6107586627)) (node (lf 2023543) (lf 7453250294686092181516) (lf 2023543) (lf 2023543))) (node (node (lf 647199) (lf 94561624227880) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 7822320309438543102010) (lf 1450033) (lf 1450033)) (node (lf 9224371956933029675162) (lf 137998776467478) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162383) (lf 101166076461092) (lf 3162383) (lf 3162383))) (node (node (lf 10256632915856606773254) (lf 1026937269984591912) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819316894) (lf 7822338331533634011208) (lf 12819316894) (lf 12819316894)) (node (lf 13134604257418583777378) (lf 1103490771766001706) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3506497)) (node (node (lf 14966579351) (lf 9150593961442522431532) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745161) (lf 8634112170965712289876) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941739) (lf 666607517547266056) (lf 1941739) (lf 1941739)) (lf 3473785))) (node (node (node (lf 10000343173) (lf 7822194189957278826520) (lf 10000343173) (lf 10000343173)) (node (lf 1053944579064422562) (lf 112155286831158) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12544308438262509879316) (lf 1130496974353940492) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056315) (lf 855785094202769428) (lf 2056315) (lf 2056315))) (node (node (lf 3288473613) (lf 125351036878888) (lf 3288473613) (lf 3288473613)) (node (lf 102266595197074) (lf 8412697184591615311930) (lf 102266595197074) (lf 102266595197074)) (node (lf 14832853205) (lf 134701181567012) (lf 14832853205) (lf 14832853205)) (node (lf 3375389) (lf 855777394668585002) (lf 3375389) (lf 3375389))) (node (node (lf 101715094462601) (lf 15301640232) (lf 101715094462601) (lf 101715094462601)) (node (lf 15235342531) (lf 8412724213885960978504) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 104465953677374) (lf 131407143526567) (lf 131407143526567)) (lf 3244369)) (node (node (lf 11476967587) (lf 126450682740788) (lf 11476967587) (lf 11476967587)) (node (lf 129206375243971) (lf 128657491050586) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040943847) (lf 828753600028393480) (lf 16040943847) (lf 16040943847)) (lf 1116976279532273688))) (node (node (node (lf 1630343) (lf 8412553050711841521688) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 1117004865827602486) (lf 95119232770189) (lf 95119232770189)) (node (lf 135254830006422) (lf 137998105378828) (lf 135254830006422) (lf 135254830006422)) (node (lf 2105581) (lf 101165136805910) (lf 2105581) (lf 2105581))) (node (node (lf 1812127763) (lf 918836583665713192) (lf 1812127763) (lf 1812127763)) (node (lf 16644513944) (lf 1026930672914726976) (lf 16644513944) (lf 16644513944)) (node (lf 1008928926708908190) (lf 138003608764510) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244331) (lf 111063023157322) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897410068490) (lf 918828887084285996) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14295867525) (lf 8486457149184428113996) (lf 14295867525) (lf 14295867525)) (node (lf 66527500754985) (lf 134702925938750) (lf 66527500754985) (lf 66527500754985)) (lf 3277151)) (node (node (lf 88253503491431971867082756) (lf 954873077803057204) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14832738507) (lf 136354743648356) (lf 14832738507) (lf 14832738507)) (node (lf 974931) (lf 891787499989942280) (lf 974931) (lf 974931)) (lf 12483354682))) (node (node (node (lf 1155085) (lf 8412670144302153367576) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 1035953265466703926) (lf 3154468903) (lf 3154468903)) (node (lf 51133398212635) (lf 137998642053140) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260675) (lf 12349341776) (lf 3260675) (lf 3260675))) (node (node (lf 3556941829) (lf 981894675969933352) (lf 3556941829) (lf 3556941829)) (node (lf 9224227824150620029098) (lf 1008926169741606976) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859683) (lf 137999715991588) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 6980042832) (lf 3359031) (lf 3359031))) (node (node (lf 156136825323532) (lf 8265060173910305767468) (lf 156136825323532) (lf 156136825323532)) (node (lf 13893181639) (lf 126457528238156) (lf 13893181639) (lf 13893181639)) (node (lf 109412288167125515646877738) (lf 1130534361910591562) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3457387)) (node (node (lf 95668720124038) (lf 1053958868151468084) (lf 95668720124038) (lf 95668720124038)) (node (lf 14966972619) (lf 1130496974085505032) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 7453151215494289850380) (lf 2023635) (lf 2023635)) (lf 1035944471588290644))))))
set_option maxRecDepth 524288 in
private def p34043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41f6323864b04ba08ea7fbcff7014541ee0df81e6a0f31a8405150778522173a83ad059065941ce323864b04b208f2838c14305c541be0b98c48a0db1a3c34d411781be045a835c2e704413e9602e8fa4a0d301ec110506785460cb2832c27304e20a2c11f50638c8e192c82b47098f5a1c22830c74320bf1c5c34e505d832a06ba82dc0cd04ca0aba7e4c0cd04ca3f2282cc79b0e39415e0e28293047d2136441884d01f627fa441c0f90202220a82ac28d03fd414e31990518ca61e643d687aaa09f17ec30284569e5741047954fa5851a3e92823cf7109cd3cae18f904719621924325816d022618140cd8f2aa09b188c31982d304220c9a825c60508b53e0e7fe86de8e0f3e0c383479b8f3a1e6a824c6a70145411e65881ef19251d1e3d68746a08b185c15a82c2a08708fc68e50419e66191c820830f163541063238a8c8d131a24383503f856a0b027cec6470c963e7281ec19906493e7611e823b004e02cc7ce503b8aae3c620f7c19703dd3ec60658fb0a07332ac2ba8cb6a06f033c09d806c9e4f3c9c5f95035880e137a819c64b033a0c927f9c0c91fe540c60de81e6a05f029c7d84f7f8c2e3dfa816c6550cae17627bfc2b51efd40ae111902981463f6436e46db8f4a1b6a813c0c900d9409632486471a463d8c69050238f2a1b4a347c7950d1d40860298118a03f192432383f507f234347b18d0a9ff3014c7fc4f7f85823dfc175501d8f6e1c1a80dc6490c8e3d8c6b546ed8dba1bb4153406f807e01ba80ccd0d0a6e359a34cc7a70d313ed67da82a69e3717bc3298f1b0f21405e6b584511b0140563d386dc9ff73fec369501380aa40227fbc69f0f4a1a5a367c04901291a061fa83f91acd19e636786d70cf21a04345872d1fed404635180a28cfb028c34f86a30cf219f434587291fef3fdc033500f8f2a1ca2806c05500ae342a805c1b5047d40260dd81f8a00f14dc802c33106f5400e013823ea0033d8c6b74fff80c6001408b46ed8f4e1bb27fec7950d5d3fee3ca86a29ff3028c351867d0d5e047a378c6810de13fde00483749feb01e403d8caa8d571e943554ff3807a02427e6c0531f993ece03180a31f661a2a7f8c05d03fd1aee3c486ba9f833f043674fef8306045a7f6c7a50d9d3fae02c806c9fd3192c1904fe78f4e1ada7f2c2731fc706fc11f4fe18f4a1c927efc3eb00ae061c7eec0a30d4619f439483729fb7028c35b8fd98f4e1a827ebc1931fab192c7e9c28f06413f463258fcf83260c827e6c0df1f97028c351867d0d5e04627e4c04701213f1e07081269f8b1ac43c486d49f87045c03186ab1f831e943454fbf8d021b5a7decf6308c13ede36b80a30d021a9a0f7c64b0c923eda0f4c1e9003a07ba7ddc64b0c9205b27dcc1bb03ed3ede07481709f6b028c3758fb38f4a1a7a7d8c04501213ebe324864707ee0fcc7d6cd751ec635fa7d5c6051e553ea605380a906493e9e02e82991f4b06f40ff407380b201ca7d1c05d053206f41004fa1803e3e7e01581e68f531ea43294f9d8c9619240b84f9b8cae19542e74f998c0a17ec1c4840308b53e5e30285fb08b90c7e325831d863e02cc18e4f958c96191c14e85c90e0b02d419046878d0e1c127bfcf7f0e0d3e4e30e863a8393071c0e4860e9f2312d42734f8f8c4215743184f8d82ba05e27c5c7990deb1eb437a46858f361a1438e83269f130a7c1934f878e3e0ca231cc6190ce618e27c2c1c300591a2634487189f071a2438c832885ab0ca416a8f818e321bfe3db86fe8def1bdc19486850e393dfe3db86f29efb0b0c7a6c6531e9a1bda31ac6110c691d6636187498f3a1d22386c7590ed61c323abc7b70ead3dee06982ae9ef31b0c7bbc79d0ded146601380290a313dd60e6829704713dce14982389ee31e6c3ce87669edf006c01483669edb07040df8f5c9ed70c047ae81bf1ed30a5411c4f6788a211240794f6580b203440364f2d867a3cb27b1c3fd067a0f3a7b0c0e1020d378e7b08de3071e37727b0cddf1bca0e4c6ed4f5f854e1b3c3d286ea860b192c18483049ebb192c1824f5b814e02ac26f463d8c5218f26efc399071a377a7acc05f0c560e22037c059019e050403740018012001400083eb071a0dcc08c872b1eaf1e243584f55832a137a7a9c0b100593d4630985271e9f194c3b88f4d8f3a1eba0e1c1c10386183a22cc62b08b2017c1fe83889e970ffc1e74f498c5218e27a3c0cf03223d1609d81a89e87173c2ec82911e83101c05c4f3f898a0f9279ec5fd0c12116a79dc3e9082d3ce60678191027606aa79bc0cf00b2051c036475b8f4a1d6a084c13501c204220d9c0a5015a06ba0d6c1b3014e06b24b6c96d06122a6a79ac0b3035d3cce323864b15a93cc602c80d100e13cbe20987250f4a1cea796c3fd078d3cae2fd845a88bf117c2ff84589e53195432c84fc9e4f302c2418c169e4b06540d44f238ca60c9c3d587ad0e353c8631184730c693c7e225814c9e3b12b432183ab0b2a121e24386530eae3c6e3db87a89e33184431985211e2f1e643b7c7ad0edd3c5632986e70f1e1ec2789c4c50ce13c4632184ad0756122a787c547040d3c36078816a9e1718242ff85510a960a6c0ff4f098c2215a423786369e0f184431186349e0b109c214802c9e07184431a85e105810ba632282b9061e0ba2103c1c50526081a318c6110c61) (ReplayFast.packedGroup 6 0x2d432380b30b9214bc0c08051072e0c7c6688d590322324c06f83790e4a1cac3d287890e761ac420c811909c204a40d650878d1e1cfa800c57515a93f8e3238fe29fff0a041738013002a057c1d7822683ff00ac0ff4fd186e217ec3028fb783220654230467d80a219f2168c3f50c92191c84683fb1f6d0b2e16882cb1e353ede1fc819519c934c67b18d7a8d031a046ba83f11afd243e34f80a28d4f1a9c0c88cc50d4e0644856890f19bd30b605a86470166172432486030bf615446c08f6307d235ea487c6a703223ebc6518d31185a02d40598647121e172429786a703220604028864900f23edc84e86d707e60fdc8494fb78166191c32581b503763ffa698c6a703224292653c391083130b63538191033a30b41428cd0985b1a9c0c88cc4921f1a9c0ce890f15832b0414382891a112b0668b82851ac5243e353819119c62b04353819d215a3ebc3248647121e344c6ae8cbb185a34a41738ca707ea0fe4672d0011af5329e6168d2903763ebc65d8079030202d402886490c8e028c35087a70dba089c2ba90b31af530b67d78cbb00f2060405a80b3015a014432486470c9608fc01581b5037e0f3c67d8d7b041600d41fa86d7014614bc29b869f1ade1e947e8490f95821a9c0c88c2d121e329c85c8cc5016634c4107820b19c934c61fd818100a201e4051869f0f4a1bac0ce81911a623edc66a8483212934c605986470c963474698823b208709041534fb780f20fec3248b072086120c69a4ca78d4e06447d78ca2921f1a9c0c88faf121e328a616c3fb15823ebc05a86490c8e3edc7958ca9185a42cc81c4c2d9f5e060405a80b3015a0144323864b047e41f4839802b036a30b465380770062082c05186d70d3e14bc29b87a5196a3f4634590b09f6f0fec56086a703220604028807901461a943c4875f2172335464fc48309a1243e3538191033a02d43248647059f42cc48742c9859e0b2478d490f8c92191c325890f19a12b0635381912139243e66a82e70aea120c56046a7a15a243c7d7818101660144323864b1902322c64e80792136421c3538c8d047e06fc644820b1f6e32841438c9f0dae030c05e9089191d327e2998c9e9f6f243c7d78c81215a327405a86470c9602cc3538c8d047e322c0df8c890416421c84d8079030201442e4852f217e1b5c1428fd08daf3edc0fc46a7921e42b464e90871916426c7d78c8100f2060405a80b300a2191c13f90bd1942172429790af03f21b5c3b086a7014642fe0628c9aa17b243c8568c9d1f5e320432486472172326424190bb8aea2efa7e8cc931fa2321285cc0b5216f192485ac64721670cdc1e750af8426327a856c90f033e0654642509b8166191c32581b5037608fc646508d8c92191c1fa83f92125410e1438051018642327ffc23f198d243e7d780b31ffe3ef44878cb11fa2328a7dec19503423342487cfff1f7a02cc48782131ac23f44670490f8166044c7ff909b1f7a02d432c86490cae191c325831f215a410c13c827f1fb2347411f907d005631241e78d5907ca355c1e98483121d410e82180df00f2060405a80b3015a014432486471ab203141f680a30d3e1a8435187a50f4e1e54345867b0e621b4c0fc852f0b92358c29b8d551ec6355c24190af065e0024858c3890716019a857c0a700a2005c1d8802f00620f440498c488f271eb43c985eea15b410c06f818100a242b485581f6a15b02d405986590c92195c323864b04f209fc6988d1d047e41f40158c49079e35641f28d5707a6232a855c6d70ec21acc08f509b9aba3f4466f4fff9f7a3ebc166909b21463ffc46c82131b193ffe16682851ffd42a60dd82e7214f09041104fff832a037c0c08051023e1ac43c486d51ffe42961098ce0a14732ec0ca8ca2a13713240898faa9f7b044c7d780b30c9217ec3238605195233147e881951a12344c84d8fbd212b19243259095061e2b1284dccc5032a344c0598faf195202d432486470c96426c681823f00560f3c686848321431924583509b998a065468980b302263f446848faf195219242fd86470c9618141738a971f7b120c7de8d0ca10b0144105803500c51bbe34786eea08702cc323864b036a06ec8214d019a5e41cc6804faf831e066c7d78cdea01702d4059864707e20fd46b78d8f1fc7151c2e44faf9f5e42140c78cc49f5f02d405986490c8e192c7f183f307f60fdc7d785c90a8e402c6b34fe39fc6418c0c7909b198d427e1448d2ea137426c39487950d46063c0c0805100f60a04051909d818a336284dd09b031e02d405980ad0c92191c0ff802b079e335284dd06302aa3cac0c7909b0aea331a84dc18f016a02cc3238ce30b92014429790050a8e334a84cc52f0401402e1e7802902dd3ffe05986470c963ee40fb900b198d3f0e0288fff0ec21b5c0fb8011000e3f0a7ffc0510d261acc7ff509787f63eba842d097210a23627fdcffb03f5425e109818f19c142563248a72a12733547b18cd2a12341cc696508f8f121c4a845ccc720e63302842d08521154236051869f0f4a1bac154508b83de063c6425089a0fa30a2843c6490c8e0fcc1fb8c991ec6325a842c18f03320b346684fe38332063c6684fd99a620b346474d19802e028c7ec867a8dc71d843714ce58c8e192c6728fe31a31420e14885c8a0e706fc8395081837e09ba83fc7170e5d)) (q (ReplayFast.packedGroup 6 0x14466fc39106e90566323847d1b02031403c809700a2192c831823b047e344c1208023037e02e467d82ad041634ec13c81591f691a9e23e8d7b1b021a9c6ae8c4f8c96025c19046cf9af60fa4062807900a21ca43ca86a3014609dc69d8fd719bd056e0ad80168d4f11f42028d6f072202ac1f480c502ba01e40288185090234a414080a30d3e1a843d287a70e761b7420a83d107560f4c1128c5b04821b3a240c0510c8e192c831823f1a2606fc14286a719f511f6627829d04ea02dc24186490c8e11f47e88d571ab20f3c1978d6288fb313c14d829104ea02dc23e84810906061c0ae80790c92191c7db90b31fbd0b4616880a2a0671e9439d84149fbf014431f8be71aee34d468680c507da06ec10780a30dae1a7c35086a30f4a1e9c3ca86eb0dba1b4c153822703ee165c28282c89f6f313c14b8483030e3eda627c6490c8e3f7c8598c4f0906025c32583211aad3f7e62784830bf61814202840120661182627c6490c8e3eac7ef82812072120c0c3815d00f2014432390891aee03141f680a30d421a8c3d387950dba1ca43698c4f0b9214bc8498d671fc6343416681bb03f9313e6bb83ed0162313a81cc15d0c92191c7ef82811f5640e284cc0cd0bb140e6241818700f201443238d77018a0fb405186a30f2a1ca436990390b9214bc8498d671fc634346be900984264022849c3ed00a20e441bc503980f2120c6bb80c5030e01441f680a30d461e5439486a10f4e1b7402d8c4f815610146b383912072313c110508d80260dca81cc051036a00540dd837521323432627c241189e402e0248090989f196432b864b07ca313c0428aae9fbf120c0c380791fbe402c7dbcfb720493f7e323864b1aee348c1f69063047e1c4c0da81bf1fbd40ce6ab829d2065402e3258647052e08fc015864908020f3a7efc0510c8e359c6bb8d0d19e2101406283ed050a082c2e4852f0dad3ede1fb848300f219243238fab0e270144323864b1a4635dc8318297018a1c4a7d7c5510b913eae20090b29e670a5c11f4d6380f203141c88fde8e2708fc1c88d0d037e0a1467886a78146082c01a82d18d461a3c03342cf9fc635aa04bc097032a06447d54097a13a1a9c7d780b50166192432382cf012e32d47b18fe32071025e1678faf0d4e418c7fa8181016a02cc02880970e2606440c9819505a2402c05186a10d4a1e9c3c486b70dba1cc43af8fb71fc6191c3248fb71ec642346b18c6701be057c17390bb1aad358e6508f331ac542368128c9f1a513ede64b8d211aaa3cce06f82e702bd338e1738cd098cf324c64c8fff21351c4e353809720c60c7c6638cd10d53192432582cb85ce2b120ffc6a90145025e1678faf0d4e418c7fa8181016a02cc05680510c92191c04b8191032606547e882d11f6e402c05186a50f121c4c63381ff1ec6338c84482e70c7e12bc8008d7b17ce120479982cb0631400617386470c964002844cc9d09063262671cd8f09063eb20ffc6490c8e35bc2418d6703fe0f3a633cfaf0d4e418c7fa80b3016a0b3c04b819305a2060402881952016028c34f87a50e7619243238fe31ae635bc6b5839d090610548178d66862b32841fa8c9885a30b4414082831aaa3f8c6b142d1a0c634746908fe32119025e04b908905a2338a04bd09303421a9c8319089012e423418a4097a12642240ae82cf1f5e1a9c8318ff50302029c02886490c8e028c35087a70d6e1b743988c6719a63d8c6718fbd19aa3ffc2ba83b3044a0f440428241012e30c2849ccdf059e192432384832125402e05a80b30c92191c85290971ade402c69850a59fc635bc1f68d6a9f5b19243238faca1130b3c35380b501663f8c6694fd18c92191c6aa8d5d1ec6120c6ab4fb7a04a120c69443159a3a0a0c6b142cf86e217ec3028fb7063e334418a8fd1059d0c5618a80b50c92191c8599038a05f0f441e542cf859e3ebc35390631fea42240c08051062a423405186a10f4e1b7435b8c6705ce057c00890a498cf1a9c2b9d063198d0b2e2b6857305950b3e35390631f5e3fd418a908d2112060402880a30d421e9c36e815d0d461e5485690af02b61abc167819f205e321463390a782560462817cfaf0d4e418c7fa8c31198e330481781b9214d42be6638cc10372092411042cf8d4e418c18a830d016a19243238ce3198e0b3c66f50ad8d4e0dc405980ad0c0617ec0de90aca14b088412090a4a15b152c10050a5a05a427e05380b3055d40e635390631f5e32f679590391979426e2ba83b6a11b0a0484f5089862a0fe41fb8d8f032a338a18ac0b50c92191c18a83f107d642cc6bb4315816a191c05985c90a5e1a9c7d790631fea0604028864921120c546968d8505020e44051908d0d4610543ca83d10e520f2c1ba83311af90c5684480b50c8e02cc2e4852f1f5e1a9c8318ff5030201441cb908d21360de47fa8181016a1924323864b0e521cac3ca87890d461ac40518281198e32ac6928191082a32341e880df0796047c691831509062b1284dc051016a060435390631f5e3fd405986470b9214bc8448397214a065484d8d28a14b014405a81810d4e418c7d78ff50166191c2e4852f21120e5c663909b8502028c354907f00a20de2846c6490c8e1cfc3a187950e2e1ca4354837501460cbc1988281079e348a844cfaf21120c7c6585089a11235840c98ce0a113) (q (ReplayFast.packedGroup 6 0x34461fc805106e60dec1ca85371a213cee39283789b170cc41b987258e4a1e946bcc73b083135ce1c8805106620dca69cc159074f101c7cd411982b2025c08c80bb018602f40628d37191e0b9c1d38acf1a66406c69c4d3b859a15d451b4d39959e1324323864b1ad635dc6458d0f00be0b3411e8a370aea361a567c4031ad50e9e08c80bd018a314c0618d37191e0b9c05d80970c92191c5678d33074e0f841e54d3380ba0a3405c4acf82b20ffc56743a786e21bac6bb8d870aea0e9a647cc530d9e3492375c6030bf6191c3754acf8232031405e80c302b215dc6bb8d3718a61b3c8008d24874f0dc430185fb0c8e192c5678d0e82b70ffc85941198c9205641d3815b05ce056408c83e72012323c6b384511a6634d46bf83ef1aed34d614d8fe29a6732643258d0d194f0b3451d4c8f82320eb4820423d8c0617ec32382910b9230dc2a8411982b60a040c2815900f2014405186a30f2a1abc11e8c8f2002359c2288c9901be04640978d78991f08f40ad828100f2061402880a30d461e54357869f0f4a1cec0ac84871912329c2428c8f17ce359c2288c98994f192404b84df09c2329c8164c8980a2322406f8119025e362a653c28d059e3f8c20c839d1ae5323e3248159012e121c26f84e102b60a0403c818500a2028c35187950d5e1a843d386dd0d3e1e9439d82e7099212140dd822707562f9c79d8c8ba02e326a644cd7508a232825f3c18500f234ea369c0510c8e17242978fd11b09121e20184071ae908f60ad828100f2061402880a30d461e5439486a10f4e0b9c0ac84c90c7e08f48008be70ada121c1b9456d872a35e2243c6dd00f200541998227095e15b42434681815602dc157423d8caa195c2ec815b050201e40c2805101461a7c3d2873b02b2025c32486d3051a08f46bf840709be35dc2708ca6847b056c1408079030a014405186a30f2a1ca435087a70dba1adc0ac8fff047a1a02369c37102b2180c2fd86470da635fc20386eb85223eba369c15b050201e40c2805101461a8c3ca87290d421e9c36e86b702b23ffc11e8681052241f41b9468180a2191c2bb837306f60e5429785c91b1515de2038d86847b014411e415b82b2056c32483a787fe42d20adc68102b60fbc1fa8d7682b71a04144818502b201e402880a30d461e5439486af02b6418c69183a71a42114464680df023204bc69343a7a0c60cc40288373072a349a11ec39106e5056e3408289030a05647db815b074e05640c2828900f2014405186a30f2a1abc11e848580a2342c2288c8b01be04640978d10847b0a2402880a30d461e54357869f0f4a1bac18686470c9615dc0578d3308a2323c1078485208608f2242c6a30f2a1b4c34f87a50d16014401581b5037e07e40fb852f059a3e64644838b0909323e0288fd91a72323c097811c9a671a8c3ca86d30d3e1e94375868b0512025c02886470c9634cc1078d35048208f401381b5037e07dc67682cd210a325c09481269a6b0a241534577812e196c32c86490caa195c323864b047608fc1208023037e09cc2bb840309be02e406584fc8aef1a7c3d286eb051234cc10782a6874f0a2403c818500a2028c35187950da61ca41b883a71a1a406469a820f03f200541bd43a780f2014405186a30f2a1ca419883a706e60e5468843a78662014405186a30f2a1ca42bb415b80f201440518159012e191c325828b20e61b3c11d823f0482008c0da815b186e0e9c6b34c378cb2192432a84031f56137a1d3c6a10f4e19ec34f87a50d2e01e40288ced189a00d41d3415b80f2014405186a10f4e19ec61b80351faa3434198815a9fab014429b820b0dad30de35087a70cf601e40288cf1186e0cc4018815a9f6f0a2403c818500a2028c35187950e52348c6818fb71a4211447ef4fb780a2401a340c1591f6e191c3258d2f1afe418c68b8fd50d020eb42288ca1059a057451b4fd59a5e418c68b830d1582061403c805101461a8c3ca87291faa35d42288d3b19413f561988fd520fb0e546c54fd580a20dca680c6a30f2a1b4c34f87a50d1634bc8318d17061a2b0404b80510c8e192c680828b041606dc842823f03ee04a40118027059a049c6504fb7830a01e404b8649080e137c2708fb720c60a6c7f18d2120fa3f546968725072e1e9439d84191a493f0e1668fc2a0fb40246b3903987d235aa804c3f107d635da7dbc0971f6e40b27efcd3b19193f5620380510c8e1c4c198837b06e614bc1ca85c9052e349a7dbc649080e137c32c86030bf6195432382910b92154402f8fab89fa35be06980b89a77037c5f4c2cd1ff12b3e2aa8537159d1b3e145907c8d4f025c7ea45778a6e0dea1d3c47d074e056a242c03500cd11fe1908d5488fb00c404342c98ec21e2c2dd42479fae33520accf9b0c92191c7d5847d1af611fc2428be902ba01e4028863f1b0203141f4815904ea0a4414d829d052e34ec6898d5d1a52083c0dd818501461a8435187a70f2a1b743698fb5044e3ee412385770591056623e8d7b1b020fa404b864b0d4e056469486cf030a0c846ae46cf8c8e1724297847d1af60fa4062807900a23edc6ae86cf19be35bc7f18d131b1a09fc0dd8fd184261b5a66fc3e900a20cc466f4fb78c8e172429783e9018a01e4028828101461a8435187a70f2a1adc36e87290da63ffc6b18d6f1fc6344c8048d8c9ac7) (ReplayFast.packedGroup 6 0x1ca4357847f0ada121420483a70902061403c8051012e3cec56080a30d461e5439486af08fe15b42648be7191511fe0288c8920fa11fa240c1190c92180c2fd8403080e15dc5678d0f0aaa1202204c18500f201441d384090d922b0405186a50f121d7c6c0818502321342364c0970dd60a4402f8faf1a1e349414281bb0da510260c283a7023201e402886490c8e192c05b84091582028c34f87a50d161b246878ac505ce34946479073047e08ec0188cf5003a009c0da8241041642140ef812901f2041c63f44818a6e2ef2204c185074e01e40288401080a35dc6878d6b06620a1405186a30f2a1ca41bd83b58a6a36121d3c409074e0f9c1f583ef07d23eac7d643a7876a102403c809700a219241d384df1f5613845608d5b07221c9424044878f4e1cc21dac409012e0ed41f383eb07de0fa479d8fac876b0614204811900f2025c02886590c92195432383b509be3cec56080a30d421a8c3d387950d6e1b7439887290d5e12042438c89090a017c7b1845117ce319c27e8ced1f6d1c4e14580b8890f192404b8f3b00f2061402880a30d461e5439484810d421e9c39886dd0d6e1a7c3d2873b0d16137c27086471a1635d46b6839b08260f4424383cb1acd121e08c80790e260f4c84d8c4d0d9e3482240c051072211fa1dac185081201e40288403080e0ffc56080a30d461e5439483b51a1635cc68643b580f2061402880a30d421e9c39886dd0d3e1e9434b83ff080602dc08c86470c9612041c884871ace1cbc1da83b10aea002461d448180f2061402880a30d421e9c39886dd0d6e1a7c3d2868b080e100c1ff81190902359c39787130761120603c818500a2028c35187950e521a843d386b702321204173908d02bd120603c818500a2028c35187950e5234047db853720e619f466f820b19e1102603c86490c8e10242408c5f189e35746848d55030e017c7b18f9b012e191c14885c91f5e14bc6b08d1d073a09fc67f4c5f8c92191c1f683e919c9313e24084090232025c324864b18be2b0468a805f189e2b141738d03198a33b61458d6e989f01e40c280510146313c1cd8079030a014405186a50f121d7c08c8d7e989f192408c864b1faa0b2c32386491ec6017c35287890ebe1a843d38731030a046403c8097189e13342718ced1a4d3f5635087a70d6e1a7c3d2868b030a046403c809700a20024009806500ce057c094820b05ce422c7e8c0d303513456324864b158a20241738d2119db0a2c7d74c5f8232025c32486470c961bac14885c900be3d8c2978faf19da317c68a8d03073a0b9c1c18aa098bf061408c8079012e014414280a30d421e9c3988cff073a35f41d883d318be033405c4cff80a2028c34f87a50e76105469c8213041635f467f83d320b6317a69cc05101461a7c3d2868b00ce001c36b4ced830a01e4028800919da34541ce8d031a720a040514faf8c8e192c11d8d89855a02e269cc09700a21a7c3d2868b0e76019420c812909c2331406981aa99db00540c2807900a20a1405186d70d42084c10587a71afa33fc35b86dd1ffe4242240c409090235542028f9a989f35ec69483b10d9e0f4c62d44818812014408c8c4f07ce01e40c28ac1014633b435287890ebe34e4240839b030a0f9c6bfc4d11b1134e60c283e709a2344a240cd390c8e19247b186a50f121d7c35087a70e62046432584811a020b9c1bf8aa0890306141f380b7023201e426884811af6426c6944d398d421e9c35b869f0f4a1a2c0c280ab023201e404b80510012004c032806702be04a410582e70352422a676c1190c92192c6858ac505ce34848398ced041624ba627c18507ce02dc03c86470c9610042028d671a160a14051869f0d421e943d386970d6e1b74398872f076200247ff8c3b9a421b3c11d8c4d0482021a397c285015601e41e883d3189a1b3c0248d2121520252389c18500f201440048fff00ce3484105907319d9102603c805106e20fac1c884090dd62b043978d5d030e1c4a397c37108121bac560839107d601e402881850e27028c35187950e5211fe1b8837306f20cbc1988f99203235fa204c4091aba34240c38f9b07d6046403c80510802355c198847f19be14d46b0447f8e4e1ca43d387950e621a8c1d880a307a609fc62486cf1a3910261f5837100f201440c2847f1582102405186a30f2a1ca435087a70d6e1a7c3d2873b0d160614055839107d6046403c809700a21924323837306f20cbc0048013079a01940af83d102520b9c2098d0109c214dc0d58cc488ff10040c280b707220fac03c80510c8e192c23f80a305020a143898d0306621b3c11d83731876090439783d320be11f223fc0510d421a8c3d387950d6e1ca41b98159830a046403c80130662057c17387128233025c325811902b2030c0628d591fa634da123cf9b053a313a0acc1191a72091c0ac8f9b012e192c14d8d3508fd05660ac8f9a9ab735542288c931ab6037c0c1812f1f9505660ac8d39205a3eae04b8f3b8dd60a4402f8c36848f091c8164f2985363cea123c64902b2025c69c84df0232091c7d58f289b17192c1928cd0848f34e485b81191b16091c6ab4d8b80a234e40ac8649012e137c270839107d6362a79dc3eb0c8e17242978f3a9f573f5c6ac4d118dd63e6a2b6c3f906e20144688832f06623e6480c856d06f13e663248647079d)))) (q (q (ReplayFast.packedGroup 6 0xeac51643af805e02d468842cf83223342165ccc5048f0b34642402f9f3600bc268864b0c8e0a2c11f80231f5d08f632b865907ca19248448c9b18520f4c5b541199fee021a017c02f1f3608f465881890d4e0464640423d830a060c2428c9302331144123402f9fea025c16582cf197a04640178c031a8233440688147035100be32582e7005e34346538c98844342ac0fe402f88fe0b9c1d880d1005e1aa4166823d208102062419089059a344a017c2e70c92191c32587d3146228dc1d6823d0aea0ebc06f8d1703762f9c08f86b10f1219fc3708017044200bc04082410122318a354cd170d4715d482043b1812e191c3258bfd17de34ec60e4119859e32f4165847f1a3a348c6818c8d1a5e0b341fa811917ce025c5ff80d100b234940608c3f007a0e8403841198c0617ec690855502322a22167c2cb012e0a4416786a317e50b3e14882cb0d520ec402f8405186e0a4455080970c92192c5fe8bef18063c9c16746a98522025c5ff86a380b203441d88577880a02e21d8c5fb0c0a091c23042cb9f36016c14886eb01a602e4375809705963d1c5f942cb880e1bac04b83b105963d1c60b43b1812e3d1c60542cb880a40341f386eb0d4611fc7fa848305961e9c35087270eba028c1d884cb09c23ce21d8c483080a40341f38097181e301c19886c909950b2e241840507ce016c39882cb02761aa46ac8d5506620ec41e9857718911aa624186a88597120c04b86490c960b2c60146eb99460a44351805b012e134437584510e4a305c550c0d101711c96392848319a91c9632a865908a213e4671829100b6025c324864b157a02e40688c1309c6303a364c41106e51abe04b8bf68d47016c23f8ff5012e2ffc6918d0300aa1b2469783f5198e04ec35186af01451a8e6918d2f07ea340c02a86a30d4a1e543c487290ebe2a843928d289543348c69783f5193e32aa357c6af1a491cbe09b806c8e4b1144690833102320dea364c09717fe034402d8291198e04ec05c8d231a4a0fa46818055012e2ffc23f8ff5080e101436480a30d5f030435746c99a4634841988cab1a52120c1f4809717fe3fd435087a70e620ec41e986af987e15de021902688ff11fc140827f1a1111fe23f8d1c848f101c3754097848e025a11ec23d1941025e04b902c876b01ec7fc4097812e3e6a11ec5751919046669785371a05025e08c8097076a08f418a447f850a340a11ec119012e08f41dacfbb196108f608c80970d5e1c941da8119012e11fc11e8d351f7632d211ec6470c921c941da86eb1ec6017c23f82910b9214bc364828100f6046404b8051047a02e43538c5f01a6028c34f87a50e7615dc6868d7d073a33fa2bbc72502323cac1d58415073a338223fc64705221c941da85c90a5e1b24140807b02320144324837107d60e44375847f0d4e028c2bb869f0d461e943ca873b0e52424c20a902f1af51c9608c8097018a1abe7dd8cb8876b046420386a7080a10041f380b10d920a0403d809700a2192432580a30d461e5435783b50e5e1c9465c81ef02e2326c06b80e3214e31fa397c119012e19243258cb502e2009c82a47258232025c02886490c9615dc65b81ef02e2326406b80e3214e31ea1dac6c900f60a0408c84070d4e0f9c02880a30d421e9c33d840508021cbc3928d0f076a35da397c07b02323cac04b80510c92192c65a8d0b1ace05c40dd83af01ae038c00b803318f11c9608c84070d4e10041f380970c92192c2bb8cb71a1a07bc0b88c9901ae2fa2364c119012e1b248318fbb19551b4e7f0868a8d931cbc1488119012e192432386c90dd6172402f83711ec614bc7d790251a4a340c696807d07d20a141ce8c370d4e33fa364c72f052204642008407080a1c9436486d30d4e0a141da472f817a031464743b580fa0f9c02880a30d461e543948577076a4012364c119012e1924323864b196a1b2469047258232025c32486470c9632a43648d028da7046404b86490c8e192c65b8d230d93400c0b8457782323cac1d585768d4f06240c68c9d03de32ea2bbc07d072201442b6c0a320661a7a0accd2320e633c208cc1590186031469b86a70232056406180bd018a19243258d371ab20b2c64744d1880e10148274481853a0c8218ad09521410b3e17382cd146105668168315051a05641f3848109a20b3c7cd44d189020f9c1f890b71aed12061f383eb07de0fa47d68d35216e359a0acc31f02b20c5483181190c92192c6ac82cb1a49056618a828d00ba025c2408159030a35bc6c5415982b20c5404b828d1fd105660ac8f9b09020c54146805d012e34d46b78cd288ff0e4404b80510c92137c2708f2882b33e6c2408315051a017404b81591ade33420acc315051a120432385c90a5e418c02e80971ade0e4408c807900a21924323864b08fe331c05182e702b22a841e58345079d12062408f9a890b06140c38d5c89030c54146805d0b8a081223fccd10502331a0acc6a30f2a1ca435087a70d6e337c6b181591aad0c5604b864b1fa60c52204cffb01450e9e13f8fb8862b0e9c6ac83a70232025c324864708120f9c23f8f3b090235ac7b18451062a361c80f82cd14e512061fc8d8688ff0f9c324864708fe425c6c783f907ea34c468a447f87ce192432386eb1ec636041f98d76881306141d38079012e014420484811e762b0405186a30f2a) (ReplayFast.packedGroup 6 0x183a3d8c1870ed51ebe1f784148f5b0a7419147ab8d161aac81041df83be1b3636686de8f4f033c0a087a5807e3faa3cec6d51eae047a3cad023074d1e4609c81068f1f3ff408f478d81be047a08cc07702311b5e02a86d68cf3015c33c445988b2116a3c5c07b20d518f630c863c8f13192c7b5478387d6358a23ec07708f91dfe3228f7e8efb0e6c6ef406780a2019a031c05100c50196028806480d30144034457d8c8215f22bfc6410afd15ee320857a8af319042bc45238c26148a292c6130a4907de02a81f6810f01dc043422380f6088a0afc07902bd0dde02b837686eb015c1ba43b380fa0eca1b9c05706e50dee02b837a86f3015c1bc41fd80aa07f20fcc05503f107ee02a81fa823f014c08f411b80a6046a08ec05302390b1630b82c48587185c16142c78c2e0b1a220c615088110fe30a843e887b185421e42c18c2e0b02113c07b044d0ede03e83b68c671844319448b8c86122a244c64309110bb632282ec85d7191417546378c2218da21dc6150875089603d82248a4f184c293451f8c26147a290c6130a411dee30c8f488147016c05142cf827a0b3a381c79d0e051ad63ce86b48ee31e743b8472f8f5a1cba39ac7ad0e691b063d686c08ea71e543a946cd8f2a1b323b5c7a5121d1c8e3d287828e431c8c390470f8e461c3a37ec7230df91ba639186e88d8f1c8c36347698ed61da23a6c76b0e991ce63b587388d8b1dac36247798f1e1dfa3b9c78f0ef51cde3c787368ec71e3c3b945ef8f6e17ba3b0c7b70ef91c5e3db877888431c5c210475f8e2e1e323aec7170ec51d0e38b87428eab1d843c547458f121d7a399c7890ea919ee3d3867a8d971e9c36546538f6a194a398c7b30ca51cbe3d586528e531ec432946838f5e194a2f7c7910bdd10863a28420802f1a0c00b467f8cfe005a33dc67b002d1c96173818505020c5a1d3c055074d1c5606f80531fdd1bae064803d1fd51b9e02e90548dc3185c81f46dd80b240da367c6291f2514b630d852c8d930174787458b8c8e162a101c05d0405080602e8200840b017410243018c960c02223c61d088d127e324849e8b1f191c2c744a18c921282251c64909451276324849c8713017c1c4412780b6049a03ac05900e91636323858c8b13191c2c4407180b201c231dc6190c750c1e32583068607192c18142ff8c960bfa252c64909491ade1d283b08d63189c31c46af80823cc2103c05d040d025e04b8c0a8d53025c60346a780b6064409e81268d4b064402d81351f8d1a8e28a802c8d431e3c373469f8cee13ca32bc1910351181602d81910276049a2f9c5b104d515ce1208fb0822f061402a82cd022d1346359847f0631121626f842b094511fe3b0871487630c7c01742218e2e1cca0f7c0411ec9028e01f872e805f00bc036c1ef0bf618147dd819b08b500be01780a3194632bc04b8bf3019e01740a3804300d9028e1108d41044200bc05180971806033c02e814700da00fc01e906f18e90b3e02e8191024d088681680a3005e418c02e865b0cae034c110847f059e3e941d88271007a01b40a38d510d46351a1d8c0d3051a0aba167c0971816400460e42218146034c017805d012e0b3c6058485007a088403642cf805e0b3c051805d08fe0ec4242803d206e3e5a242c6590cae0f9402e8485003a4152266c1910171121630185f30cae3e9429680d300ba1964302806d02824154223802b06d90ec617382cf0762025c603848506620b3c04b8c07181e306c1c7805705ce0a04069828d20c63fd42f986490c06195c323864b055e416c1208bf90a5a06e483586df0f2a1ca41ba852f0b92101c79388e10ab62afa242c097181e034c32c86490cae192c5f583e507a62aa47938195080e34ca23fc02f0146418c04b8bff08fe00fc01e8c6d02e630fa23fc09720c62ffc069805d00da051c68d440982461172051d02d01463e6a18ac38308b9028e6688cd5005e0a343238315080e172429782cf20c63fd435780d107620abc1208573050210240518cd919a633840608331071e30c41ba905b0e4e33043d381b90dba41aa051c2e7050209041d8818501461a7c35087a50f4e1cec35b86dd044a41ac00880070372057c1d5811908fe1054669838f19c111fe67a826518a51026167840700a6015c64b819f1a650ec61f89038847b028c11e86a4862b0c547cd43afa052089a18ac02f209e0b3e2028d3485970a5c2e4424780b20104038423d8f121d7c266423b8cb6195c323864b1fca08ea110c1471a8d056635280a2805f00bc816408181960242017c5fb0c0a00bc04090a3194613240c8845a8103020401782cf1f7a025c60181a31a82051c16c40819f3600bc0c080b50166191c2e4852f010234346be823d19320b341108159041a2362110c2cd01be0a1402a81bb044108f60c88cd4810300bc05a8647016617241d780a7015a025c32c86570c9611fc16590730d9e08fc1f2801d062a02040ca823d048e1a9c5fe423d862a05741d84081890602cc05a86470b9214bc03c818119f608f462d8081185a344c6c08d8d041a014c14280c108110b2e23f802f075e12140ca82cb032a1342353c38300e1134602486af07423cc2165c6590cae0f9466382e705960ec2242c5fb209611fe01783af032202d432380b30b92029c05686af02460e0c03a43b18c92191c3258a371462)) (q (ReplayFast.packedGroup 6 0x4043f250858b5e19c20fad0850d1607d43b5508d9f8e0b02377c6ef054d41f605880ad00be016c83e84de8c7318a431c508b8c52422602f805b0846117283ec42b08b941ce02d906f00b236b2837ce310256395a3cec79d03f941ae05680a50361372e1048dcaa0c71bd4161505f9eee1d9a6dbc2111b6d405e12c82ae8f77405c3dd50559f624112827c20f04163a62825c05f00ba410e28385509f5f19a47d740098d221cac1c88373001201922c3c5850b0e152a820c2790dad19e633c81f8a07f0c241805039850e07e25f7c41317de1cfa81bc405071140ce1f08497866e0f1a0b8c49702e140be0e48ff0a05b120c0af478d83061e32814c053031641222ebc27f03f9174e2e9865f0bad409e0c4811ea04b13041dd8c84a03f032403846e584461b943af85b6a03710042c083430791406639487790af121fe80c80f9020221fa80cc84901f627ea3ddc7bd02021eea80bc0fb01f21f1a806c7990ede147a800c085200134be3a5874f0ec61bf469750098a06147a7dcc5df0bc23ee2692c52d009e3492803c5090456162a802c59d010a1ca439b83dca0070d241ad802ca00305fc3ac843e9fff012404c4f4d8c2e3d327fdcea31d5a15d475b4ff783e63ad27fac5071fdf0e0c2a84c6798ce019a7f4c61108de12d465a4fe38c4a141478d4d779aee139a7efc5bf0ba13f663cc86f520893f5e1618fd58dfa1e8c31a4fcb8a423f1e3b186f89f830acc07c82c29f7b0acc16143158c560c52698cd310ca53d367a686e099db12c430884650e621a0c3a68cec9f77107421e4fb9887a3ede1618fb18dfa1d3a7d7cc8f04e13eb639487630a3d39963bc857a99a333442bd4e338c8a1cba708ce651c6605cc7084f838dfa3e0a343c6870f453eae15a8f7c9f3710ac2514f9780620194836847c85ab188c15c830f05a933c667886829f27347421d4f838f4618ca7bfc28d1e81094e30b86f50e5e094c1634f6b8cba19547b2c1cb039a183a7afc60f039a3d727a4c07b04ee41227a0c1bd04013cee29b83789e630f241e784c119c13cae10d8eb49e530a140c69010899f138c2674f2783320bec0b44f1781a63c3e0c980b89df7034c778c19501713bbe14582591bbf06fc11b4be7819e2f9a6c7cf170c650cfe216844f067e183a6c2c05b1b09363628185249b130b8431481931b11362e701812f1bd536260d886750c75361e33a86290c770b6431d4d8580be117a6c0c0cb1c01324e649837891c315d44704d7f809604326bec547040135ee84384149aef1da43984d758aea16e26b9c295017135be7b18f2d1adb168c2c5467b8cf61a326b5c71b0651359e0298fca9ac706e412490689ac302341374d5d84ee06e412182229a6b0ff469a4d5b852a0c6a6acc0cd0129355e7bb871c8edb024c13747178e2e1db26a8c4c30ce1044607181688217044400d810a9a8f1b043b24d3b852a0c8a69bc59f0ce134d619e83889a631b1c0be4d2f858a17ac2924d2d8b4e17621b7c5a70ce10d961b2801f06dd34a633986709a4f01241f08d25866e0d9a691c2b31a431bf41604d1d8e9a1cc268dc4bf084a111a68bc5970afb1ea43b0857c9a2b19dc27e4d138e521de42bf43398c1214b4027833906cd34462618d0f8846111a686c3c118fd342e3858f772089342611883049a0714242c44d0189820f0424e4cff8a1a00b267dc66d0cc6173a67ac74d0f4218d2678c749087933b63cd843d0bbe18d2672c50d0a1600b2671c42509393386215849e99b30aac6c44cd5861219c2245c4ab0915334e82c832899a31de43944cc78462162a662c6530bb618d2660c7a9056a40741764cbda0a218c265dc23105fd32e615a82ec996f06fc11c4cb5a0a218d2654cca90d8532c625a807900ee05ea655c2ed0e1632a63cd8634994f140c2bf448b883a122a651c29505f640f2650c0550e5a403c7df9011001a07e264fc0cb0171327600d81e6993713042514c998092024a64bc37519271b4c0334c8f8c3607b2646c50f0b11322e01e80928c0b03a43024c89804205aa642c4db08561272640c19701d205a227dc4971e1913d627d866109e931fe21584bd09a6127263dc0e318f3063c0b448e1848623823cac27f03760b9c16687948b97172c33846a38a2e1a8a2a1c54307da0fdc77745439df60fac778453d8a7a150c3074c75816606a2636c07b05020b9c1d74c679f8207e208bc2cd022e3f140fb4c639f06089a3cac795044d317e7b681ec98b7016c0ce80b898a70a3c1574c4f8736019434a8743083131360cf81269893168c2c74c178b3e305a5fbc03f17ed30fe09f81ee98770a4415744cd80b6133261bc6df1ffa045a618c4c70ce1306e0d08c1a8d9b06e411186cd03c130b62e080b89853013c1b34c1d84f214cc2db4c1b853a3d0260bc5090b1d304e2cf858e981f14a43074c0b898e111a603c1c303d919fe7ab867e98070cd41b34bff80560da25fec66d0cc617625fccf5f03f11bb606386ec97ef05147f54bf38f5601a25f7c68f00cd2fae2028be9866a0e223d7c0c307361eba5f3c0411fd51e563ca86de959f16941354ac18306037c810426d853a15da134c26d0cda09a255fc5a30ce11bb613b86ec95533d3c2924a3185ca0c6a516c33506d5243e2d2826e91c309dc0dc86ed8dda088a3e9c6530f6f1c8419447b5898a06ba3d9c33b0672) (q (ReplayFast.packedGroup 6 0x43fe071810e99070eec1f084c121fa19241e88c8304b64342875c27319bb06fc0f64c838ce209046418ccd85161762641d0eb190208fc0118027038a02e40878181031e3194617803719ae33746668c83198603041f68053050a046287ec3e1093613041dd83bd0c920c240b3822d0ce243a487dd0f3005a013c87cc2ad04e543a62f890e8a1ef164c66050f5852e1752879c22902ca02e2875c2951e4e066401080b8a1c327ec4ff90e10c2643aa878c64121d7164c87550ef887a43b62f682c29983191466050eb8a06344a655c2b5195534c630a81011a6143a602d805f08c141468288636a1cf0a5c2e950e58c462712871ca1b0b26288a870c6450c82273286fc18f035d15f6320857ca1bb065c23050db85b6352a86cc46308ca27a286bc641144943563e585930f99400625c900097df03145f7500589764012636c18518d937062ab8dc09f5f19947d74009818a00227fbc55f1fed3ca602a8f28899f0fb42674117850a045a851c0d3035d37662d28dd8807300e4851502d830e40b279dc3f91e753c5e1478f16a1a719dc2ec50d18b5217623c5c2810f153f360cd8fcc8fbb066c3ee4dd7819a375a3eccd110fb1401e2d290069b1b164c6c650cf853635f280fc1a10f5911f605e847c9e4318447904d038b42340a0b8c19b02e100f601e901e89f7066c27d4f758b063dd204ad0c321960252866c3370791432e00e801f219308e405b83c8a18f14dc33c50c5893e18347ae50c3815202ac11c802b079143062038297017142fe30082fea17b06f47f850bb89a613ca85cc027003607b285bc1bd040542d628485a10a59325e0618679992e19e22ebc1bb0bad379e025810e9bcb130c2234de381a613d2275c4eb1bc5322e7ae82590f111df62758de50efa379a2a9c9e302022cba275c4eb0aa505c60788170823b3f1408e40c98192322a858c1bf03d542be212849ea073066c0884f8d895e3e32806c60f0f663f56289802c9ee707147b94fcd87fe126426f4f1b8b4614541df85889c8f16ac1574ddd8c56152a6edc19d06453766118826a9baf09748054d1980f2037c0c18d189b93403c1b94dc58b32147a6e0c6210a0240343194da985663c6a6cac5010aae18cc3cc876f0f26193428f4d278a6e40e2644c4ab083a10ea3fdc7470eca13b23fcc0f51a211f7624c816a8267391c09947d980b6017c22f80b1015a346c26f47b581b24082354c18b204104ce7ea813284c313041f241338266017c02c8ddd00b2017c02d8da5071602b40528025003204b43ee843506ce42d43da87d900b2017c60286a904c219c40d984f11b09098602c805f00b6369406c805d1b8202b401090b120421acc23f82611b5205a485782e51bae0a14166831884c3016402f805b1b4a006402e8dc1014a01e40b98d951a4e02446ec8ddb04c2099c1f48dc91b8a031c7e647dd80b2017c07a80ad00421fec3ee816b1b511f7602c805f01ea1fec6448d95180a1aa405280190126024485a83e30b62017c02d845f21421fe40ae87dd061219c427881b2a16b016402f8dae9913016402f8c8902e636a23fdc05f00b6346c22f84d30c721fec2378802a15f02b401090aea163016402f805b1b4a02b401081890306375c6d490af85de05a2856c05f00ba18ac2a84dc584f209fc6e250ab8c561182851c24d010d42763cf8636882f07fc3a18416a0271bf41634f8b8c021182099c1331dff13246c24ef78c663bd67c582c2800b030c10782790ed6359c345800500c5391e02f805909d6378c723838d1bc913ae1ca84ea9c8f017c02c8de31bcd13ae1c883971dfd04ce1c584eb02663bd47239013072a0e4427581330cee3bdc770506b83761b5a809ce471fab017c2a94fbb84fe404a723c13309d6391c1c586771dea3bde27e814321393bd60128019088a13141b34e4780be01646e78dd3071a37426cecf831f791ade01280190c3a186c1b540978d6e025a6cdc4ab1f751fde7ea90448fb3009400c836b0b5a0d9a3dfce7f072239ea3dcc5e1058504ce09988108ecf1e6437a8fbc8aa7154c1cd839d1df1154e77a839f1ded13ae275805900be154c6cd44eba15601646cf838d1b3904ce02c84e11c8e13ac0998d9e8d6b1cac8078f572022002c810413389c204ca275c4e10c7202c4056805f00b611bc231880308be137c68d81339c8e1fdc31c813308de1f3c25a87d909d2417c7de413380b213ac3b3879b0d6a04cc3dc8dd3028636ca3dcc7b91e121efa748c5070a59372e30485fd08b9370e6e58dc29d1b0a147e14e678c564222723ce471cce017c7488e8d073e41ac7454e8d8c72017c851846f08e21efc0a18e8c9d230e541cb8e471cce3a44835c14320d5391e72390ab872e0e5472a50a98dea0b1a723c05f0aa739241cf8e468a9f154c2fe854ea143131c6874e6780be399c1cf83951db5399e76c83971dcd1fde02f805921421fdc6e7839d1db5384e73381731c250dbe30d836ea14f0f042c447f78fee0e741cd90a12147017c77c47f7a142103c31c805f00b2428c237846308e21fdc40187bf1b5e131c852c1431a1d428e850805900be3772850c391071e0e3402c8de6a13b008400c8106a137060c7e64c89815a322284bc7991fb31bd41604da783b61b826cbcfd90c6d364e6cb8d9302e6369a84ac6f72089424e25884e6992f00540038c96a123) (ReplayFast.packedGroup 6 0x5aa86ec0b5079e0d047c5d0dd033206747c58f5ca1bb0bfc181860121b9454617f819902d51f9e09987e6a29f0bb42608309218a05948a780af22a20c8c17f515186121304862805f00b6126c7c5514f85da0eec2608309218a05940b383bd19b2358489f826b03820bfc14e85d2a29b1904281859322973d3c29050978566425a8a4c29d0ba944fe66c802d2263023c13750198c82140c2c990189ac333646b080b8a207141c880c62b0c1d43ae89783ce99ab192c66a50e98d4a117a552d04505860acc51949398ad2157449c4a37856628da12dc25b142244fc1af8f63098e0e9421183511a1e115c22f81070c52044c09b821d09d62d5c8838b13154a292c16a8b4a995742a431a4a11845a096c012835f1e0a096c1168a10990702d41914a11804a131c1a8844706be0cdc01680e108b1279e19b802d01c6111a4e6c16b016a0f3a4e0c0e3020d1fa6308861314351f1663d84f684b71094263849f0fd20eec88090eb04b6009c0b1823f0e260a5c1ae83e10baa198c3e2425b898e192430e8425093e1fa48818155077a08741d290e906a23d941ae861f04b619dc33989e7074a270212dc425098e127c3f4910306a20ef41dd861d0c9243a47b2861f06ba055410e83a50ce2320c12d89cd1382279e4f3910722622d345e4846f19562b324f3cbe516ae2b5465c870b0f3618cc31a856308de2f124e0c9c1220e28724e0c9c11445273631382cb0ba127064eb8a11139a279c4e0846f228b0c3c34447e9877a08741d2914306a2422c1ae91450fd643c409987e88fd704cc3f5514781ea05e28a2c6110c2e1f3a8a1c167045a0d7c01651418c82185488f513f804e00a411f80b7079d02c6014801f0219009601280b0a27b0a7c1965075a0ea18d289dc4570c123772653c593194d44c630b90f117bd1f362b289488efb0b8c67340b181620f3a176c2ed0efa44c43e651378c56115a89ac6451f57185c7d551318c2e08741d29131226e43c45ce9131226e0e9410e861721e22ee41d2821d0c2e43c489a8acca26f44dc5d35139898a1a7a89bcbbf043a0e9456a913582ba122c3868cb8a2671d343ba47cd8efa0bb43e69131a1c208fc05b90b2a1c307340df852c8f9b08741d287cd21c144be20085ce968711942348b42a25b18242fe8456a257065c074816aa253119465a51278c6a43be3cc86f50e8e43ba654c465195205e2892c6f71f79448e7a3845e8f731cbc34187991eee1ee43195121820205fa88fcd1d087d44767f8854ea23318a422b51178c4e152a888c5050fc91df6176911108021df4884c6610b9d42a68548798a20b00b415e8d0b885e183a3bec401077202d405580b10d3e3d8c0d7877d0452342a7fbd109087d342e15e911701d2117a3bec64b061234a411682291ec60e94016816b06c201341aa80430efa44641918617045a08a410e83a5207e18043058ff105b6152c88290f1172e342c48f8ff714cd446e88d85ed181d446e080843ea2330b6c8828ba68efb192c1848d29043a344c512911909d713ac3be5119a1e2278a88bc323207d445621780f2a227013c0f6511185da42ca887c5b30b9d44367de90fd9aae0cb282cc32d20b218ca87dc6610bb134a630c8d28a1f3007c0f650f78cee13e287ac5f10ce143ce2328440a1d7008c057823e9ee33dc427642ed89820bb467050e9847e02bc0164f938c2a3e4a848c6fd0585342e4018d0b17353f9623286888ecf1d9c7834f6b97ca3bd65e98a8d08ca39d615981011dea3c1a344ccd31e0d0bb617686770d1138e67bb82c28d1313041dd86891905344e30886151401320e88084f9031e05a40138021047e1c4c87a47c9831e02e2344c49b09820eec1de86490612059c116867121d243cc016808d09f2034c40642ed82aa08741f0868919061f2450a8b9502020bb456447c9877a1f24689813306a61f9a689c22d02ce342e1b0802c8f9308b40b3866307760ef410e83a50f9243ea406c04f04e5202e320861721e21a0c3f28b8d1eee17ac60747c9901a1f2487e880a981f0404161468987c21a2464147e58c82344a176c2b51a160bb23e5c46308ca2d2a3acc46308ca2d52344c49b077a19241d2875922061f2c3f291032202198c0aa821d0ce643ac86f829f1dde27fc87b8617181e43c455982b5065a1a241764c0f9732248c5d281db0aca39d23e5c7592206126c1de86490f961f963f285fd181e174c777852c981f198c2e682971fc91f96331865d1ed608fc057828b005a09cc0778c0e8f97440c87f910119020e9486f87e50c2a087433987cb21e20b6c0a6887f1c611f2e16d814d0f95220e7bc82c68fcb0e9410e87cd8c2a28948788a1c8f97220c71847c78202442a3e2d0b904e51d661dd83bd043a059c11687590f8e1f9487c4759845a059c0aa83bd0f960d4c1b090ff005a029486f81330f8a42443ac47cb8cc60eec1de87cd0c2a08b40b38155077a08741d2835521fe00b405290df0f9604043acc7591c72138c71b510b888244267d882c68fcb0d8401681330fc927fe4fd89ff220f184c87847c7874a0d4c1aa802d0f8e20043fe90fd8c2e43c287cc6630f9b0dac00c804f21f243ca3acc10102f21d6422047cb8f9643c43e650f78c2e2bdc57c90f71529320e87e91012206320a882c1011c61440e00e801b047e02cc0b451018152029c11f802702d1))))) (q (q (q (ReplayFast.packedGroup 6 0x19dc6b1d17b1341268e05589a29a47106c0aa849e994f185432084910ca61bf46534d17810a05fa666d17b1791329e5bd8b5b83ba0b1a4a7d17b16e912462c984908107185404a857d01060cdc1e4894f08021e0432091090156194c4ff89a30d8e198c4fa8959218a021412a494f866e0f2420087810c8218544ad87310e5e1e6488489ff0cc6253a4ffc0b70156202a4a7c7390c36192c1d286710cee253c04283da929f27bc2328f07136d1e062cb8595129d020e1d280830cc2185450e81dfa21e4062041c0830afa192c40c8641074a077c40c86410c2a1cc480c87390b6627dc1ed808512b21ba633985ce83bf185450d89f112aa34a404286530d8e05ec0aa8cfb093e10048ac408385ca0e9440c8a1d13ee185487885030c821854398868320321ce43b8828307b636346e28085010606e46b1856503bd09560aa817a812b15f41d2821d219245f404a89ff0ca212ec5ad917312fa27b45ae8ca703ba1e043748255053e434a4ffc4b9012b02542be90c922fa27fc5d386171ee608748ab83a5199927fe1d2857d043a43248be809513fd3336320910716ba262c8888d17172e16cc2a74bcb9a46194a4d2c29f0bb11e263c4859b0b3226123c4c9a50b3a2dda248c5970b2a260204ac57d012a2f2c864917d043a455c1d284910f122f925e5d0c30ce6268c1e4802b142f333411c49a38ce602dc405c2af141d1e261d2821d0c2a43c432081010f12202c2ca91110ca61b1c358817f010a268a405d0f116f51e2632087fb134e2de432980850d8e05fa248c61521ae288c8c090f1229e455450b85b309fe445a04ac3a50afa455c10e90c922fa456c31690cb021e025487a8101224e2f2c33784bd0922124c405899d22ca115c5e281dd010a18043c48df0979708748ab864b074a338424d82f522be115c2f8862b0ce219dc5e28bcb133a166c6e0515f901619dc8af867090171ffc40550f5874a455c10e915b0c2a3dcc32590d7230243c450684bd19c20bd487a51818c2a460287ad0f1229e45545068a170b6613fc33b90f50aa9432601380292191456e8bd90d70c2a456c8c0c95713e645fe2ce80850e621ce41ed517da1960cdc1e490e11ea5456e8bd861522b545ee23291629ac335842e9457d8afa12d48bd857d094e1a7c5ca517b897215f28bcc4b916b712d425d8b5aa2eb011c0495171897245c28b9c4bb16c145c625d8b64a23b194c3acc6fd0e420c24195832d05620a7c3ac82c0a17f1dd43bb86fd0e9a20041624f8b83b623e27b8c29f04d53dae2329126995316542c98aea903316542c989f08afb0c24176857d173e455c40c830917a33e2c22b8323217d2e7e05480b705560f24137801f01252066306849b06090cae363872106120c1417f8155061a05ec195807f053e09ba400c5ed087d1ffe2ca859316d91fee2ca859316f11d660e8826a8afb3dac30d916f05da1d642be87ff19aa124c5d3822d22f61d64114821d0ff600a415e83c9190640fa3ffc2ed045a3dac3ac857d0c3645bc10e866122da45d43fd8ba516c22e444008b9f20062ccc237840f1ee23e3a3fdc3a50ff6185c3ff8b6322222e823ffc6170c820e945b2859522221f943ff8b8f0bba400c7f48b308ff7344c4f6911113f91d6633985d904b214b480d85ce8afb3dac11682ed0afa28946548b8102021d6458c81010bb20a7c8868a8a8eb3186c8b78bd1103219848b690030eb22d5420787fb088132a67b5857d144a186c8b78ca90bb20a7c58d8bd3020211947dc911c995704047dc8caa99530bb47b5857d144a08b4330861b22de45b48ba8ce102aa04045e98be10c4232a22becf6b0c3645bc176857d22e245cc1d2821d22f145ee8ba8e910052096450783c8a2e745cc14f82591d222e145bf862116ea44745785171843a0e948b891798b2a45de30a81010fca17a48a05171845a19848b691750c3645bc8b88b84a2eb141c29681e5066e3d4c1e4517196fe18840808b7519520554670457d874a0bb48ab821d045208b47b5861b22de15f48b85173941e43328b8c2ed13ed45be33b84bd19a944762329074941f10042ea457d8b2a1854888857d141e16cc88e4a0f8c821854398874d0fca17a450f8a0f08ca10ea8b6c43302ce127a8b5c07f04e545a62ab8632a2bb1bec37e874d0ca6179421f51538b32370250bc9f11432444450b4f6b843a0bb48ab83a522ba10ac7b59153220e2e9a8a9c61716ba2e648889137172d3dae215915d045208741769157074a454c883845708be18042f886291bb640fc2498cd50cee3daa8b3d0ed087d45965c0846516e1454e215915d045208741769157074a454c22b845f0c0217c4314862b1bb640fc2498cd50cee45948b38bdb08ca2f128b3c6170c8244442ca810117ae33b45e1516596f211945b65153a23245948a9916317b5454e30b86410b2a1f9439885e90e9a454a8b2cb7922c7040489351618c2e32d2888c5952221347668e8440a24f3ee4893515f8be2115a8aec3a505da08744ff861522ae28948add14f22aa43c42d984ff0a0a377450b514fa29e15f28acc3410791455e19e83fd079145568a787e4a2a7040421e514f8b2a441c4f84a239436441c51150dd80860e8a176c2ed229e3d8c18490dd22a53586200829d1ac1454e8a987ad06460aac2e9515385da0c248a78f6305fe0c0c30682bd1f16) (ReplayFast.packedGroup 6 0x16ac32083a513ee289c4ed8a1d0976406488386530b6608745cf832b0c02182c15d8555138a43145104b878cee461a0efc6171795020e6b18ba71fd22e1c0ef80830b5243ca865c2a31e453fa65c385a903be19cc30c917d19a91ba62d386e8970f020c1e580b703be02d41e683231ec600ac5c38239134619b417f860123052e1e20086730b56173a4ffc5950b262d72342c4af096a2e1a176c6850c65077e04181df05da1d862d3867713fd0bb60418d632312077c6538ba90c2e169c3208d6301063d8c5c58b9509520bb419b8993079e165c200872f21961e645d186210c660d4c2bcc55d166d077e6b180830af22bcc257913b0cee020c8c487611fd216a430b81de9fd319dc1e580b7015610042e78e470ba515e68c48761010644ec33b8d631fd219dc1d283cb080215e425384f2a277358c8c480830ec22ea45c583a51ec645dc257913aa31702dc05a83b9005a0c8c15e82fea277185c80c85b30c5644ea6c7c5931b1e40223b0cd63173915e62c986170c821ea43b085cf19f615e42d581dd132545de30b8b8b1746164c32086210aae18cc3cc872f09522e524ffd17713fd46266b18a02a30f44bc85951858b361cba4ffc5a713fd460e1a08456a3033d3c8044d638106358c33685ab0b524602676c10119d915567f88554a3030f2c05b80b5079a00a401582390e6d45f625382eca2ef186c33b8cd5098a329a8b8c04f06d545a62ca859316f5453e2cb8730a1eb10747c94d638106358c8a78337079e100437484b921ea28928a7c4b901060bb4653514182e60f6a4ffc33713fe0f3a77ac46514e9358e25c914f05da3bd40418d63066e0f3c4d1810109722f044d8841d0b2e4502879c9a32165358e04184b91dea453c17683a5066e0f3c05b80b513fe198c33b81010c8212e430a8d630b2e1a0c3d491770e921d5c10e8737057a3d740aa848b21e62eca6b1c4b91ac5333625c8ccc9017198c405514f8106329a88bc6770b9d40ee07d88509deb12e40418ef5194e0bb419b83cf1346289a7f4c4c509e53ede300860b0a951cde0b587369deb12e40418ca705da0cdc1e789ff0cee3bd2653c3370799253e2ca89f68e6f0c8c18140838e6e020c5d346a18b66174a041c94f0e6e020c32086170b52169c2c883a5173a329c0ee8b650976021439490190d42445a653c5ab1325253e501873781060e9465385a90b4e16ac2c88bdd129e26bc5c1810109721cda4a7c4b9129d348e7db8440994f329c6918fe9010616440428101096e190430a87310d8a05fa653cd231fd2020c2d485a70b56040425c8ca69fd3020c6918fe9207616ac2c884b70c82185439487631b1a43c60ed88b0a07716a42d589889fd3169c2d589a89a47348c04185ab12b5348e1d280830b52169c32089f7143a12dc878457f8a02188481d457d856618942f7443d8b26165c4aa40838106130434f8083087a0eec691443d887a2bf4041914f087a15f41a983a50afe45a267fc52d06c233fa2bcc6170ca61c8437e82c10bd60ac43f28579043a16cc17f85d31f130c347c44f03896a2e3a2bfc617174e264c5ca8ba9166e19042cb84b508de194c39486831fd21c8437e87790f361774196857f04863c0a8b4c43d1405453e04184c10d3e10f42be914ea2cb12d457a51599f8e0b1a8a7ca03174e264c5ce8b950c2e19042c981dd096a420e39487631b1941de83b85d89a4719cc35886e91187420c2ec443d8106130434f91590afa020c260914f11860d4c08084b90c2a10f45e989a10c82165c32986fd1f7a29f221ed165087a118c31c8b58887b040421e863917c910f625c86150c82165c32987310d8e1d340bc8d230879459631c89b0a2b3192c2be80830982453c4618353074a45628afc6291a6a115a8acd0d7097218544ad8a27142a28944f58d290b2e118c394877919f616cc2bc85e91f253bd686b895b144a165c77a514f8972230c041914f020245ec893846906a62d1a8a7d14f144a165c86b8ef4a29f15f44ad5097a12e3c1a894c76f1b193bd630a89c5142a188c258912893af03342e948c3810615f446189d71dea2c6c8a78101151a434414f910ca29f19cc5f24ef589821a7c77a4b5b80fe05fa4ebc6410afa230c08084b90c2a275c2c986831eee2d6c50cc1011f7a25924ebc641020212e430a89a90b2e1a0c7bb8fbd1509230e86b914f12ae28642cd84b90c2a194c39089d720ce230a8a7d0d722b2453c25c861503bf0e940ef514f874a27548a78a1ca2b711a47835159a1ae19dc33984b90c2a28742c986830f36289c50a84651e0e27128aac62b0706115a8a7c5930972185480c86530b661c8489e85d0a18b1894309855720a51cde042873684ab18848b44083a2e2020a04ac3412231020e0418ba7010602542be8337079219045018b651326165404286170ca61b1c4ff8255218902660238098a22f095c2d9910f853e174a884c2b3058143c62ca86150e621a0c87887390ee20f6c698c2491b19020e2be80831a620cdc1e484010dd243d65f289ff22f619dc5e947378c2a07748ae83db058a1cdc2f38728a187404c3294d31874a253e86b9180810702542be8083066e0f2420086e90c82253c5c285951a6226c24a7c4010c82430c2cb894f1a63021469881550b9e431633086632189432e74890c98a9e3e942e9494f93fe19dc4a750c393fe)) (q (ReplayFast.packedGroup 6 0x12fc24f8155012a45b43f5878917a6346c07a84b5129e267e30b86c30d8e3ddc32985e705851fae2d3833706ae0d8c1e487eb005a02ac64c89a30612267a4d1c3570fd60cdc1b1802d0a1a1094325861d0576183c30f8be517a6268c2378b56934718d43cc86c1096a2e0c71c89ae929f12d40bc4095804a020c1a8835d17a612fc212849f02aa0252313c59b129d02565f28bdd16ae12d42b1846f0c6e1e643609146804b009404186271ec6268c04a83cc934718742d484c7134642ca313c083084a00943138b73a2ae44624d1c67319aa268a20bc18d082d189e0418025084a12fc24f861d0ce6192c2d4867105e60d448b6835f0c4d28460ee81db114d189e212861d21162844313900c942310948af4025810600942aac4c30d3d109e21384ad09522dca213cbb109662da2012c555194e00942138a26929f07740ef4427810616a401285550e6e109c50887370c2e19042c986830ee236343f2c1dd03b622ba39bc4b5095e2ec2213c083004a0d745ef40258aaa329c2aa8025004e00ac1e780b7016a109c184822d0e6d109e2aa802500560f3c20080b5016e009c0418427170e18441d2835d129e10f450e850319f61f92502cf5d1ed20c02012c083084e15545c38611074a0d744a78a1d2032441c2d9821d0049273605b8c82804b020c012835f066e0f3c67d918a929f12d42578a0491db18444a7481385663f5a405c66b0b9d1f8e3088cb48ec3158c47644278c2215541d287610b26140c21383cb079a02dc05a8bab00521f8c18487e58e6e08743f247e38aaa109c40544298c2232f2213c555170e020c3b085550a06164c28d8611074a438c3f2821d1f0e184487186410b261a0c3b88503084e0d4428f88130a49109e1d28611203216cc2c986410ca61c8428187e5043a131c2d48329065a0c3414f84270fc6055418186630ba9109e30684270852273418350e3895e12d45d947618aaa1d846534bab894e12bc25d84b50d3e2d9a405c3cd00560f2c05b8239005202d405587370cda202a3b0c0830b522eac3b08a11942243561ae8f87861216a419b83e1079e09c405b80b521721cda784c60b05fd1d8625784b50ec12eae0418bab06ba3c244d44b878b522e1a784c6110b2e19043418f77098e108c8be4bab8106131c25784b506ba1a7c5d5476197721d845d94d619a36266e19b880f809a0da23e7c0f51f7915560418425097e127c0aa916d0aaa203c6b0899b144e1f3c30b8641170a165439886c5136238e6042817a9ac3020c1ae8554979712d4585480f8aaa020c407835d010612fc34f90c4929f458434185e11c71203e2aa808306ba020c25f916d0aaa1904407894f179534c6578808512dd267e0f1899e979718442d386831eee0cdc1e48d1b06c603d47a982c70a1a288e0e8852c933f08b4138494f8b2e16544c48083097e45b43e7480f8106109425f916d093e18442aa8155129e190439886c50f9e05ec3f0c9f7010a256a3e7c5a7219a0d8c19b8f530eb314340f1852c8aab020c2aa87cf084a12fc24f87e10eb2203c25a869f133e2c2c0ee91290e3612d4833893493371a7c654480f897e12d434f8bc68eb3020c2aa8425097e127c3e787e10eb212fc212849f02aa1f8e2c98bca8eb3020c2aa8425097e127c3e787e1134e165c30b87588fc305541d289590d3e1f8c50d90e30fd21904341873114461dc43628d3102f51f3e3e784b5010612fc7c3869f0aaa1f3c6b08083084a12fc24f8651101e346c07a8f0903ba37041af861d0c961f844cd89e70a260aec8804f87810612fc34f8f870f9d3e2e0eb89309f0f12d45e4480f897e1a7c4074f09a2b23632407d0f3097612d44bf81dd1a36203c07a91589ac312d404184bf0d3e28524b4c62b20191f3e2aa87cf0105204e2b181dd12d11f3e40987ce973f1b140bc48138b26165c4d4480f892240246c6856503ba229a3e7c6110eb3190439886c5084a12fc24f8155173d15560418425097e127c2aa87590f9e12d41dd83bd0c3a16ac8b7830902ca203c8a191828fc712d450947cf8eb215541dd83bd0b56020c25f8425093e05940aa916d0c820e9412d87cf0c2e204c58887e3230d204e30b85ab0c82204c2c9911c90270c242d5881319b244fc13782bb00fe0bfc0bd830d0fcf1b147c347cf861216ac3f490e30f9e2764329913f05760caa3acc555010612fc212849f22da1d6425a83bb077a16ac30e916f061205943f0914319b244fc15d8d6105fd1f861a887e68eb315541dd85ab010612fc212849f02ca055412d90d50eb20c243f085931f151f862d587e123051d662d584bf0c3a0eec8b78425093e05943ac85ab06120d441f087e719b209ba3acc6110b5619043ac87a30ca6164c1a8893f1e122d328c3ccd90d42406286ac61107760c2432091870b5643548c1ccd907c209ba654c4bb096a2dca5e5c6410c2e2f2a2aac555010618742d5916f230644ec8c18ca91f17185c3208b1314821a0c1598f771f160b028c1c5ab010618748b790c5230543ce25a90f2a31303d468d51878e621b148a3d1471a35460e30b85ab010612fc2128641074a45a43418f7722fa441c10e8617223945f6542917790323ef289dc4b509762ba2879c4bb16d9431625a84bb16e93fa625a84bb13dd358e25d89f097971cc43628b9f82f2206607a84468aab20643f491570612) (q (ReplayFast.packedGroup 6 0x365235ac0530d69426e03c909a997b01047c24bab84a22eaa129d0fd20890946326825104a632f25d5c72f0d061c6c7bb8bab0659461630991849a3b185468e44ad895a1a0a914c04d06cd489e7c68f799ef24112669ccd30c65489607c8fd696870a4477d48c39186173a599cb43166611bc5c84dd39c86374c0958e5ea447010c0395221870e487e2e28ddca43b171c2e9521b8bfe18040794f8789563e1a2a2c5450c1d486620e843e94d70684190440f881e29aa90bc30f0ded484e1e6802ea0af415c909854ca42b438411f52138b7e171c11f5211a3b62c72907c12101e548368e285d4a417064c69d52098b8647e42ea520789a63382837d06f1b592b56322864115a92b163218645158948162df858aa40716742cb8aec9a1718ac685520189be3f348ffc1a1060147f605980b5239147ee18789c4a3f30a2c148858aa3ef14242d38e910b7e3bbc2c551cd8a1214b402791cc9fbf169c7ef51f58af2119423491f3968224062af8900a3e3471461d51ef8b3a2daa8c7c1c1231d47b60cb91eb81d2049a64ec02719392ac619b802c95470cdc50783c6953f2a7c551846915612a7e2328a9e8a870fcc2a151e9852a08fa8f3cf99005d47961a083c6911b101422f440f911a11bc20746f78dee0b028f1c19f0295344e30b8d12a3c30a6410051df853a17228eec4030711476e56b830f151d473e28485a71a06163c0df91ce8f7f1efc6d651d9a06e174a825d17d09452916300904b1ef9103e5228a4908ca29421eec40f07b9475e4848935081e24628eac9eb212e294a8e9ca2722162ea2827c8d911d60c3c47c4dc79b8e36e48278e94953f11bc54f51d18342117a6e7c38f073a373a8e7c58f0b8608da4b9c97508ca25ca8e6c5090b1e41ec2964cb58c2243b465a51cb85b6054a8e2c0a9015617226e3d1c51b8d47262e485d29f2b0a6c10049499f2a00ba435c94910d611cc596494988da1194436400580aa0012238c4b308e121c62af894888e3103c276446b88d621c42388b92a38f165457451c5842a08246df511985b63b9a86ccdd51d8a083c75a4cc18aba22d2585d1c715f7471488c4ae38c2e3302535d0d914d5284e5098ae315f6118c5854a13942611a42328adca38f2d645d4846317a947162348465168d470e18788629b8f3a948278dc6a3830afc3d951bf809a04328dec0e501ce183a8dcd1b91d4a084c6e351bb8dee1b82636c1bb18d92f3649a81f3179946e6108821b1b7d0ee679f90b307723d2a8dbc62b0a9946d622e8c4d08ad46ce1d190dd1fd546c64fb84ad141546be05480a7064546b61478322a35719045d351a98566469c22347a98c8212b43d451a781ea3dd212dc25b0a413f562888fd4a107164c320861303ba420a8d2c46d105d427684e8520a347166c0ee82b305821be43b18524a3430c343e9519f8b36164c4d6509d8ec642728cec5651199466e2ab8565126515ee10e85b30af546662cd8593131d44ce8998d8c925324442568928a1e307748785197857a2812878d0f112b546562d48d289ebf192c7af8a04a30319048c04c8988c632224cac6430c8226525dac6430c822ed2732c7290a0639926abc3291aae0b0a2bbc05f0aed1e2688481d712750f6627183d8892312443c4514d8c2645328c9c6410c2a420a8c8c45b08ba100c26f502f853640ba8c7c04f03cd3c463258f10a29f19048a7447188e22cd28c6c3ff07953e7e0278f9f06cd34ee7ae8d3b0601092612483daa31712cc25889eca30f11946bb51838c822f928bec3ff07913fbe3158feea2df377414d8ff0a2bf0e0c1d1514785663dd28a1c3831bb944fe2d38e9099eb07445b0c5a70a5927ce3118cf51911255e4ab859d0b2a263a4abcb610b2e25f23c0c78113e6255a894c01d00560d9a5dfc641177d2d1666286fd0582179c2f08cb492ff2d142ca859712fd2d165b8859d133915e62bc8b4488d711ac438511d88ca11a4236886c968b2cc42b4892088d7119c2358b44a2332e542378b36a20f2e542398886a1b329ec2318a5095b70acc31182d294272b6c57a49df93be27a450984631401277e88390d908de277a883c9e108d227e256dc46f15b522365328469149121c6446887108c6221287acf7d05fd43b6311862115114146308905093e716744f950d586023df615d82bd00593dd630b8f7c9607190c3208b02998b1e8c6624f1185fe3dd430747a98f521d5c78850cd86ba43325c1c61b0c960aec286860e935f26bc2ca8597131126be4d7859d170542a68768488a11b42342ca8597130d42364d6859d17012efe3218bbea033075c884500d8c4645827c3c64321e93da63978cbd8e360cb2641c99f02fd2f460428c349763192c01682bb20192eae12682c6970f188c54648ed91da176c2f38fd693473c643cc85eb1fb1096e2f0908c812b020c2aa809504b6329a34fd0a90c6d096e0128a25010602544d185a90d3e2e1c25a825a970f020c04a89a30b521a7c0128baf095e096e12d90d49347185c34f8025012a2efc5e98bdd134626bc32184a90d0607747bb910915192dce07a8d0e8d3f0d740414095810612fc34f8083012a10945b98095010610941a886b122bd268e4d7859b17b9025604a802514491fae2d58cd4812b020c04a87eb0612455c25f842522da346c0268337079202dc7a9822d17a11fae0418025084a) (ReplayFast.packedGroup 6 0x48f2709c3d30ad936de7098e349b6b36dc6da4cff8b5a33fa959c6410b2a12ec3975091a012363c3bb85e1212149ae0148431193649ac24e52b1861209741478f5d033202e28ffc56523fd2af625784b515794abe18492ad045a43d2956c02d02ce4352955c509005208c415e8cc7182e0c142008167078d4aa611883091bb20ade13880cd012503de15b80f705854a9e25a872e9017202c2794fd998323f646c1529f873a0e5c94f8d68a54b116c201845c9fb30e446b845eb9fb217ac29152a38c320b6a7c1c04300e135363118f8322111f0e3e1861905b63532950c3e119313e2e50d88c503b225624a9c8bd141a07644a94a1194223e2c4cc52918bd60b02442c5f10bee1172427c8850202213a369c6d3247910862cd9290802f108400b529f809e28b2797cf2f24794a760c487b4a53714047d644f78cce19740d284d909ed42b6333865d2159224630c861d11222cd294cc095093946062c99180978f188c6694b9382022e4a3e5cb9b0f962f1a59fc46925312cbe59f87cb165d4a662378b8c945b186c30e8a2ca15b135c2794b97971e11cc440488b88ca11b444548b58be217dc091845b032a052a444c65d0cca173c401c40507451ff65a185ce8f871f0c3fe888908d21f0c30d8897020222fc40185571181225e08088b491131ff43e18619020223123fec7c30ffa156c2b28567172e222444b88038be217d41c1854b0bee115c203845d033e197433285c7253a200a44bc619112e03f450f48898f86156c2b28567172e186494c865d0cca173c2fa90ad22be17140358888a533040450f48898bea17c42fb838308ba152c0918888972f1864448c10113d117462e385d09113171c05c47fd8f86186c30c87fd08d222223fec7c30c3618643fe88898202286a3fec7c30c361874232855f08da1ff4444855300be1f0c236855f0c36197430c861d0cca0e0c9328891253213647a148898cce186c32e86190c3a22241c184f324c9222630d861d0aa51ff630d861d0aa617dc2f884570ffa1172401c05b01711ff60cf805b0cce186c32e86650746437436e84fd111201ac7a147c38c3617d42f8865d0c32187433285f70f86200c5cd87fd0abe15a45cb8b2f25364a7a401c5f50be2197430c861d0cca17dc2ad85650ace2e8440192a116691f0e30d85f50be2197430c861d0cca17dc3e1891f124a158c2ab88fd12424a861c1929f88ba152c22b819f080e171c05c929d8bb203441d1529b8c3618745978383172d4a66333865d034e13f27b8c30f05d20c9c10e8f70a52f12e47ba4da98c82140c6d44341868212541e7529599364a4e81c849ca523077412d4bff803a2ffa947c04d1a1d47fe0ed825aa08f16bc2964b43880e2d0a753c19b23fd3a6e21591e49d2f130424e4dc383e6411a6ddce971b8636ea74bce97041e082c74d4e979d2e08547534da580a2014c02b8da4a51b030c10d82a8a517187432484bf0ce14a2625e816aa50f19ac337826ea50b479c19b802e8f231e4468749f388ca27ca941c5a504620c0c17f860b01de1f742c752058a1e4812731ce631c1d039e07180e7093d32362df8c8c9d933b2429a8ea883f70a140fd4e6d80f601e473650c787f2431a762c0bd00cd3a6674c8e9f1d8a082475a4e999d32085c1068ea49d333a641088e94a503185425c872e9cc705cc731527f927a23140ee88aea4fb075c0ec8a1aa4f749ec4de81d712c549ee0ed81d9129949e610d8068a4ef00d4032479181c201343c852759eca08da939c3ff092d49c623d816aa4df3584251526d80620192934c01b24d10bae15c82eaa4d7066c0b4526980520da23cacdfb1bd637b46f987951be94706015802923810aa613b82a8a4cf07141498ff09ec300fc7b0410d807e0432932cbc3172e11945eb5263801e005436b52618946127c92bc33722f942be2d090ae85af014c02a82d68cff0b5c92b80530cfd497e1e08c9aa4bb0a6c10249a388da12e43f1425b9346177412d49a3934618ca92dc1010972449a377c0c30dde019a7a0c29b1e81260e4c188a2a4b30fa420a49838c72261c2af85650ad2260c4c0897120630e0c3158507227e0d6c81885508ceb19d43bd45118a220e142a843438c12127c251834322f9495e16982d70312408292ac9a50659494e1ff83c6a4a31834300845aa49f143c2a64a0f941e17042c4524d878a1272925c42f08b94926257872e8e1b013c55844898e1a1222732c6131cc9491e02d90d501d200b2922c5370a663b6a64bc279192d490e5ed8b818b322e02168c05105a149060e48202a47f062c3da523d87e20cc41b9523b81d21f7291cc18b023d42be284858a9dff12fc85748118186019a3ecc69100c91ef62878cc6836718a40d988111dfe206c23984650042006491c81070fb21ef291cc05b00b248de16d81509dff3bfc31c881aa46b0b6c7674eff9dfe204430f86350f421da47c852338b0a0f22918c1011f7948962399224a08f0ae41694f4f9e9e37127c7c46f208e3e3a917c4b9088148b625f849c8cf719ec033522b85720c3c1694cbb861232ea903ccc704623c22663c5a5198d00261f580088a8713242a152058b3e4812342c4b90d0940262c990089bb30c246ec4039817e00e287ec4bd240d1d662d787588fd3185c3f44da98c2e36a20fac05503e93f8e3208fe2a09b18448264d958c26)))) (q (q (ReplayFast.packedGroup 6 0x2c4c1878acc8efb25bc4b2830f12cd1b76224844f039119ee42b91c310cd199e7408dad025e395a32bcafd161a119458e45f79362268423289928beb151c92e456d8856116a182c3090609154e1f686b6828f3a4c443412b88aa183a086ce631c61008e011810d25aa2fd433d802318020436086861902560b8c0a38c650f86336a095cd4b0bea04362b6861d055a2fdc08681411991020e1c0921e8047186416d8083004615b430e82ad0556332444285530dba195c64881ad0bee138409580350cce19746a48d4b09e61adc77d83eb00be350a2fbc4e1025600d41f38d490d6e352a2a9c1291992008c01a82ad0556154c26681911a960f9c44881ae8aa718742b68083110a01840a740db803a024a041c0831882036c61087c318a9036e30c9071185d020e06d80c5181a008c2a985ab0cd20744138856d04823e5c1e883d32546199c32e861d0bee16ac6a28337010616142e74553855a186409482e30c3a4b2c08586dd025633240c88c9081b74a8c6a44023981a16ac47f865d0b9e154c06d861b009e07b40de8c390b562224333861d04b23ebc1b683e500461df409480c50f060ab4155840118ba133466c8f170426309c0c08e8d188928b6027836c91ff22242a980db04b23ebc3c1856d055a0aac12080c50c36186430e804f06da0f447cb847d02521a7417191bf0dba1d0c095841519220f9c26648898aa6036c12c8faf0ada186c30e85ab048222248b8804f07160db41e88c5111fb02f47cb48898c32187409482e31afe1b740988d4a8efb18641718c4081070f248be83cd016a020c0b4849e81b733cc2a98c330062303405e877d0252019434a874304823e5c1e887830c36187415683d319de0cdc06d836d19d601341f58c69083205cc27090df19491df630c877c81b7017c2a98c33006216ac3c180610cba0ab415580db0b9e33dc4448b43099a33e464383ed09c604bc35b4553945a154c1c592d28aa7012413282ad012633f4516805f11fe23f413287830ada19742d585530b9e0fb45a18cf8945b23fc47e82650ada0ab46758cfd07220fac13280491932154e30e83d1082a043c39f8c690d1e00cc2a948ff84ca33ca47ec265018a33ca44bc2c90e591e0e1558783017a32fc82d8c2e8f07303444b8cbf04b23ebc30d86190c3a0904027836d07a230bc3c18f96916b0134087489784ca32fa442c045021d1e0e09492c88be30a1c1098d388adb186416d85f10ada0ab430d90b919ce00d43c1802119b233241f38885025206bc6a5889189c21adc6a448858c3a042a3c1c5f10c3a1e0c094810a8f0702d42b680210556009c2f880e10c3642e467380e3195a1e0c78b8cc88f07324469e8ff11a0a082c0db81168be317c430c90da8be315b403080210be217dc3e186dd116a04849528cd88dbb18641718c6e8d6f031462745f58f8631ba2b6c2ad003617d403883a1055a006c2b685f5110a006c09f86dd199119ee0a18c110f862fb22fac61905b630022b6cfeb25a9154e30c806500ce04a410c877c81b719742d585cf0c36187415686b706ca3e0c7ec836b005600a419b8c8f021e28b42d5802b07a219742e78c0d0c320ab415580db19b20f9c2e282010aa6225c96580c5082a1cfc347927700ca00cc63445538c3a30646028bed17f614d48dc40db8bea16ac33383e504ba3124197802900560f4432e85cf181a186c2fc86690c3a0ab4155830524d605bc2b680db18322fb46048bf1182a22442a984830aca23fa06dc051112e03143c18d711aca31dc6598d1f19d601f401980db0372086433d48978c3a360c6798c7d0432225c47e4783816a197406283eb082a1cfc80787830a5e230a2b6c18118362d0c0cf8da517ea32546618d831a5639b46af80c507d60a042b64c959ad2359464a8c771966354c68f8ceb018a0fa4019828103723462661ccd7018a0fac20a873f201e1e0c29785350402330a7ecc61d0c360d9435b86670bf219a415682ab0b560074027808f04e20f94200858501724b3c7994c0d855a0e2c7ec929f1b0635a41cb8f83181945c630d86690c3a09c47d79170a53f4b5c9668fd90716199c30d86690cba187415682ab0b56173c606929f06ca4b4c13892d107c94b5e7ec8d82a5ab18641718c009f5f00ac00f8faea59b0e2c1568f829fb30e2c966803d1fb24b4e0248a2c9fb33f641c7839d18094b3632e85ab0b9e0e2c333861b0bf219a430e82ad05560d9496683e504e2161435b833708021c4c1b5801d259e08fa968c5850bea17c42fc866900be101419a8a2d017240dc00e9057259f3a9c04a52cd8cce186c30e8365009e0f9419b836aa59704a40d492c985c63322927c5bf249d4b1e6b386b5258b004c1b94db99b723a7c75a820b1ba936e69628213041a36e2962ce95043236fa8dccb3102022792182c30503320bfa86cc1a509e940ee8dc90d8891f066c247816c9d27040481d4dbd8c8e183c17b858e9b7703bc0b44db59b7636f47498db4a58729b455d830f15f936f66dd8217043208346de52c18c2e4012904c59f24114afe3228aa6a57b03447c152bb9a4a0d921efc3df091a49ca400c10110023dd23d4c5950f514ae62119100a2430214890529782024a5a7b4c6111ed14ade2d485cea56b12d43e94e61825638fa717c6630ef538367068e6102e638ba749c213043608647494e35a01e) (ReplayFast.packedGroup 6 0x3ac0138c25184219f46f9853f1bfa15262a482028a7f19f46f988db0e8a364447f80e91bda03ac0768375004e14fc10148ff8436381a3a2c2210152006c435467d982a236c33e8e0507f622842c187450ebf321c70347458be2381a33ec75f11b622842c1805501d237b403c8375202211446fe88ff1809160e11080b7015203a46f683750042026c0c381851c0a37bc6fd8c1b18663c5c14c8e091b2237dc6f9820f08a237f447f90c68b03309c8638d908443018c110853d864637ea1dbc67d1c0d08862a28df300aa03a46f6807901d60dd406b8027061a06143a28bf7197e1aec29e83e7080a101c20081ff1bfa38146ff8221090640b419882e712de0eda29eccbf0d761d145fb80e91bda0c342a28df301da03ac0138c2518421604297853d1bfa381c33e8c6d0b0637d2636c18506ea035c01481bb05ce30647dd815f07e21b4423d8dff202a0f3c2b582268cfb018c10882131bee2a846c845838cfa160c880458180521d146648bf701d237b42a28df301d603b42c085c900aa3094610856b08a6183c2c18c6c99931d145fb80e91bda01e41ba81850a8a37cc02a802901d603b42c081ff044232fc35d830d01ae009c6128c211c0a33246ff8483205a0b9c6fa867d0b0615ac30783b7066211546fe4cc99bda332466bc3cf0792130424f4cc980aa15ac2c28c6d98da37d22c0cc251842332470283f707e637f46ff812b8b0204aa664c4511bfa330e1f58e00997f2fdc0748ded030a15146f9805500f20dd4010806302b20f9c05c8cbf1c0a330c1f584511bf9330e0748ded030a01e41ba85451be601545fb81590042018c1f38c09017132fe1f68c088e8b1d145fbc1171c0125be2b5867d1be91d1670480e91bda06142a28df300aa01e41ba875f02b240443a2900f02422fdc6fe8f3b0716488c4b74bf781d237b40c28451099f38142678e028ebf03ac07483fb07f238147b38dfc8cfb08fc81f82388a9315042a4860e8a7f3084612853f1c120fe429780791c0e0e5c5fb867c86eb0dd413a8545804e3fc229fc53f0a890dd66f982851bf609e46fb837500423c5c6f743759be60a146fd827500c60c841438e09080237fc2028dfd0662101c7028e0104fe37d41428dfb0142035c17282fb1bda40b435c900f184e0dd22c0c4010b023cc236cd087185d154e27185528b7714cc143821303f21b643af85ba996715d46fa4cad87de3802408c20f102106c609481b0991f0a7435ac063064507ee35a8372823b0b3408e81fa8e2b0e74703424b8426381a08bc0c51141018e4508e07049637cc1098def0322063c0c98deb1bda37ec1668c8f0e2a045c7ab80070d22018a2f8c213050e17c2652cf65047d238e33585d891b7030c450406380c6031470047158322063c6f587151bd922866348d90849731a46c88c8f04950e7e1cf8e06849702cc7f88def032637ec0c78ded194a307c61181c7037a07146f88df5060e0b9c41181a511c6236c25a817f0d8e1b14329871f0496228489e826890d721ac7f54ca598d2381c6c880b3043242f46f84c95833a4742648cdf10432381a647cdef0322362a2dad26700f637d2136c05f017235cc14c828f1bea37cc6fb807b037609b406190410b6a321e1ce8e008b770a1c1f385ba98fb03141684c77946237da634cc331bdd2fa606984cc899f133c700479d80863faa3c3c38b17d109b629a85331bfa09b470442c99c120fbc063852f04ea02dc1c187871bd6014c0c4800d1be60a4c6fa82c91e9100360c48053059a002c8088ff9204600440fe400b801600343ce4787870a1e1a518c0d31bdd1b960938dea848709dc1218a3120d118160c581871bd637b46f786050dca3642633cfe10d92081c6fe852f06f323fc1bc4c6585f606846ad4c5d9f4e37c262ac5331c0d2a8602c8aa098a301ec1409010827b04f46fc437586ea313e29a8e068dcb309c6fb80c7042a00d4033868b1fc21b946f9874118a11b966138df7018e085401a80670d261bc43458fe10dca14bc6278c519c12100491e8dfe989f37dc10a80c704fa081c15382431be91b9666f8dff08021b947044c45819e36046c88c27042a00d461c4c41874201c261fc1931fa130e606280669867010c79b8df8985f031c20c4c27871a380a372c39107f20de2141c2830dc90d061ff8340983b0e847c14c1980f641aa60ac2111c0d304644b8e06980b14dc1fc900f20460dd400a8d268e83031c143820f0722431a2dac09b0a6608447dd86d90ebe16d42ba87411bfd16d629982790b6917c62998c050be11d061088740981336046f74741813e380444b8dfd0e8230446048dfa982306340c28e05093237b23a0c33d07fa3cb41e783d10ad6105460e87550e81302670088971bfa09e46048ded0306061c606cdeb08a23812604c533013e1264702818b1bd603a47938df51f761b643af85ba980b000c0068c66980301f41f48d3897f737ac6c58fc297ef1a9c6fc4bf5842a37c244bc27d0a620e3c1f5889706f12fc670183931c0d2fb66fc813f12df364447fc3951c051a9e6f786a7027a03a46f681851bf646bc6c4487d9c0e08346f88c3f1bf11e1e14483ef071211442978e051c0606342dd84cf0e8a1e1a435c13f1bf111ae235886b223a11d4237887c9123166c2cc89889113108c22d488583ae28723e1cb1715a20c3c5444783950a)) (q (ReplayFast.packedGroup 6 0x3409e809b8006018c093400d9bd6362c46d8df7051a37cc1478dfb04260a44704853301360472005cfe12479001e80f8dfa8007000c6fe8cc30042018c0038e05001a03b47048407017230246f780031bfa002c6f98c27004203b470480071c0a2d0c6fb80f1186636446278c9681e303b4704800b1be6001c70280211bde30cc5a18d91041e37da076cdef01e200340038e05004203b46fb8e01001637cc1ba80031bfa14dc6198efb184e36441ff86811e76082c6ff872d1be21d5412c8cb30b6d03c670080031bfa002c6f98bf706ea37bc619858081db000c6fe800b1be637bc6198d910e823802006c00b1be6000c6fe80ed1bd60dd45fb80f11c1214dc0068dfb051e37dc6088e0081e3002c6f980ed1bd60dd406b829d052e37ec6fa8189059a0ed2005cdef186636441f9852f01da37ac0298545051a37dc46d8375052637d403d82991bf60624808900f00060de46fe4007801637cc07680030992001c6f680f1004e42ac101400b81da37ac00582cd023637ea005c0031bfa04ac704853701da37ac0c5837501ae2fdc0058ff88237046c6fb80031bfa04ac70485370d6a03b46f580d705160a3c6fa8dfb059a0a8c91c412b823637dc148812b03f9086e0948fd11bdd04ae0038ded0052009c03d807d1bea04ac6ff41fd97ee03b46f5818b06ea035c7fc82cd191e37ea08dc8a111b603b46f5818b000637f41ba820f189e046a095c4010b0a08fc0b383ce82373284931837a800f03b40aa921b2496000e6348d91000614bc00380ed1bd60dd4010812b1be60b346fd811b0136062c0c181151c0a37bc6f6840319463c5c6fa8df70376083c0fc8fed0d1607f208dc12b1be631a46c8824b0052008400d80ed1bd6001c1668dfb06ea000c297811b18d2364410d806306363df47008117183237d4651911484370a3c14a8df71bea236c1078c18825731a46c8811b000e03b46f58053004e1b9c9338ff11c0e37dc6fa829911b6086c6fd818902563d2418786f10551046e45080ed0442362c08d422187ce009c03182210152381c10d82131bee34cc6f942219fe2088208dc11b013a07f63af80688237027c0768deb01ae1eaa001ce010052046c1c480ed1bd60dd401081fd1c0a31a46c88d8b0006027c0c481831bde37ec6f68f171bee31946fa8d911c06045c1c58c1f1846381c93c821b0d261a543788743251a0a9c20c84150b3a13943e940038052046c0768c691b22362c08b8389071637ac06b902100063d5c34883a700d208861258df283fb045c0768deb03160fb445080038052046c1c4838b01da37ac1ba80d703fa40846b38f5700061f620fec0ed1b15046e00380ed1bd60dd406b8027016e02ac1f3840307fa08047028dff1c0237cc0c5807d022e0b346fd8df91ace04a46c48dee800f03b46f5837501ae001c1f3840307fa38146ff8e01031601f408b8ff8800f38040148317071214bc0768375022e380c6348d9107ea046c6c5839b1bee1acc7ab82211f7e1a446f98065000e07f21face0301da046c7ab8d8b07361a441fd431781da0e2c18b8f570d2231a46c883f51be608846fb8d8b07f7236c93c8e06874f009c1f790cf1c1108860138221051a0e9a1facc691b220c5c7ab86910d663efc1c5837507f60fd46fb809d04410fd61c5837504960fd403343fb841e20441fac00703ed0c5e6f78c331b22046e0768deb01ae362c08d422181da37ac029837501ae0884147828b1bf637d40c4807b0f1e2fdc80842a39f8a175a110c02100c60882095c063025637dc1518df3062e0eb65188d32874f32b46be8e08862f04ac6fb82a31be60a340768deb031201ec0298375004e0f9c1fe8405209237fc70487550aea16f42978200854703b46f582cd0545088651880b8825704ac6f680f101de009c6128c21044215246f942a383120dd406b84d1204d08860768deb03120dd406b81bb059a1e3c36f871120d20c5c15183a70daa3d5c813412b81da37ac0c4830d043a035c0aa812b02be11ec1108df3075a37fc7b1856b182a1e521d6c0d701da37ac0c4812b02be0dd403d847b044237cc16681bb1ff21e341d68c6284430dd40768deb0312014c10e815504423d243aa8027219e38241f9852f0a8235bc6ff85750b6d0fce01382028443009c8678e0907f60fd47028dff1ade182c7b3412b81da37ac0c4807b00a60dd435d8159025637cc110829b195a3822110c3e70042009c03180b90402151c70483ef181104ae35e847f0dc61ae481181bb059a1e2c0fb82a30e4903b61ba80d70052309461080e901d603b46f680790442160c29f8e0905220a7414b829b1bee37ec6fa8df311b60b9c02a867d1bfa1144702812b1bfe40b41f98fda8cfb088429f8e09053637cc33e82971bea06ec1ba801b01520a446fb86d1189e07e2368c20f10d6364233ec2210a7e382414d8df300aa03a46f6829d1bf60a5c6fa82e703760a446fb88db0b0602dc03c837501ae00a43689023202a3f9c808822702be0fc42b5867c8a7f088429f8df705160a346fa8df30e8a1b444b7852f1f7621f41258d9092df088429f8df7051a37cc0748ded051e37ec1458df505ce03ac1838e070a662b423a2c0e91bda088429f8df7051e37ec1458df505ce0a346f981bb0b0602dc1ba80d7005240547f3822702be15ac2ba867d88f60f3c6ff453f81da) (q (ReplayFast.packedGroup 6 0x2e14e8f0e800f04a4085906e800b038c0b540039bde000c00580d31bee09dc6fa827d1c1209e46f980a118d236440028c670d15001600580d31bee00146fe800304f637ec13c8df3188a3172002c00304ee37d413e8e0904f21b246f9400381aa002c05d8c691b22000c0028def1b020fb41f780111c0a38246f980ed000d00160788df718d236441078df301e237dc0018c691b2200145fa4011998637f41f683ef1c0a38242a3812a800b06f400580a9040232b47008e0907d6151c6fe4003802200146f9800318d236447d38c908007000c09482d91bf1000e0058115027a1a2c36d80d51bd6060c6f68011000a37cc0788df70152000c0318f271bea31740dc8242822b00440028df30236002c05d8c691b2201440ff8fb2800b31a46c88063000a37c40db800b017602a4008811704161a2c7f681f7022a1b6c0788df7048637d40fc80d51bd6046c65181f5030637b208ac0051be206dc08b820b0d163fb40fb8011001602ec6348d9100a2045408d876a841700146f88c691b2200d408b800b0176019c6f787151b01001606a8c691b22362c0788df7002203546f5800b18d2364408d8005031638146f78d81041637f43a0901f1c11082e00580d51bd6062c70280a5000630946108449009e0cd4016844f038504f60058def1b0202ec6348d910e2a01a2002c0f11bee03546f58c69000a364208dc07b00f237d46518dec822f002c05580a9076d00460058c7718d2364447f800b017631a46c8805101aa37ac6fd8189023640448118ffd022e37cc166813d0022409a08bcc691b22045c0ffc0351be206f400581fd81523fc208bc0d51bd637ec0c48c691b22014400580bb02361dac34580a91bde360485e81171be1046e00580a5000601ec03e8df51bfe046c6f881bf0e1904f616681f6823703546f58dfb18d2364410a85b51be60b343e0411798d2364410a800b01761c5403340f19462002a06ac00b1462380c6348d91073e03c46fe84511c0a380c6348d911bee03546f9800b0176046c39f8e0107da138c20c40f19bee03546f9827918d2364410780f10d163f847f68bf1189e07e400a837681e331a46c88df701aa37cc107800b0176000c031812702522fb403440d5801631a40018df9059e0352005c1fd1bfa07fc0058403022e3812005c2211bf607fc10581fd1bfa017c6348d91001604f46f9820f00c603c46f5818b1c0a306c10d8e0881e3380410581fd1bfa04f46f9800b18d236442288e031c0a0e6c271811b0e7e03c2110c1ff03fa08846fe41ff84da37d4700820b03fa37f402f800b027a37cc13c8c691b22236c0288063066a07fc808807d1bfe0ff46b980b91bf60a5c70482c9027a37cc62a881683ff09b46fa8e0103fa37f402f800b00c6092c0ff83891ae602e46fd8297059107fe005813d1be609e446d8c691b22014410581fd1bfa0ff46ff807d03fe1d7420184ce84db082c0fe8dfd001604f46f9827918d2364410788db00a201ec60c8f49202214bc3aa8335049634d481b8dff1aea3822125cc691b22002c09e8df30716046a110c189031a303210dc26d1c0d082e700820b1c0a002c09e8df304f2236c6348d91041e086c0768dfb03fa37f402f83ef1836382210dc1fd1bfa1144702820b87da380208ac00300c604a408a86e483fb3804005813d1be609e46348d91041e236c1c883eb189e19e209ec13d0536443c00541b18e4616e209ec13d1c01045e08b8df8827b0174005829f00c6381c05c813d03fa37f444b820b040104f6703800b053e04f46fe85470ba504f629783e718d236441ce800b11b6018c44b8e09080237fc66f900f20fe1cfc34a8c2f24f213840d88dee801737dc0058e06823b15d414141178d4e062c6f540af8516405a04dd2671f4a09c2006c3911871002e6348d91001a14bc110809b1be604747bf8bf71be200d40578dfd0a620e5c704806708021a2c0058dfe815f31a409e8d908137003403185330a6a38246fe82910aed0036006809b015e1ad204dcc691b2201746f9821300b62fdc6fd828501d900366348d91001a084c10c824b1be5003610d8e0918d2364403181171be60a6438980b91bea00347dd8fed0d16026c6348c871b21045e14980631a660e1c6fe8e01022e0a8c125429398d236441498df3023a3dfc6f88bf7054637f409ec13d1c010a8e6348d91072e00d41f38c928527086c7048c691b22018c14382990e2602e46fa800d1f763fb434582a31bfa0fe414942a38f0e31a46c8809b80d204a404d8d8a85330a1c6348d9107ce2fdc1498dfd08060ff47008e051bfe0e7460085bb030e06340dd8ded1bf637d417d8eef036e37c2149c3970cf1086e0318291043602e2110cc691b22084c10c8df31efe37c210dc0631c0231a46c884011bfe10146fe8cdf20fe1a54807807d080e38141f3839d022e0a441108df30526086c032429398d2364401a824b9f4a37c2110c0631e5214f2105c29f1c1210046ff84071c0a309c198807d00ae045c1f381bd038a37c46fa82770c0a3f720fecdf711b610141fe8e091bfe08040de81c51be237d410b88e0827b04ac70283ed022e3dfc6f880351c0e0e7410c80670d2a1d0c20c84e31c0504ae6128c210dba080a08ec0630759046e10788db0006018c34780690252049c6c540f191b61062076cdeb03122fea006cd911bde) (ReplayFast.packedGroup 6 0xfe039803f06120904274887b0efe25b4273866f0cc642ec31c8353139e0acc55d8c0f0dfa1e8c56b8b0b1e0d1ac63588a2492db19bc328866315262a544e390bb020218e41a9896d1426449a3bfc4e900e600fc3bf896e88b3116424e496f8cde19443318af12176276c2db8afd0c720d4c58e8b0b224d1dfe43d84e9061219bc18e8073007e19b4187896f0efe134c27383530c722c2c91a4a0f8242372a3bfcce102aa32043bf8f3d144525be4b7803f142a1fdc4fb496f8c7221ec1878073144e3f94501487b938a00fc03984e910f629b43968639151d21ee530866f0cc642ec4dd863914ca04043288a7b224e103e1a9840e8fef134c89c46b182022ada274c6b1061201cc2748afd14822c4c4ed8a9d0202164c58d83c11a1a1eac58b8e2f0c4a2c7432b87f689d30c2403984e90b261e0c5ce8a1d150a040489244e98d62409403984e9085644e46808a2517a62e9c31c872d17c91ac6184803f00e62bc4273cb6513ee2abc530810108bb0acc1878d5680e710ac33783090cc6139c1a880731a1e11741cf86b11a6901ce16d8309063a01cc27383510cde25bc1e0887b025228c45078d1a94631e0c2c98a2516ae2f9423a8b8701f228da43dc4e70cde0c2401f80730cc625bc1e0831d06a2090443d8d0f0f8a03d41f08a310f06164c5128b5717a62f945c3846f146f3f5c3fb8a3694633b3c7668e211cf205046e6839b11f921ee184831d0cf621ec507ce79035a31ec87e487b9a2206b443d496f88564a54850487b863a19ec73c44e788560c243378a0f1a360e7c07a86630f8a0d1c3bd8073007e139c4b7803f06122e14557803f13ee2dec82286fd0f4600fc215859304aa21ec8be915516f921ee82286fd0f46095401f822f240a2dfa273cd1b01ea1b5407384c9170a27dc328887b16ea2abc23984e720be4112507c073061219bc6b0842b24d205ba367ccd904d11176314845d0d9d01ce33783090cc60d3c039875912dd199e14282811d4501ce331866f06120d5c1ae83630ef600fc68d87c50daa06b407082dd10f601cc333496f9a1e1f1444589398366422247fcc9904d111662158ce11902116201fc03f07a223fc26d84d307fa137466c86631a5923fe21583090cde198c670849d1902117c47f91568d9b09dc36642c59f620b1247fc50916c2098c69648e187fa02e22daca1d199a2e7201fc03f09b613a626e84d311c20ff60d9907c807f13a41e8842b0cde0c2432d8ce1093a320422f8f3d24a20ff42da803f061232046c288e1031e2ff42cc826705b6053443f8e4107ae000a470c6630cda236e66c85d8807f0c243378ce119023cf4215925108be12741fe865b0b6a43fc085803f18f648da274c6630cde0c2468d87c507a210ac1cf8d6111b6132427448db8cde0c243318ce101ce320463d86d508be0e8426781508f8b43f426987c489d30c2468d80f50b3219445668bc9143a411437d86c50ed205fc1eb84e8914318042fc86070c1a329244bc60b0c02181c3068f6520ad05be0b784a29117040c082802c9103187495c487d86124a0a061c0c324f121ae2cf8a0e909712d40bd4817841e3caa408c1371ec11ff605e926c8fb300c476247c7851e3f3a288c62b0a211f06096923e8f7b12fc67147ab8b3e32323cacd550c9200bc3238f628f27016465e478f87fe48023c6c5ab20c918ee339863a8f17185c5a247878b32464a3afc61119891d7630a915c8eab12e465547458c4236523a0c4c509f91cb625c917a804b15ac01247258ac624e2391c0b5035d1c560658c988e23108c916816a8dcb032c04946dd80963e1236ac04d020d1b46024833707c20da2364c4991e951af614b8585196d1aee2d882fd22623df235cc4b50d050ac615887928d6b08b47ae46b3870618ac21184568d4f16c466a467d8c36421233ccc8122ae117a302c40502770e8c09d845e8527187414945d78cee131427c445d8f2211722e5c101245d16f608084b902f116ee315845c8b6f040457e4257810a12ec78a82568b6b18643148e9b0c1d161e2878513047d160e3fe85d88b0301ec8154575884a34442698c7f066e116435284f48a9332746f3454788ba03848da41cf846a073a2a2c1990645150618e8e788a7f3e04169453d8c4614de30890528a43076c30b87290ca61d8c37e92910a4114c6031860924bd13960f481ed0b564202268c6a31825133e3bd82da88ff17342e5416f82d205bc0cd849c888302a463a4429804e00ac8948cff06d5105620a80fb0202212a20ac88101f227f21fdc4b90f8d0fd61878ae487e706ec61b878a876f1a0c2f1851e876b0b2c8ef82fe875b16641d3c59517b90e7e9498f9a86f7038c0c7816a86f3032c1bbc04501250dd648585651699092e33b824a863706b474043178b1e09c42009032859f168c85342cd88ca10a2164c51700c50aa6020807285471694118830904e10a662d486771e250a4e33b8d508507164c732426d8b3e32349028f2d0b0d092e3238d36848716fc3de42218b8630b210dc5e31e31082e2ef85db097233c20ffc1db125d07e63118a7283ef222c5cb41f587fe3bc20dccdd3037238b40988da2837304bc0968d98827b3e542c5412b8972040482a8440823742d49304117846a400a08ac1ef0bb103c62d282310b1d03b601680d58a2e08d4031c3c1189100461f6818d0ed5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f45a3835706420f542458b94864315b400c8357064107e600c8bc90ada01cc0898019007e411437d86fd0d8a1e8c12a81f91f1a2eb20fcc56d022601cc82286f3203a07e42c98599003200fc331870702ba2ebc35f8b668e0f32e410e920517a51afe2df92b683f315b403982b50c8a044c00c803f0d7e44d477b84af03f11afe2b28f750d0a1afc2578b388d7f0d4449445e58c221ee2039c01900e60c245644073861217942b6862d00e5179601f830900322af42b681130cde179454b86430d7e1d9c51446bf884611bc548835106ae2a4c54c8599235228a22f2c56d0226179435f832d20ea1c6c2f090628d7f198c33689a48bcb0c242378019007e2af42b681130c22179414f910d065a1c6c38e86f50f360b0c16385e70bc21c1c39745e58cde0c24239846f0d7e006449c856d022618442f283290e361c7437a879b1f7a0b0c16385e70bc24ad4383c6330a3a28ac1ab8aa48d7f108c687804d10b2041c1a8835701c2216c42f9153062a21822f2c4230cde343c01f830900322af42b681130bca05fc03f87070c562b1455383570d7e1e0c8d48dc114691c1e08183090cd2196c8e086dd11163d9413446bf8cde343c081804d007e0c241a88357068e222c3c183090cc619b42cc859315562a8c11784d08bcb1b0c4cf8f770f363ef416182c7145617841ab86330a3a2a922b6c3090ada273a2b7c7e71f1915b601f8a0b0226198c3368f8d0d8a1c7c92a89da89cf033c123405b80b627942b488c0822703d4089866f1a1e1afa21bc6210abe18ca190c3530efd0b4e060856c822719bc07a8d0f06121b3c00c811301ea18b433782d31a1e195a169c11305a604044ed42d3807e044c33782d285d719bc5b942d381ea343c57985e513a5044e1878689061e0ae4322862301ea18b43088019007e19bc1208d0f0d0a0c8437a87090e5e0ba41758bc706520b5438e8719022604b456087030d5a0b4c80a827f0376088c2b785ef083610dc273855f041a44244ef831513f9139e01f815d1235122616d814c86430c3c6b541798e0e0baa056c401078d02960808ba880bb0c3c5e3405b8abe330200cc6630cde006433684e709e500865cf86fa803305e401f83091b0a132400c908b0fbe1f6c4038809061e122200cc96d06120c7402f805d004200640bc82db00b603d408790890fbe1f6c40a881b0fa2187c15c830f1d923bda02dc2db061202b418e80a500b60164688814f0f7606a4190496d80b6016401080190cc6399c087896d099e053a4b6c0210032399c0878309015a0c7405287bb0352361c190c2dd20e619ec71f428f86420a3c8a441479d26051c07c8a0291b708ac2c648638052007c0874179861205e44ed8863007e344407a8a9d05861bec3628f8d160d218e15982b514511d863b085650ad22b7a3b0c76111e121468ee8dca89cf136426b88da8367057408084e682f305e40d9484f8eb2400a244c4b902ba10742444179899200fc1848178891312241754179953a276c58385b702ba05e23a2c9b3020228ba367c9cf02022aea35fc9c5020229b22f2cafd0b6e0ff22decf6f116915b61e983e9023105e625781790d861afc7bb875721510ff682a8d9a836719bc33184f282f7213c07d80f9140100fe331866f21760c2401f863902f60ff42de862b036628545648b0d179e29f42b6830f218a0d445a3855d178d06ce2f281b313b517963378309085600fc31c83fd0b7a1b3c3b281b382f60c24315866f085600fc31c861f07fa16f436787c3036612d42b68a3b056646a491285e50cf6343c1cf8103020a2ac43a287590f051d968fd89ce8d9f184418e87650d9e276a3b2c765153a290425a864523511d96308831d0d9f4ad469f8ccf214a0b722decbd5144e2c7456b8a8f096a185c51143fd861200fc31c817b0c560ff43678a1487fb284c68983fd0c8a01cc4e743fd87fa276c6768afc87fb12d465a87d308ca4b0a0bdc639061200fc215866f02f6127c26483fd1426344c2de8a15139e280c25a8645230d16f62de86cf959225b45ca45bd80e6191425a872f0e3633b44b78afc87fb19bc215817b093e18e4184803f0b7a0ff468d80f50d9e18442648765142a273c42884b50c8a11cc6bb476590c61d92433c30f14f9218e25a88ed08e644d443146cf961a276c43384b508e623b21fec309007e18e4337817b1f3610ac24f85bd09ba136c334865b1a1e040c08283fd01ea2ac47b281c30d9e2c344ed8a9d096a44d2367c61106121b3c50a89cf138a12d4511c645061e1f4a367c3090d9e1d96564845d14f91b3e25a899f02fe01fc36745bd97aa289c56b84b50adb0ad432291a71a3505ee184856d207205ec25a84b91a362e520bdc3090ada40e431c817b139e2b2468d807282f7288c184856d2072055401f864502f6276c30887310d8a346c2de8afc82f700fc51186110612191439787650ada40e4264817b142a3e442328d1b140505ee322803f14463d340e8815515c6087430887310d8a05ec7b4807f053e09a2511c3090ada40e40aa8639007e2f545138ad7096a185c32287310d8a346c2de8ba88adb0c24640856c9427289c56b8ba912db19144b649d1861e0baa4e3c4b5172925be961832888b310ac22c496d897204047d5487b897245923bfcb750e5a2d92274cae724b62742273cf790b7901ce55d872d15ad) (ReplayFast.packedGroup 6 0x4ac2562c059255d2af602c92ac957701646724ab180b24412555c05921e92a8e02c8b42953b01645584a9980b23df254bc05921a9284602c8bb093cf016467f490580b2279a3f8c05920051c4e02c87128fdb016477d478580b235ca3b8c0591e2d18fe02c8cd88b73016464f44fd80b2306a1fcc0591e8502e602c80b8805b016401643af80b23c12144c0591e150a0607c909484673e4c2ef87e2810313142d4913909fa0ee406580810ada007c7a541d9944a458c5aa415f8aca155c48240d780b2190c322863f0c824afc3f687f1167a2d5c0ec861b0a12193c5958233084a0d8c06b816702ca057c1e183c509323df4016860f036a08d47ac90af044202ec144898712f63ffc0428c59187a311c625818d05020fdc1d7428980b219045ab81d9257e190c59e80d702ce193c119836302be0f140168235215e170c0b2832282bf01640b38363182e08d41a7802c81af016495f81d90c822d5c3218b3d0c9e08cc25f842506c63bfc25183c51efa035c183901f215d035e02c8643167a19045ab863f257e07643278233097e109425183c3078a186c28483631efa183c7ac8eff0ee225ec5958645046a161454b802d1ffe035c0428c2b18c2311c62583f9051216e40c287851fce057a327c0590a120f0462482350c9e0d84218464f80b20f042848c49046a497c54a82f506c20d3495642338c862cf42158643167a193c595864116ae0764284861b257e18fc54c8493182e03c4119897b1ffe250c04286290c862cf425e8a10953319045ab81d90a12167c6928643167a193c25e866f16562cdc3208b5703b2142430d859f257e03c44bd80851ffe2a6418089eb057a040445a8002953336f43148a119616315a327c643167a10ac0ec864116ae167c59585091422349495f8643167a05540ec861b0c822d5c2cf8b370a12193c31f8c17093a03c417a84c912f634a41258b47161638e46a39092942307643208b570b3e14243218b3d1a4a128a3b8c309142107663208b570c862cf495f81d9084a1dc443ec34b01db0d7c07647718c862cf40ec8d6100b22a6454e92bf0c862cf40b38b2b03b22d343208b570f7a21f44bd80850ee20bd44f584d103ba013c7ff8c348ee34afc3218b3d153219045ab8a9d03b21ef443e897b0f562d4c0aa8b2b097e167c5a6864f0c7e178c6948b591c72155c36187711b892a7695f8643167a076425f864116ae167c5728b4d0c7e0c3417782fb1a5248145ac8b530aae2f1c5294a998c862cf40ec84bf084a49ba54bceff034208cc19141d98c862cf4215864116ae190c59e8365166e2d3495f8d0124be059c54a887d121607a44f588b503b204046354a9580b2497c0b38d010782167c17d84d10b1a306c0458260952708c478480f0946f0164218924d005903b602c836924be059c07646a380b21a8a256c77109591f7e2d487de946b03e477b4a31897a092a515c3eb06e504ce23d83c680bf165429b40598266017c02c83a2895b190c25641f9856607e23f7c5990a023d3a099c1330fdd28a626184f29447130c68a4a13846a3d72508c2311a120c0c30581a10f5a331a4a1c60f05fa49d2303c60712862f5c2b38b50928715842ad8b4a8c0f242449e85591285154630586010c0e18342a8902f1f6d228614a88a08ebb1d7416185e70bda447a4fec61b0c962e0c88249d38c3a46f422186dc936714340de852c8d0f0c3c6e18687086d267e1e9847c92a728444a945ad9c2a05cc71b42c58cb2343a14dc36b06ce16b474841fd808206f414d81fc83f7172c08082c4801f4b1c00781fa80fb01dc03e8e0a892b12541ff91e4930f0c2417f49758c2618545cd496d87d20f4c2099061010d24e603d807700fa387a494c5ab21a510c6219843100590a6e1d081bd1fe242dc14d90c892370fbc20c43e387c63262430c0f10802331a42fc04703d9216e3228ad690b3169428b822f0b1521460978bf2903739846e64815861208c448748098c2e12e408090c2900f100491947b180f21ec217cc19905f236ea190c50103b60c823f3c5150a2e222a3efc61d18611f6e4288f3c8fa311a4232897483fb07f403847bba1e2231c0ecc1d903b6256a3dccba908ce2f523b3c31d1efa34ea3abc07b04ee404238cc75d05851c1e46788d708ca233235fc677098a17641f280cd0ad919b611890ae82e305c481c848f088d15b680583e48a7f14fc5bc859d134d14fe2cd8599130d122e8cf89a70b2e2f6a1fec6630cda44fc13185d887b3100424b43d58ab214046e243218ab6148a175cf1d07560f62129c53f065106ce0ae811282fb05744e841798c26460201fc0191c5e00fc513416d833605b201fc3091c5e006456b8019007e38bc5e09227003238bc08082eb1751044e187817880e703f41fe4019836605f42b68073022600642378d970ad223e200cc1b300322c320fcc6231ded06ce3368663022615b403989a504a505f62b68073022600fc0be81b3208a1bec36282b50c8a12d47c68f75167a0d5c1a88bb90b322daa0d9c56d022601cc82286fb0d8a05f400c803f0d0a3e347b58b8a82fb15b40398019007e07e40be8add15fe0d5c0d98af482fb00642b68073022600fc0be815d08ba29ba0bec17d0ada044c03990450de640744e88019007e29ba0bec56d022601cc82286f3056a1bec362875703f2191400c84af1eea)) (q (ReplayFast.packedGroup 6 0x27aa105c46f1e0e1e8c39087a10ed2188c19484b506220c4c83a84ed082210347da41d982560764145812b041607642b1861d098619dc3f58783063a16ac2b48a4b11ba1d848a283930f2a006414941d9841604ac1ba8759069e0d8c2888a4503b1152e18485ab155609bc15583228a23082c1ba862d05b61d640958363069e00b41d7831d069e44fc283861d0c56152c94280590c1e03ac60a9223035a39e4837867a872f373c6e883971dad11364458d0e85170d8c1a7913f0a0e18ac2118d110a9601644fe831d250908ce25d84af14ad082e105812b06c60d3c283913f0c56108c2a589fd219a0c74017918f1101082e095820b0466158c5a5874105160e642b18611135240145bd428b8922188c5a584c30fc60a2c6b142338ac62a12105c56316962a1431189a90416124487987e308de28341198b6c841704ac2638563041611bc5e4420b8ac62a14095820b0c460a2e5b988128467184480284bb07324032095c37502560a2c1198afa85170dd489f81d103ce15a48ea42338eb244fc02785a70cee092c2e8851083cf30e446c412b82562cdc0f38375227e04ac283856908de3e8448e87411841079e1ba913f025607440f38569166d079e45c909711990766325913f009e141c30d862b12a104ae1ba913f03a2013c095828b08d2035c3168b3312e6277c2cb8808825704ac3258375227e013c283861b0a92327483d918f1f42079c61081bd236e17140ec86bf043f10ac4b441d98b8a0dd431682db227e013c30d862b12d2410c215844d177e0f3c3428c151c863aec76f82330ae22132095c1d90cee0dd418e913f03a218b416d812b07ea1f4476741d986ea04ac1fa862d06160c7456a913f03a2013c283861b0c223e840f382db184206f46a08299236e0dbc38187d10b6613040ec821f12b904ae2b4846902551f4606b862d13be1f44599870313922a7a288c51106cd27262cb8f4c82c710c40b18c9a8ba33e942e88ff092a31ecc558421f843e165c84b895a843f18444e4821f201a3e1c4a849c9a01a3e1c4e4495d92ba165c61e495d988a257261ecc3d043e31164a682b503f5087e10f8f930bd2334261ec7451a391afe2d3834d079e1afa61cd097118d21be437826a986f19dc8684c358c460acc07e846d1fad292e4688569149508061038200986702341f24c31897212d44fc4c2d886212725f0c64117c130ae1d78982851b00ac01487f084030804146826a8257231c493812b11d5260e4458de4929323ec1fec55f16490a3e5a7859712ed099e320872f2566165c4c1424b8cee169c30d8b9721a2131414782670802230c85a82630495099e79f894904ce0a62147cb970c3644fc2e283fd069a0a6414791e6985318442b4855d1156401448a428b9f421d041b3413d840e04f211cc2390516439a613c5c1092d2e3e5e7855f126d07de0fb855f184e2e3c239882a984f11948d24c2584023e548034b8f971e157c48e4c239746157c4934b41874207f48214b3192fe11944ab475595fa1d544ed49e596822cc48bd89e49843169c614852c983f06642404c1b88de304260cd17d012921be8ba826e906714b41b18aba904f209c2af856910dd209e413855d106530560a784e702991f6e28587da982315a42ae89328e4702ac391428f8b4e192c32a86591f320a3c69683e504ca427a607cb551a35303621884a49813346c77f84bf01ce320463c8150980b12f43384c018b2a1f8a5fdc5ab17ef18fc2ec4b9f88ca2e7c93249218aae15948cd846512412fd625d8b5c973f157c48f4931928a2e7a392c72512612f0e77f83ff17e52e7e49f855f17b125162ab856512891c962af8bc282bf1c940af8b238e4a2c8c48148dd973e23725f9c425097e0e7a2a5c5c5070e152a5f8c59311592fb6304849c97bb167c2df85ce8eff1dfc4fb46658cca19742ec4bd7970646ca5e9c8f90aca2c4a482d28f12092ec62d486be975f131c5d784470696222a5d7c35f075d2eb67c1814a90bf09ac42f826e973f158c472437586ea15a42b1893e887b10f45124b978cee4ada5c3c4910e5d2e0e33b8de311c7238c27947418cee16a43a0913896fb17141c0854e841727ac2b18a1c81f703ec1054b75868e00b25abc4bb22c1095e2ce82568a9b18242a64b55868e222a5a8c4b309622d725a5c64117b92d1e1849206968b10b44b44b2d95322202553c25516b11d062c186888e0712e425a8b2c84db18ac136425587ea09545298aa715ca0ca4089871b02ba1bd459e8d1b01ea3ef44f546898cee1d0212aca530c461a2430880d7154e2d3459b8ae5161612e45a289d10e161c3c3cd87030ca60954915859316a607c45ab862b249d2d160aa815d21fa2cf2344ca5307ea1a245724b43878a1622548d267236d28f60808ef687eb2d0c51e8b4307ea2a425a1caa7061e294a59cc26f0386217a591c55f16912c8628191a28dab039c36a4b1b895e12ec5904b07897612d45914aff81523cd2579c0ab016a06a2190cfc70641274e215929880b301644e94ae380b243023e4c0590f9110c602c84308fcf01643f349fd80b227f236ec0590db9222e02c888a8ecf01643b3484f80b2213a2c1c0590b051aee02c86ba89a30164268411780b2045a0fac05903e910a602c842895bf01647ea496980b225a2110c05904411c3602c870c801701640054add80b2) (q (ReplayFast.packedGroup 6 0x6bc69d80e309111b9e15e81210166058475385c91e7a174c6458b608a9f005c02d85ab00320aa4427801b075218b416d854f035e19e4740454f802e016c00c862d05b60aa442787590b56006c1d482030166172433c831d1d623b3c77485330f850ea63ac80dd06a6499c373876c8553016c00b83a9126200641c1854f05521e24144c2890aa317e42a842898c563a9c182822d051211840ce91ed06011e260d6862d05be0b0c2a043a980b6006400b862d05b60ea449847618cee230a1d4c3830a9e0ea4091842f0512117c00e8195021e3c7a2a7c5ab0c7e02e42e3854e8ebf0e0c1d4860d0ebd153e6ee854f0a26499c42f475f82463a9c22f468589722fd2133c26711ca155c47342678aca157c565405b80b6099c34286771a5a169c8f891168e832e74236889484cf099c00b83570d091c96542855715111c662ab856511e51c0e5d18465179d099e133805b0cf1099e02d801712622e3c25a835304cd1c060b38a048d7f059c8cb4267935e43b465a826710e22f82342c05b126119e65c78465184515e6490862d173e15e22e8c42b19c219e424e4579a3361c922a3c62b0706108c2a38d0e8ae3462c4fc84b713dd10262a791570811153653e846514d9102624e85ff0a990ea6315838308110db625a84bb14b10b5e25c84b514c90b0e3c1856517a60b0c18788d8858723ac2b28acc85530e0c26c8bd6851f19045464249a332262c2cb8b9880b7005c818805a825712e425d8a5481bb18ac7fa405b80b603740958565096a12ec4cc8741130104ae25a84bb114e1d0445140dd802e04ac2b280dd0492358c80c86f50e36419c25d8aea84930d443a081d5896a12e45c640dd897212ec06e835114b504ae00b812b03aa12e425d891f06a2244a0eac01703aa092459084bb116d092625d891683ab1d041a884b9096a2472095c017097212ec06e83511195016e02d843d092204ac0ea8565002e1d041a8899922f6262a0eacbf1115104ae00b85970b361d041a88bc522f62e6202dc05b025615944d4412b8256188c00b88a9113a22b46d482b30c82106c94b8f75114a03e440e91a90cb20a3a095c9630aca227a02dc62d05b607a4308805b1ffe07540958565143a40640eb86fd19d2194a095c62d05b6016c00b8fff03aa04ac45f893b056619047ba929701f2247c1618830825718b416d805b002e04ac7ff81d503d218441248a25116e19048a780850e72385c1ed83a5075622ec1b688b905520b5a1b6c46518fe254a124c62703ba33a20eac1e90492159493d81d514b5092645988d1119607740eac0851c2d04ae0f4875f0dfa075431187e30c8233a451281dd0f11016e00b861102561cbc341871b1eee0d4402d82490aca406483389d48493231c31382b31eea040448f405b80b6092406e42d78c221cbc3138799103e3c8445e8a231a221e9c8af42c5a1ba15443d9836c85870acc30886831eee0b0c07a82c5051d0aa645b808508460a3c18a86590f22310a147c61d08460e0c1ac83150aa204844b4428b8566040438c42498c8209242b2927b101226f2124c8b3210623420eac1e91ffe07542b2927b0f1626f20eac8b311a2232c0ee80851c3104ae32087cd169503768ce8a6680b72a042b288d4802f04ac02d857101ae0aa4095801707520d741458949097609242ca81d5098603720eac4bb05160acc31191f303aa489441342498256241c2af8b4e83ab0a2c1a7875901ae18443418f7722120d8c0e8802d06ea411a00bc579002e12ec2b8812b1291005e2bc85d10552005c26186850ae2103406b80dd8c221a0c8d48f770c1233d488440178ae20a3c2af89070ae215e458386850566103415485d10b4e0d3c147862101ae10d409586110e5e1a0c7ba8fe30e023ddc07a80dd08360b5c8848d1b088e074401d83cd0cc23ffc5b088330a1a285c49c86bf002e03e41ba883a802f035c30887310e72075400b824922211afe07c837510d11a162b8828f0abe23222bcc5790ba30a3c2ab812b16450a3e2b880d7055204ac3088a4d169e25dc14782b30ba22c9425d8f7501ea346c59d83ab22fd17460958571169e15e44bb8a4d16422d222b8c12b00b615742b482a9025615c42e883a90eb20d3c1ae8363075e250446989151306190431185950976209c23a87e28ba304ac0af835d183615742b48c111282234c48a84b50c82188c6004571855204ac1d4835d0ae20e642ae856912821904614457182560aa41d4857106ba188c2ae85690256250445589150c82165c5ab42678c2218d413387988af30d7415445718aba15a4469437582421f6a154c12b06ea0aa42bc43758256016a154c37501ae04ac15485710abe0a2c48382b30e824a5c2ca88fa8ae30dd415480d7025629345a782b30e824a5c2ca8b2485530dd409582a88a2312e40808d22875304ac0af43758256016c0958579025615a42ae84691cea234a00bc3ab0752005a154c05b0af21c0c8bd890113c90a2e464855f149907662ca89dc82570dd4095834f03b2141c1b1851083b30a2c1ba862d05b607641fa831d1a8204ac28383630eb20d3c01690470c56220402c80eb182a3974154881b10e514463258b2c8627032c137428b83b204ac1ba835d227e0744529828b081a2c1c189441197e6346a206c40d12e216544bc440d8b2e1674593431381ae184432986fd2212) (ReplayFast.packedGroup 6 0x12bc43b47ad9f7a275235dc6230c82001c30887db0fc61fe440586330f321aec3d692b30b26211412588488d77188c31987a30e421e6438486f51a9a3ef40e8881310fe186c2d786bb246221d4262803f1ee20f2c42e48138c46363a405c62310862194404c2b314791fe631180070c2218cc3cc876f0ff24acc422835d10011fe6311800705661fe477b47e38c5a0b740d680071d091f6e3c6800703b211b45018623101107663ed878d08ea188c32080070c661e6437a87e31a220d5c1ae857501ea2c6c7de81d90a791f8e31180070c661e6437a876f0c22344407a90091f7a278c1a886ca8fb71e34239846d0c46001c3ed880913f11f6e3c684730c46190400386330f321bd43ed87e3094e131c29e85951f8227ba3edc4730c821f6c25384c70ffe14f2404c2b31469200680488488fbf188c31987990dea1f7a3f1c47308ea0d5c4f087df96e63ef23edc4730c4618cc3cc86f50ede343c07a8fbd201228323e8c22d15551d563cc86f50ea91f365cc89230f0f076c88446b98c6e1e6c32086110d72414406d87cd0f0e233a3e6c5030b26076c84e42ed8a0e2202104c62322120bb41048ada8f5b4a0442347959e9602523c8ce73053e082413592671ced1e3631682e10f13001c773420f841e3b023c3c4b520a11db64ce847113091b2e95989f083c31b2c0f047618b2e16544af46b98d7226ea3afc597254d1d567e08a248daf141c3ed46bb8c2e4aca12ac62d04a9181e0af8606818f031c48d46878c421a1a10dc5db043519e61a689e68cbf0c24549407d89b2436203cc07900f9193630889748c6b0bdc45045f1897220022e3c6171755161e3208cd0862f0c5c2c543b78c260eda2bec64b15610cae25a832a85e70bcc35d44b1897645fa166c4b105990a0e32082828437193410d4429803a10a22a7c6771015152e2d292a889d3185c2be44e58c8a3d3220bc5a123990f9e25b8786879719dc3f543a98b560a4a088cbf3079202d40888bc2843f192410f4381896a2e42162c4b9095e298a161c4af16010a2653384b114e90a1e25a84bb16e103ee30880fb13450a16261854684f3197c331826a84cb09946ac42178c6a41d43cc829f0d822d6c1394205937611944dc41c789723c0a08ec4b922e5036e25a8a74815f29d4533917b1379026e1c187590a0e45bc06e405b82a603840a84019861234ea00bc4bb10f1001e003801706ae0064498405583321eb200cc05b0c5a0b6c00385ab002e0d5c297838b015e0b0c18e8ecd1a82006404d85c50b8e036c2e6826320b609647d2863f0fbe4a2c7108eb91d5206041e580770182015413f8ecb07d2384a06dcecd0b5609045fe8ec1038e036c0638ea9036a09e4142409b9d9a0e2c2e990c91daa0aac156905b1f4a0e041f780b91c423aa40c080c10be20e846e6401980b6006404d85c700b602bc18e80070b56005c1ab82c30c5a0b6c74e8d411d9a14bc30e811d055a17343ef8359012609c444b8587110104761208ec1038e036c06382171d5206d4102409b815e0c74003801706ae0b0c31682db1d3a0d641a8805b015e0c7431682db000e005c1ab82c31d9a3b541f785d3055a14bc04d811d012618fc7548e2103020a1c10681b700ee030436b40af800e005c1a8805b05120ab41848017013602ba144c05b000e005c1ab828906a242e4184835916ea1394015822d22ea46bc555428980b616ac18485d90cc2001c00b826b045a0d641d781f70a8d0a161088bf8840b09e45fc41f796aa111a057c0af0c7d071e9338ff1037a09aa08ec5d300b618fc155852f0482499c7f881c7005606d418283c905860c747668ecb1daa3ae41f7811c81b73ccc42f40af87061d7c14440838c46188453f400780b616ac00b80070152029c05582ad17f62ff42e986610646020c1aa808d04e609bc1f281bf1e660d1456283ce8107001c05580a900b6005c0538bfb055a174c2e486550cca020c31583830589020e3ac8ff101b9001e00b800706a624c40fb80b7002e2df47f885130105001e0fb80b500b616ac00b809b000e13a433c4007802e016c06d884f0036024c0fb80b70136081405a85ab06460f9c31682db000e138433b911707f210142008e251dc23b6476f8eb11dca3b3c03b80c107a6015c1428416800f016c00b81f70a9e0a7c06d884f0036024c0148759016e026c10290ed016a0c8c39186350f461c841d48761000e1d543c640079fd618b416d854b158a491c05780071b7220bc415882113e620b21d4c05b21da18d43d1872122f20c2456a8cb5065a0ea23b0c05b002e43b431686350f461c8439182db053e02dc05a83230ec21d560e8832d0ea91d86427802900361d643c68ac5152e491c002814c8a9f005c02d80db109e006c04980290eb207dc05b85ab016a0c8c5fe85d304de101c2029215248e117a274c677222e0fe420284f522460e8a06dc05b002e07dc498809b816e16ac2e28b7d0ba633ec7f880db01350a3e14791ab2462435a250c16509d212843068ea689d3059425143a989d2165447a855f16290586184802900362aac54b822902c202e2154c4b513b645ec57e41f780b600642d580170552213c00d83a90ec2153c0fb46e7857a10bc092816101e507de31682df0b560064427801b075207dc18d454f802e016c154884f024200642d5801b075218b42a782bd0dce)))) (q (q (ReplayFast.packedGroup 6 0xca482c830d061e0a7c55b830904e601fc047884b02aa0d3454b41d58032017c51281d906ba0acc311800703a9076600c8a250566017c31180070c663bdc3cc86f503b204043e6417593a205d471941d98c46001c51282b31dee03d485041d5947a2be202fc623000e18cc3cc86f50032289402f9231174d017e02f8623000e18cc3cc86f500321d5202fc11d007e188c02f80070c661e642d78019144a35340e886f51f7a03d400b862d20b20a7c13980c90e2a472a08ec019023a0eb400c8007144a188c31987990dea2ddc3c38916823b188c00386330f321bd45128fbd01ea075408e828f0a79075631180070c661e6437a876f0f36108c68d853b0a7a0edc5da405f80be00643118007144a0acc77b80f50202344457c405f80322c2402f8aed0c46001c51286330e5a1e8457c876906ae2b84237847080bf00645768b0f0032166425d8623144a0acc0038ef70a6e03d40808b031a362be200cc05f0526001c00c81d503b2188c31987a30e421e6437a92310eca0ca20ecc35d0c4618cc3d1872112dd075600c805f03aa085404080070492165c0ec895a84930d74320853d03b230c210ac35d0102188c0038641138e14dc2cb899283ab017c00c864b0c360a4c003803f0532075410a81d914290856003805f0526006431681d508ca4462105c09508563a5a0ecc6231011075630d864b007e0a641ae8b95007e09041ae85a90c4618cc3d187210f321b043168cb1065a0a7c50188051a9a074489f835304d609cc5d18b37040e082c0f9821505b600f46df401980be00640408623000e18cc3cc86f50c8207640ea8537087a48c412441d98c4618cc3cc86f50c22108c263844701ea3ef46c789550922283200cc6230526001c31987a30e42006419488130f05006600b805f0b52076426283cb0d1219dc3fb91390bf213dc01190ad034e175480f801902c205aa0ecc00700be188c31987990dea0b0c0ea82cd03b2164c9188a1c83b30b0c0ea81d8859b001c320853d0b262e720eac81303a90b0e31186330f321bd421184c7088e03d47de8d8f14390aa61a88574810319dc3fb80808527017c2d482930d1219dc2c1913885270a4c02f835d05522c32149c05f000e0a4c19987f70c460b346c782c286670a4c003887b059b190431186330a6e1e642c986f50f190a4e003805f098e108c20f844680bf0b3402f86410c46001c30882930c661e6421c847509720cca23ac623000e18cc3cc86f50c8214f43fc92310f0110e631180070c661e6437a8d1101ea3ef43c091b10a79107e07a875e859b0b342d78623000e18cc3cc86f500be0a4c0e9841f096e48c44fb441f8c4618cc3cc861106674acc5b242cd8c46001c31987990dea19041668333083e12dc29e8593246227c220fc64113fe14f2199c00710261a12166c5ab0c46001c319879900be1b2c0e9cca703a50a4e25e8c7f09a602542e841d38986187401f8293020b0f2c07bc31d005d017e32080070f12017c07b8b3122f214f207bc623000e18cc3cc86f5084603dc237897f0a7614f207bc4230c46001c31987990dea184429d8b870a7a0d5c206405f8f12190431180170252001c31987990f3e1e5c37a877300be45e421c853d0b2a12cc6a68fbd03a200ec89f92310665017e31180070c661e5c37f87990dea190400b8129084614ec29e85930b2a017c4f78b6d0fea0acc6a68fbd01ee04140e8803b16ce244489f81d316de141427481f3083e19fa02fc64100be001c31186330f321bd43c484230a7614f42ca8591007e18b423782cd06ae27746a6905905b623ec0e8829f0f221c5413942cd8c82001c31186330f321bd4211853b22d214f202fc7890c46001c166913b0f121904311800708ea15c402f8ae88ae3190423785370b2a2bac1ab8ad888eb44ec3208623000e11d221cc6230c661e6437a86410f5a1ffc29e857110263ef421c8b8c8f5b190423289ff0a7a204c5a844b393da11944f742cd8c8218cc259879908ca471c166453b894e45dc7f4433385661bfc32087f3121a2d7c3d680f703a61414274853b066619fa3c4c62d05b61e223f1c71502a51b2e37a86230c22346c07a8fbd1b1e1b2a25bc6410fc5041668d8103020a0d3c3ac802c859b184439782cd096e2ba2259c64115ea2b9c2ca84b30a6d1fe600389570a6d1f8e2ca84b70a791f3e06280648f5b2d7c0f9890c88e70c24239888a8f1b27549188af68ebf188c31987990dea363c3d644918c821d7a23ac5930a6d11ce15d822d1eba0c140024285884a412c77f40178f1a005c248885508ea11b42398a4f14d229e41a8828514ba0d5c54391531501124600b849111311d5668887cf1449124600b8623000e1d543194017802e215c00b878d08da29b43c68475002e12441ab8a5289231e342398475002e001c2488a530c220d4414290ed0c66363c3cc92b314b5124653a8491094e05e23edd09113891aee0bc8a848a8f346c07a9090892329d452485930a8e370453b40178c82001c31186bb002e1f6c24885970a6e12e444344918c46001c31987990dea20fc918883883b3188c3208536802f1aec3118641000e18440ec80170c661e641ae84910a7a1f8c1ab8575218912462cb85951079005e0ec86bb0c46001c31987990ede1bd400b90a101ea3ef440040178c46190400384910a7a363c00b47e3a566) (ReplayFast.packedGroup 6 0xf6e25d83da8e6b18ac2be41a5834a069c11047079f06033c0a642c388ca0b0a382c3b50c7e174a18cc677063103ee23680fa8dcb16642cd88a284cf001c25982668d9b42d400346cb8b3e16fc88b46c1915216744894467926a20d42338924868719841a146bb955a0eac56146b98f4e0e8a141c5b305051ac62d390d28d4f34d481b858c8d470324372814a8d3f2de45db83ab17b50c16182816a84cb2bbc58c83ab1609011e02382648d2f1fec921467f8b560aac2ea45ff897612bc5b445e18b4226cc1014005846200122efc29f22d5174614e852089ef17f42ff84f70a4115d63098aa88ae326440428b628a8f08bc15b453b935a05e44d340458b16163428a83c6806b152c02282a2801b00d400645398442162a21ec8910879148681e8a6b093d141601683c509a113fe3518b43005913de14e82950b1513b62ee82ea89d313fc08e44b78a0214e2252c4b9138d01b625c806c85d3274425282e8896716fc2879142894b08740aa85308923358420844758ff62e0221ecb7b0b3a26a221cc6431781107e309929a800b3d742068004881f47b469d819d06010c8e17f8323081b0bfc0cc8f5c87bb34d45f58588877f131c19343b79592219c58643ad965e2cfc3e54397872e16642cd897c856f0adc1354397931616745ae43858c8a311c1c0caaf010a259a08ec5a3189204742c4436d893e1294335912f19ad0cce75f8ec7048a38aa193c647157d0c663248c0485d7184c8a542cd82d634ea162c3bf18910b0e236888e854b1ee444d429787863212149c64515990a3e876863285132fac2754287870a154206dc0db06d502060408946850b0cd47ac424989063782119cc0309d508562cf85d88413342c5a2802c840b34d481b8d0283b3191c287888083ab00a41b541d3832a40d20aec5bf15224812095c12b1b7d04be758812f1cb1056663e82d1017a388a095ceab07223aba08ec297046d0466351858a81b70cd427540af806600c4001409b872e375477183911db5020648c83ab125901fe05b870480fb3b7475b85351dd501b62578b8a807712bc5054019884a0a1419b84a2802f005c00c8a8c802f01fc06d8019002e0474095401780fe036c00c8007002e02043b080ae802f00ec03f824b000e006403f803b0c36036c31682db00da190400b809b0b2a26dc521846924b5005e03f80170076169c33b8929222e41dc03e82ad109e0fe405c8121111901b601f86770c82026c2ca8a55098a1fdc14c86a714c601b4657815d145d036e00c803b00fe1904003835d1a220d5c07a85750466036c2c881d30ec1036e2f289c4807700645428007003201fc01d80db023204763fb82c48233001c00c807f007604ac06dcd1101ea1f6a057c641013714dc2f089c5252e29b203fc0af00fe026c00c835d05ad02be03f86510032001c31680af01b60a2410291ff0e0d036e25a80db137612bc2a38a6e815f194435c407f823201fc04d80190c5a103c3c4407f8232006432080070c5a02bc03f82050b26148438340af8232006432080070c2218dc3cc872f0b2602ba08cc09b06ba00ea04dc01906da026c08c80190a990466003801901361904828859514aa296439689b68137001c00c811d0c82026c3b0853720a2177c08c80f51a360d5c0ac8a4308de29620acc6410c2207544b08a6f075612c208cc6110e621b142f289b71a2e253204dc007002e006408e811902b2026c52c846f06ae290a04dcd1b0c8218442ca87310a6e026c39c85df06ae075453783ab22821ea20eac6410c221654398873908de0bac52341598c8203d4081809b0b2a2964237884f1485026e29b85e50c4226ec4df846f013626d208cc241000e006432090510c6e16543cc87a10f4628fc52c87d70faa26dc36087690e423e44194832d09da13241f688cb031a09ec15281590022423c34b81d501fe046442581551dfe295c0ae831883ab18dc3cc86c10d3e00e40bf411d80320db401d407f9dea299a01dc019000e1aea00cc019144a001c6a6803b03ae188c1598ef700fe0404491407f8032289415980070c463bdc07a8d1100fd00ee00c8a250566001c311803b1dee03d403f8101023901fe00c8a250c46001c31987990dea01fc0ea828706ba48c41c041d5803200ec03f8a250c46001c31987990e6a1bd488481d50f421da40ec8209049e001c82c4209933a1cb44c7835d06ae1034237876c83b3006401d8a250c46001c31982b31dee03d43cc86f50a7a076480c82092462248a104c6230032001c31987990dea289401d82b31dee03d429e81d92032190c4958019144a0acc003862323123bda0ecc99d132a1cb468d898e83ab25ac584872d096a2be41ae8aed240602141ab83dd15c101fe31180070c661e6437a803b003228941598ef701ea01fc0ea92311a222e620eac2b3000e188c77b80f50c661e6437a842124620476688898e80ff006401d8a250566001c3118ef701ea18cc3cc86f5023a01fc91890a1173101fe0038421133a1cb4850898e80bf18cc3cc879b0ede0eda01dc05f048200643118007144a0acc0ec851b0c360d740ea8ef700fe131401d83cb0d6100ee31186330f461c843cb86ff0f321c2437a8d4d05663bdc01d830f05d20c9c10486cc80ff188c00c800703aa18cc3d187210f321b045128d4d03a20acc77b805f03b20d742d881011722)) (q (ReplayFast.packedGroup 6 0x158c28d82550aae12cc51040ff861208c46ec82a3058a023c54c8aab139a1eb201dc03b002e01cc0ab861d098e05f412190ed0c661e8c39081cf061a0ca401d80ff036e01cc0ba817d002e090c87686330f321bd4520878711f1073e11882c50612191c5a38cbb060611fc179417d80e600ec07f81b702ea055c26387df14e6077451d4175802e168c87286330f461c840ba8231058a28544ed832b065a2a6414f808f102905d687286330f321c244ed8a0b139e05f44e24157836e03fc01d801700e6073c1188243058a43b431987990f461c840ec815703f235342db81d1054605d40478a9883b3005c12190ed046201cc2d18613142a282c4ed8a031442190c20e832b0a020ac20e7c0ff039e055c31181f90c661b3c2db87a3061e1eda0e7c1b713b6282c4e781b3138906de07f801700e600ec1e084c10b4610ac8128f9b1a02066c1f2808d11c2088446d415785ae06da07fc073002e00ec07dc647007e0a640118c3680bf08c4191403b802e01cc07f805f098e00ec4ad87df12c900ee31987990ede146c2cd803b02ae10941a8887c80bf03fc07d81cf0b361b9425c805e839f26844c9872d12b503fe31180ff21c903ee03980fb06a201cc33b801701f60efc185851b03c2076403986130c6600ec3cc879712b625944d589970dea3ef415985010c8603d42f7841b181500ee31984210f3200ec0e741d9a40a0bc40ec41e1884a21f207dc01700e603ec03686330f321bd40e789931432256a0e7c421230a190c50541b78a9a1d945364157898e10941e0816f004e13a428f40ff8842259207ec3c101e2197c3048a9481f70f045d840738a3601cc07d80fd0aae158c2ed801681fb01740e88d4d14c103ee4fb807380ba07442cc801700e6096c2b180fb01fa03fc2598b0681ff03f402e859903a21e2c00b84b30f5618b45858d6104d903f602e81d10b3212ec12d86110e4a442437c86fd0ec6194c2f1852481f701740e880730b32096c3e5801680e701cc2b2859900ba07442bf801702ba2302039c4bb0b3201740e8821a80bb01cc3af805d16f5020e15d81ce80e7005c039808301fa03ec26a80ff0eaa01743af86110f060a4c95a8bc881ff135402e875f21e626a40428c8301ea343c3358d1b1a1e2ee43308643134a3da207dc4d501fa167407d805d0ebe10f43aa8783150a2b3414080fe81f701743af8a85087a1d543c18bc6810701cc2cf86771452160c511407380e601743af868501f6001c04140fb80e601743af83a680e701cc3af805d0b6901ce039875f00ba03ea07ec75f00ba287207dca1d150a0acc5ce92970c8614545dc4083973a179450e407380e604a426a805d0ebe1674041878101f6287407e8623042e055c55980ff81fe11720abcdd904860a7c2bc907481ff03fc1598623061e044c16a82530dee055c3da81b7041a078435642178c5a496c1d684b30af103f6533872d14e903ee50e8b9d0e5a04040fc8a748107164404180fd007e01743af862d01f6066410b8aa50de61bf437a901d0f461c6c1cb8f711566456c1338aa6872f1b2c53f855f11a1085e4de89cb061e085c2b78a06842f19dc51887b9063a31ca0ccca1d02022e7207ec05d0ebe26a2041c05d0ebe03f410b810103f2258c36585150106066477b82b51465085e2c8805d0ebe0e5c533803f0c4618cc3cc87a30e121c847b880fb156503f62c8805d0ebe26f44aa8623007e18cc3cc87a30e121c847b889cb01f737640cc8023146101ce02e875f0d0a18b443f810b01fa0b7463880fb00e614f207dc0fb11da451c3178a671346214a07dc9fb01f62122039c75f00ba21fc085862d05ba31bc26a86850b22167410b85dd007e28c40cc8bb9173a2254566874100e506660cc854b0c16007c27645dd9082262c61a8962842f27ec42489bd12aa11b4311803f042d03f63af805d0d0a03f450e453d835a38c226ac75f00ba2c4a145c03f061507765b9922683330a8c2a58d09197637643d6801b033205ac944886109aa0f0c5f6417599763e246ec405d82ea01742b28a610f3e27da0bac4bb0b3201742b291ff0c5a0b6c4e28d4f0a79017600b81dd00ba155c2b18915096623ea02ec1dd1196188c47780170c2218cc3cc870900ba22dc2108d9d11461d540ba88de80bb077446588ef002e1d7c360875500ba237a0eec0170bba155c2b187cd0ebe231c25d87890c460acc14589271262242c49b920504da077491284bf084a22c441b822f03ed1f363af80170bba1f2e36589308f13232425988d28bbb12ec2cc805e83bb09043138fff03b9176e5bf84b31655017e308805f0bba176c7d6428b8976166414541dd83ba2f422f2c1010bca176c2f38ef688eb146c23a41cf8a2e073a00cc4bf0031058e00d81628a2b19dc3c443bf8c3a0efa162c51505891f167ce894284a3194412843758a0e0dd23dcc4bd0f891eb60668adc8dab12fc36a8d1a8f3f076c6a644ed81e221841e3421b843613b429b40fd973a22543a080fc82bb143c0ae46e58842280a360c6e50d811e461e180948f1b174c10a91c48f1312f485d47818b320e5c2ce89990e5a25523b9ca9d18591db6060896c882314242d0858f184e42ba088c4111a360cdc08846318dae2d8207ec0fd0c611d9608086319f7243bc318476195762d823afd0b5002d0c5e1848231062d1d562a580490545) (q (ReplayFast.packedGroup 6 0x3a3a12bce891b5e0e6c74542278b4615b20d1d27f034649f43f28958834724f493e89a6824b00ec3f28f8a8237098479f8f5a8227192c07b801f005200ac54e40e7850e0822023c0471ad5016e2d7850904620c5c0318754808f1d1c37a84b92235008619b8021079a0f1c85a80b70156100420890170ba500862d383370042174c200901b079214b42df8217004234b43398bfd0ba6406c02d83570b4e0cdc4038401079216fc35380470a5a013c555843d01ce099c13782db007a40ec17840e79dfe13241ab81d11ffe039c1c290c50226046c5138bd513622e1430b859d2569046e1c290ed0236049470e8e291c4e0e3c29a8b52824b1f848dd8380823738ac1998eed0a6e0f5c4c44113962e2c746988ae50aba38aa073c3f50f860edc25a8f8f2421016e2d383370042174c4038bfd203614b40278aab1a5a19cc21e83a506ce044c073805b024a046c3be41258b4e00842e9901b0a5a2ff42008337100e34b41e4804f06ce10f4339856b1556044c02d8099193a049202dc5a700b504960278a9d05b606d47608eb91d523b347698e2104220914376405b84ce21bc42782db00d6016a073c0210ba6169c19b88071a5a19cc80d852d17fa013c55582db01cd044e16e817501cf3b3c7738eb11d8608448274047887a0084696866117fa011c2e985a7066e406c2968807009e2aac7e68458808f00842e985a7066e10041e48d2d0c36192480d852d0936106c21e8fcd02aa201c5fe804f1556198408980e701d2169c2968bfd008e099c64e411b876e4b0c68984650346216c25840478b4e14b4696867317fa327416d826f029a0324023411386ae174c69686730b4e14b416d8c790226065c0938455044201ac1d14113809e055445a8169029a029c7f58047a0de40ec0894021866e10f408d8fcd0926049401085071f4a011c2df91b6808f0f242008408804b07940f1802c80430084092811b092610f432485a7066e186c8bc802503ca2b1413182ad04b243fc6408d2908fe437c85782db002e07440a6817b06dd0096092811b004a427c64e8168804b00840928f7f008e074408d8493087a3f3414f85a705ca45b40b28de7012a00943c8850923f202e45508d25009e2a747bd80bb022e04640da85cd0892089c0a582d8844f05341a18dad20de0e2c152868b0db61aac31c82570426199c1138e311d763af43e08e5a8687051c63842a5815e0192010c12503a2046c249849b087a3f340aa85a7066e013c152916d005a0d5c04a81bf257a1a9c22380f509d627ac5838021058d0a9609282a504c60c2a152c1251dde046c2498649066e186c23f90af07920a940f18680854b046c249849b1209049621e829f0b4e0cdc5b0875f216a143480d83c90dd233ec055812506c62af464c8ca920ca42341528617144d0a968c1872f0e360cb458e41258b4e2d8480d8337216a0f2405a8cfb0a1a046c21e8fcd024a3dbc04a8168824b42d4055835b157a326483286808237169c152852d054a0494331866f02363382152c3370c1214248be834306d9095e41a881d04ae20a213fc2131b9a3b4475c8ea91c423b3413f803107da0562109cdcd1d52084c76942578c22095a0bac175054902168858993010a2d921b7c2a523a5068e3bf8b84824b0dbc2e685a7066e10041e48bdd1efe4a2c692856b087a046c0278a971dde1084120884f0c7e04940d181bb8742117a0d1c1a3035a0fcc0c084cf1cba37347688eb91d523b3402980c507da06ea1f9c1290c72133c1db92c307e611948ed865687e739bc7588ebb07e6397a210c36f0b9a169c19b928b0522011c0278a97055e3dec84f80d1193a22d42108449824e133c0a94421916a052c16c906f0cf638421b7c5a7066e013c54b8eef0b9e0dbc8578661016e02ac1ff8019093e3494219884f055d0dbe1e485090b16013c54b8eee8237126424a848d023619242d385cf06de098c35e8420860f2a64183442184c610820d9c4bd093206cc87b443d8b4e19dc2e784010a2a125a210c30b231e0c1a20dc60f038603bc38643f7819645d210ac21523910efe15687c8875f2eec53881f312590e9e81b85ce872f108c1a7836313f90c861908da686270c24336823106c20b145558a99053a017a187c44b08a6070a179c44f0892070a178c31d209e39e205fc0bf0ead0ba601d890285af428464c42d58d563f841fb92c50d510b3e905903e83ab006c0ea41139042209408988228563364c15883911b6d0b0e33b878c837706ec13f8580856316b47344293840e478417f42818eb200b40f2867884cf0c4c43741dd86a2303c212801d0386077212dc3c1082d09566ef8538843714241674217837a04f2106c59f0442173a0fcc4b5126907de899843e83c3302c1b441dd9eca0ada0ecc59f0a71002e08c858f0802002a0e7c707029d071e05980b50b9106de1d781f68367034c3e4417d838600b20bac2c3220d055e78d8d6d046a00b2039c02b21f100ee0ab801700e605d42df8243172e12cc00b80730a1e0b3c01d856301ae294c4f5897b21c6189a0bac9450075055e01d85630a36095400b84b300e600ec2b1851b04aa005c0ab81750aae1c640be8ad103662ef20bec5570c260d4468681c702fa1914174870b0e1e3ddc329851d0dc105f655a872d158d05d601d85570ac6146c12a801709662a220abc03b002e) (ReplayFast.packedGroup 6 0x3aa4333800d1d66063414f824506da3abc0068eb307da004430586010c1a0c5c6828d0700c201440188c7d05a6371c20d8eac8073004430586010c1a02a46828241048a00e2006ceaf001a028404f83eb1d5611447588e59235e015c754833500220c5c02183a115320fd202bc0110c1618043068317017602ac05380a91a0a36fc73b85b90fda386c752903b0062214437780df0482091473580398f8a3a8a006d1af0022182c300860d062e3abc05580a91a0a341c754823d1c3639dc06787ed1b7e3a9413d8039030a06247358e5908a23aac02b87fd0d163f84515923d065e3ab4152841b07a2003202bc12923d900e66df80311d4a01dc18b80bb102e0b42008c2dd007202ac00880a91cee1fb475283651b7e3ac418b8eaf00ce1ff447e86950482093412287431d2a3a8c3d78cb71d6e161402b80bf87d23ab2033c039015600440548e770fda0d946df8eb11d5e3414683812f026238f4070845308a2112c3d986dd001a3aaa01cc0ab002202a473b87ed1d4a0d946df83171d5e0f441e98ead24ae15ac01c8eb707de09f403387fd03621a2a033c3651b7e3ac4094812f026202fc71e403987a2004475783d31d5a0cdc1528e6b24ae15ac939849507be02ac0548e770fda3a941b28dbf062e08ec7518277048a00e411280670dbd02fe05380e1024d00e617282e70ba23aa2006cea51d2a0034836803880cf1a3c1a14057862e3abc05d8d7b068500460088eaf002b3acc2718eb080233abc75983ed062e019c755823d1c3639dc06780d31b7e3a9401880151d5a0f4c008876d05422fba00ac0cf1b7e00c40698ea5018e3abc1f68317017600542098bef0e7a371c34c847d0482091413f401581a63a940678dbf00ee015c75783ed062e02ec05580a707a208ec751833704ee0f242b580150dbe4054371868f20f240a43fe81871cb204a48f58e6a802b091413b8057044635740da80151d2a1c346e480bf030e062c73580e91cb108ee1e88337100d031e75b838100ee015c75783ed062e02ec053827d018e1cfc39d8e770d1e1dac3d880cf031639ac6df8e590ffa03a40948126801b36fc6e3800d1d29019e759806706663ab419e823b1c360334752827d04ee3adc75183e1100d08ee7598eaf07da0dbc34e874304750dbe759806706da0ccc7568eaf07da0e0419e831704fa09dc11d8eb71d461cfc403868f07a21f64150847c86673abc1f683330e7e1a3c1b783819d4a034c73b436f862e08f470d834306db36fc1b2c0cf1ced0d0e40b87d886670c5c75780bb08260f4c70d80cd185e3a92033c06705bb386c11ec0cb1ced08ee18b8eaf01761062033ceaf1d660fb418b80bb00ee019c72c8053031608f2033ceaf1d660fb418b80bb015602a473b80cf17d236fc752803104761b64033423b847636fa008cdbf0062014475280771d5e0fb418b80bb01520f4c3b6841317de0904122873b1b8e3a8c3d880111bbe39ac17d8ea8847b1dac11e873b08f6104c1e883d305b90c5e7578eb105e30e6475a42dd9e5a3ab216cc8fd007209041228e9504ff1af4751423b902e3a92119c1d10d99086657984410f92133407941f78c060d842d7834d208e0d4c0fb8fc91a5907de32d81f700e24af4054823b04dd07de324864721d6025a0d3c7210d8e0cb42ef817e834b093c19641818c2a1d7209dc22904dd042e0b38504815f21fc01d817a814b189454740798276042c27a91390cee13cc052805d07ee19ac03c84e7097a28a427085bd009e0f641b38003066a41dc5c180af0302001c7248e4d1ca2368416e83eb07a61adc2368b1e83031704266845e815f000c7298e4f1b3e39547258543015e001c1e98bef0b7e0ff209dc4f50cee01e489c80a500ba139c514804f0465042e33b8a2900f227ac0808b36814b19d408581d10cee13cc25e84a7145244e40c080a516d204ec5b140a5830219dc5148079014a344c08581d109e612f425381a70202166459a8b89095a06920d3c5991a5e069c21f85e9217e14920d3cb3522b206966c683d5174a16fc5d04181814a042c0e880790cee13cc25e84a7145244e450489f5140227a40c0841d087e07dc3a58a250ec616fc1ea8a1e814b042c03c867709e612f4514913909ea029450d8a0913ea28044f4841d0302400410c8958830344e44fa86771452280427984bd141210743218d13094e13d40bd81a5144a16541d587a90e6205cc39c83da814b19dc514810b03a213cc25e84a7030219dc27984bd178219dc514810b00f213cc89c84f5014a074425381a70e9e486459a82c70df61b140bf8571043307942738232834f07448094181976e2e6c09dc41d02023fda085d1390cee28a403c83650cee01e4279866b227e14b45f5912c80f319dc27984f50216069c335813b09ea19dc27991390e2a042c86c80790cde19ac13986050c7d04ee61d90d2821719dc279866b21a644e433b84f51452042c03c805d1bc646cc1d0877b02f63f440c882e3037238ec7228d99043220d203cc67709e612f43378a29227213d416c8fc91bc6013c1ec813b03de0e8c19a8a2d0ef60a4420287c900f207bc1c58c3f152e3bbc60b8fd1030217d4171827f002e484209dd0d909ea0b646f182910aee04ea16ec031006e368216cc67711c50a9624c9252850f182430580f284af095c1438db1071a36ca143c391072a))))) (q (q (q (ReplayFast.packedGroup 6 0x4964756400980123aba006cb5900762d32004ceb5000238f40288dbf006600240078ead00720fa4062839d00ca1a543a1800d1cb2114400a8418801b00e40288dbf1d6a0e740008e3d00660314032868b0d561a3c00483351cee00343da8ac1031639ac759840323ba00443e4405180ce00260048eab1cee003c75680011c7a00e475780511e7236fc0958033018a015a028ce770012064400684e11e8a3abc0078ead1d560fc46df812b1cee003c75680011c7a00e401980c500ca1a543a1841307a200c2004c0511cb2003c7568eab00c2002491e4071880e477a034c2fb23d101860008e3d01b2003c756833107e200e400687270e56121c7ab83b30d522b0494e8eb31cd63aa427e8ca31ff5014675783d1001e3ab473b803187a61c5470d401181663abc6df80c500a200340188ea903124874008871318a23a8a018c29d0ee2174a007c00f0062386a007ce77001e01847598195001a00040348e6b09323c340b5923b01de053c10c4069800205cc71e400f801e019e0068c1c801f3ac47558eaf071a3aac75880011c7a00e475780c102e639ac7a38e59001e01a475984e300cd01a624c83ff1ea9003e1f58039001a341427080671d6612640fa84f10fba13bc0b682750052003c9298f4b03120c9c1778ea880cf0fac16a8d7880c33ac40008e3d1b7e00cc01c85531d5d015e36980648063003495040139a5a1abc5b0400980c23ac2000ceaf00263aac7588039001a0e34000873f0d1e015c75680091c361ff40338dbe80130f841bb400180263aac01880091d620e341f5800109c201dc6df80c508260f441d1922880cf019c3d240099d620e341f5833701623ab402b873f018e000427080c5001202ec20940579d620e3471a40319d563ac41c683eb000213840068031066e0d2c7568c991c36030402b4031886a3aac758838d07d60004270803908ee1d443a98fe10e7e48f4756806909a600c2034d0e909e900c61ff925320660f4470d80c10825004e01880131b7d00c675780691c3600c4758800109c200e403883d107a63ab479686b707da134c759407180723ac41cd87fd0d2a1d0c3468699017a0004270841307de0fa475b8ead05b23a940088e7680d33ac401c8eaf002636fc062839b00121cfc347927700d23a547e4903a802701340068c4080133abc00683771d62000427080c507360f441f080bf08250006004804d1cee042472c800100f61ae473b400180f63abc0008e7700260e2c01c80a1013a0fbc1f583e90816004475b8eab1d5a3a941d08eb5207636fc061868d0d261a6437882d9054e15cc70d4001813e3acc757807b0012003473b80711cb200041f783eb07d23adc7558ead074207d475a8011207618f42e18007126901c60268108800339dc026800900263aac000818300e102ee1e98e1a8027027c75981951d5e01ec01c800d0742100c6df80c5017209d406940019d623abc03d838b00720004009868b00ee1f3c6df40139fc21aac1b980132041027e75783ed1d62138c264804d00f6002473b81091cb202ec04f81bb1b7d027e1c5809e8177062c01c86ab0eb62b042658e6b08f60dea04fc0c507da138c6bc407b9d62002431e8b0a80e343fc735400981ea00e421a8eaf1d6201ec04f8e5900e202ec6df80c50012278423b87510e661aac3488ac10ffa49dc4418176801300247558335088a110c75780bb1b7e0314758807b013e39640388039001a341468384e31cee3acc201819523ba3d6406f8e6b15823d5c34892771d2a0bcc22681aa81bf01340718a11207102ee03d80de80e300341cd8dbf009a01c204fceb11d5e0bc47588eaf00123aac03d803908a23acc271886d026a39da004ceb11d5e0034004809f09c639dc7598195026a06aa004c0bb1d5e01ec72c80091b7e037e0378e76801300e40048f571cee2b041bd8e6a81773abc1f5837100f600e400680bb1cb2117c26e84db017209d473b806f1b7e0314069d09b21be39aa05dc6a51ced027e7588eaf071a01ec21a803910da11dc09b8733001236fa03dc38b1d623abc21a8039001a01ec1a883771c36027c1be888b01761ccc34887fd018f019c6df40bb80723414683847708f2138c02e82f31d65027e03383a280f70d447588eaf086a00348d9800d1932386c1c58039074236fc3fe86910e6611dc2718e771e4a3aca03bc7a71ced019e0a08e7680c30e4c75a403980c200e40978dbe80c304a4006879c80af0f4c79740399cee0644094800d035100461f783ed1d6e2a8c759400d9cee02ac05380a90b72034c70d8ea5001a38f4008803902e639aa008c0110d36029c05480ab0b72386c0678dbf0062015c75780bb133e021c75683d1092d00460068e3d014e02a405585b91c36033c6df83170d1e1ff40988eb0801b033c0698057001a3acc1bd8e6b030e40ec00880610382029c05480ab0b72386c03b80cf1b7e00c40698ea51d5e003475983ed062e1f640ac868d04f609f413b86991d523adc751863505ee08dc2c28241133e3ab2030c0a7015202ac2dc8e1b00ee033c6df803101a63a94757800d1d660fb418b80bb1b8e3a543ec8159049a1a3413e82770d323adc751899f010e08ec756405780ae39ac11e8e1b02e638f4026801100ae39ac11e8e1b02e638f4072800d1dfe043a02bc2dd0702004407780a702d20bf4751807b05f2) (ReplayFast.packedGroup 6 0x2360788416811713bc03c4061a16a1ac428a8eef0821015e1078dcc809b47dc7ef402b812e00ac1af834b011a198c212835d06a203b40578a990cba018410f80c28057025c33b84a5011a19cc331804d06e2027c326802b003a007c1aa80490116027404a82390d9228141818551061a005c3038056811713042d483c107c900ae04f808d012e130433986630b5200ac1e087ab011608d4858820708622a541138261157a3fcc06683451b6a036c1748908805702ec01586090a260184061c08d098216a42b6849d238a031a015c09f017600ac1b580610576023404b86630b521304130856d019a02a405585d306460ed40e28fee8177023404b8663015e027c02683710ce600b454e81eb068a02ec2a880c28177130404b8663011a16a42b6823901520c8a057c0270d7d027e04680970cc6193c1a9834d06c22a6404f84290e0219e204fc09706c20d34046864f0cc641ec5558061011a16a426091af0ad9018604b866300c1013604b808d0982198c2d4804d1fe6010c1f283c100c302ec04a404d811a025c33980c500c2007c1b0804f009a0d54024809f015e477430380a11d4102be215808d012e198c32e85a90c9218ac307850f1ebe1264130409f85b6027c0ae8551002e11440d1814f015e38ea04fd1dd0c0e3b6a030c08d012e198c3398677018a10ac260865d0c9202ec64d809f0c160aec17e8a99231e0b6c0738203011636e4030409f811a025c33186730cee0314215865d0176326c0b38649043e034c015834d067e0d140f586071d42027c77c40d3812e198c062842b0176326c0b3802d01aa130404b85a9011a198c062842b0cba02ec64d8167043e40941da80c701220f92063c5a913ae046a05dc4dd07820ef43648a991a75015e245853b230602ec8658056818b10ac2608d012531025e04684c1012e07a432789d30982025c04685a903d203146968fc907c903163248097011a16a40f4864f07760d040f4918f1186029630d9102812f025c32780a480c3005c46b8947115e2314320859700c100460088000814b025c812913f0b52230a04bc097011a02863dd893f110a26a204bc0a50b5202840458097012a0ef436492b7203e0c1c02685831c1902962d480a10116025c0628095014a03341fc40a58b52028404580970982192404a83bd0d9202945fe8670818b0284045809709ba0252061c2db0c0e005c0d18e9e811716a426083c10a620b24624858d021605943048221093a022c08d40bf8b520f942b680bd819a483205dcb1916222f2c0bc40a58cd217e47ae40a1811a025c1e085a9077a285c0e68f730776230c7f781cd0396007432488810535025e2d4809704c1027e09283ac812f023426085a9213215b2046c5a909821924184809f012e1284050867100460294139826b011a2b8c2ea40a5812e16a426083090c920284338809f014a097c13040a5804617e418485a904de261c04684fd0ba902862608309012e128404e808f0142059c05280bb0c7e17cc05e834d004902f618480a50cba025c260809d0942027c05d863f0be6023c05084fb0b52192405e862b167102f632484c10612465407e80a50cba025c04e84a1013e02ec00b8be30c7e17cc04782db03da42dc00081c105e60ed400840bb8982025c64240a5812e130404e8309094202341148c85017102861848c9b0c1a1ad42184097813e0c242d484c10c9212641dd80a1012e02943384097861217e40118ea7207e3d743c2808d012d02961dd809f014a137431f40b1800200445f140a581420ef404f8499061216a40528f6d0e190296184827304f2023c116802c8143027c1de84990612009c00d82bd157a3a9c3b3409f81fa082a04ec5a904c1025e18485a904de09cc116870c80fb02d405580b71c8e0fe203dc50901e2078c0f292ab078a00b203bc1f30001019e01084330a41019689f85070bf6025c5a0801280c30acc0fc9297228e20644924057928e190495a8934808344fc1a9875f0c7242d41ab8ba90072169c02084a5170a2f942ca8a2700a304040c040418cee445c40188c2807300e43af86390c362d8489f835707420d6c30486030bfa372c55d812101c2490416f8feb01a205ec74c86b108ce390a01cc00f00820e843f88353007207f406e863900ae03440284057801e01041d087f106a6213c01c81fd01ba18e461d805197fa06fc0e082db00a23db402a82fe80a30c74010803309a2005a01cc5a7001e07f406e80410c722aec42787f1005606fc1d0858b0ba633ec0688c531556005c16d803397c6484401840158c420292008d24500f9003e1d0852b06ae0d4c0fe80dd008218e400786eb1fd607bc5f38115014e02ac16186550cc20b848d780210022117c07080e90219004617084df090a059c0718011006200cc90840118f86105471f400f874214a41ab8353005207f406e8639024201ac22f924b0022005490d814502821524955831d0042304c6818eef080e1ac400780330f8639e2019c31d00620edc961904f08ca157c77340319d923b4a007c00f17c500560cd82a50442340a008c52b002e2f8c16d81fd00a2491403e84070b920b2c46182910cc621bc64e400f83fa014474285331d0e407c0b08009a42239e2000ce7700020f44757800f00623ab2000c03900a236fc004838b000238f40198eaf018a019434a8743001e)) (q (ReplayFast.packedGroup 6 0x40d44e68403008646446e586010b1234ec00b80648087346c68884df080640d47ad81af000a49a40b58423088e0f7c3358069189a01c41b4804f0086017403540718676162400b810d027e01ae1588b5880d301a403580f50192001440786d106760cd404d80d7154e2d34078803b08ea29444f48b290976451a035c2e102720ddc8d780ab06f20324002803f101e1b44942833b066a0ea422f80051eb61244078801704ae2d62034c0c9000a00fc2118d1100d20b8468d82d702622ffc02480a7235e3d6c016816b066a115c300830109d62a9a034cd11019200143f181ad019249a45ff8049193200b40538335024e41bc3df887280bf107c5ef4045807e4a3c335880c800b00fc07b83a900d201141708359068e0d5c1a88005035a43cc665805f002e1a5c50d8893150603e48a3405f80d62a6402f80a9018501ae3c18540800b0d44034803b00e2109c02282e106b20d1c0d68e81000a11147188009035a00fc54c82e1081e395c096889a800b01141708ccb00760d5c01f87e906b20d1c1a88d0f020e0394071806b016a125c73e8009000a2a5c13284752341002618e800880e300ec01f804505c20d641a384bf1a361b540d6810702821374072806b8ece34ec0044069808a18a431d40458c720d441a3806900e212fc035844506b200b40908489068e0d641a8806900e212fc035802d024212cc22284c30cc216943918aff092e0114118807f0b12074c4448215077e486a03fcf3d091e0a1a022c5a5007e304c022826715463cf2035c5a50a2e01aa038c0690b4a0d1c1ac80f706a200fc30e8d0f0c721f9c226822f10b202b415b85c308fe07740e0890f00be0b6c06483a3089e3022035c22f015901a6034834706b200fc03f87d102220d44653807f00e201a41ab842306b203dc01f861d00d63d942d582b680d70174314862b00d501fe1a3842313060d1c2268071068e0d5c211835906a200fc30e866b088a0adc0b08121062a020409d807f0c521c8c24440818cd6419411f80a907c501fe090803f06b20d4437386a302b501c6034834706ae0d6401f807119ba2aaa038c0f706ae108c1ac861d180e18ac31483510222329c0348357002e01ae5f1921105b6289c76580810d3e0c8404b406986a201a464a806b00e201fc0b94071868e01a464a806b00e232541a38351111608b48d791ad11fd01c6211835906a200fc687866b056e328c31a8295064a08b4907802c80d70d1c211835901ee1874035862b062a070c090802c80d701a464a835706b20d4401f806b1a1e346c335807108be44ac0f68c5f037e3ea47e9886e80e3346c6888c9506b200fc26f807f03da42e40ac406b81e618f40348fa3028a01ac051845f00e202c600b80b0828b01a41d140f380d203cc64a834706b200fc6888d1b028a117c8958766828b273426f40f380d205141d14069868e0d448ab83a102d205b41d0837f06a20d648ab834701ee00fc30e8069004e0bcc388876680d3108c1ac83511856303c0db888b005a137c0909251029603cc1fb90a300d24a1a0b6c35106fe05b40b9837f07060d6401f834715321c120b9cfa91fa632643c2826882db0d441d09157068e05a60c981a1033a1ef40a58473063903de325864706a2192465380f682c72f7c2ac8b5882c30d6401640ad8b1602b42c7415b8c7e09ca0acc1c1037e0c147b6414189f64a3c4e084468277009c00d85190af904c609892688117022c2ea4135869a01ca098c027175e0752097cd0302570c7401041298c463ddc3cd9109046618ca092c5010f0e076c2ad8fca82230d44088411b8ede076c2f5409f813e306208ac28d00e501e603c854e822703946f3410b89564862084c02702c503be30987ee81db0a7433f40e7834e1d3a06fc4b5049a093c64140dd8c96141c30d85af0eb20184073873481b7191c3248113242503560e881a681a742e40b540d184b21762066c50901e21c3418992aa80cf2f3453d404da40a08ac2df88590f56143c12185ab009a34943f8866100ce09b202fc30900bd031e16d8076818b14242d091cf066e0f1c05b80ab016a0952061c5ab06120aac114886e817f0c24155813a80f701ec02d40bd869a0a0205dc6f50f0d027e0158794813b109419c405980b2027433b809e81231d141634059813a016427a4061809e14b202cc4d7017601842d386770122463402c88c280cb484470840598c56141c89f84d90122169c33b83f90bb20344032915f1f3e34441a780588177135c26c85a70cee2fda057c59509c9024604e85d7098a01842d3861b0cee02bc89f8091063219c40fb815b017d0246030809d0bae02bc89f8677098a00fc05f85a7017602f41ff8091003e027c1e740bb813a19dc2eb80610b4e027c1dc40af813a175c26280610b4e19dc06180bb077200ac61b80af061502ee2d386770175030e04e85d700c2169c30d867706320ee405dcfc90bb102be13181f70cf902762d386770b06169c33b80790b9d025e35d8ad280c3018461b809d012e142433b92091ef502761258060812f1a24030408d8b3a1a0a030c50900c2023428485a7012e47e404e84bd21fa0a5c0d9409d8cee125c05580b50419025e03085090cee21ac04b809d092e14242d3861b146243f40b282f50a71027633b8fdf0a1221ac04e409f897a134c27c409d8152085204bc0610a12) (q (ReplayFast.packedGroup 6 0x9c0608021183e04ba029d0b5193a168402b809d1ede014c03180530255018e33081710945015e33085090b42018485a834d0782086c03181bf086200b492f8d010212059c5718c330239014e07e807a807b145c0138235057600f40319150803b145c013801d10b2055c1854051805e00ec589402f80a600ec017805d03a214bc50e89311a9900be029852f0c4600bc3cc8066805f00ec50e802f00a614bc00b86230dea44247de81d1033203fc1a8878302be334a017c03b00a614bc30889a900ae014403787990f461bd40178721143a0694884406f8c46019e498863280af00ec029802b159a1a1c49f4053802e057401d8bd880471994011861905b6186c0f480a119cd003631c8b59002e00345ac8a5300a61d7c0e88ae513d60acc09491090e3a1bcc37e897b0dfe1e8c02483f5209a242a029cb5900a6294c4f5850916c2074402c8d4d212e05748fa405380b20d7452989eb160e184406b8129011a2caa024c75900020106066805a807b0aec509403788d20202019cefd1e02120c738402f8c864922014c55f0ad225da004c4f70041000600d875900120c7416d82030002005c5f1921100663b4c01b85331daa101431f8ec10422252a004c00900361d642d7861b0a0e44fc315922100c20c7494291c1004a082421780eb08b5002600d87590b5e186c0048029016602d40d084dd216600bc31c801724220b6c7f880011da600dc2838061041100de0e38be30a663b52014c00900b200a4283922109be192403740298c7200a4823850b007e006c3ac85af002e0c74020820105b6477401940298c72006c3ac8059002e0c7410182db005248440008033069a02f42018389001e252c31f80568053005c05740098c720b6c004801b0eb200a415f812101ca073a014c84f00720484072814e801318e4171801b00b206b400b8008803716bc014801b0c1a180430582bd00c202f44278397180646d200dc309003603747538037080e1ba400d840708061d6418480dd052600a417180b0806f0c243824029803600f401b8759005100f60ca8059007a3d6c0d7403d832a016426d863f035e174c06e91c4806f006c18485af006e00e401e92bd009209bc20180dd0596174a024c0530c720c242d78039007a4af4139801705b6091c5f191c5002100de01b863906121d6416d8db9207605440a981e50556019c1a78862806f18e400b894a80371d6400d802981ba080a00dc09506121d642d78241005244fc02090470c12182c2fe850b00920ab4155832304ba00dc00d912d074e0e2433080b5190a0b3201bc50b0bfa182c30480591576019c23083a70712198433980b507ca0b6c69d90df01c600da024c30904d609cc8ec822900921184033cddb248d00a62d780d901ba00a405480b7017e019c09a8c9880cf07941848a99076a174a014c01701b203740f281d1012a1d6402c85af0192034412f86610ce60b6c00080670052009405d83af0952005c5f182db000202b48c180c306a600e481d88d70146077a061c2db002e2f8c8ec8011129647147c1903a80530b6c00b8be303ca0164014834f026a10b44278c03093a00446f380c3038e47140d7810c8193079418487590b5e186c19180c90c1a180415e834f026a213c60190fb08c203046ed912b060503660f283090eb2186c15582590646183430080c9066a115a064c3230c1618042be40c3805247f40b540c1a2da1dca05dc167181902be6548be303a242dc16d8001015a02ec51c8a5f015e2a2a05dc1f3056623dc90b88e8815b270c0f988c4814b00ac3c78094814724642ca8946812f16bc28492ab0462305c4278d24810f314c2ec408188de2e5203fd06f0292226a038c069207501be21580a480db3fbc1c18a0f15bd01ae028863917810146505805100762ee2028c06d132e01ac59e835706a62e2c8f7805080db01b400385a500d62cf401d8bb90d9a142408a8353125e02b42af92671fde2ef2036c06f177201c45c5872d00d901c60358005167901be0ff8d4d14e501ae5398071177224bc31c8bc10ad201ac31b806f0f3101c64978639178215a4035863714161e843b480591766496c2388b8b06ba2daa035c639178211bc5d9803b00d501be05d8a0a80db01645d9406b80b22ee2028c43500da0142034cf8300bf033c74240538c56410a022c5af004a151c016404380860014222899b00be010c0298005008a01bc0d6814301360032029c2db00a5017e01f861d020a0ea2029c043000a00340028e7f008a39ec1c68e80808b0cd440740379cfa395c741818b1c6203640298e0f006e043473f80c105a60f4c13a80870d363ff408f80450a8a39e2022c31115e1010e6888069000a108c2238d1b24d2129c021806b02d6011422f805f00c9011600292691a36108c0348d11008601ac0b58447094e00fc09380450e46017c22b86011a7601c45538723027e0ac202fc9cd0e460cd41c38f2d06d2013c02e843917c63844908865f0d2e058c02f404585b6346c0029269084601a4688804300d605ac01f807115fe3ce45f4804503c20cd422b809b0c020b3c5534071800a49a468d816b021901ae05a8065024647b40c882e10219019622f828508b5010e68d8d1100d200147ad8043033e06540cd810d175a0b82021c0051a22346c7ad8423088e0f7c335926900d200fc0b581af09be) (ReplayFast.packedGroup 6 0x36406e850103a212942ba400780f20744001830d002e006c06080cf000d013e79180b0800f037468984a501160f9c04740038006001c184801b005642e40398159009e00b2003c003002e006c06e85930612344c015806b0c8601e42528081061a17cc14f8f230131000e07f800301020b143258067000e1834300860b057a044c6b68861235e01a414e8c5b00ff0b6c03f400786120d4c015840d01a63d72001c00301ba0c4c00d4003801a00ac035808100f20c340518017240a03642ac8501000e03fc0e885230eea1d3464480030215001e57e80ad06521c6c08d8006814701e4186856b0145000e0018a14810302e42d5830901020974118807905ee02941f28661002e006c06e802b017e087414185ce811f023c5ca40b98462006c0678081053e005c03c830d015f19043f480bd0d063c8c3a480af0be2010c57e40a3805601ac05f80170c82006c00580dd0fd2164c3418f770e92028c50a8b950006459a051c7e91912023e95a8afc81171f4c05840818462005c10e8079003603743f485930a06020401580bf011d020611880170036037428185930fd2087403c80bd011e005a03cc92900ce01e40d084f480f30ab433b80ed00ce01e405c407d8b8a173a03cc67700fa13d2033c19300ce022c851808109de01e2045c7c700cf019c0c980a280cf0c2403381930b56022c0d740a38902174a045c0cb04de205410e80170036037428185930fd2022c047c6a10b0d022e04784a480cf19dc2d5808b00cd027e04884c700b9023e00580010085002e000801701ba164c3f48641005602fc32987290ec61de400580e30696027a005c08f005602fc1a8800d061216ac1a58d8d02f22a640e8856701ca375c051832b0015039628185930ba615ec2f940e3898e16ac1f240df83b60282001c003172503760018bde80ff000c03f40d980062f8a06bc0030345034600191d6819f000c34b40cd800617fa064c0030871031e001885a818b000c29f40c380064842060c003230502fe0018736817b000c65440bb80062a6a05ac00316c502ce00189f48163000c57740af80062762056c0031401028e00189348143000c4a5409d800626c204cc003163902460018b84810b000c56b406380062f52030c003151d01760018ba880a3000c556403b800628e201bc003157100be0018a268053000c48c4027800622ba00bc00317c9003e00188c48017000c47b40098006235a003c925000700dc0288003001601740e88017000e00bc1ab8097001e002421b400f802e01441ab800b0006025c02e81e30a121fc42d28063042e00bc31682db063a1f0c00782128017027402840098f321bd4013400780c6005c00385e1005e18b44e280c71441001e01d8a1c8007000c4ad800300c6001c14787a30e4200bc83389da800f000c031802f0abe2882001c051013a005c0018357000d000e02c84a500ba152400b8009018a473c1e18c9d013200bc01481d70a1216843168037007200841ad812f1f5241ec2e18c5b0016052c0a38175010a000a013d1090dc20242004c62d05b6005c031809d006e017464e8117082200240134029813a005c28485a100c600bc02e82170142157c0148357131a018492d40a180b2028c05084a48147016402e81d100c60a3c3cc86f50e8e0b042f680a10c5a17dc21d899281430d5c01b406da27e48142df82590ba500be01b802f06ae231c036872d124d02761a9803680db00bc02c8936805f00ec478802f11a1018631685a10a12018402c817500da1c0a04ac0950b8e320a04dd0a100850256328825102fe1b0c3628f770e3e0b1c06f832c811b0744073402380460c3a043c02305e5020601183ca80f7008c36e407180460a62037c02308fd01a6011879280cf008c3f540578046072202ac023024211540be4053898201aa01bc017000f00340288059000e00dc316805502ba0b6c02b806900a5015602885090c5a001c0068059006e169c3af804f06ce4aec6818c170f563d047d081d104b20b6c02a4007800e018e0ae8016800f014431680070ebe005c2d3850906ba018483d8411082e00842d382db235e0024043400780a2169c316800105b6142485a815d00920d740e885e107ba0c740108c1704b2001c02ac05500ae01c2003c00d000e026a028c03b00a22a12003c00d08de001c31682db00d1001e316800d0ad21574003815d126601643034057801a015c2ae85611295015e85a81d1001a2f8c2b488d3212e230202ac1e71295014e2848353001a16841ee809a804f096c20b8021004e46bc62940278b421762004c0570a12168401385890042002485a85a10a12009c2c581bf0fe20d2414a85090b42018421886630cc21484060816715323a9c69d4027804e198c33085090b42018485a842b0ba2015480f8f6d0181009e004834900ae198c33085090b42018485a80210b9a170c60b81bf08621fc455e823709460e7c61280e9001e40ec0dc814f106d002602b80270eb2105c01086610b42015c04e8009093e009c8708055215d002601185a1004e42d43ac84170c92015c04e81c30cc6198424c8f6d0011009e01185a100ae0274013800d0c72198c330850900c200b454e8a3709fe0d3c60b84a303360164110816f1e4e03c417e8f1108a60a24067810f029a11ac18d40278b42015c04e85090cc2014c24e849f00c2)))) (q (q (ReplayFast.packedGroup 5 0x16c00c80290a52004c005862b24420034047819523c5003600280111a220d3c687866100b600a432c842308b6015422b400b8022343c33080051a22169c1a7836300b618e400c80290a52004c1d3800b0296117c0ca90a30bb1002e00280111a22169c1a783631a1e198402d863906ba006401485290cde196409081230046002c099800d005a01148e7400d8cc2230a005c05b24e219842d3834f074e036429480130c8619bc1b1843501563d4c01285d9037e3db40078fd303b202b40108017013e00cc03a800b001a3bca011c0231ea6023a014c5a7227e2d841d3850d06ea1b5c8968f530246023a008c0050c72004402c801985be06b47428e81015e02e2008c07d069e040c002863905b6004405b80ab004a42f41578f83207602c2008c63905b601f41a7835d0096108c0148137014a01544458023000a18e4211913701b242dc00c8010805318e416d805900fa0d3c1ae80050846019405e888b015246bc0e081bf037a036c0108029182e021c06c85c9002102f67c1905d02a101f603e80050c6100a621185bb00520bb205cc2e1035a39fa007c0d1001d029618f80da80fb03841b18760800b0d5c2118005062a1acc0cf80a51a22343c335866100b601f404740a5800a108c18a881122bd001631c80d906a2001406280dd014a00ba05ac0d71ea102ce0808036814b018409280a0805b00b411a81190b1e100409940a3820200ba039c073026501d66f482491b5500a632391570761009e05280a0801f00a401392c1001d017e771805f1baa028c773405f80be01d2058c639014100361ca800c815f0e6400640ad8ac20032052c5670019028e1cd800c812f118c006408f88f6137a035c4a300d5022e1e0806a810305940354079878a01aa033c49300d5016e25f806a809f10ac03540018c720002023c001019d01060238041009e03342698554809f011c02082a9095e01aa023c4b900b9010625a806280572c2c0fd401b82f2005a00cc2890019002e1e883ab003201aa001c02b000601e400580030056006c021402b8006020403c80470056010c3ac80408057481406c802b06a2032400680ff03a2012406e85010ab202fc17540478612011c07f8049007a444a023c049000f03742cc809080070c34001800700ce016c06e8047000e019c02d80dd061a013c04580df005d013e03c808100ce481406c800700b60c242d5826b053e344c00184a5061a013c06e84a50142156c0774067861216ac040800704d60a7c0018079061a005c00d80cf015d001e001808100f20c34003809703a2022c06e8067008f166405a80b3008e02c2045c5e7005e1bdc04c4067a40a) (ReplayFast.packedGroup 4 0x4c0c78197010201cc162806900fd004e5a385c1044218fc00988148033170411883090c962b3c07f82a3055a01bc00c80668037000c65d801b01fe00d200dc00502250066049801f0265004e1188987057a0c24181865f014e02249388079153100468a38060801f0014017800f00b20374010804100ba002c0c0400f80c20014005802f008200147de86fb0d8a027402e80110132018c00780952242253c02780c101220554045806a802302647de86fb0d8a0104007805322420242007c0410c860254031400d80420372005c0a300b9001631c800b01ba00140138639003218e40078041007e00340e8800b01ba0014211804301360d2c081914d002e191c5d7807b05b606f442c803d0c562fac061831d00620362007c00b03d20036009800f0c72002c06e8041002200347a885270bce1ddc690802e802318e400d804100160374009800f229a005c3238423098e0d2c22680110516007404185b30b7e07c402b80d90c3e140425b87170a45004631c800b01ba00f40108010802718e400d800b01ba0104021803f0136004c5d740218b36027200dc63900330b84002805e8027006c2d8822f0fce09c41f0858e802318e40638041001602d406e400f8c72002c06b400d801618e402180c480170d8c1a780111a22001431c8d0f0cc2)) (q (ReplayFast.packedGroup 3 0x744427802b00b90036000804d0bc2036416d8077014100060008011001a00bc15a805d16161442000c00101ba166c04e800101ba164c07d80168023000406e8593002e191c0088071007e003a008c00f001a19442c88003017600dc5648097005e02cc1fd85cb007e0232006c00101ba164c00b84b301b200540068003018601840508003010a0ae404c81f304a50036006800186a6003c3ac834d0092164400080170a1201b409e80d9040a030c18e82db00610006007856b0001000e02480dd0006005c0608041005e001400585930021000e00180490612192c118865f168e32ec18185c10c1a180415e801b0032) (q (ReplayFast.packedGroup 2 0xbc2d5804100021a0c3298f77000e02cc163803f01a9001e0008041005e002c89a4001800e00042ce809c8003000404840078002011c0008003000e01442cc80dd001a00ea003c001001242d400340098002001c00080030b2214240268217005e00340088f6f0072030c18e82db04260022008c2b500b2) (ReplayFast.packedGroup 0 0x31c80050132003c00180c71a26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34043 : (runProg 6 (evenMask 217) (s34043,get4 s34043 0) p34043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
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
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h63 h64 h69 h78 h84 h90 h91 h96 h98 h104 h107 h108 h116 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s34043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4574,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z966 u84 84),(R Z5380 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5990 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R Z6896 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z259,Z4863,Z259,Z259⟩,⟨(R u7 Z1143 7),(R Z5495 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2308,Z6172,Z2308,Z2308⟩,⟨Z3326,(R (R (R Z7449 u16 16) u28 28) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u14 Z459 14),(R Z5131 u84 84),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1496,(R Z5626 u96 96),Z1496,Z1496⟩,⟨(R u57 Z2509 57),Z6400,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,(R (R Z7849 u108 108) u116 116),Z3574,Z3574⟩⟩,⟨⟨Z705,Z5262,Z705,Z705⟩,⟨Z1797,Z5748,Z1797,Z1797⟩,⟨Z2757,(R Z6680 u104 104),Z2757,Z2757⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4753 u84 84) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1044,Z1044⟩,⟨(R Z2105 u43 43),Z6030,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u57 Z3020 57),(R Z6992 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z5059 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1183,Z5524,Z1183,Z1183⟩,⟨Z2345,Z6232,Z2345,Z2345⟩,⟨Z3384,(R Z7550 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u107 Z523 107),(R Z5152 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5655,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2582,Z6468,Z2582,Z2582⟩,Z3619⟩,⟨⟨(R u71 Z751 71),(R (R Z5297 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1848 98),Z5781,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u126 Z2803 126),(R Z6746 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4778,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R (R (R (R Z5442 u63 63) u91 91) u96 96) u127 127),Z1076,Z1076⟩,⟨(R Z2162 u34 34),(R Z6062 u28 28),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7132 u28 28) u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5083 u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5562,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2382 126),(R Z6296 u16 16),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3452,(R Z7688 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z583,(R Z5183 u84 84),Z583,Z583⟩,⟨(R u65 Z1703 65),Z5688,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,(R Z6536 u28 28),Z2655,Z2655⟩,Z3694⟩,⟨⟨(R u65 Z845 65),(R (R Z5323 u90 90) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1905,(R (R Z5837 u63 63) u127 127),Z1905,Z1905⟩,⟨(R u120 Z2854 120),Z6811,(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R (R Z4131 u84 84) u91 91)⟩⟩,⟨⟨⟨Z141,Z4821,Z141,Z141⟩,⟨Z1110,(R (R (R Z5463 u63 63) u91 91) u127 127),Z1110,Z1110⟩,⟨(R u107 Z2241 107),Z6099,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3202 126),(R Z7293 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5107 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1445 u84 84) u91 91) u96 96),(R Z5594 u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96)⟩,⟨Z2454,(R (R Z6344 u16 16) u116 116),Z2454,Z2454⟩,⟨Z3522,(R (R (R Z7759 u28 28) u104 104) u108 108),Z3522,Z3522⟩⟩,⟨⟨Z637,(R Z5215 u91 91),Z637,Z637⟩,⟨(R u98 Z1757 98),Z5713,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2676,(R Z6596 u116 116),Z2676,Z2676⟩,Z3756⟩,⟨⟨Z887,(R Z5356 u90 90),Z887,Z887⟩,⟨(R u98 Z1957 98),(R (R Z5865 u63 63) u127 127),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z2941 57),(R Z6872 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4446 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4646 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z971,(R Z5395 u90 90),Z971,Z971⟩,⟨(R Z2024 u104 104),Z6006,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2961 121),Z6900,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z285,Z4883,Z285,Z285⟩,⟨(R u7 Z1149 7),(R (R (R Z5502 u63 63) u91 91) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2318,Z6180,Z2318,Z2318⟩,⟨Z3341,(R (R Z7469 u16 16) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z488 u78 78),(R Z5136 u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u126 Z1535 126),(R Z5634 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2538 121),Z6416,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3591⟩,⟨⟨(R u7 Z722 7),(R (R Z5267 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1814,Z5766,Z1814,Z1814⟩,⟨Z2766,(R Z6692 u108 108),Z2766,Z2766⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4757 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,(R (R Z5418 u91 91) u96 96),Z1051,Z1051⟩,⟨(R u121 Z2119 121),Z6036,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7004 u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5067 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1207 u56 56),Z5534,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 Z2351 62),Z6244,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3390,(R Z7588 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z546,(R Z5165 u84 84),Z546,Z546⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5661,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2596 98),Z6484,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3645⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5302 u63 63) u127 127),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1877,(R (R Z5788 u63 63) u127 127),Z1877,Z1877⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6772,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3873⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4793 u90 90),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1082,(R Z5447 u91 91),Z1082,Z1082⟩,⟨(R u107 Z2226 107),Z6068,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7156 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5090 u84 84) u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1352,(R (R Z5571 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2401,(R (R Z6310 u16 16) u28 28),Z2401,Z2401⟩,⟨Z3488,(R Z7734 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z593,(R (R (R Z5189 u63 63) u84 84) u127 127),Z593,Z593⟩,⟨(R u98 Z1741 98),Z5693,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2659,(R (R Z6550 u28 28) u104 104),Z2659,Z2659⟩,Z3710⟩,⟨⟨(R u65 Z853 65),(R Z5332 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1920 u69 69),(R (R Z5842 u63 63) u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2877 u127 127),Z6832,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨Z166,Z4838,Z166,Z166⟩,⟨Z1123,(R Z5469 u91 91),Z1123,Z1123⟩,⟨Z2256,Z6114,Z2256,Z2256⟩,⟨(R u126 Z3206 126),(R (R Z7302 u16 16) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5113 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1469 u30 30),(R Z5601 u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6363 u28 28),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3534,(R (R Z7765 u28 28) u108 108),Z3534,Z3534⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z5235 u96 96),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R u98 Z1761 98),Z5730,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2686,(R Z6634 u104 104),Z2686,Z2686⟩,Z3762⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5361 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),Z5942,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R Z6881 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4670 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z977,(R Z5399 u90 90),Z977,Z977⟩,⟨Z2048,(R Z6014 u108 108),Z2048,Z2048⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6937 u16 16),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4889,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u71 Z1165 71),(R Z5509 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2326,(R Z6194 u28 28),Z2326,Z2326⟩,⟨Z3355,(R (R (R Z7484 u16 16) u108 108) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5141 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1558,(R Z5641 u96 96),Z1558,Z1558⟩,⟨(R u121 Z2547 121),(R Z6436 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3609⟩,⟨⟨(R u71 Z736 71),Z5275,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1825,Z5770,Z1825,Z1825⟩,⟨Z2772,Z6713,Z2772,Z2772⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4762 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1058,(R Z5423 u91 91),Z1058,Z1058⟩,⟨(R u121 Z2126 121),(R Z6044 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3092 u64 64),(R (R Z7072 u16 16) u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,Z5544,Z1235,Z1235⟩,⟨(R u62 Z2360 62),Z6260,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3427,(R (R Z7593 u28 28) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z561,(R Z5172 u84 84),Z561,Z561⟩,⟨(R u1 Z1672 1),Z5667,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,Z6500,Z2619,Z2619⟩,Z3663⟩,⟨⟨(R Z809 u96 96),(R (R Z5312 u63 63) u127 127),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1893,Z5821,Z1893,Z1893⟩,⟨(R u126 Z2818 126),(R (R Z6788 u16 16) u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4798 u63 63) u90 90) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1092,(R Z5452 u91 91),Z1092,Z1092⟩,⟨(R u107 Z2233 107),(R Z6082 u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 Z3191 62),(R (R Z7165 u104 104) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5096 u84 84) u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1360,(R (R Z5580 u63 63) u127 127),Z1360,Z1360⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6316 u16 16),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3500,(R Z7738 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z597 u108 108),(R Z5200 u90 90),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u98 Z1749 98),Z5700,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R Z2663 u116 116),(R Z6568 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3725⟩,⟨⟨Z864,(R (R Z5341 u90 90) u96 96),Z864,Z864⟩,⟨Z1924,Z5848,Z1924,Z1924⟩,⟨(R u120 (R Z2926 u116 116) 120),(R (R Z6843 u28 28) u104 104),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,(R (R (R Z4310 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4847,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1127,(R Z5486 u91 91),Z1127,Z1127⟩,⟨Z2260,(R Z6131 u28 28),Z2260,Z2260⟩,⟨(R u126 Z3210 126),(R (R Z7393 u108 108) u116 116),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5121 u84 84) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1478,(R (R (R Z5607 u63 63) u96 96) u127 127),Z1478,Z1478⟩,⟨Z2490,Z6380,Z2490,Z2490⟩,⟨Z3550,Z7820,Z3550,Z3550⟩⟩,⟨⟨(R Z651 u69 69),Z5247,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1765,Z5734,Z1765,Z1765⟩,⟨Z2729,(R Z6646 u116 116),Z2729,Z2729⟩,Z3778⟩,⟨⟨Z917,(R Z5367 u90 90),Z917,Z917⟩,⟨(R u7 Z1990 7),Z5966,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),Z6887,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4511 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4714,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,(R Z5404 u90 90),Z986,Z986⟩,⟨(R Z2055 u56 56),(R Z6022 u116 116),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6955 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z4900 u63 63) u127 127),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u71 Z1172 71),(R Z5515 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2336,Z6212,Z2336,Z2336⟩,⟨Z3373,(R Z7512 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z515 u43 43),(R Z5146 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1579 u63 63),(R Z5648 u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2556,Z6452,Z2556,Z2556⟩,Z3614⟩,⟨⟨(R u71 Z745 71),Z5292,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1835,Z5775,Z1835,Z1835⟩,⟨(R u62 Z2789 62),(R Z6738 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4768 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1072 u69 69),(R Z5429 u91 91),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2149,Z6050,Z2149,Z2149⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7079 u16 16),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5078 u84 84) u90 90),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u57 Z1248 57),Z5549,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6276 u104 104),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3445,(R Z7643 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z575,(R Z5178 u84 84),Z575,Z575⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5680,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2635,(R Z6520 u108 108),Z2635,Z2635⟩,Z3677⟩,⟨⟨(R u1 Z817 1),(R (R Z5317 u90 90) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1898,(R (R Z5827 u63 63) u127 127),Z1898,Z1898⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6796 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4814,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R Z5457 u91 91),Z1103,Z1103⟩,⟨(R (R u107 Z2237 107) u108 108),Z6091,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u126 Z3198 126),(R Z7217 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5101 u63 63) u84 84) u91 91) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R Z5587 u96 96),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96)⟩,⟨(R u107 Z2434 107),(R (R Z6332 u16 16) u104 104),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3506,(R (R Z7750 u28 28) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u14 Z603 14),(R Z5206 u90 90),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u98 Z1753 98),(R (R Z5707 u63 63) u127 127),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2669,(R Z6584 u104 104),Z2669,Z2669⟩,Z3739⟩,⟨⟨Z877,(R (R Z5350 u90 90) u96 96),Z877,Z877⟩,⟨(R Z1945 u34 34),(R (R Z5856 u63 63) u127 127),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u120 (R (R Z2930 u104 104) u116 116) 120),Z6863,(R u120 (R (R Z2930 u104 104) u116 116) 120),(R u120 (R (R Z2930 u104 104) u116 116) 120)⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4853,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5490 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2266 u43 43),Z6144,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3318,(R (R Z7444 u16 16) u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u14 Z452 14),(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1485,(R Z5613 u96 96),Z1485,Z1485⟩,⟨(R Z2504 u104 104),Z6390,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3568,(R (R Z7828 u108 108) u116 116),Z3568,Z3568⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z5254,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R Z1790 u43 43),Z5741,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2740,(R Z6660 u108 108),Z2740,Z2740⟩,Z3784⟩,⟨⟨Z940,(R Z5375 u90 90),Z940,Z940⟩,⟨(R u7 Z1996 7),Z5976,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),(R Z6891 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4558⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4582,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5381 u63 63) u90 90) u127 127),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u71 Z2021 71),Z5996,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2958 121),(R Z6897 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u14 Z265 14),Z4864,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u7 Z1145 7),(R Z5497 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2310,(R Z6174 u16 16),Z2310,Z2310⟩,⟨Z3327,(R (R Z7450 u16 16) u28 28),Z3327,Z3327⟩⟩,⟨⟨Z470,(R Z5132 u84 84),Z470,Z470⟩,⟨Z1497,(R Z5628 u96 96),Z1497,Z1497⟩,⟨(R u57 Z2512 57),Z6404,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3575⟩,⟨⟨(R u7 Z716 7),Z5263,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 Z1799 107),(R (R Z5749 u63 63) u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2758,(R (R Z6682 u104 104) u116 116),Z2758,Z2758⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4754 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,(R Z5413 u90 90),Z1046,Z1046⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6031,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3022 57),(R (R Z6996 u28 28) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5062 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1193,Z5525,Z1193,Z1193⟩,⟨Z2346,(R Z6236 u16 16),Z2346,Z2346⟩,⟨Z3385,(R Z7568 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u107 Z526 107),(R Z5153 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z5656,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R Z2584 u34 34),Z6472,(R Z2584 u34 34),(R Z2584 u34 34)⟩,Z3620⟩,⟨⟨Z754,Z5298,Z754,Z754⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R Z5782 u63 63) u127 127),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u126 Z2806 126),(R Z6754 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4786 u90 90) u96 96),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1077,(R Z5443 u91 91),Z1077,Z1077⟩,⟨(R u98 Z2171 98),(R Z6064 u28 28),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7133 u28 28) u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5084 u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5564,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2386 126),(R Z6298 u16 16),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3454,(R (R Z7693 u28 28) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z584,(R Z5185 u84 84),Z584,Z584⟩,⟨(R u65 Z1704 65),Z5689,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,(R Z6542 u28 28),Z2656,Z2656⟩,Z3696⟩,⟨⟨(R u65 Z847 65),(R (R Z5325 u90 90) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1911,Z5838,Z1911,Z1911⟩,⟨(R u120 Z2855 120),(R Z6816 u116 116),(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨Z162,(R (R Z4825 u63 63) u127 127),Z162,Z162⟩,⟨Z1113,(R Z5465 u91 91),Z1113,Z1113⟩,⟨Z2253,Z6100,Z2253,Z2253⟩,⟨(R u126 Z3203 126),(R (R Z7297 u16 16) u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5108 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5596 u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2459,(R Z6348 u16 16),Z2459,Z2459⟩,⟨Z3524,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z638,(R Z5216 u91 91),Z638,Z638⟩,⟨(R u98 Z1758 98),Z5715,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2680,Z6600,Z2680,Z2680⟩,Z3757⟩,⟨⟨Z897,(R Z5357 u90 90),Z897,Z897⟩,⟨(R u98 Z1968 98),(R (R Z5868 u63 63) u127 127),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u57 Z2942 57),(R (R Z6874 u104 104) u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4462 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4650,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z973,(R (R (R Z5396 u63 63) u90 90) u127 127),Z973,Z973⟩,⟨Z2032,Z6008,Z2032,Z2032⟩,⟨(R u121 Z2962 121),Z6926,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z286,Z4884,Z286,Z286⟩,⟨(R u71 Z1158 71),(R Z5504 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2320,Z6184,Z2320,Z2320⟩,⟨Z3351,(R (R Z7470 u16 16) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R (R Z5137 u63 63) u84 84) u127 127),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5636 u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u121 Z2541 121),Z6424,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3593⟩,⟨⟨(R u7 Z723 7),Z5271,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1818,(R (R Z5767 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2767,(R Z6700 u108 108),Z2767,Z2767⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4758 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1053,(R Z5419 u91 91),Z1053,Z1053⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6039,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7007 u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5068 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1212 120),Z5538,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2354 62),Z6248,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3422,(R Z7590 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z548,(R Z5168 u84 84),Z548,Z548⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5662 u63 63) u127 127),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u98 Z2605 98),(R Z6486 u116 116),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3647⟩,⟨⟨(R Z806 u78 78),(R (R Z5306 u63 63) u127 127),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1879,Z5817,Z1879,Z1879⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6777 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4794 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1083,(R Z5448 u91 91),Z1083,Z1083⟩,⟨(R u107 Z2228 107),Z6075,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7159 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5091 u84 84) u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1353,Z5572,Z1353,Z1353⟩,⟨(R Z2423 u43 43),(R (R Z6311 u16 16) u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3489,(R Z7735 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z594 u108 108),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u98 Z1743 98),Z5696,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R Z2660 u116 116),(R (R Z6554 u28 28) u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3712⟩,⟨⟨(R u65 Z854 65),(R Z5334 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1921 u69 69),Z5843,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u120 Z2908 120),(R Z6837 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z4290 u90 90)⟩⟩,⟨⟨⟨Z185,Z4839,Z185,Z185⟩,⟨Z1124,(R Z5471 u91 91),Z1124,Z1124⟩,⟨Z2257,Z6115,Z2257,Z2257⟩,⟨(R u126 Z3207 126),(R Z7322 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1470 u30 30),(R Z5602 u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6374,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3545,(R (R Z7768 u28 28) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z5243 u96 96),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u98 Z1762 98),(R (R Z5731 u63 63) u127 127),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2719,(R Z6636 u104 104),Z2719,Z2719⟩,Z3763⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1984 7),Z5956,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),Z6884,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4686,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z980,(R Z5401 u90 90),Z980,Z980⟩,⟨Z2052,(R Z6016 u108 108),Z2052,Z2052⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6939 u16 16),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4892,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u71 Z1167 71),(R Z5510 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2330,Z6200,Z2330,Z2330⟩,⟨Z3357,Z7490,Z3357,Z3357⟩⟩,⟨⟨Z493,(R Z5142 u84 84),Z493,Z493⟩,⟨Z1559,(R (R (R Z5642 u63 63) u96 96) u127 127),Z1559,Z1559⟩,⟨(R u121 Z2548 121),Z6440,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3610⟩,⟨⟨(R u71 Z739 71),(R (R Z5276 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1826,Z5772,Z1826,Z1826⟩,⟨(R u62 Z2777 62),(R Z6716 u16 16),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4763 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1064,(R Z5425 u91 91),Z1064,Z1064⟩,⟨(R u121 Z2128 121),Z6046,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7073 u16 16),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),Z5545,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2362 62),Z6266,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3428,(R Z7594 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5173 u84 84),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u1 Z1674 1),Z5668,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2620,Z6508,Z2620,Z2620⟩,Z3670⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5313 u90 90) u91 91),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1894,(R (R Z5822 u63 63) u127 127),Z1894,Z1894⟩,⟨Z2825,(R (R Z6789 u16 16) u108 108),Z2825,Z2825⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4807 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1095,(R (R (R Z5453 u63 63) u91 91) u127 127),Z1095,Z1095⟩,⟨(R u107 Z2234 107),(R Z6084 u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7167 u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5097 u84 84) u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1363 u28 28),Z5582,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2428 107),(R Z6324 u16 16),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3501,(R (R Z7739 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z598 u108 108),(R Z5201 u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u98 Z1750 98),(R (R Z5701 u63 63) u127 127),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R Z2664 u116 116),Z6574,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3727⟩,⟨⟨Z866,(R (R Z5342 u90 90) u96 96),Z866,Z866⟩,⟨Z1928,(R (R Z5849 u63 63) u127 127),Z1928,Z1928⟩,⟨(R u120 (R (R Z2927 u104 104) u116 116) 120),(R (R Z6844 u28 28) u108 108),(R u120 (R (R Z2927 u104 104) u116 116) 120),(R u120 (R (R Z2927 u104 104) u116 116) 120)⟩,(R Z4313 u91 91)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4848 u63 63) u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1128,(R (R (R Z5487 u63 63) u91 91) u127 127),Z1128,Z1128⟩,⟨Z2261,Z6134,Z2261,Z2261⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7401 u16 16) u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z436,(R (R Z5122 u84 84) u96 96),Z436,Z436⟩,⟨Z1479,(R Z5609 u96 96),Z1479,Z1479⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6382 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3563,(R Z7821 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u14 Z657 14),Z5248,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1787 u43 43),Z5736,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2732,(R Z6648 u116 116),Z2732,Z2732⟩,Z3780⟩,⟨⟨Z926,(R Z5369 u90 90),Z926,Z926⟩,⟨(R u7 Z1992 7),Z5968,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2950 121),Z6888,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4730 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,(R Z5406 u90 90),Z989,Z989⟩,⟨Z2083,(R Z6024 u116 116),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4903 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5519 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2339,(R Z6216 u104 104),Z2339,Z2339⟩,⟨Z3375,(R Z7520 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z517 u43 43),(R Z5149 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R (R Z5649 u63 63) u96 96) u127 127),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2560,(R Z6456 u28 28),Z2560,Z2560⟩,Z3615⟩,⟨⟨(R u71 Z746 71),Z5293,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1836,Z5777,Z1836,Z1836⟩,⟨(R u62 Z2790 62),Z6741,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4772,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1073 u69 69),(R (R (R Z5430 u63 63) u91 91) u127 127),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z2157 u34 34),Z6052,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R Z3120 u108 108),(R Z7085 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z334,(R (R Z5080 u84 84) u90 90),Z334,Z334⟩,⟨(R u121 Z1279 121),(R (R Z5550 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6284,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3446,(R (R Z7648 u28 28) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z577,(R Z5179 u84 84),Z577,Z577⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5682,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2637,Z6524,Z2637,Z2637⟩,Z3689⟩,⟨⟨(R u1 Z823 1),(R (R Z5320 u90 90) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1899,Z5830,Z1899,Z1899⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6804 u116 116),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R Z3986 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4815,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1104,(R Z5458 u91 91),Z1104,Z1104⟩,⟨(R (R u107 Z2238 107) u108 108),Z6092,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u126 Z3199 126),(R Z7228 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5102 u84 84) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R Z5588 u96 96),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96)⟩,⟨(R u107 Z2438 107),(R (R Z6334 u16 16) u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3517,(R (R Z7752 u28 28) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u14 Z606 14),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u98 Z1754 98),Z5710,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2670,(R Z6588 u108 108),Z2670,Z2670⟩,Z3750⟩,⟨⟨Z879,(R (R (R (R Z5351 u63 63) u90 90) u96 96) u127 127),Z879,Z879⟩,⟨(R Z1949 u34 34),Z5858,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u57 Z2938 57),(R Z6864 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z4366 u63 63) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4858 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5492 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2295,Z6148,Z2295,Z2295⟩,⟨Z3319,(R (R Z7446 u16 16) u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z453 14),(R Z5127 u84 84),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1487,(R Z5615 u96 96),Z1487,Z1487⟩,⟨(R (R Z2505 u104 104) u108 108),Z6392,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3569,(R Z7834 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R (R Z5257 u63 63) u127 127),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R Z1791 u43 43),(R (R Z5742 u63 63) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2741,Z6664,Z2741,Z2741⟩,Z3789⟩,⟨⟨Z942,(R Z5376 u90 90),Z942,Z942⟩,⟨(R u7 Z1997 7),Z5978,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),Z6892,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4562⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4585 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5390 u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u71 Z2022 71),Z6002,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2959 121),Z6898,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u14 Z267 14),Z4866,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u7 Z1146 7),(R (R (R Z5498 u63 63) u91 91) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2313,(R Z6176 u16 16),Z2313,Z2313⟩,⟨Z3333,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z481,(R Z5133 u84 84),Z481,Z481⟩,⟨Z1498,(R Z5630 u96 96),Z1498,Z1498⟩,⟨(R u57 Z2518 57),(R Z6410 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3579⟩,⟨⟨(R u7 Z719 7),Z5264,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 Z1805 107),(R (R Z5752 u63 63) u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2761,(R (R Z6684 u104 104) u116 116),Z2761,Z2761⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4755 u84 84) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1047,(R (R (R Z5414 u63 63) u90 90) u127 127),Z1047,Z1047⟩,⟨(R u121 Z2115 121),Z6032,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3033 57),(R (R Z6997 u28 28) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5063 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1199,Z5526,Z1199,Z1199⟩,⟨Z2347,Z6238,Z2347,Z2347⟩,⟨Z3386,(R Z7578 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u107 Z532 107),(R Z5155 u84 84),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5658,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2585 u34 34),(R Z6476 u104 104),(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3642⟩,⟨⟨Z791,Z5299,Z791,Z791⟩,⟨Z1871,Z5784,Z1871,Z1871⟩,⟨(R u126 Z2807 126),Z6757,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4788 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R Z5444 u91 91),Z1079,Z1079⟩,⟨(R u98 Z2180 98),Z6066,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7135 u28 28) u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5086 u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1312 u28 28),(R (R Z5565 u63 63) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2388 126),(R Z6300 u16 16),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3456,(R (R Z7695 u28 28) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z586,(R (R (R Z5186 u63 63) u84 84) u127 127),Z586,Z586⟩,⟨(R u98 Z1739 98),Z5691,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2657,(R Z6546 u28 28),Z2657,Z2657⟩,Z3706⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5326 u63 63) u90 90) u91 91) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1914,Z5839,Z1914,Z1914⟩,⟨(R u120 Z2857 120),Z6818,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨Z163,(R Z4828 u96 96),Z163,Z163⟩,⟨Z1114,(R Z5466 u91 91),Z1114,Z1114⟩,⟨Z2254,(R Z6110 u16 16),Z2254,Z2254⟩,⟨(R u126 Z3204 126),(R Z7298 u16 16),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5109 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,(R (R (R Z5597 u63 63) u96 96) u127 127),Z1447,Z1447⟩,⟨Z2465,Z6360,Z2465,Z2465⟩,⟨Z3525,(R (R Z7763 u28 28) u108 108),Z3525,Z3525⟩⟩,⟨⟨Z641,(R (R (R Z5221 u63 63) u91 91) u127 127),Z641,Z641⟩,⟨(R u98 Z1759 98),(R (R Z5716 u63 63) u127 127),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2681,Z6630,Z2681,Z2681⟩,Z3759⟩,⟨⟨Z909,(R Z5358 u90 90),Z909,Z909⟩,⟨(R Z1974 u104 104),(R (R Z5871 u63 63) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2943 57),(R (R Z6876 u104 104) u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4658,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z974,(R Z5397 u90 90),Z974,Z974⟩,⟨Z2035,(R Z6010 u104 104),Z2035,Z2035⟩,⟨(R u121 Z2963 121),(R Z6932 u16 16),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z289,Z4887,Z289,Z289⟩,⟨(R u71 Z1161 71),(R (R (R Z5505 u63 63) u91 91) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2323,Z6188,Z2323,Z2323⟩,⟨Z3352,(R (R Z7472 u16 16) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z490 u90 90),(R Z5138 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1553,(R (R (R Z5637 u63 63) u96 96) u127 127),Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z6428,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3595⟩,⟨⟨(R u7 Z725 7),Z5272,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1823,Z5768,Z1823,Z1823⟩,⟨Z2769,(R Z6704 u116 116),Z2769,Z2769⟩,Z3825⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4760 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1054,(R Z5420 u91 91),Z1054,Z1054⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6040,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3071,(R Z7043 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z327 71),(R Z5069 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1224 120),Z5540,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2356 62),(R Z6254 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3424,(R Z7591 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z550,(R Z5170 u84 84),Z550,Z550⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5665,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u116 116),(R Z6488 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3649⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z5308,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1885,Z5818,Z1885,Z1885⟩,⟨(R u126 Z2815 126),(R (R Z6783 u16 16) u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4795 u90 90),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1088,(R Z5449 u91 91),Z1088,Z1088⟩,⟨(R u107 Z2230 107),Z6076,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z3181 62),(R Z7161 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5092 u84 84) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,(R (R Z5576 u63 63) u127 127),Z1358,Z1358⟩,⟨(R Z2425 u63 63),(R Z6314 u16 16),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3491,(R (R Z7736 u28 28) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z5193 u90 90) u91 91),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u98 Z1744 98),(R (R Z5697 u63 63) u127 127),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R Z2661 u116 116),(R (R Z6562 u28 28) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3713⟩,⟨⟨(R u65 Z856 65),(R Z5336 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1922 u69 69),Z5845,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u120 Z2913 120),(R Z6839 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4842,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1125,(R (R (R Z5472 u63 63) u91 91) u127 127),Z1125,Z1125⟩,⟨Z2258,Z6124,Z2258,Z2258⟩,⟨(R u126 Z3208 126),(R Z7341 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5115 u84 84) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1472 u30 30),(R Z5604 u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6376,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3546,(R (R Z7789 u104 104) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z5245 u96 96),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R u98 Z1763 98),Z5732,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2723,(R Z6640 u108 108),Z2723,Z2723⟩,Z3775⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5363 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),Z5958,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z6885,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4509 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4706 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,(R (R (R Z5402 u63 63) u90 90) u127 127),Z982,Z982⟩,⟨(R Z2053 u56 56),Z6018,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6941 u16 16) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4893 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1169 71),(R Z5511 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2332,Z6206,Z2332,Z2332⟩,⟨Z3359,(R Z7491 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z499,(R Z5143 u84 84),Z499,Z499⟩,⟨Z1564,(R Z5643 u96 96),Z1564,Z1564⟩,⟨(R u121 Z2550 121),(R Z6444 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3611⟩,⟨⟨(R u71 Z740 71),Z5288,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1827,(R (R Z5773 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u62 Z2780 62),Z6724,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4766 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1067,(R Z5426 u91 91),Z1067,Z1067⟩,⟨Z2136,Z6047,Z2136,Z2136⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7075 u16 16),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5076 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),Z5546,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6268,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3434,(R (R Z7595 u28 28) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z573,(R Z5176 u84 84),Z573,Z573⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5670,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2623,Z6512,Z2623,Z2623⟩,Z3672⟩,⟨⟨Z811,(R (R Z5315 u90 90) u91 91),Z811,Z811⟩,⟨Z1895,Z5824,Z1895,Z1895⟩,⟨(R (R Z2847 u56 56) u63 63),Z6793,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4809 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5454 u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u107 Z2235 107),(R Z6086 u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3195 126),(R (R Z7168 u108 108) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z5098 u84 84) u91 91),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1364 u28 28),(R (R Z5583 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2429,(R Z6328 u16 16),Z2429,Z2429⟩,⟨Z3503,(R Z7740 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z599,(R Z5202 u90 90),Z599,Z599⟩,⟨(R u98 Z1751 98),Z5703,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2665,Z6576,Z2665,Z2665⟩,Z3729⟩,⟨⟨Z869,(R (R Z5346 u90 90) u96 96),Z869,Z869⟩,⟨Z1934,(R (R Z5852 u63 63) u127 127),Z1934,Z1934⟩,⟨(R u120 (R Z2928 u104 104) 120),(R (R Z6846 u28 28) u116 116),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,(R Z4325 u91 91)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4849,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1129,(R Z5488 u91 91),Z1129,Z1129⟩,⟨Z2262,Z6136,Z2262,Z2262⟩,⟨(R u126 Z3302 126),(R (R Z7409 u16 16) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z440,(R (R Z5123 u84 84) u96 96),Z440,Z440⟩,⟨Z1481,(R Z5610 u96 96),Z1481,Z1481⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6384 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3564,(R (R Z7823 u104 104) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u14 Z659 14),Z5251,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1788,(R (R Z5737 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2735,Z6652,Z2735,Z2735⟩,Z3782⟩,⟨⟨Z935,(R Z5371 u90 90),Z935,Z935⟩,⟨(R u7 Z1993 7),(R Z5970 u16 16),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z6889,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4751 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z6028,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6962,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5057 u84 84) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5520 u63 63) u96 96) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2342,Z6224,Z2342,Z2342⟩,⟨Z3380,(R Z7522 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z518 u43 43),(R Z5150 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z5652 u63 63) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2573,Z6460,Z2573,Z2573⟩,Z3616⟩,⟨⟨(R u71 Z748 71),Z5294,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1837,(R (R Z5778 u63 63) u127 127),Z1837,Z1837⟩,⟨(R u62 Z2792 62),(R Z6743 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4773,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1074 u69 69),(R (R Z5431 u91 91) u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2159,Z6055,Z2159,Z2159⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7097 u28 28),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5081 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),Z5559,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2377 126),Z6292,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3447,(R Z7649 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z578,(R Z5181 u84 84),Z578,Z578⟩,⟨(R u65 Z1698 65),(R (R Z5686 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2651,(R Z6534 u28 28),Z2651,Z2651⟩,Z3690⟩,⟨⟨(R u65 Z840 65),(R (R Z5321 u90 90) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,(R (R Z5831 u63 63) u127 127),Z1902,Z1902⟩,⟨(R Z2851 u63 63),Z6807,(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4816,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z5460 u91 91),Z1105,Z1105⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6094 u116 116),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R u126 Z3200 126),(R Z7248 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z5103 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R Z5591 u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨(R u107 Z2440 107),(R Z6338 u16 16),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3519,(R Z7753 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u14 Z609 14),(R Z5208 u91 91),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u98 Z1755 98),Z5711,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2674,Z6592,Z2674,Z2674⟩,Z3752⟩,⟨⟨Z882,(R Z5352 u90 90),Z882,Z882⟩,⟨(R Z1950 u34 34),(R (R Z5859 u63 63) u127 127),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u57 Z2939 57),(R Z6865 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4382⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4861,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5493 u63 63) u91 91) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2299,(R Z6150 u104 104),Z2299,Z2299⟩,⟨Z3322,(R (R Z7447 u16 16) u28 28),Z3322,Z3322⟩⟩,⟨⟨Z456,(R Z5128 u84 84),Z456,Z456⟩,⟨Z1490,(R (R (R Z5616 u63 63) u96 96) u127 127),Z1490,Z1490⟩,⟨(R (R Z2506 u104 104) u108 108),(R Z6394 u116 116),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,⟨Z3570,(R (R Z7838 u108 108) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z5258,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u107 Z1793 107),Z5743,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2743,(R Z6668 u116 116),Z2743,Z2743⟩,Z3801⟩,⟨⟨Z943,(R Z5377 u90 90),Z943,Z943⟩,⟨(R u71 Z2016 71),Z5980,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z6894,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4586 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z969 u91 91),(R Z5391 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2023 71),Z6004,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2960 121),(R Z6899 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z270,(R (R Z4867 u63 63) u127 127),Z270,Z270⟩,⟨(R u7 Z1148 7),(R Z5499 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2316,Z6178,Z2316,Z2316⟩,⟨Z3339,(R (R Z7452 u16 16) u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5134 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1499,(R (R (R Z5631 u63 63) u96 96) u127 127),Z1499,Z1499⟩,⟨(R u121 Z2535 121),(R Z6412 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3589⟩,⟨⟨(R u7 Z720 7),Z5266,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1808 107),Z5761,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2764,(R Z6688 u104 104),Z2764,Z2764⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4756 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1049,Z1049⟩,⟨(R u121 Z2117 121),Z6034,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),Z7002,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5066 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1205 u56 56),(R (R Z5531 u63 63) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2348,Z6240,Z2348,Z2348⟩,⟨Z3388,(R Z7586 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5156 u63 63) u84 84) u127 127),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5659,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2586 u34 34),(R Z6480 u108 108),(R Z2586 u34 34),(R Z2586 u34 34)⟩,Z3644⟩,⟨⟨Z802,Z5301,Z802,Z802⟩,⟨Z1876,(R (R Z5785 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6764 u16 16),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4789 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1080,(R Z5446 u91 91),Z1080,Z1080⟩,⟨(R Z2185 u108 108),Z6067,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7154 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5567,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2391 126),(R Z6304 u16 16),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3458,(R Z7703 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z589,(R Z5188 u84 84),Z589,Z589⟩,⟨(R u98 Z1740 98),(R (R Z5692 u63 63) u127 127),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2658,(R Z6548 u28 28),Z2658,Z2658⟩,Z3708⟩,⟨⟨(R u65 Z851 65),(R (R Z5327 u90 90) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1919 u69 69),Z5841,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u120 Z2858 120),(R Z6829 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4837 u63 63) u96 96) u127 127),Z164,Z164⟩,⟨Z1116,(R Z5467 u91 91),Z1116,Z1116⟩,⟨Z2255,(R Z6112 u16 16),Z2255,Z2255⟩,⟨(R u126 Z3205 126),(R Z7300 u16 16),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5110 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,(R Z5598 u96 96),Z1461,Z1461⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6362 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3531,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z644,(R (R Z5234 u63 63) u127 127),Z644,Z644⟩,⟨(R u98 Z1760 98),Z5725,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2682,Z6632,Z2682,Z2682⟩,Z3760⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5359 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1977,Z5930,Z1977,Z1977⟩,⟨(R u57 Z2944 57),(R (R Z6879 u108 108) u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4666,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z976,(R Z5398 u90 90),Z976,Z976⟩,⟨Z2041,(R Z6012 u104 104),Z2041,Z2041⟩,⟨(R u121 Z2964 121),(R (R Z6936 u16 16) u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z292,(R (R Z4888 u63 63) u127 127),Z292,Z292⟩,⟨(R u71 Z1163 71),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2325,Z6192,Z2325,Z2325⟩,⟨Z3353,(R (R (R Z7479 u16 16) u104 104) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5140 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1554,(R Z5639 u96 96),Z1554,Z1554⟩,⟨(R u121 Z2544 121),(R Z6432 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3596⟩,⟨⟨(R u71 Z733 71),Z5273,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1824,Z5769,Z1824,Z1824⟩,⟨Z2770,Z6708,Z2770,Z2770⟩,Z3830⟩⟩,⟨⟨⟨Z35,(R Z4761 u84 84),Z35,Z35⟩,⟨Z1056,(R Z5421 u91 91),Z1056,Z1056⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6042 u16 16),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3079,(R Z7068 u16 16),Z3079,Z3079⟩⟩,⟨⟨(R u71 Z328 71),(R Z5071 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5541 u63 63) u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6256 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3425,(R (R Z7592 u28 28) u104 104),Z3425,Z3425⟩⟩,⟨⟨Z555,(R (R (R Z5171 u63 63) u84 84) u127 127),Z555,Z555⟩,⟨Z1659,Z5666,Z1659,Z1659⟩,⟨Z2613,Z6492,Z2613,Z2613⟩,Z3651⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5309 u63 63) u127 127),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1888,Z5819,Z1888,Z1888⟩,⟨(R u126 Z2816 126),(R Z6786 u16 16),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3876⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4797 u90 90),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1089,(R Z5450 u91 91),Z1089,Z1089⟩,⟨(R u107 Z2232 107),Z6080,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 Z3182 62),(R (R Z7163 u104 104) u108 108),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5095 u84 84) u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1359,Z5577,Z1359,Z1359⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6315 u16 16),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3498,(R (R Z7737 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z596 u108 108),(R Z5197 u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u98 Z1746 98),Z5698,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R Z2662 u116 116),(R (R Z6563 u28 28) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3715⟩,⟨⟨Z859,(R (R (R Z5339 u63 63) u90 90) u127 127),Z859,Z859⟩,⟨(R Z1923 u69 69),(R (R Z5846 u63 63) u127 127),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u120 (R (R Z2925 u104 104) u116 116) 120),(R Z6841 u28 28),(R u120 (R (R Z2925 u104 104) u116 116) 120),(R u120 (R (R Z2925 u104 104) u116 116) 120)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨Z189,Z4844,Z189,Z189⟩,⟨Z1126,(R Z5481 u91 91),Z1126,Z1126⟩,⟨Z2259,(R Z6130 u28 28),Z2259,Z2259⟩,⟨(R u126 Z3209 126),(R (R Z7358 u28 28) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5116 u84 84) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1476,(R Z5606 u96 96),Z1476,Z1476⟩,⟨Z2484,Z6378,Z2484,Z2484⟩,⟨Z3547,(R Z7818 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R (R (R Z5246 u63 63) u96 96) u127 127),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨(R u98 Z1764 98),Z5733,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2726,Z6644,Z2726,Z2726⟩,Z3776⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5366 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z5964,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2948 57),(R Z6886 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4510 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4707 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z983,(R Z5403 u90 90),Z983,Z983⟩,⟨(R Z2054 u56 56),Z6020,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6949 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4896,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R u71 Z1171 71),(R Z5513 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2334,Z6208,Z2334,Z2334⟩,⟨Z3372,(R Z7499 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z514,(R Z5144 u84 84),Z514,Z514⟩,⟨Z1574,(R (R (R Z5646 u63 63) u96 96) u127 127),Z1574,Z1574⟩,⟨(R u121 Z2551 121),Z6448,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3613⟩,⟨⟨(R u71 Z742 71),(R (R Z5291 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1828,Z5774,Z1828,Z1828⟩,⟨(R u62 Z2781 62),(R Z6733 u16 16),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4767 u63 63) u84 84) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1070 u69 69),(R Z5427 u91 91),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2140,Z6048,Z2140,Z2140⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7077 u16 16) u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5077 u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1245 57),Z5547,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2365 62),Z6272,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3443,(R Z7596 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z574,(R (R (R Z5177 u63 63) u84 84) u127 127),Z574,Z574⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5671 u63 63) u127 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2632,(R Z6516 u104 104),Z2632,Z2632⟩,Z3675⟩,⟨⟨(R u1 Z814 1),(R (R Z5316 u90 90) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,Z5826,Z1897,Z1897⟩,⟨(R Z2848 u56 56),Z6795,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4812 u63 63) u91 91) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5456 u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6087 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 Z3197 126),(R (R Z7192 u16 16) u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z387,(R (R Z5100 u84 84) u91 91),Z387,Z387⟩,⟨(R Z1365 u28 28),(R (R Z5586 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2432 107),(R (R Z6330 u16 16) u104 104),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3505,(R (R Z7749 u28 28) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u14 Z602 14),(R Z5204 u90 90),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u98 Z1752 98),(R (R Z5704 u63 63) u127 127),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2668,Z6580,Z2668,Z2668⟩,Z3733⟩,⟨⟨Z875,(R (R Z5348 u90 90) u96 96),Z875,Z875⟩,⟨Z1940,Z5855,Z1940,Z1940⟩,⟨(R u120 (R (R Z2929 u104 104) u116 116) 120),Z6849,(R u120 (R (R Z2929 u104 104) u116 116) 120),(R u120 (R (R Z2929 u104 104) u116 116) 120)⟩,(R Z4327 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4851,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5489 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2264 u43 43),Z6142,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7413 u16 16) u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u14 Z446 14),(R (R Z5125 u84 84) u96 96),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1484,(R Z5611 u96 96),Z1484,Z1484⟩,⟨(R Z2503 u108 108),(R Z6386 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3566,(R (R Z7825 u104 104) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),Z5253,(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R Z1789 u43 43),Z5739,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2738,(R Z6656 u104 104),Z2738,Z2738⟩,Z3783⟩,⟨⟨Z938,(R (R (R Z5372 u63 63) u90 90) u127 127),Z938,Z938⟩,⟨(R u7 Z1995 7),(R Z5972 u16 16),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z6890,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4752 u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,(R Z5410 u90 90),Z1032,Z1032⟩,⟨(R u57 Z2100 57),Z6029,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3018,Z6976,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5058 u84 84) u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,Z5522,Z1182,Z1182⟩,⟨Z2344,(R Z6228 u116 116),Z2344,Z2344⟩,⟨Z3382,(R (R Z7529 u28 28) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z519 u43 43),(R Z5151 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),Z5653,(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R Z2581 u34 34),Z6466,(R Z2581 u34 34),(R Z2581 u34 34)⟩,Z3618⟩,⟨⟨(R u71 Z749 71),Z5296,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1838,Z5779,Z1838,Z1838⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6744 u108 108),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1075 u69 69),(R (R Z5432 u91 91) u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z2161 u34 34),Z6056,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3124,(R Z7128 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5082 u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5560,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u126 Z2380 126),(R Z6294 u16 16),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3451,(R Z7658 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z580,(R (R (R Z5182 u63 63) u84 84) u127 127),Z580,Z580⟩,⟨(R u65 Z1701 65),Z5687,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,(R Z6535 u28 28),Z2652,Z2652⟩,Z3691⟩,⟨⟨(R u65 Z843 65),(R (R Z5322 u90 90) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1903,(R (R Z5834 u63 63) u127 127),Z1903,Z1903⟩,⟨(R u120 Z2852 120),(R Z6808 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z4042⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4820,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R Z5462 u91 91),Z1108,Z1108⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6096 u116 116),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R u126 Z3201 126),(R (R Z7253 u28 28) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5104 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5592 u96 96),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R Z2451 u127 127),(R Z6340 u16 16),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3521,(R (R Z7755 u28 28) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z625,(R Z5211 u91 91),Z625,Z625⟩,⟨(R u98 Z1756 98),Z5712,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2675,(R Z6594 u116 116),Z2675,Z2675⟩,Z3754⟩,⟨⟨Z885,(R Z5353 u90 90),Z885,Z885⟩,⟨(R u98 Z1955 98),(R (R Z5862 u63 63) u127 127),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u57 Z2940 57),(R Z6867 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,Z4862,Z247,Z247⟩,⟨(R u7 Z1141 7),(R Z5494 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2304,(R Z6152 u104 104),Z2304,Z2304⟩,⟨Z3323,(R (R (R Z7448 u16 16) u28 28) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u14 Z457 14),(R Z5130 u84 84),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨Z1495,(R Z5625 u96 96),Z1495,Z1495⟩,⟨Z2507,(R Z6396 u116 116),Z2507,Z2507⟩,⟨Z3572,(R (R (R Z7844 u104 104) u108 108) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z5261,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R u107 Z1796 107),(R (R Z5746 u63 63) u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2744,Z6672,Z2744,Z2744⟩,Z3806⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5378 u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u71 Z2018 71),Z5984,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z6895,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34043 ok34043)
