import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s11461 : Store4 := (node (node (node (node (node (lf 286725) (lf 121510330671253) (lf 125358687682646) (lf 286725)) (node (lf 116558232961156) (lf 843875) (lf 1130496974085505032) (lf 116558232961156)) (node (lf 15906201741) (lf 2023635) (lf 1130511268944838682) (lf 15906201741)) (node (lf 15503909063) (lf 3162439) (lf 1103503967784779846) (lf 15503909063))) (node (node (lf 4630814725) (lf 999917878962176198) (lf 123159664394326) (lf 4630814725)) (node (lf 14765211796) (lf 61029808136231) (lf 137997836943368) (lf 14765211796)) (node (lf 7449468971) (lf 16712130775) (lf 138002265882656) (lf 7449468971)) (node (lf 13826089154) (lf 3490145) (lf 74768938352648) (lf 13826089154))) (node (node (lf 1207006482650996740) (lf 123709622509781) (lf 9150593979034708475980) (lf 1207006482650996740)) (node (lf 14966579355) (lf 16175177957) (lf 1103472078591655956) (lf 14966579355)) (node (lf 16711622839) (lf 1941725) (lf 1103489671985922086) (lf 16711622839)) (node (lf 1695947) (lf 3424633) (lf 972858889278324756) (lf 1695947))) (node (node (lf 2214731785) (lf 1810637) (lf 9150666042126304673878) (lf 2214731785)) (node (lf 15369281699) (lf 1974385) (lf 138001460477974) (lf 15369281699)) (node (lf 1613893) (lf 3244301) (lf 1103490772168654896) (lf 1613893)) (node (lf 16174915729) (lf 1867876) (lf 1071975465952673814) (lf 16174915729)))) (node (node (node (lf 1597573) (lf 9003002018649834291348) (lf 136354743648356) (lf 1597573)) (node (lf 5972877333) (lf 57731139018789) (lf 1103486371437723656) (lf 5972877333)) (node (lf 15906152589) (lf 2056371) (lf 1130525562596212762) (lf 15906152589)) (node (lf 13356277897) (lf 3375445) (lf 1103500669518282826) (lf 13356277897))) (node (node (lf 13221568645) (lf 1108007568553951430) (lf 126458870415456) (lf 13221568645)) (node (lf 1302559) (lf 1108016365720846534) (lf 1130488178260787212) (lf 1302559)) (node (lf 1450033) (lf 16577650871) (lf 16442523680) (lf 1450033)) (node (lf 13758980293) (lf 3457381) (lf 74773770190856) (lf 13758980293))) (node (node (lf 1679501) (lf 15101272277) (lf 9150548947436481200212) (lf 1679501)) (node (lf 1335331) (lf 1941709) (lf 1103490770289606676) (lf 1335331)) (node (lf 516151) (lf 210014640652350) (lf 1130525563401519142) (lf 516151)) (node (lf 13893198023) (lf 3219847) (lf 118753161642006) (lf 13893198023))) (node (node (lf 11879456909) (lf 6510338135) (lf 1103458883646619656) (lf 11879456909)) (node (lf 1324114368627269666) (lf 202317723664432) (lf 134704670638102) (lf 1324114368627269666)) (node (lf 14295867589) (lf 3293455) (lf 1130534360165761072) (lf 14295867589)) (node (lf 1080987069697327248) (lf 116560447045686) (lf 1080987069697327248) (lf 1080987069697327248)))) (node (node (node (lf 106663500726404) (lf 52232775720983) (lf 131953610063926) (lf 106663500726404)) (node (lf 2214764553) (lf 1099008066820260004) (lf 1130512367248523272) (lf 2214764553)) (node (lf 129753781928076) (lf 2040053) (lf 137999849668640) (lf 129753781928076)) (node (lf 1777801) (lf 3359067) (lf 134705073422430) (lf 1777801))) (node (node (lf 11074183301) (lf 5973401685) (lf 131956831289446) (lf 11074183301)) (node (lf 6375612447) (lf 66527500755045) (lf 1103490769752735756) (lf 6375612447)) (node (lf 1450129) (lf 206716307046488) (lf 1103490771363348516) (lf 1450129)) (node (lf 8707854107422429315212) (lf 3457387) (lf 972878683709308936) (lf 8707854107422429315212))) (node (node (lf 1216014783430770704) (lf 6375956507) (lf 9150593983432754987092) (lf 1216014783430770704)) (node (lf 11208532131) (lf 7584211047) (lf 134700107366420) (lf 11208532131)) (node (lf 1556664) (lf 3252619) (lf 1130500274902138922) (lf 1556664)) (node (lf 16040714439) (lf 3408255) (lf 972870983906312214) (lf 16040714439))) (node (node (lf 1450129) (lf 123160269340830) (lf 134699301388296) (lf 1450129)) (node (lf 15436406946) (lf 974931) (lf 16845176854) (lf 15436406946)) (node (lf 125908377247941) (lf 3162407) (lf 1130514569895690302) (lf 125908377247941)) (node (lf 712787) (lf 116561923440716) (lf 712787) (lf 712787)))) (node (node (node (lf 2483101701) (lf 119311441748167) (lf 117661971955796) (lf 2483101701)) (node (lf 1269787) (lf 1892455) (lf 1130522262853320712) (lf 1269787)) (node (lf 4228259887) (lf 974935) (lf 16845832224) (lf 4228259887)) (node (lf 647243) (lf 3490139) (lf 666607513118081032) (lf 647243))) (node (node (lf 145136608681988) (lf 66526963769429) (lf 8265096220299510841420) (lf 145136608681988)) (node (lf 4228112407) (lf 7449698347) (lf 1103512759985618956) (lf 4228112407)) (node (lf 1499191) (lf 2056429) (lf 1103512761596231716) (lf 1499191)) (node (lf 7449731147) (lf 3482023) (lf 81366008119316) (lf 7449731147))) (node (node (lf 1187857) (lf 15101305037) (lf 8412724221582542372950) (lf 1187857)) (node (lf 11476983971) (lf 131957436235982) (lf 16844587030) (lf 11476983971)) (node (lf 4765294659) (lf 3211529) (lf 134701583761450) (lf 4765294659)) (node (lf 1974479) (lf 1671244) (lf 972885277557686294) (lf 1974479))) (node (node (lf 14161191059) (lf 193520556818520) (lf 137997836353544) (lf 14161191059)) (node (lf 11879669925) (lf 2007267) (lf 1130496975293464602) (lf 11879669925)) (node (lf 1468220762757849154) (lf 3211569) (lf 134703328591940) (lf 1468220762757849154)) (node (lf 14430134419) (lf 125358553464916) (lf 14430134419) (lf 14430134419))))) (node (node (node (node (lf 548869) (lf 9003002018649834406084) (lf 136353804124246) (lf 548869)) (node (lf 5838921751) (lf 15504023779) (lf 1103478674856214536) (lf 5838921751)) (node (lf 11879620749) (lf 2023603) (lf 1130512368456482842) (lf 11879620749)) (node (lf 1035945575865442498) (lf 3227975) (lf 1130525565549002822) (lf 1035945575865442498))) (node (node (lf 9463472261) (lf 1108007568621101266) (lf 131955757547606) (lf 9463472261)) (node (lf 14765211788) (lf 131407143526567) (lf 1103512759717183496) (lf 14765211788)) (node (lf 4228243495) (lf 16712130743) (lf 134704670638112) (lf 4228243495)) (node (lf 1679437) (lf 3514795) (lf 101164196741128) (lf 1679437))) (node (node (lf 1187981) (lf 14564384981) (lf 8265105231896812109908) (lf 1187981)) (node (lf 14966841503) (lf 1974509) (lf 1130496974890811412) (lf 14966841503)) (node (lf 16644513974) (lf 137455329968348) (lf 1130512369261789222) (lf 16644513974)) (node (lf 1695943) (lf 3449251) (lf 972878684514615316) (lf 1695943))) (node (node (lf 3288473609) (lf 1826911) (lf 9150612004428334268512) (lf 3288473609)) (node (lf 15369281669) (lf 62129856913457) (lf 134703462531094) (lf 15369281669)) (node (lf 55531042086981) (lf 3293453) (lf 1103500667773452336) (lf 55531042086981)) (node (lf 1974497) (lf 1884262) (lf 122058139484192) (lf 1974497)))) (node (node (node (lf 1335443) (lf 1761367) (lf 131956831289446) (lf 1335443)) (node (lf 2214780937) (lf 1603338648727339076) (lf 1130507969201946632) (lf 2214780937)) (node (lf 96768433094796) (lf 1859795) (lf 137999044902938) (lf 96768433094796)) (node (lf 1777863) (lf 3391829) (lf 1130525565817438282) (lf 1777863))) (node (node (lf 10000375941) (lf 1777753) (lf 131956428636256) (lf 10000375941)) (node (lf 2214846491) (lf 1108016365720846502) (lf 137998104789004) (lf 2214846491)) (node (lf 167129056133136) (lf 2039929) (lf 138004682096672) (lf 167129056133136)) (node (lf 13758980237) (lf 3309929) (lf 101164196823048) (lf 13758980237))) (node (node (lf 253969) (lf 16711885013) (lf 8412724220483030745172) (lf 253969)) (node (lf 2617548835) (lf 1957999) (lf 1130512368053829652) (lf 2617548835)) (node (lf 12819292319) (lf 210014640521278) (lf 134701315325990) (lf 12819292319)) (node (lf 14966972619) (lf 3416479) (lf 6979584022) (lf 14966972619))) (node (node (lf 1187981) (lf 778327) (lf 1130480481410842632) (lf 1187981)) (node (lf 1324114369164197927) (lf 16175194289) (lf 138003205521430) (lf 1324114369164197927)) (node (lf 15369609413) (lf 3277089) (lf 138003608961118) (lf 15369609413)) (node (lf 1728595) (lf 123157516910646) (lf 1728595) (lf 1728595)))) (node (node (node (lf 1089541) (lf 48934106488855) (lf 125358016593996) (lf 1089541)) (node (lf 5972959253) (lf 1099004218327990436) (lf 1103492968507588616) (lf 5972959253)) (node (lf 129754184581260) (lf 2007269) (lf 138000118136864) (lf 129754184581260)) (node (lf 118760544960648) (lf 3391835) (lf 138003608305758) (lf 118760544960648))) (node (node (lf 13221666949) (lf 66526963769431) (lf 136355548954736) (lf 13221666949)) (node (lf 2080595991) (lf 66528037642343) (lf 1130512367516958732) (lf 2080595991)) (node (lf 1974449) (lf 136905708437720) (lf 1103500666968145956) (lf 1974449)) (node (lf 1695823) (lf 3285391) (lf 999900281473581064) (lf 1695823))) (node (node (lf 1695889) (lf 190221820510282) (lf 9150611997831264501844) (lf 1695889)) (node (lf 11476967587) (lf 909415) (lf 137998642249748) (lf 11476967587)) (node (lf 1556656) (lf 3318163) (lf 1130507971483648042) (lf 1556656)) (node (lf 16040845519) (lf 3441023) (lf 972874282441244694) (lf 16040845519))) (node (node (lf 1204243) (lf 123160269275294) (lf 137997836271624) (lf 1204243)) (node (lf 15436529831) (lf 811091) (lf 138004682096662) (lf 15436529831)) (node (lf 125908377182341) (lf 3227943) (lf 1130525565012131902) (lf 125908377182341)) (node (lf 14430150867) (lf 136353133035596) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 4630585349) (lf 122610110881991) (lf 123159530176596) (lf 4630585349)) (node (lf 10604470418) (lf 61029942616135) (lf 1103503963624030216) (lf 10604470418)) (node (lf 7449485359) (lf 974903) (lf 138001460477984) (lf 7449485359)) (node (lf 113263389532354) (lf 3318163) (lf 666607513789169672) (lf 113263389532354))) (node (node (lf 9664798852) (lf 6510288981) (lf 9150539935839179931724) (lf 9664798852)) (node (lf 6375596055) (lf 199018987405386) (lf 134700106694676) (lf 6375596055)) (node (lf 34638307581975) (lf 2056413) (lf 1130496976098770982) (lf 34638307581975)) (node (lf 6375989319) (lf 3252619) (lf 101165002047508) (lf 6375989319))) (node (node (lf 1140957193) (lf 1843421) (lf 8855446079352376918102) (lf 1140957193)) (node (lf 15235113123) (lf 16108085454) (lf 137999849668630) (lf 15235113123)) (node (lf 5033746499) (lf 3293449) (lf 1130534359763107882) (lf 5033746499)) (node (lf 1843405) (lf 1736788) (lf 972886377069330454) (lf 1843405))) (node (node (lf 1220629) (lf 15101321433) (lf 1103472077786349576) (lf 1220629)) (node (lf 11879669901) (lf 2007251) (lf 1130500273828397082) (lf 11879669901)) (node (lf 1468229558850871362) (lf 3244337) (lf 1103512763743715396) (lf 1468229558850871362)) (node (lf 1531272257522516036) (lf 126458065109076) (lf 1531272257522516036) (lf 1531272257522516036))))) (node (node (node (node (lf 1161964990027153412) (lf 9003002018649834406036) (lf 126459138850916) (lf 1161964990027153412)) (node (lf 2214780949) (lf 15369789635) (lf 1130500272620437512) (lf 2214780949)) (node (lf 15906250917) (lf 2056419) (lf 1130514567479771162) (lf 15906250917)) (node (lf 1630405) (lf 3293511) (lf 134703462809670) (lf 1630405))) (node (node (lf 10000343173) (lf 1108004270019068102) (lf 136353804124246) (lf 10000343173)) (node (lf 120956615032972) (lf 127008828350631) (lf 1130534357481406472) (lf 120956615032972)) (node (lf 7449468967) (lf 16577781975) (lf 138003205521440) (lf 7449468967)) (node (lf 42336231399437) (lf 3391845) (lf 891787497707847688) (lf 42336231399437))) (node (node (lf 1155205) (lf 15101272279) (lf 8412679184486756958292) (lf 1155205)) (node (lf 122058542669978) (lf 15906676941) (lf 1130500273425743892) (lf 122058542669978)) (node (lf 4228210715) (lf 7449862207) (lf 1130514568285077542) (lf 4228210715)) (node (lf 1827023) (lf 3473785) (lf 12348293142) (lf 1827023))) (node (node (lf 3288604689) (lf 6510338135) (lf 9150666047623862812768) (lf 3288604689)) (node (lf 125355399856260) (lf 202317723713640) (lf 138001997414422) (lf 125355399856260)) (node (lf 15369543875) (lf 3162383) (lf 1130525564072607792) (lf 15369543875)) (node (lf 1843345) (lf 1966192) (lf 118754235842592) (lf 1843345)))) (node (node (node (lf 1597587) (lf 48934106587207) (lf 136354877866086) (lf 1597587)) (node (lf 5972959255) (lf 1603338648727339044) (lf 1103489669972656136) (lf 5972959255)) (node (lf 129754184630436) (lf 1728691) (lf 1130534358689366042) (lf 129754184630436)) (node (lf 1777861) (lf 3473749) (lf 1130534361910591562) (lf 1777861))) (node (node (lf 11074117765) (lf 53332287348821) (lf 131956697071716) (lf 11074117765)) (node (lf 2214846487) (lf 1108012517094375590) (lf 1103472078054785036) (lf 2214846487)) (node (lf 1369155862660497424) (lf 206716307161192) (lf 1103478676735262756) (lf 1369155862660497424)) (node (lf 112713566560397) (lf 3391851) (lf 972852292208558088) (lf 112713566560397))) (node (node (lf 385055) (lf 16711950553) (lf 8486511196778003169364) (lf 385055)) (node (lf 2885984291) (lf 7584211047) (lf 1130514567077117972) (lf 2885984291)) (node (lf 12819284126) (lf 3187075) (lf 137999850209318) (lf 12819284126)) (node (lf 16040714443) (lf 3359103) (lf 972867685371379734) (lf 16040714443))) (node (node (lf 11879456905) (lf 123710025162911) (lf 1103463281693196296) (lf 11879456905)) (node (lf 127005875298467) (lf 132507124990128) (lf 138003608223766) (lf 127005875298467)) (node (lf 15369674949) (lf 3195173) (lf 16443179112) (lf 15369674949)) (node (lf 5839167571) (lf 125356540198966) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 872488965) (lf 52232641372183) (lf 131955086458956) (lf 872488965)) (node (lf 5972860937) (lf 9003074083391570215076) (lf 1130514566271811592) (lf 5972860937)) (node (lf 3288719403) (lf 2007253) (lf 134701985955872) (lf 3288719403)) (node (lf 1663051) (lf 3440987) (lf 1130534363252768862) (lf 1663051))) (node (node (lf 13221798021) (lf 6510288983) (lf 9150548930943806783542) (lf 13221798021)) (node (lf 4228112411) (lf 66528037642341) (lf 1130525561656688652) (lf 4228112411)) (node (lf 12282388643) (lf 1121531563521802424) (lf 1103503965503078436) (lf 12282388643)) (node (lf 5302214727) (lf 3408241) (lf 972852293282758664) (lf 5302214727))) (node (node (lf 1695903) (lf 190221015138330) (lf 8855473099850629562452) (lf 1695903)) (node (lf 12013838499) (lf 131957436235982) (lf 1130534358286712852) (lf 12013838499)) (node (lf 1507504) (lf 3482023) (lf 1130512369530224682) (lf 1507504)) (node (lf 1695949) (lf 3506559) (lf 118759604551702) (lf 1695949))) (node (node (lf 10403094675) (lf 122609909481630) (lf 1130488177992351752) (lf 10403094675)) (node (lf 1400875) (lf 2023669) (lf 137999044313114) (lf 1400875)) (node (lf 8412670172895966150788) (lf 3309863) (lf 1130534361105285182) (lf 8412670172895966150788)) (node (lf 14295916739) (lf 117661971955796) (lf 14295916739) (lf 14295916739)))) (node (node (node (lf 2483134469) (lf 135804250415303) (lf 131955623329876) (lf 2483134469)) (node (lf 10403094669) (lf 61029942616103) (lf 1130525561388253192) (lf 10403094669)) (node (lf 3154468903) (lf 7986667575) (lf 138001997414432) (lf 3154468903)) (node (lf 13826097355) (lf 3408225) (lf 828743704423596040) (lf 13826097355))) (node (node (lf 147335631970308) (lf 8120901717) (lf 8265105227498765598796) (lf 147335631970308)) (node (lf 6375858207) (lf 199018987405354) (lf 137998641578004) (lf 6375858207)) (node (lf 105015777091751) (lf 2007277) (lf 1130500274633703462) (lf 105015777091751)) (node (lf 7449731143) (lf 3375481) (lf 972858889278242836) (lf 7449731143))) (node (node (lf 2214731789) (lf 14832804045) (lf 9150593984532266614870) (lf 2214731789)) (node (lf 1351717) (lf 131957436235982) (lf 138000118136854) (lf 1351717)) (node (lf 13624713411) (lf 3178765) (lf 1130507971886301232) (lf 13624713411)) (node (lf 1974477) (lf 1753174) (lf 972888576092618774) (lf 1974477))) (node (node (lf 14295408787) (lf 123709958095064) (lf 1130493675550572552) (lf 14295408787)) (node (lf 15906250923) (lf 2056439) (lf 138001058578458) (lf 15906250923)) (node (lf 1468229559387742274) (lf 3260721) (lf 1130514570432561222) (lf 1468229559387742274)) (node (lf 1531272257522515988) (lf 136353669906516) (lf 1531272257522515988) (lf 1531272257522515988))))) (node (node (node (node (lf 1204357) (lf 9003002017000365523092) (lf 131956697071716) (lf 1204357)) (node (lf 1543675913) (lf 15369789603) (lf 138001058430984) (lf 1543675913)) (node (lf 15906250893) (lf 2056403) (lf 1130522264061280282) (lf 15906250893)) (node (lf 14564253893) (lf 3457357) (lf 1130534361642156102) (lf 14564253893))) (node (node (lf 11074084997) (lf 1108007568621101254) (lf 125359358771296) (lf 11074084997)) (node (lf 14765162636) (lf 131407143297191) (lf 137998104707084) (lf 14765162636)) (node (lf 7449600047) (lf 16577781943) (lf 138003608223776) (lf 7449600047)) (node (lf 182524098199620) (lf 3424613) (lf 972852292208476168) (lf 182524098199620))) (node (node (lf 13758472325) (lf 16711885015) (lf 8855401042256591503444) (lf 13758472325)) (node (lf 1297089471455674384) (lf 1941733) (lf 1130507970007253012) (lf 1297089471455674384)) (node (lf 1564735) (lf 210014640652382) (lf 1103500667102363686) (lf 1564735)) (node (lf 1958095) (lf 3187075) (lf 108856349032470) (lf 1958095))) (node (node (lf 9731940489) (lf 794719) (lf 9150666050922397696102) (lf 9731940489)) (node (lf 1324087980348203042) (lf 1657386792662138928) (lf 138002265882646) (lf 1324087980348203042)) (node (lf 125908377182403) (lf 3244303) (lf 134701986414640) (lf 125908377182403)) (node (lf 1974417) (lf 2031736) (lf 130854232637544) (lf 1974417)))) (node (node (node (lf 1597603) (lf 52232775721031) (lf 136355548954736) (lf 1597603)) (node (lf 5972877321) (lf 1099008066820260036) (lf 1103490769484300296) (lf 5972877321)) (node (lf 129754184630412) (lf 9224480056518695862450) (lf 137999715434528) (lf 129754184630412)) (node (lf 1613961) (lf 3424599) (lf 134704670769240) (lf 1613961))) (node (node (lf 13221601413) (lf 66526426882133) (lf 136354743648356) (lf 13221601413)) (node (lf 4228128799) (lf 62129454243941) (lf 1103478675124649996) (lf 4228128799)) (node (lf 1369155862660497424) (lf 206716307161176) (lf 1103489671851704356) (lf 1369155862660497424)) (node (lf 13758931085) (lf 3441003) (lf 74773770272776) (lf 13758931085))) (node (node (lf 647199) (lf 1117015867454570708) (lf 8855446078252865290324) (lf 647199)) (node (lf 2886000675) (lf 925807) (lf 1103500665894404116) (lf 2886000675)) (node (lf 12819308721) (lf 3195139) (lf 1130534359494672422) (lf 12819308721)) (node (lf 14966972615) (lf 3383707) (lf 972868784883023894) (lf 14966972615))) (node (node (lf 1187977) (lf 123160269340878) (lf 1130484879457419272) (lf 1187977)) (node (lf 12215181474) (lf 974947) (lf 16442523670) (lf 12215181474)) (node (lf 15369543813) (lf 3227941) (lf 138004682702958) (lf 15369543813)) (node (lf 696403) (lf 126456051843126) (lf 696403) (lf 696403)))) (node (node (node (lf 1409359877) (lf 103367511432038939215151126) (lf 136353133035596) (lf 1409359877)) (node (lf 5972959241) (lf 1099008066820014244) (lf 1103500665089097736) (lf 5972959241)) (node (lf 3288719399) (lf 991351) (lf 138000520839200) (lf 3288719399)) (node (lf 630859) (lf 3473755) (lf 134706147213416) (lf 630859))) (node (node (lf 1122313) (lf 8120901719) (lf 7896161338824648720460) (lf 1122313)) (node (lf 6375596059) (lf 1621361843598311524) (lf 134699570495500) (lf 6375596059)) (node (lf 12282388627) (lf 136905573990584) (lf 1130525563267301412) (lf 12282388627)) (node (lf 6375989323) (lf 3457393) (lf 972854491231731724) (lf 6375989323))) (node (node (lf 13825720464) (lf 15101305045) (lf 9150666041026793046100) (lf 13825720464)) (node (lf 15235063971) (lf 16108085478) (lf 137999044263958) (lf 15235063971)) (node (lf 1597507) (lf 3178761) (lf 1130525563669954602) (lf 1597507)) (node (lf 1843407) (lf 1490998) (lf 122058139484182) (lf 1843407))) (node (node (lf 12013707411) (lf 1843297) (lf 134699301470216) (lf 12013707411)) (node (lf 1400994) (lf 2056437) (lf 1130494776270176282) (lf 1400994)) (node (lf 1630279) (lf 3178801) (lf 1103500669115629636) (lf 1630279)) (node (lf 14295916691) (lf 123159530176596) (lf 14295916691) (lf 14295916691)))) (node (node (node (lf 4630618117) (lf 9076798002144061571270) (lf 136353669906516) (lf 4630618117)) (node (lf 14832279693) (lf 57731273252903) (lf 134699302060040) (lf 14832279693)) (node (lf 4228243499) (lf 16712130791) (lf 134703730999328) (lf 4228243499)) (node (lf 13691871426) (lf 3440993) (lf 7969660047360073564168) (lf 13691871426))) (node (node (lf 1207006482650996740) (lf 8120967257) (lf 9150548943038434689100) (lf 1207006482650996740)) (node (lf 12819095707) (lf 199018181902378) (lf 137998641659924) (lf 12819095707)) (node (lf 1107986675685277862) (lf 2007261) (lf 1130507971215212582) (lf 1107986675685277862)) (node (lf 7449862223) (lf 3408249) (lf 101165002129428) (lf 7449862223))) (node (node (lf 3288473613) (lf 1810645) (lf 9150611998930776129622) (lf 3288473613)) (node (lf 160531180961796) (lf 16040902862) (lf 138000520839190) (lf 160531180961796)) (node (lf 13624729795) (lf 3195149) (lf 1103489672657010736) (lf 13624729795)) (node (lf 1679505) (lf 1835104) (lf 118754235842582) (lf 1679505))) (node (node (lf 14295408773) (lf 827491) (lf 1130494775062216712) (lf 14295408773)) (node (lf 11476967565) (lf 2023651) (lf 1130507970409906202) (lf 11476967565)) (node (lf 15503843527) (lf 3309873) (lf 1103500669249847366) (lf 15503843527)) (node (lf 119311307530437) (lf 123159664394326) (lf 119311307530437) (lf 119311307530437))))))
set_option maxRecDepth 524288 in
private def p11461 : Prog := (q (q (ReplayFast.packedGroup 6 0x47425384f305be0b6c14c80e906ea0e6c1b480510b1b018c175c2eb09bd129e0df84db023a0d8c27686510006135c253851184a2139a253c0a900aa057c0d084e502ae0a840bd838307760d9c028806109b10d8e0df84db0a1e000c26b80c309c2048c26c8061015201541b180e90532144416f84df09e60a84272815f09ce06e40288365078e0d7425345118252054a287c0c9019e03dc26e43638186054c0df800309ae030c270837507360d8c253c4a7028a1372253c4d900c203ec25341bf811614440df858d0a1e016c30684ab01f60514289450f8276048c2c6860d0cb20dd41cd835b028a143c00c80388c1b051c0a9458d800613d225fc0550c6d06fe0df864c86e7045c02a82df05b60a6417080e901ae04ba0dfc08b0356149c2888055037e045c09286410a2d06fe05480550a32053c28b8063037e14ac16f82db05320b84097837b07760dcc074861d0cad06fe28b81bf0c1d06ae061851a800706ac001851100aa197425f81b7037e06ec2c682df05b60a9c2be81dd033912fe2fd80030c1a000c05f80a90c9e18fc045851b097e047c00a805106ca0f1c1ae803c8c9f00dc030862500b6193c28b455d823e04542ae44bf8956027425f464f80aa018425583850c9e148232ec0030182190a32dc2a705bd144604585108c9f0ae4320461f81161482306c08b0a25000e06084ed0ca202fc27081ab09b617ec26e811f09b20184054805106ce0eec1c18365078e0d5c001834509e512f614c80f08007015416f82a70532000c27241ab818202fc05484bd0356136427084ed00c2048c328805106ce0eec1b985f901ce187c26e41ab806e18340d580610c4a145a0d5c4bd018202a402a864f0246022c293865906ea0e6c0d546598bf2039c32bc61f0a251836060860d0c87022c293460d8c9e022c32140eb8c1a03aa321c0550c85193e05f864c8a1f144c07c850e897b193c06084ed0ca202fc270812309b20184054805106ca0f1c1ae84bd094f129c32ac015007912f626c809d012212f2329c0fb094d19460db81bb09ce057c272464f817e04ec326c08b0a35192e072864981a6043a31fc0870c7d181606886048a4b149424c464783de07ea322c09b00ea029a016c33b006200b405341ab86d20d8c02881b7037606ac2904643868a190631b852a8c63026c03a8631097a18fe04884d88c7b00940e445258a4a136404b84728a4b023c0468478893313ac292808b093118ee0ad81788c73071c31bc2eb05b518d60c0822887970c5c196439387960e4a1e0c3c307810e2e1e5838a8c6702fc0a646318116021c25f447589f20ae4282427184e211d229dc115022e14ea037c02500dd18b603a86028c53148405684e6816702cc26b80ab09b1181e28980ad09b90d360948543069912460e081a0869b181c2b4834d0c5a18a40dc81bd092118a61a686290c0d18b631481b9037a18b4317c08b09cd18b60af862b81161392314c0650c1d189e04584dc8c0f0d342b4811b0a861894303852102be14740de82cf0259181e0dc860e835706740d581a3007f005401f454d87760dca2a2c4dd0986021c24045438a8601be037803a8a87008c3034491892a057c248434d8ade136c2b485430236144403280ad00a20d941a68377025e0b8c2a64543837206f42a2815f0a8512ce02a814c8357057c0ce81ab09651896032806308f102ce05680b309e90d7e1e4835e8c4713dc28282a102be140a306c60d06e51806028803f06ca0f1c1ae4385838218021a9c37106ea0d341a98357070a000a1a8c05106ca0d9c1a6835106ae0e0c001c003007118861dd83828c3f032407b461d819e03a230dc09b0c33002c07b46178a06057c282412d825a014230ac03d02560d7c1e483788c27009401d46118382015a2b7c56f01a218140aa460d87760d9a096c369025a0dfe1a9837e816f02cc05b84ec8007000c0bd4605827a03ba2b7c3390c1915a619c86050ad215bc306c10d0bf7036407b45698bf615a2304c1390c1915a6304856f0ad118262a786090c1e019429546098c1206cc2c6805701861652307c1170bed1816302852a8c1b04ac06b80e68c170f1c1b846058c1600b4304860500761292305c56f0c0f0ce43034609867204c40358607821e044c06980f687030f1c1c04605811613ca033c0670075180e05f809a8adf053c2b74601835606722ffc02300750f461e883ad87960eb22fec37500a20d4c1b445fb8a5602b427945f9819e039a2fbc12b00a20ddc1e383648b1b06ec0db858702be16321e7c0d101dd0ede06880f086ab0d541db42f786760c1c17b816d04050d260c28224866b0c5c1a44333862a05a412e820286470c44125833282830c8c188814106690e4618b832e81ab035400841fd83de07f2123c3210622091c199438987120f3c1c8431d86220cca10bc31d046a020c10b439f84f20f041e1839e8beb0c4c1478341040517ce0f681fa839301b401d415f8392057c0d040d786e20f1c1bb40d581aa035c187433786660c7c1908182844f0c4419b4221844e0c041104271892a094424e419b82ba066a137c27100aa09ba0cdc1a90382066a2f8c261068517be196828d0bdb0efc1d2c3cb074917ae0eb81e500ad0d261968349077a0f361e783cc888f111c227822f08b5111e1198239088d07de0fa81f7002117a613281f104a5) (q (ReplayFast.packedGroup 6 0x4fc055805102be00dc01f84f70a0613ec08b80e70ad206f430740ab827e00dc05580b9800602de0a6813d007e13f2055c03706120bf405580b7028a031431940b780c200fc27a40ab827e014401f84fb0a0a13dc30781b3036e04742844051824200de01f803709c213fc001809b00ea021c2634037806e000c05e80ab0bf602dc16a80b902be00fc001805101d6140a028c00301d600fc00184fb09ae143403181bd00a20d9c1dd8383038206840ab81790416085413a8508815702e405e815f007e000c0558503013601d40d540ab806e02f400180ab01d7026c0068490815702ac0738195007e143427d84f70c4606f4031812681cf057c01f8003039a047c0d0800d02ba026c28084fb0a0613dc27c801b00c600e41ab83c706e20dd430e40bd817a03ac2fd80b50006026c03a84a7017a03ac2fd80b50006026c03a85fb01cd03ae05c8037017a0d8c0758003013601d425380bd06c600dc07581990006026c03a81450bee137c04384c481d700fc28684fb0a0a13dc0dc80f100c600fc26b813b01d60b34096413f800618c2073c0e7027e0ae4255413f810e130a073c37709e502f601f8003038e04fc05e865b0a06026c02b807501cd02f609f81c7006e000c05e809b00ea05da0d5c4e5010e132a0bbc00300ae039e19d8176817b02ac01f80030a0613dc05e82750436135c0478506817b00fc00181bf09f2033c27d8063017a142426d80e703c104fe0e38003067604fc04d807500ae05de03580a6817302e405784d8828b01840318516827f071c01b803f09f6141408c82df05320944078c0af09e902de2ae850f0aa100de01f80030c7200dc27f83510136003405b82b9092215c205bc365006f04fc31c8037000601a401f80030a06143405b80f0827f00dc001814504ea09cc0bb82fd060e04fa0a2c639006e000c034803f0a1a03c61a2850880d30cec03440b5807e156a01bc003006e17ec05a8145035502d631c85fb016a000c04d800b01e20c1417e8177055102d601f80030a1a12f423a4037807e07140018037035602d404d800b01ee05160a282b9097a070c2be40b58386140a01bc003097a02f431c8363000602d404d800b00ea03dc01b40b5836600fc28684f708ea03ec07b84a90192016c05a4037806e12d415c84a6896b13cc255c08709a900de01b8544894f139c04384cc86ef0ae426e4375853e142a034c09b00ea015c03480a686d30e041ab4365807e000c27f861b0aa502f605c80bd09d90d760d981be825f053409c85f906e20f1c1bb812f05c20a860e382da8357071c0e18586828b070c2aa413f848a0892075c0eb00a1049e0288365078e0d5c01c8001094d04960e280568243000c18482fd029a03160a7813e807f00fc062811d800609cc01b827b0a49039e14c84a6818b071401f40b7839e12aa055c119024614f201fc1ab028a04940af85830156031401f8573016e16540738121037a033c05ac2a1094d00fe06280b5007d031602d80c4807f1654090815f0b0606f40288365078e0d741c281c1007e12d2055c1ab028a1654092815f0b0606f42ab8127015615cc05a811c824f0164092c145024a01842934125835605142ca858b0372049c2b980ab09e1039e2a4856b0add02ae00185fb0a9203dc0a68125019204e4073837507360da402880ab0a4d049e0d581450b2a049c278c2b90aad049e0a281ab0b2a06e405a812700a213c42b2851105c6164a288c127025913c61b283c706ba051407d8655096905160a280030382067425fc1df00ad00fe306803e897b0704255c07100ad0d462b4857480b3000c02c861085ab0734255425180c606d41a841e185aa0b8409640d7825e035c2fc411d8bf603dc2a480d30246047429b41bf867203dc02b80d3037d06ae0d581c700060b6c0a281e103390516128861f028912ae0ce82db03c3078402b41bf80d6044a08fc0f7001e07340d0411d80a200640df40c5870a12d2001c00300c2016c25583850a4204742fd8513097e0ae42954003823a000c02a80c5023e140c0af865b0bf9051628884ec823f047c25e80c3028a14fc28d44bd823a17ec278411f823e06ae32184ec823f094408f815f0c5e148208fc0c50c561472062c003023a17ec05484bf0b1a031428684f90c2e048402840c5823e163425f811d0bf602a40d58051018a030c2a981210ae9031608e85fb000603142b481210c4e144a0d5c11f097a030c29f81aa897b153c00180c5029e1464045858d023a01542768251097a139a30bc58d097e047402a85fd097b12f40d0460d8346067208fc11d0bf6047c278c4f10a25047e25f811f028a17f608e85fb0006156e23a850c823f163425f811d0bf602a402a81a1023e156c09385fc823f163408e80a9023e17f602884bd86ce0eec1c18157001e12f40bd458d897e04742fd8003037a14342ad8569028a15d225fc4bf0a9d15ae0a7856a8a9f04742b781528a7f022c270450f8aba04642a944f1823a17ec31344db836e06ec30b436386c60494093853e86c7153c091857485d701440dfc365078e0d5c01c411d86c606fc05484db09da143c328811d09ba0bac279812509e2129c031805b0ca6137a278c29d09e10bae0df836309da015426d86510a1e02a416f82db05321634253811705d5129e2fe80e8823b06fc1b184ed0ca2136c28780a900aa) (ReplayFast.packedGroup 6 0xa5c15d4123845a069c09185f283db08bc0f6448b836a18ea15ec16d058e0dd207ac2bd01ba03d408642ed858604cc17641ed872207b41df439b858e0e6c06441cf82da0dd202fc049039d007602f801c89030b1c2404487849209f2142c5c30b62021c2ea40f781ee044202ac05505b5059e142816701d5121619382ac89030a1c07080f881a7034c07b4387814e028c03a8350833b01540ce804e87070e0c2d583870b390f0e32280a285cb0f0c30c82e48023028c053800b00ea18b4019804f02ba004223fc19f050a0574064447d826e17042cf808b0b7906860998112826f026c2d380910b91026e04280870b59002e007800b0136180c02a81a1009d04d6193830f026a04dc00840798066020203bc07700f20c3a18cc3170631073e13081ce87570eac1a3443584b60d0a15fc0f5032a0afa18dc197087d0a561d2829486330c6418d843488ab0c7c22a447983de07c4224447584be03c21e0c23308890cbe1338317065d0af613f82bc85e7075425f426585e60aea015c0a1014600ac040413f827e17a20e5c1cb0339085e0f88265042d05be0b780d6873f0a0c0c083c0871b0b041cc412382460e32197c39f065d0ee611f8237084109a60cb8268836312440d843a983e6097c1d44127832e049a134c265077217a2097c269046604bc1a3447383e60ea20ffc30103fe0c72237c26b068d0eee16283ba86f30b3c1bc83ca84ab026412a439582ba067a09fc13f072911ae135826708b91166135845888c70b041ba436586ca0a2a1c4c1630711117e0e0819c885308e4214432186420c7222ac24d06391146117823908b10f5614082d305750f4e1b780ea87a30b2c17643c988c608b422f43c784ba06a40e080bd03ea06821e1c05507850b961a8809b0149036e16782e4801b0034004808081a7036c06980f8878703dc00781a087570eac1e943c1864a0aa21ddc16b06e90ee61c98278876b0b3c169845487670b3c169843086e307bc1b8438983de09c41c481fa876307e416a43af80120392071c0e301910eae1e083ca8083017c30a401d803a0102093c2cf024d0db612b836c8753090c05e40078016001c072435385d20d4c198417d82b205f21d3c1d304e7030c13943a3864e0a0c15443a1846208d411b8450819f0bec17a8228800b033c002439d81d60e6e18580ba86f30d4c172411982320de21ccc28301f10d1e18b8346872f04cc0aa438f83e608921c3c0850b450e0e1c1808b012216ea1c1c5bf010e17121a5c34b025f04bc1ea433385060ab2179c125072d05de0bb819285e3092c199428b84fe0a2a093c267024e0bcc17882bb07a20d1a1bbc2d70ad1049e133812706e10dd614180ea827709fc09d82ba86e3099c129410f85920124087436f82ca05bc0084059800e01621b6c24901790dae192804c8293052419a436984fe0a3210dc1b504350d9e13f85ee86cb17b4196436385ce0d4e1aa83c486a300c404042ef837a0a6c0bd4127824e0f541cb8125059e0aec1778346869f09841a2c049014d0cde1f283e7056a0f8201fc03f02a90c2612b80bc82770a2c09d83ae83db07b41c581fa85bb0c4c1a142d5865208a215cc16d01890a5e1d68295876a0b9213cc39d04f10a4e0b685f485230a1c1428010851f04cc0a9427183de0952128c03101c9086e0ad817b04130da401c420786260392102c01b0407018c01c41e184b6029a0e7c2c90361014e02982da839b097c1a14183839e060a0e4c105068500fe061803e837f090c0f98332837305640bc41b383a60b720d5c31106850666013803a82ef070c0c1412f825e09e20abc11700be007430a414586220cda09fc3c3071d04ee1e183a682730eec1b7412f87460e82093c3a3073104961dc83b082470ee41c3412187720ea208fc39b075504761d9836a800b0f24002411987920db2002c34f000903ee18f832281f30c4c14840f1862a0812075c313051d039e189829681af0c4c14940c986260a52062c315041102f618a820281770c5410340b9863e0c72001c003093902de0018494816b000c24240b3800611fa058c00308f902ae001847880e3000c239406d800611ba034c0030941019e08c80650255014602f801d0079013e0a98051009d01660068174809f013c2fd805880bb000c24340598006125424082b90c721292027c04f00060144245404f809e0146036833b007617fc01280a6809f000c23f849508f2048c0578639094a06e415c848101f203ec23e846b00ba00740cb8600809b060411240238046019a025c027039100fe0388124806f09c4001c00300b2012c01b80b30162072c0344037807e15bc01b404b806e00fc001814d027a05540258037007e000c2fd8069017602c40e98568809700dc05c803f800602ac01f809b001a06840e580b0807f014402c804b009a00dc01f800309ee13ec02780b509f1013e028803f09f613dc055815f0a06065402c804f0096013401b80b70ad2188c1a9861c816f0164025804d006e000c0e6814d05b604e417080d68157000c055809b001603dc01b80b70ad202ee02c8607057218a205bc0b103a60472058c0590162022c05d85268163136405884ec8157014402c804b009a00dc01f800309ee13ec05580b581ee05340648608815700fc02c804b009a00dc00180b5025e13e202cc13f000602ac01b8059016e))) (q (q (ReplayFast.packedGroup 6 0xad4182801101d505de01f833480eb05dc21d4025814e028c03a80248137023404785ae812711f40f881a10136024c2d041a183e20df42cd4197846208d41fb40e387d6020c1ff4069823a01a2064c0c901c60db2033c16d00ce03aa070c24b02810326163828701c20322071c30b01c607da057c28b015e069a088c22f0221011602281fa80bf00fc0cb81a10092017c008834680bf06840cb805f078e064403483468343065c1a7804904c2028c03a82c9001a01e40d84197832e034a007c00f075d065e06e831706cd05fe13581ac81f30a4c19140db84de076c22f804f03ae073a050c25b0141035e051862d014d034e01f80d307960f141aa80db07c9034e06983cb01ae0f1207ac14302a9035e161813307a203d2069c03f00ee0f2c1e283550826034c06d842d03420d2c011845f032e02da069c07701a6109c10e832e81a701dc0f18379085901de0bf807702da035a033c30b00ce0a3203bc03f03ce034c09480f900ee079c06980f9025200fc19883c506aa0ba419883c506aa0efc1c981fd03b210aa03bc317042201dc168832c83fb0ed4173841c81a70b1c069810c83f7097c03f80a683eb013c0a7805c83d711fc02741e7871a052a06bc25f01ae019c1cd41d980a60dc207cc2c7062610d418280f8839f030c13a40c18182015a0e3c0d90b9d05de0bb8440830f0f242294177845a10fa0b7c2a706ed059e181830d0c6902b60568070829b0864156413b8bca16d404585de8247099c091413587d2020c1fa412384d6116a052c1fd0c8e01ec052403384fe0d940198368822310e4119843681cf095c15c407d82c604ea033c07f00fa0a42019c0dd02c200ca008c33b0021011e03280668067044415f805e801300240238033036102060198174807f04d40b3832b004e053407382c7007e0eec1ba8161057a0f6c1ee83df07b2065c091403f807e050c040403f849200fa052c1610149020612d815502ee0e640b7810703c2028c03a808082ef040c1c3417187be08e41ed4165846e108a0a6c13505b9052e0ec82df05d904f61338458826b009c19580c681df076416f40e7890203bc073412588a2079a073c325061d00c60b8803080ab01540a640c782860e5a018c25f058a0a94073807d006101de11e823f089d014e0cb8414804f052c029802700ee031c132816d04920db40fa817701db079430940c78296009c16381cf029501de12b82b90295009e05d816702960b1c0a58283064e0d8c013822b055606040924027864e071c0a58375006a0c4c0b2828300ee009c0b083bb018e12640cf8187009e04f419940c7826a07ac1c883bf071607ec1ed407782960dd40e38327004e0a0c05d831301da0dbc159822b00ba01dc06342b3864e071c0a58375017603b41b7802702960dd4159818d09310ace0a58283064e0c4c03b838281db0a0c07641c7829605fe14180f881db03b40bf41c3868203aa029c0bb00a6059e1f282b307c5014e0a582830176059c16383bb057607a402983a282cf070c0e383a28063059c18980eb06160c1417f8030845f08e4117843c804f06240138332851f08dc11e844482970b7405dc28f029602ea184c1f304860daa05dc1d90175079e1e0844a8177079c02b4031806202ea155c23d046e10620bfc327055612140bf82da8603052c02b42dd86560cda120c241061100fe0a1803e84ab012413080a2807f00fc16940a584c2012402f80a5032a0952088c2c90092044209dc19702750b3602482dc854b0b140b8825d0739031612f80c485270bfc180824b05250a8e13383a083f3065c1c440d18492095c0624027876e063c0688027054607e2013c2a5079e009c16683b6854b0edc0c780d1054a07e2166c0d107460392140c281059a094a1d3c44708ca11841168456874309ac210437d811a16621b1c48107a50c260f9830883430b0c0d040d580c6086a04dc089013500c601880d486970b0c08c42f185e20c04191431f84ce0d2a0a8c31f06660f3c1cc403f807e05421a3c2c902310cb61b1832c85a7096c13e42a7859e0b4c233429583c6093a145c2cf052a0a2a0e9c3a703a60a9a104c209091505be141816e861f060419942dd8592044a142c3a1050a08f411f8442842310a41084285874211741d0823b0891031e14280c70b7602542d140c7811e02242ce40af82c2065402f4029805200ea033c067015e031a10ec23d047e112a10cc21d04320c3a0f8c08f012a025c2dc41ad83e2094a017c02f06260c540ae81ac802f005c03c84c0839b08bc200404d89c615fc26481cd00990aee0c280ea857305b4239426584ae092415c4253832e099412942b5859217c2158c01500810a9e0f182da82e70b1c16e40e3858e05cc071404d809a024c29442138196045c07441ad835a05d2108c23f089901360268311062a0fd411e8402809b08ac026823d06220f9a026c31305ea0c4418a82fb07f20ff4158804d07f5073610982110b01046618a81cc81f30b1c07c411580c6045406680190256046406f425181a2094214bc267068d039e16280e6851b097c05d411d823a102420782af0819047608e84070566101208ec2b1056a102a063c0c7023a0df2112c257090d05ee0ad81b502f507e601380e5058e03aa06cc0d901dd00960128080824b07e41124121854e064a07ac27f0242049407a828c834f) (ReplayFast.packedGroup 6 0x47c020819306260c5401e8299024206041f282e30a7215ec144828f056d005e00280410a66003400a857705120c4c18881a6802b010400a819b0b12010400a84970122158c0028533003206142bf80d5053200f200ac1850122008401780150036018428a4015800a011c0068185008201ac1898315002a01640178021002e006400e8035009a071403280a103d100d618a8078802f061418a8531002e00761898311006a035200dc005001a024418983110ac214b400c8035043500560178021000a00340c2809106260c4418a81a303b607540d782f3003602a400a85610a5a0064104821b04160e9c1578092802b006c00e8531095a06d400a82eb01aa082408d8299041e14e40d98534803b0064101835906be007425880d505320a6c16c84b8805f0084023802f012e147a023c00500b5008619f8313062a0084249815d005e06a404080a68043020c048848300820614010833f00a201ac0f4805704ee11dc13e804701861222028c185091e001423d809109060034189831108d201441b08621006a05ea041c185091e056c0208021000a11ec0488483001a068c0d78469003a0d8431082ef02f6128c14c82d880e711ec144848c80830a840c5800d06260be417a83110552047201ec03d001b0014048800d031606340078579093e159c2c2820306ae0e04039820b02fa06e414c81bb037a01042c84073801a127c002818d001e02442b3820306ae0e04188831500e609ec1274073831616140c6857902b216440dd8179042a13ba02dc091067a044a010c48f092e0bd418882fb038207140ea84930936087c068820f0635006e048806300b612ba007c09b091a008423d4005801e0234002801b01220c4c17c82f506220474156860502a500f61898082806b0a6408e401b80360244189818b092e158c2bb8063040a0d6c1bf8035099e09442a38117025500d604384e88037006c01a846d011211c200dc313062a04bc04a808f09750016002818b093e163c04784ee800b0cfc19e849f0af2161400d8159000a05ac04384ee800b02442b3806306260c54128854b06a2080c0398359000a0d7c2ac803d01fe12da020c1b30b2d00d61898315025d003e01a809106260c5419e800f040e05d40d78040811b02342b6409b803600642974093824a061a048c133011a14a4277833f067a022c042849f0c7a05aa046c31106260cda041c311023900a611d8267005101d6088807480f702ec073406f858e03ac0f54065838a0302021c04903c100a60528278804b0934000401f8c960b32009c3090052004c063824303e611d416b8029075205b400f81bf00260c541008025028604742f382a70392034a020c64902250096012802984860002012c01301e9007e1218013037e0cec2398395009e0c8425982fd03e60bdc1b5838f05be06241768068802707cc12183a906520d22006c13b0136004a003c023004900060a4820b028200041188007032e04d40ed82d303c6115413183e507f600a400680ed0306007c106828107e100a60f080230125001e12f800701e207fc062400780de03ec1f18149000208d400383de803f171c04b85a4800f001c00080f903c60f9400982af07c1004e2d480970b95001e0a4800101f603e411a820b0282020c047808d01c60fb41f781e303ca03241f28613055e16ba000c00101f2000405c814902820f5c1f1808301e60c7417f85df000e173c2de829f053a00342ed85e103a20512003c5df0b9201ec09b8091004602fc0e180a6800304fc1ec815f044e0504003814f0ba600042e680130046169c04f8101022a1742000c141044e057c0a785c90ba6019400083cf0332173c2d3809f022e04240a540018ba6010c2db80130b9a0f3c2e78117008204ac000801f002a0dec2ec854d01d202fc2ef40138b6e174c06e8157038e042a003c3e102a604c40a8815f0292001c01180290c2616dc06285d903c2058c0d280d90835001e0af84eb02a6001c2e68131002617242d38061013e041c07e85b70ba200f406683610272037a04fc09302be13ac09f811903560034040809f0bb216dc0d2819f0bb9001e098800703320414049811906a1004e009803b0b4e006400a85cd020616da0afc149010605460a083d682970ac42db413f862204fc15a414986420f7209fc2fd063904be003835081a300fc1dc832b03c600aa064c0d10492063c04940bf8b4e173c0c4829f0bb5014e0b680c8805700ac219402d8676002c08183c3017e00b407280530339039e0a58397058e118c0a1818502a100fe01f8378814b0e2c1c980a481b304fc10b40678582019a057c0d9079e0432029c0eb02e500ce16780ae805700cc20e805300560b2c1d9812f02c207b41cf8422805700fc1e583bd079a0efc1c98033083a0eac0a4829708de098c208842b0846039c0ca815f04e20ec412d8099005504be02982c706ea0eca073c053058e0c4c0bb8147009e10d2019c05f085a097c01982b9084500ce019842b025e0af41d9403380660594073842d0482058418b803f06c9039e0738165006700cc029c05f085900ce1c883bf075a00cc02983d5057a10c2019c03f07960efc1d683a5062e0044019842c814b07bc05241a7807e102209ec46b00be04f20b5c4d309a20d0a057c27f015d03ae18282c702d603aa0d0c0ad0155004616383130092)) (q (ReplayFast.packedGroup 5 0x52003c247000b001c002802a800f003400e82e1000e0024007801900160cdc03e400d8006005c1ef800d00520062007c01d05c2001c004800b04fe004c0bf801e800f0014163802b000e0f7c001800e800f049c00e80110012049c00e82e1066e00ca002c2ed01de01ec004827f02660b0c05d81e305da077416580070006054c0a381d3003606041928167044208a418580af0009006e01083190046094c00d8075063d0026004842e8047002423c4021801211aa00fc0090849007600484168037002422040198012107a005c2cf0055002600c800b00ce002200cc05f07c1002e005827702e20cba005c3df03c6002601f83e4800f0d2c001c0030672001c089802300060ce4003810d0bf602d405880b3022e032c0d081530c4a0d342fb837306b9001e00180070092008c00c80ab00120274036808500e100261c28036800f0cec19c80f70016028a001c0030096150a001c05d0006013c003833b020600b4051400788be0cec006804905ca043a001c33b000e035c0a786050342012407f80b50a760d3431281d300060024170845f025a06dc05b4009860e0b6c02a81d105aa0a8a003c0070022096c0b9807b058e0094004839900ee05bc0374009800e014c12d8173070e008c0818008800f001c01180ed03c1001e003802502a605540f281d70602050a004c153004a02ac05680b5069a074c1698225048a0a541504007804a04cc00382fd060a01a4004818b05420aa200cc1cb03e9002616985eb04da036a003c13104b6002408380a3000e0194169400784b6002408380a301320414012800704560924069842f07fa07e41f94017859209640044005800a053200ac0050569003e0028434801b0bc40ed825d068a00c40df813d04de00340a185d700fe077c01d85b30116178a006c25d02d2003c00680bc801f06441158011059203840ee81db037e0124022800f08d6048c01383530252007a007c26f00060d1a006c307068d00260028342800f001412d82c900860ad402482550012002c07280f6800b0c54002833f000d001600281e3001a0714048827302a500360028311062a003c00a800505f60bd4111800d09d2022c2914015800a0bd417d8015092e088c0064015800a0c4418a800f852a062c067400d86220c540f18284800b00140068041002a064c007849700e6005a007c041001a00540c980050122003c2b1852d0abe0a2400bc31306220c5408e840907f206040e6400f8082003400a8193000a003c1898311062a018c01c83570c16005c00c811d0532060414281db01a610241fe83f302c614bc10985408033005c0028015001e018c006803906b6) (ReplayFast.packedGroup 0 0x307b20014003802507be00041158268800f001c1ee40038006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11461 : (runProg 5 (evenMask 217) (s11461,get4 s11461 0) p11461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h64 h75 h76 h80 h84 h87 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R (R (R (R Z4125 u20 20) u26 26) u84 84) u90 90)
  have u67 := (R (R (R (R Z4126 u20 20) u26 26) u84 84) u90 90)
  have u5 := (R (R (R (R Z4127 u20 20) u26 26) u84 84) u90 90)
  have u69 := (R (R (R (R Z4128 u20 20) u26 26) u84 84) u90 90)
  have u12 := (R (R (R (R (R Z4752 u20 20) u26 26) u76 76) u84 84) u90 90)
  have u29 := (R (R (R (R (R Z5074 u20 20) u26 26) u84 84) u90 90) u93 93)
  have u45 := (R (R (R (R (R Z5080 u20 20) u26 26) u84 84) u90 90) u109 109)
  have u53 := (R (R (R (R (R Z5084 u20 20) u26 26) u84 84) u90 90) u117 117)
  have u63 := (R (R (R (R (R Z5087 u20 20) u26 26) u84 84) u90 90) u127 127)
  have u32 := (R u62 (R u30 (R u29 Z1504 29) 30) 62)
  have u22 := (R u62 (R u30 (R u29 Z1509 29) 30) 62)
  have u14 := (R u62 (R u30 (R u29 Z1510 29) 30) 62)
  have u78 := (R (R (R (R (R Z4905 u14 14) u20 20) u26 26) u84 84) u90 90)
  have u86 := (R (R (R (R (R Z5057 u20 20) u22 22) u26 26) u84 84) u90 90)
  have u96 := (R (R (R (R (R Z5075 u20 20) u26 26) u32 32) u84 84) u90 90)
  have good : Claims4 f s11461 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z2180,(R (R Z5159 u20 20) u84 84),(R u1 Z6 1)⟩,⟨(R (R Z490 u76 76) u90 90),(R u57 (R u53 Z2518 53) 57),Z5984,(R (R Z490 u76 76) u90 90)⟩,⟨(R u86 Z1112 86),(R u121 Z2956 121),Z6264,(R u86 Z1112 86)⟩,⟨(R u100 Z1799 100),Z3642,Z6642,(R u100 Z1799 100)⟩⟩,⟨⟨(R u1 Z45 1),(R Z2237 u75 75),(R (R Z5383 u26 26) u90 90),(R u1 Z45 1)⟩,⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z2632,(R Z6024 u116 116),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u7 Z1145 7),(R u121 Z3047 121),(R Z6328 u80 80),(R u7 Z1145 7)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z3762,(R (R Z6749 u75 75) u80 80),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z2269,Z5736,(R (R Z270 u5 5) u22 22)⟩,⟨(R u71 Z746 71),(R u126 Z2809 126),Z6114,(R u71 Z746 71)⟩,⟨(R u96 Z1427 96),(R u126 Z3207 126),Z6418,(R u96 Z1427 96)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z3860,(R Z7078 u80 80),(R u104 (R u71 Z2007 71) 104)⟩⟩,⟨⟨(R u7 Z339 7),(R u126 (R u78 Z2394 78) 126),Z5814,(R u7 Z339 7)⟩,⟨(R u86 Z897 86),Z2878,(R Z6200 u75 75),(R u86 Z897 86)⟩,⟨Z1712,Z3375,Z6506,Z1712⟩,⟨(R u104 Z2072 104),(R (R (R (R Z5082 u20 20) u26 26) u84 84) u90 90),(R Z7289 u75 75),(R u104 Z2072 104)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2188,(R (R Z5181 u20 20) u84 84),(R u65 Z23 65)⟩,⟨(R u12 Z550 12),Z2576,Z5994,(R u12 Z550 12)⟩,⟨(R u86 Z1121 86),(R u121 Z2960 121),Z6284,(R u86 Z1121 86)⟩,⟨(R u100 Z1848 100),Z3707,Z6658,(R u100 Z1848 100)⟩⟩,⟨⟨(R u65 Z65 65),(R Z2241 u75 75),(R (R Z5398 u26 26) u90 90),(R u65 Z65 65)⟩,⟨Z705,(R Z2660 u116 116),Z6040,Z705⟩,⟨Z1182,(R u121 Z3060 121),(R (R Z6342 u80 80) u116 116),Z1182⟩,⟨(R u104 Z1951 104),Z3780,(R (R Z6762 u75 75) u116 116),(R u104 Z1951 104)⟩⟩,⟨⟨(R u86 (R u78 Z293 78) 86),(R u100 Z2279 100),Z5759,(R u86 (R u78 Z293 78) 86)⟩,⟨Z811,(R u126 (R u86 Z2818 86) 126),Z6142,Z811⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6440,(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u71 Z2016 71),Z3868,(R (R Z7198 u75 75) u80 80),(R u71 Z2016 71)⟩⟩,⟨⟨(R u71 Z363 71),(R u63 Z2407 63),Z5954,(R u71 Z363 71)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z6218 u75 75),(R (R Z940 u3 3) u20 20)⟩,⟨(R u100 Z1749 100),Z3388,Z6532,(R u100 Z1749 100)⟩,⟨(R u104 Z2080 104),(R (R Z5092 u20 20) u84 84),(R u104 Z2080 104),(R u104 Z2080 104)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z2196,(R (R Z5324 u26 26) u90 90),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u12 Z557 12),(R Z2608 u116 116),Z6004,(R u12 Z557 12)⟩,⟨(R (R u86 Z1127 86) u94 94),(R u126 (R u121 Z2992 121) 126),(R Z6300 u80 80),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z3733,(R Z6702 u116 116),(R u104 (R u100 Z1862 100) 104)⟩⟩,⟨⟨(R u65 Z69 65),(R u12 Z2246 12),(R (R Z5409 u26 26) u90 90),(R u65 Z69 65)⟩,⟨(R u7 Z714 7),Z2668,Z6074,(R u7 Z714 7)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R (R Z3097 u28 28) u58 58) u64 64),Z6374,(R u96 (R u86 Z1222 86) 96)⟩,⟨Z1975,Z3806,(R Z6844 u28 28),Z1975⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u45 Z2310 45),Z5772,(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u65 Z840 65),(R u63 Z2830 63),(R Z6162 u116 116),(R u65 Z840 65)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z3322,Z6452,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R u71 Z2022 71),Z3882,(R Z7234 u75 75),(R u71 Z2022 71)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z2450 u109 109) u127 127),(R Z5962 u75 75),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R u57 Z2940 57),(R (R Z6228 u75 75) u116 116),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1755,Z3498,Z6580,Z1755⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R Z5138 u20 20) u84 84),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2217,(R (R Z5373 u26 26) u90 90),(R u1 Z38 1)⟩,⟨Z599,Z2613,Z6016,Z599⟩,⟨(R u7 Z1137 7),(R u63 (R u57 Z3030 57) 63),(R (R Z6312 u28 28) u80 80),(R u7 Z1137 7)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z3739,(R Z6731 u75 75),(R u53 (R u45 Z1885 45) 53)⟩⟩,⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z2254,Z5710,(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R u7 Z722 7),(R u53 Z2735 53),Z6098,(R u7 Z722 7)⟩,⟨Z1341,(R u126 Z3197 126),Z6398,Z1341⟩,⟨(R u7 Z1993 7),Z3830,(R (R Z7038 u75 75) u80 80),(R u7 Z1993 7)⟩⟩,⟨⟨Z334,(R u126 Z2388 126),Z5796,Z334⟩,⟨(R u65 Z849 65),(R (R Z2874 u87 87) u117 117),(R (R Z6176 u75 75) u80 80),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z3352,(R Z6486 u116 116),(R u1 Z1663 1)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R (R (R Z5077 u20 20) u26 26) u84 84) u90 90),(R Z7268 u75 75),(R u104 (R u100 Z2062 100) 104)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5972 u80 80),(R u65 Z422 65)⟩,⟨(R u86 Z1103 86),(R u121 Z2951 121),Z6248,(R u86 Z1103 86)⟩,⟨(R (R Z1787 u3 3) u36 36),Z3546,(R Z6622 u116 116),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u121 Z2125 121),(R (R Z5151 u20 20) u84 84),(R u121 Z2125 121),(R u121 Z2125 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z2183,(R (R Z5163 u20 20) u84 84),(R u1 Z7 1)⟩,⟨(R u12 Z503 12),(R u121 Z2535 121),Z5986,(R u12 Z503 12)⟩,⟨(R u86 Z1114 86),(R u121 Z2957 121),Z6268,(R u86 Z1114 86)⟩,⟨(R Z1817 u67 67),Z3645,Z6644,(R Z1817 u67 67)⟩⟩,⟨⟨(R u65 Z62 65),(R Z2238 u75 75),(R (R Z5387 u26 26) u90 90),(R u65 Z62 65)⟩,⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z2652,Z6026,(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R u7 Z1146 7),(R u121 Z3048 121),(R Z6334 u80 80),(R u7 Z1146 7)⟩,⟨Z1924,Z3763,(R (R Z6754 u28 28) u75 75),Z1924⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),(R u100 Z2270 100),Z5754,(R u86 (R u78 Z287 78) 86)⟩,⟨(R u71 Z751 71),(R u126 (R u86 Z2813 86) 126),Z6124,(R u71 Z751 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6424,(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z3861,(R Z7133 u28 28),(R u104 (R u71 Z2010 71) 104)⟩⟩,⟨⟨(R u7 Z340 7),Z2401,Z5841,(R u7 Z340 7)⟩,⟨(R u86 Z909 86),Z2885,(R Z6206 u75 75),(R u86 Z909 86)⟩,⟨Z1729,Z3378,Z6518,Z1729⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R (R (R Z5083 u20 20) u26 26) u84 84) u90 90),(R (R Z7450 u28 28) u80 80),(R u104 (R u100 Z2073 100) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2189,(R (R Z5184 u20 20) u84 84),(R u65 Z31 65)⟩,⟨(R u12 Z551 12),(R (R Z2581 u54 54) u58 58),Z5996,(R u12 Z551 12)⟩,⟨(R (R u86 Z1123 86) u94 94),(R u121 Z2961 121),(R Z6288 u116 116),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z3708,Z6664,(R u104 (R u100 Z1849 100) 104)⟩⟩,⟨⟨(R u65 Z66 65),Z2242,(R (R Z5400 u26 26) u90 90),(R u65 Z66 65)⟩,⟨(R u7 Z707 7),(R Z2661 u116 116),(R Z6044 u80 80),(R u7 Z707 7)⟩,⟨(R (R (R Z1203 u20 20) u22 22) u32 32),Z3071,(R Z6348 u80 80),(R (R (R Z1203 u20 20) u22 22) u32 32)⟩,⟨(R u104 Z1954 104),Z3799,(R (R Z6783 u28 28) u80 80),(R u104 Z1954 104)⟩⟩,⟨⟨(R u7 Z304 7),(R u100 Z2282 100),Z5768,(R u7 Z304 7)⟩,⟨(R u1 Z814 1),Z2825,Z6144,(R u1 Z814 1)⟩,⟨(R u96 Z1585 96),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6442 u116 116),(R u96 Z1585 96)⟩,⟨(R u71 Z2018 71),Z3875,(R (R (R Z7200 u75 75) u80 80) u116 116),(R u71 Z2018 71)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R u63 (R u45 Z2413 45) 63),Z5956,(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z942 u3 3) u20 20),(R u104 Z2914 104),(R Z6220 u75 75),(R (R Z942 u3 3) u20 20)⟩,⟨(R u100 Z1750 100),Z3472,(R Z6560 u28 28),(R u100 Z1750 100)⟩,⟨Z2083,(R (R Z5095 u20 20) u84 84),Z2083,Z2083⟩⟩⟩,⟨⟨⟨Z35,Z2198,(R (R Z5367 u26 26) u90 90),Z35⟩,⟨(R u12 Z559 12),(R Z2610 u116 116),Z6006,(R u12 Z559 12)⟩,⟨(R (R u86 Z1128 86) u94 94),(R u126 (R u121 Z2996 121) 126),(R Z6304 u80 80),(R (R u86 Z1128 86) u94 94)⟩,⟨(R (R u100 Z1868 100) u116 116),Z3735,(R Z6704 u116 116),(R (R u100 Z1868 100) u116 116)⟩⟩,⟨⟨(R u65 Z70 65),Z2248,(R (R Z5415 u26 26) u90 90),(R u65 Z70 65)⟩,⟨(R u7 Z716 7),Z2671,Z6076,(R u7 Z716 7)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z3118 u116 116) u128 128),Z6386,(R u96 (R u86 Z1223 86) 96)⟩,⟨Z1977,Z3823,(R Z6845 u28 28),Z1977⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R u45 Z2316 45) u46 46) u61 61),Z5777,(R u71 Z322 71)⟩,⟨(R u65 Z843 65),(R u63 (R u53 Z2836 53) 63),(R Z6164 u116 116),(R u65 Z843 65)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),Z3326,Z6460,(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨(R u71 Z2023 71),Z3883,(R Z7244 u75 75),(R u71 Z2023 71)⟩⟩,⟨⟨Z387,(R (R Z2451 u109 109) u127 127),(R Z5964 u75 75),Z387⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R u57 Z2945 57),(R Z6232 u75 75),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1758,Z3501,Z6592,Z1758⟩,⟨(R u121 Z2112 121),(R (R Z5146 u20 20) u84 84),(R u121 Z2112 121),(R u121 Z2112 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2220,(R (R Z5375 u26 26) u90 90),(R u1 Z39 1)⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z2619,Z6018,(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨(R u7 Z1139 7),(R u63 (R u57 Z3031 57) 63),(R Z6316 u80 80),(R u7 Z1139 7)⟩,⟨(R (R Z1919 u69 69) u109 109),Z3756,(R Z6733 u80 80),(R (R Z1919 u69 69) u109 109)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R u12 Z2255 12),Z5715,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z723 7),(R (R (R u53 Z2740 53) u54 54) u61 61),(R Z6102 u75 75),(R u7 Z723 7)⟩,⟨Z1358,(R u126 Z3198 126),Z6404,Z1358⟩,⟨(R u7 Z1995 7),Z3854,(R (R Z7043 u28 28) u75 75),(R u7 Z1995 7)⟩⟩,⟨⟨(R u7 Z335 7),(R u126 (R u78 Z2390 78) 126),Z5799,(R u7 Z335 7)⟩,⟨(R u65 Z856 65),(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z6184 u75 75),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),Z3357,Z6492,(R u1 Z1672 1)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R (R (R (R Z5078 u20 20) u26 26) u84 84) u90 90),(R Z7274 u75 75),(R u104 (R u100 Z2067 100) 104)⟩⟩,⟨⟨Z440,(R u104 Z2485 104),Z5974,Z440⟩,⟨(R u86 Z1105 86),(R u121 Z2952 121),Z6252,(R u86 Z1105 86)⟩,⟨(R (R Z1788 u3 3) u36 36),Z3547,Z6626,(R (R Z1788 u3 3) u36 36)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5152 u20 20) u84 84),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z2185,(R (R Z5178 u20 20) u84 84),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u12 Z547 12),(R u121 Z2541 121),Z5988,(R u12 Z547 12)⟩,⟨(R u86 Z1115 86),(R u121 Z2958 121),Z6272,(R u86 Z1115 86)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z3649,(R Z6646 u116 116),(R u104 (R u100 Z1845 100) 104)⟩⟩,⟨⟨(R u65 Z63 65),(R Z2239 u75 75),(R (R Z5388 u26 26) u90 90),(R u65 Z63 65)⟩,⟨(R (R u78 Z703 78) u94 94),Z2655,Z6028,(R (R u78 Z703 78) u94 94)⟩,⟨(R u7 Z1148 7),(R u121 Z3058 121),(R Z6336 u80 80),(R u7 Z1148 7)⟩,⟨Z1931,Z3776,(R Z6757 u75 75),Z1931⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),(R u100 Z2273 100),Z5755,(R u86 (R u78 Z290 78) 86)⟩,⟨(R (R Z754 u75 75) u80 80),(R u126 Z2815 126),Z6128,(R (R Z754 u75 75) u80 80)⟩,⟨(R u29 Z1461 29),(R u63 Z3231 63),Z6428,(R u29 Z1461 29)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z3862,(R (R (R Z7192 u28 28) u75 75) u80 80),(R u104 (R u71 Z2012 71) 104)⟩⟩,⟨⟨(R u7 Z342 7),(R u45 Z2402 45),Z5850,(R u7 Z342 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z6208 u75 75),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1741 100),Z3382,Z6524,(R u100 Z1741 100)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R (R (R Z5085 u20 20) u26 26) u84 84) u90 90),(R (R Z7484 u80 80) u116 116),(R u104 (R u100 Z2074 100) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2191,(R (R Z5185 u20 20) u84 84),(R u65 Z32 65)⟩,⟨(R u12 Z553 12),(R (R Z2582 u54 54) u58 58),Z5998,(R u12 Z553 12)⟩,⟨(R (R u86 Z1124 86) u94 94),(R u121 Z2963 121),Z6292,(R (R u86 Z1124 86) u94 94)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z3712,Z6672,(R u104 (R u100 Z1855 100) 104)⟩⟩,⟨⟨(R u65 Z67 65),Z2243,(R (R Z5405 u26 26) u90 90),(R u65 Z67 65)⟩,⟨(R u7 Z710 7),(R Z2663 u116 116),Z6046,(R u7 Z710 7)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R (R Z3093 u28 28) u58 58) u64 64),Z6358,(R (R Z1206 u22 22) u32 32)⟩,⟨Z1957,Z3803,(R Z6789 u80 80),Z1957⟩⟩,⟨⟨(R u7 Z314 7),(R u100 Z2285 100),Z5769,(R u7 Z314 7)⟩,⟨(R u1 Z817 1),(R u53 Z2826 53),Z6148,(R u1 Z817 1)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z3318,(R Z6444 u116 116),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u71 Z2019 71),Z3880,(R Z7211 u75 75),(R u71 Z2019 71)⟩⟩,⟨⟨(R u71 Z366 71),Z2434,Z5958,(R u71 Z366 71)⟩,⟨Z958,(R (R Z2926 u116 116) u128 128),(R Z6224 u75 75),Z958⟩,⟨(R u100 Z1752 100),Z3489,(R (R Z6562 u28 28) u116 116),(R u100 Z1752 100)⟩,⟨(R u57 Z2086 57),(R (R Z5096 u20 20) u84 84),(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2207,(R (R Z5370 u26 26) u90 90),(R u1 Z36 1)⟩,⟨(R u12 Z561 12),Z2611,Z6008,(R u12 Z561 12)⟩,⟨(R u7 Z1132 7),(R u126 (R u121 Z2997 121) 126),(R Z6306 u80 80),(R u7 Z1132 7)⟩,⟨Z1871,Z3737,Z6708,Z1871⟩⟩,⟨⟨(R u65 Z71 65),(R u12 Z2249 12),Z5479,(R u65 Z71 65)⟩,⟨(R u7 Z719 7),Z2677,Z6092,(R u7 Z719 7)⟩,⟨(R u121 Z1276 121),(R Z3120 u128 128),Z6390,(R u121 Z1276 121)⟩,⟨(R u7 Z1990 7),Z3827,(R Z6879 u116 116),(R u7 Z1990 7)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R u45 Z2320 45) u46 46) u61 61),Z5780,(R u71 Z331 71)⟩,⟨(R u65 Z845 65),(R (R Z2872 u117 117) u127 127),Z6168,(R u65 Z845 65)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z3335,Z6468,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z3885,(R (R Z7253 u28 28) u75 75),(R u104 (R u100 Z2057 100) 104)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z2453 u109 109) u127 127),Z5968,(R u65 Z418 65)⟩,⟨Z1023,(R u121 Z2949 121),(R Z6236 u80 80),Z1023⟩,⟨Z1763,Z3505,Z6600,Z1763⟩,⟨(R u121 Z2117 121),(R (R Z5148 u20 20) u84 84),(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2223,(R (R Z5379 u26 26) u90 90),(R u1 Z41 1)⟩,⟨(R u78 Z683 78),Z2620,Z6020,(R u78 Z683 78)⟩,⟨(R u7 Z1141 7),(R u57 Z3034 57),(R Z6324 u80 80),(R u7 Z1141 7)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z3759,(R Z6738 u28 28),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩⟩,⟨⟨(R (R (R Z268 u5 5) u14 14) u22 22),(R u12 Z2258 12),Z5718,(R (R (R Z268 u5 5) u14 14) u22 22)⟩,⟨(R u7 Z725 7),(R (R (R u53 Z2741 53) u54 54) u61 61),(R Z6104 u75 75),(R u7 Z725 7)⟩,⟨Z1372,(R u126 Z3204 126),Z6408,Z1372⟩,⟨(R u7 Z1996 7),Z3858,(R Z7049 u75 75),(R u7 Z1996 7)⟩⟩,⟨⟨(R u7 Z336 7),(R u126 Z2391 126),Z5800,(R u7 Z336 7)⟩,⟨Z864,(R (R Z2876 u87 87) u127 127),(R Z6188 u75 75),Z864⟩,⟨(R u65 Z1692 65),Z3372,Z6500,(R u65 Z1692 65)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R (R (R (R Z5079 u20 20) u26 26) u84 84) u90 90),(R Z7279 u75 75),(R u104 (R u100 Z2068 100) 104)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z2503 u80 80) u128 128),Z5976,(R u78 Z473 78)⟩,⟨(R u86 Z1106 86),(R u121 Z2954 121),(R Z6256 u28 28),(R u86 Z1106 86)⟩,⟨(R (R Z1789 u3 3) u36 36),Z3548,Z6632,(R (R Z1789 u3 3) u36 36)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5155 u20 20) u84 84),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2187,(R (R Z5180 u20 20) u84 84),(R u65 Z21 65)⟩,⟨(R u12 Z548 12),(R u121 Z2542 121),(R Z5992 u28 28),(R u12 Z548 12)⟩,⟨(R u86 Z1118 86),(R u121 Z2959 121),Z6280,(R u86 Z1118 86)⟩,⟨(R u100 Z1846 100),Z3675,Z6652,(R u100 Z1846 100)⟩⟩,⟨⟨(R u65 Z64 65),(R Z2240 u75 75),(R (R Z5397 u26 26) u90 90),(R u65 Z64 65)⟩,⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z2658,(R Z6036 u75 75),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u7 Z1149 7),(R u121 Z3059 121),(R Z6340 u80 80),(R u7 Z1149 7)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z3778,(R Z6760 u75 75),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩⟩,⟨⟨(R u86 Z292 86),(R u100 Z2276 100),Z5758,(R u86 Z292 86)⟩,⟨(R (R Z782 u14 14) u32 32),(R u126 (R u86 Z2816 86) 126),Z6136,(R (R Z782 u14 14) u32 32)⟩,⟨Z1553,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6434,Z1553⟩,⟨(R u104 (R u71 Z2013 71) 104),Z3866,(R (R Z7195 u75 75) u80 80),(R u104 (R u71 Z2013 71) 104)⟩⟩,⟨⟨(R u71 Z361 71),(R u63 (R u45 Z2404 45) 63),Z5866,(R u71 Z361 71)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R Z2900 u54 54) u64 64),(R Z6212 u75 75),(R (R Z938 u3 3) u20 20)⟩,⟨Z1746,Z3385,(R Z6526 u116 116),Z1746⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R (R (R Z5086 u20 20) u26 26) u84 84) u90 90),(R (R Z7768 u28 28) u116 116),(R u104 (R u100 Z2075 100) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2194,(R (R Z5190 u20 20) u84 84),(R u65 Z33 65)⟩,⟨(R u12 Z555 12),(R Z2607 u116 116),Z6002,(R u12 Z555 12)⟩,⟨(R (R u86 Z1126 86) u94 94),(R u121 Z2964 121),(R Z6296 u80 80),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z3719,(R Z6694 u116 116),(R u104 (R u100 Z1857 100) 104)⟩⟩,⟨⟨(R u65 Z68 65),Z2245,(R (R Z5406 u26 26) u90 90),(R u65 Z68 65)⟩,⟨(R u7 Z713 7),Z2667,Z6058,(R u7 Z713 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R (R Z3094 u28 28) u58 58) u64 64),Z6370,(R (R Z1207 u20 20) u32 32)⟩,⟨(R u104 Z1963 104),Z3805,(R (R Z6791 u80 80) u116 116),(R u104 Z1963 104)⟩⟩,⟨⟨(R u7 Z315 7),(R Z2291 u76 76),Z5771,(R u7 Z315 7)⟩,⟨(R u1 Z823 1),(R u63 (R u53 Z2827 53) 63),Z6154,(R u1 Z823 1)⟩,⟨(R u96 Z1637 96),Z3319,Z6448,(R u96 Z1637 96)⟩,⟨(R u71 Z2021 71),Z3881,(R Z7223 u75 75),(R u71 Z2021 71)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z2448 u109 109) u127 127),Z5960,(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R u57 Z2939 57),(R (R Z6226 u75 75) u116 116),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u100 Z1754 100),Z3491,(R Z6568 u28 28),(R u100 Z1754 100)⟩,⟨(R u57 (R u45 Z2089 45) 57),(R (R Z5097 u20 20) u84 84),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2212,(R (R Z5371 u26 26) u90 90),(R u1 Z37 1)⟩,⟨(R u12 Z564 12),(R Z2612 u116 116),Z6014,(R u12 Z564 12)⟩,⟨(R u7 Z1135 7),(R u63 (R u57 Z3019 57) 63),(R Z6308 u80 80),(R u7 Z1135 7)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z3738,(R Z6710 u116 116),(R u53 (R u45 Z1879 45) 53)⟩⟩,⟨⟨Z141,(R u12 Z2252 12),Z5708,Z141⟩,⟨(R u7 Z720 7),(R (R Z2690 u20 20) u36 36),(R Z6094 u116 116),(R u7 Z720 7)⟩,⟨(R u121 Z1277 121),(R (R Z3123 u116 116) u128 128),Z6392,(R u121 Z1277 121)⟩,⟨(R u7 Z1992 7),Z3829,(R Z6913 u75 75),(R u7 Z1992 7)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R u126 Z2386 126),Z5786,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨(R u65 Z847 65),(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6172 u75 75),(R u65 Z847 65)⟩,⟨Z1659,Z3351,Z6484,Z1659⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R (R (R Z5073 u20 20) u26 26) u84 84) u90 90),(R (R Z7254 u28 28) u75 75),(R u104 (R u100 Z2061 100) 104)⟩⟩,⟨⟨(R u65 Z421 65),Z2454,(R Z5970 u80 80),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R u121 Z2950 121),Z6244,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z1765,Z3545,Z6614,Z1765⟩,⟨(R u121 Z2119 121),(R (R Z5150 u20 20) u84 84),(R u121 Z2119 121),(R u121 Z2119 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2236,(R (R Z5380 u26 26) u90 90),(R u1 Z42 1)⟩,⟨(R u78 Z696 78),Z2623,(R Z6022 u116 116),(R u78 Z696 78)⟩,⟨(R u7 Z1143 7),(R u121 Z3046 121),(R Z6326 u80 80),(R u7 Z1143 7)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z3760,Z6744,(R (R (R Z1922 u69 69) u109 109) u117 117)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u12 Z2261 12),Z5723,(R (R Z269 u5 5) u14 14)⟩,⟨(R u71 Z745 71),(R (R (R u53 Z2744 53) u54 54) u61 61),(R Z6112 u80 80),(R u71 Z745 71)⟩,⟨(R Z1391 u75 75),(R u126 Z3205 126),Z6416,(R Z1391 u75 75)⟩,⟨(R u7 Z1997 7),Z3859,(R (R Z7072 u28 28) u80 80),(R u7 Z1997 7)⟩⟩,⟨⟨(R u7 Z337 7),(R u126 (R u78 Z2393 78) 126),Z5805,(R u7 Z337 7)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6192 u75 75),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u65 Z1698 65),Z3373,Z6502,(R u65 Z1698 65)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R (R (R (R Z5081 u20 20) u26 26) u84 84) u90 90),(R (R Z7288 u75 75) u116 116),(R u104 (R u100 Z2069 100) 104)⟩⟩,⟨⟨(R u78 Z484 78),(R u57 (R u53 Z2512 53) 57),Z5980,(R u78 Z484 78)⟩,⟨(R u86 Z1108 86),(R u121 Z2955 121),Z6260,(R u86 Z1108 86)⟩,⟨(R u100 Z1797 100),Z3550,Z6638,(R u100 Z1797 100)⟩,⟨Z2164,(R (R Z5158 u20 20) u84 84),Z2164,Z2164⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11461 ok11461)
