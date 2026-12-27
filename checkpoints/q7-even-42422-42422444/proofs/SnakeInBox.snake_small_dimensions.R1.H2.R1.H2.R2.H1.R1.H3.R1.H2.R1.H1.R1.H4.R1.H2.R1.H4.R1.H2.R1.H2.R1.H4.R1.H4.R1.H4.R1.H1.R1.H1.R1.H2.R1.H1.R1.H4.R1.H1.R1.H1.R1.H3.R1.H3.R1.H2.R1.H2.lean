import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s30942 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008892084880637963) (lf 90117) (lf 90117)) (node (lf 126456052433063) (lf 981879282807144492) (lf 126456052433063) (lf 126456052433063)) (node (lf 102762974726246480931749908) (lf 1130517866014703642) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859763) (lf 7969930296323065118788) (lf 1859763) (lf 1859763))) (node (node (lf 6346382602072256233604) (lf 136348770959432) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583703085) (lf 8855419040162426601526) (lf 7583703085) (lf 7583703085)) (node (lf 120410684874907) (lf 1044925282630533128) (lf 120410684874907) (lf 120410684874907)) (lf 3285391)) (node (node (lf 117108525670547) (lf 8264961085922410414108) (lf 117108525670547) (lf 117108525670547)) (node (lf 21475328048) (lf 1008926169741606984) (lf 21475328048) (lf 21475328048)) (node (lf 15772475619) (lf 972881982512627724) (lf 15772475619) (lf 15772475619)) (lf 3309873)) (node (node (lf 86322065875085) (lf 1116987273641295912) (lf 86322065875085) (lf 86322065875085)) (node (lf 6241787973) (lf 9150666042126304673878) (lf 6241787973) (lf 6241787973)) (node (lf 15906726061) (lf 936849888703545382) (lf 15906726061) (lf 15906726061)) (lf 3424613))) (node (node (node (lf 1597579) (lf 126453166161960) (lf 1597579) (lf 1597579)) (node (lf 1053937981860438154) (lf 9150548925446248644652) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14967054551) (lf 1130525563401519142) (lf 14967054551) (lf 14967054551)) (lf 7986667575)) (node (node (lf 1302673) (lf 1026940568519524363) (lf 1302673) (lf 1302673)) (node (lf 1466531) (lf 125351037042746) (lf 1466531) (lf 1466531)) (node (lf 761885) (lf 7674728314962298044424) (lf 761885) (lf 761885)) (lf 3195149)) (node (node (lf 84023517546408279781031942) (lf 963856087936204828) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1859779) (lf 1080990361923141704) (lf 1859779) (lf 1859779)) (node (lf 1062977070778040484) (lf 882809990501924884) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3506497)) (node (node (lf 14966841503) (lf 125351037042728) (lf 14966841503) (lf 14966841503)) (node (lf 7449862223) (lf 9150612004428334268512) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317913796814) (lf 8191291210914331230250) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3342703))) (node (node (node (lf 11074084997) (lf 100059450884107) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 9150666019036560490540) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769431) (lf 1130525564072607792) (lf 66526963769431) (lf 66526963769431)) (lf 1153058410315186360)) (node (node (lf 9731940489) (lf 1117018061242564708) (lf 9731940489) (lf 9731940489)) (node (lf 1396180759362289702) (lf 1008926169741606970) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 123710025195735) (lf 7969660049559096819724) (lf 123710025195735) (lf 123710025195735)) (lf 3277079)) (node (node (lf 1515657) (lf 8043744272225569259548) (lf 1515657) (lf 1515657)) (node (lf 1026937276495052932) (lf 8855419056655101018196) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 104465953931290) (lf 16577781927) (lf 16577781927)) (lf 3244369)) (node (node (lf 15235063971) (lf 1117010363385823272) (lf 15235063971) (lf 15235063971)) (node (lf 101553901350691461298454544) (lf 1130500272620437512) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303419363505) (lf 107764891713604) (lf 141303419363505) (lf 141303419363505)) (lf 3408249))) (node (node (node (lf 79791760605864921497911300) (lf 123154631229498) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702699) (lf 8265096208204882935862) (lf 11879702699) (lf 11879702699)) (node (lf 16711885013) (lf 1130522266879852612) (lf 16711885013) (lf 16711885013)) (lf 140754267504860)) (node (node (lf 10403094675) (lf 1080949679992406044) (lf 10403094675) (lf 10403094675)) (node (lf 1414163272303001626) (lf 1117024657037197370) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 15101321425) (lf 7231889365801174908940) (lf 15101321425) (lf 15101321425)) (lf 3227943)) (node (node (lf 8043492070650799079562) (lf 9150593952646429409308) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12101460473106039078920) (lf 8486484176279750525014) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1630361895557480490) (lf 855780697229885476) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3440987)) (node (node (lf 15369347237) (lf 819749695013699628) (lf 15369347237) (lf 15369347237)) (node (lf 14295916739) (lf 1130496974890811412) (lf 14295916739) (lf 14295916739)) (node (lf 958515) (lf 999917876880851032) (lf 958515) (lf 958515)) (lf 3383707)))) (node (node (node (node (lf 286731) (lf 1053928084040663068) (lf 286731) (lf 286731)) (node (lf 26940786647049) (lf 1053936877918814252) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311307415701) (lf 1130534358689366042) (lf 119311307415701) (lf 119311307415701)) (node (lf 958565) (lf 8191291228506517274698) (lf 958565) (lf 958565))) (node (node (lf 774704907278172292) (lf 1053958868151468043) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132503030849709) (lf 8634085132875273601078) (lf 132503030849709) (lf 132503030849709)) (node (lf 9224362949183415074970) (lf 7969741112153366380552) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3350935)) (node (node (lf 14295474325) (lf 9150404801462079504412) (lf 14295474325) (lf 14295474325)) (node (lf 21475328048) (lf 1080983764853276744) (lf 21475328048) (lf 21475328048)) (node (lf 15772442787) (lf 1044946173620207628) (lf 15772442787) (lf 15772442787)) (lf 3522871)) (node (node (lf 1302559) (lf 1116992771199516712) (lf 1302559) (lf 1302559)) (node (lf 1495245659191197764) (lf 8855446081551400173658) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 1957999) (lf 1071957877524906022) (lf 1957999) (lf 1957999)) (lf 3359079))) (node (node (node (lf 873787397950750852) (lf 136348770959400) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 26941055131685) (lf 8634058105779951190060) (lf 26941055131685) (lf 26941055131685)) (node (lf 14967038163) (lf 1130517867088445482) (lf 14967038163) (lf 14967038163)) (lf 16577781975)) (node (node (lf 1433739) (lf 1080983764853276683) (lf 1433739) (lf 1433739)) (node (lf 12416606373) (lf 136347495497786) (lf 12416606373) (lf 12416606373)) (node (lf 15101305045) (lf 1044953869933281288) (lf 15101305045) (lf 15101305045)) (lf 3211535)) (node (node (lf 118209782145171) (lf 1035913683047874588) (lf 118209782145171) (lf 118209782145171)) (node (lf 55530236715075) (lf 1117024657037197384) (lf 55530236715075) (lf 55530236715075)) (node (lf 1892455) (lf 882809990636142614) (lf 1892455) (lf 1892455)) (lf 3375433)) (node (node (lf 1286289) (lf 136347495497768) (lf 1286289) (lf 1286289)) (node (lf 16040730831) (lf 9150621013826612281444) (lf 16040730831) (lf 16040730831)) (node (lf 1076488969238724782) (lf 936849889374634032) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3457393))) (node (node (node (lf 13221601413) (lf 1008906378532012043) (lf 13221601413) (lf 13221601413)) (node (lf 792728653582860428) (lf 1008906378532044854) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426865737) (lf 16845881528) (lf 66526426865737) (lf 66526426865737)) (lf 2056427)) (node (node (lf 1187977) (lf 1117019160754192486) (lf 1187977) (lf 1187977)) (node (lf 105015777091735) (lf 1080983764853276730) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008928926708973726) (lf 6272586616372495335436) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3195163)) (node (node (lf 972878684649324680) (lf 8855401011470265925660) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 15503909071) (lf 8634085149367948017748) (lf 15503909071) (lf 15503909071)) (node (lf 136905372803303) (lf 882809990904578074) (lf 136905372803303) (lf 136905372803303)) (lf 3375445)) (node (node (lf 12013887651) (lf 1053962166686400552) (lf 12013887651) (lf 12013887651)) (node (lf 123159329751184) (lf 1130522262853320712) (lf 123159329751184) (lf 123159329751184)) (node (lf 141303419314385) (lf 122058542874718) (lf 141303419314385) (lf 141303419314385)) (lf 3506553))) (node (node (node (lf 106507) (lf 128649974464523) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 8855392018564662329398) (lf 11745452199) (lf 11745452199)) (node (lf 52233044189211) (lf 138004280197194) (lf 52233044189211) (lf 52233044189211)) (lf 25636552798)) (node (node (lf 14161207443) (lf 774704902646890524) (lf 14161207443) (lf 14161207443)) (node (lf 499771) (lf 1026937269984591944) (lf 499771) (lf 499771)) (node (lf 15101272273) (lf 855780695619272716) (lf 15101272273) (lf 15101272273)) (lf 3457321)) (node (node (lf 1286173) (lf 9150611967044938924060) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385788735498) (lf 8412724221582542372950) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130307900137643) (lf 936849888569327652) (lf 130307900137643) (lf 130307900137643)) (lf 3162463)) (node (node (lf 1368103) (lf 9150404810258172526636) (lf 1368103) (lf 1368103)) (node (lf 14430134419) (lf 1130500273559961622) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 130857454469230) (lf 811091) (lf 811091)) (lf 3506559)))) (node (node (node (node (lf 548899) (lf 94560953106439) (lf 548899) (lf 548899)) (node (lf 58827831861283) (lf 8265096202707324796972) (lf 58827831861283) (lf 58827831861283)) (node (lf 972894631594852500) (lf 138001461313572) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147495) (lf 1044953874765119568) (lf 8121147495) (lf 8121147495))) (node (node (lf 90119) (lf 1008923970718318603) (lf 90119) (lf 90119)) (node (lf 1080961229026328720) (lf 9150620988537844842550) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6241869909) (lf 7674638242969750470664) (lf 6241869909) (lf 6241869909)) (lf 3547567)) (node (node (lf 10537312389) (lf 981870486714007580) (lf 10537312389) (lf 10537312389)) (node (lf 5570650179) (lf 1053965465221333064) (lf 5570650179) (lf 5570650179)) (node (lf 13134604253569890156580) (lf 8781623033578455236620) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3473723)) (node (node (lf 1302683) (lf 125351036928040) (lf 1302683) (lf 1302683)) (node (lf 1495245658788495372) (lf 8855464095949909688410) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 7449960551) (lf 828759099868315690) (lf 7449960551) (lf 7449960551)) (lf 3391851))) (node (node (node (lf 2483101701) (lf 954857684640038923) (lf 2483101701) (lf 2483101701)) (node (lf 33538393350157) (lf 8486511174787770613804) (lf 33538393350157) (lf 33538393350157)) (node (lf 135804653068439) (lf 1130534359763107882) (lf 135804653068439) (lf 135804653068439)) (lf 2039929)) (node (node (lf 1695919) (lf 1035951066443415563) (lf 1695919) (lf 1695919)) (node (lf 12349489316) (lf 1053958868151468090) (lf 12349489316) (lf 12349489316)) (node (lf 53332690034775) (lf 6124985642184786214924) (lf 53332690034775) (lf 53332690034775)) (lf 3326223)) (node (node (lf 14563860629) (lf 7896161312436369653788) (lf 14563860629) (lf 14563860629)) (node (lf 55531042054213) (lf 8486466160781729382484) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643239) (lf 855777398023864346) (lf 128108608643239) (lf 128108608643239)) (lf 3195211)) (node (node (lf 1335331) (lf 1026937269984591912) (lf 1335331) (lf 1335331)) (node (lf 1827023) (lf 9150666050922397696102) (lf 1827023) (lf 1827023)) (node (lf 202317723713584) (lf 972881984928546864) (lf 202317723713584) (lf 202317723713584)) (lf 3359091))) (node (node (node (lf 7231862348606289805445) (lf 1116992771199516683) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062946280693858444) (lf 963870381587365942) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709622509781) (lf 138001864179780) (lf 123709622509781) (lf 123709622509781)) (lf 761917)) (node (node (lf 1712273) (lf 774704900767809564) (lf 1712273) (lf 1712273)) (node (lf 9076626847213796245654) (lf 1053965465221333050) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 7674539165976971395084) (lf 1843297) (lf 1843297)) (lf 3375389)) (node (node (lf 85231410240267290920763402) (lf 8486484144393913319452) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15436792014) (lf 8855464092651374805076) (lf 15436792014) (lf 15436792014)) (node (lf 136355080093924) (lf 7969930273233320935450) (lf 136355080093924) (lf 136355080093924)) (lf 3490133)) (node (node (lf 24741763391493) (lf 1117015860944044072) (lf 24741763391493) (lf 24741763391493)) (node (lf 131956429430928) (lf 1130494775330652172) (lf 131956429430928) (lf 131956429430928)) (node (lf 9445818464107210014896) (lf 936856486981271620) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3375485))) (node (node (node (lf 1155211) (lf 136348770959418) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 8412679167994082541622) (lf 16040452263) (lf 16040452263)) (node (lf 12765570287955625000986) (lf 138004280361054) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 17248952545)) (node (node (lf 1220629) (lf 8412490002516081475612) (lf 1220629) (lf 1220629)) (node (lf 499741) (lf 1117009263874179144) (lf 499741) (lf 499741)) (node (lf 1859683) (lf 882806691430170636) (lf 1859683) (lf 1859683)) (lf 3244331)) (node (node (lf 10478020865789331144716) (lf 819749693805658152) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1053955576127045770) (lf 9150593984532266614870) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 129207851638955) (lf 7969903257133114802212) (lf 129207851638955) (lf 129207851638955)) (lf 3318163)) (node (node (lf 88859811120685952419553286) (lf 1008900880973905964) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1744981) (lf 765696606900404250) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 972888582937837642) (lf 2056439) (lf 2056439)) (lf 774704907143184412)))) (node (node (node (node (lf 1335429) (lf 116553870016523) (lf 1335429) (lf 1335429)) (node (lf 129204227498147) (lf 8043744281021662281772) (lf 129204227498147) (lf 129204227498147)) (node (lf 52232775720983) (lf 138001058676774) (lf 52232775720983) (lf 52232775720983)) (lf 974935)) (node (node (lf 647199) (lf 1080981565829988363) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 116553870278714) (lf 1466419) (lf 1466419)) (node (lf 794717) (lf 936849886690279432) (lf 794717) (lf 794717)) (lf 3227913)) (node (node (lf 1237015) (lf 1053928081825677340) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 1053967664244621384) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 828759098391920660) (lf 125909316706469) (lf 125909316706469)) (lf 3375425)) (node (node (lf 10671579287) (lf 116553870278696) (lf 10671579287) (lf 10671579287)) (node (lf 6376005711) (lf 8855491117547673960538) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090831) (lf 936849888971980842) (lf 132507192090831) (lf 132507192090831)) (lf 3539307))) (node (node (node (lf 4630683653) (lf 1035922479140667403) (lf 4630683653) (lf 4630683653)) (node (lf 11068316686594672508940) (lf 9150611975841031946284) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 53332287348821) (lf 138001461411888) (lf 53332287348821) (lf 53332287348821)) (lf 206716307144792)) (node (node (lf 3288473613) (lf 1035953265466703883) (lf 3288473613) (lf 3288473613)) (node (lf 12349374612) (lf 1026938369496236090) (lf 12349374612) (lf 12349374612)) (node (lf 6376087639) (lf 855765302456254476) (lf 6376087639) (lf 6376087639)) (lf 3277077)) (node (node (lf 1220745) (lf 8486457122796149047324) (lf 1220745) (lf 1220745)) (node (lf 125908377182341) (lf 8265123246295321624660) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577798375) (lf 1044928582373425178) (lf 16577798375) (lf 16577798375)) (lf 3457357)) (node (node (lf 3422904355) (lf 981902372551442472) (lf 3422904355) (lf 3422904355)) (node (lf 6510223433) (lf 1130480481410842632) (lf 6510223433) (lf 6510223433)) (node (lf 141303419363561) (lf 7969876242132420296752) (lf 141303419363561) (lf 141303419363561)) (lf 3506547))) (node (node (node (lf 1122313) (lf 116557561364538) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 1053942375476953142) (lf 7449485359) (lf 7449485359)) (node (lf 15101272279) (lf 138003206357080) (lf 15101272279) (lf 15101272279)) (lf 2056413)) (node (node (lf 1812111379) (lf 954848888546983964) (lf 1812111379) (lf 1812111379)) (node (lf 2039993) (lf 1080989262411497530) (lf 2039993) (lf 2039993)) (node (lf 12986944728738600517712) (lf 828753600296828940) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522845)) (node (node (lf 120407194837147) (lf 8412724189696705167388) (lf 120407194837147) (lf 120407194837147)) (node (lf 48933166948361) (lf 9150639019429028773972) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076604459) (lf 828753601907441700) (lf 61030076604459) (lf 61030076604459)) (lf 3178841)) (node (node (lf 11611185315) (lf 1117019159478976552) (lf 11611185315) (lf 11611185315)) (node (lf 6107619411) (lf 104463000838156) (lf 6107619411) (lf 6107619411)) (node (lf 9445818463007429755056) (lf 999910180299456586) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3473789))) (node (node (node (lf 1155085) (lf 125353654517832) (lf 1155085) (lf 1155085)) (node (lf 26941189365801) (lf 8265123229802647207990) (lf 26941189365801) (lf 26941189365801)) (node (lf 122610379350219) (lf 7231754255613330292744) (lf 122610379350219) (lf 122610379350219)) (lf 3219847)) (node (node (lf 1243039678521843716) (lf 9150359765465805717532) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 12819284126) (lf 1035945568885194824) (lf 12819284126) (lf 12819284126)) (node (lf 15504023779) (lf 127555697999884) (lf 15504023779) (lf 15504023779)) (lf 3391789)) (node (node (lf 10478164998020038557708) (lf 981879282806915112) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 5436432453) (lf 8634112172065223917654) (lf 5436432453) (lf 5436432453)) (node (lf 9224435015574619766954) (lf 1044931881713664038) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3490145)) (node (node (lf 127005875364007) (lf 1080958476085575724) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933972254741) (lf 138001461231642) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 1071975471321563224) (lf 2056419) (lf 2056419)) (lf 954848888546885639))))) (node (node (node (node (node (lf 286725) (lf 1026906483658555403) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 1008900880974020652) (lf 26940786663461) (lf 26940786663461)) (node (lf 102762974726248130400518164) (lf 999883787524096026) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1728691) (lf 1044949475913236548) (lf 1728691) (lf 1728691))) (node (node (lf 702640716170477700) (lf 981901273039798283) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288670225) (lf 9150566945342316298294) (lf 3288670225) (lf 3288670225)) (node (lf 9224371956933029675210) (lf 828753600028393480) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293443)) (node (node (lf 14295408787) (lf 8412535038512355262492) (lf 14295408787) (lf 14295408787)) (node (lf 21475328048) (lf 1026940568519524424) (lf 21475328048) (lf 21475328048)) (node (lf 15504007363) (lf 999903580276899852) (lf 15504007363) (lf 15504007363)) (lf 3359031)) (node (node (lf 10537312397) (lf 100060390408232) (lf 10537312397) (lf 10537312397)) (node (lf 5436383245) (lf 8412724223781565628506) (lf 5436383245) (lf 5436383245)) (node (lf 16175177957) (lf 972878685722574886) (lf 16175177957) (lf 16175177957)) (lf 3457381))) (node (node (node (lf 1335443) (lf 128652189450280) (lf 1335443) (lf 1335443)) (node (lf 1053936882281627786) (lf 8265123224305089069100) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 135804653084887) (lf 1130500274902138922) (lf 135804653084887) (lf 135804653084887)) (lf 16712130791)) (node (node (lf 1433745) (lf 1035947767908483083) (lf 1433745) (lf 1433745)) (node (lf 1466515) (lf 126450682888250) (lf 1466515) (lf 1466515)) (node (lf 15101305051) (lf 1044942874816839688) (lf 15101305051) (lf 15101305051)) (lf 3244301)) (node (node (lf 12282159251) (lf 981870486714122268) (lf 12282159251) (lf 12282159251)) (node (lf 14161633475) (lf 1117019159478976584) (lf 14161633475) (lf 14161633475)) (node (lf 1044961022799544484) (lf 828753600967917590) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3522881)) (node (node (lf 1302685) (lf 126450682888232) (lf 1302685) (lf 1302685)) (node (lf 14027448523) (lf 9150621011627589025888) (lf 14027448523) (lf 14027448523)) (node (lf 1080995317913796782) (lf 1044957170749915178) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3375473))) (node (node (node (lf 13221568645) (lf 954863185889493046) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 100060390441014) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882121) (lf 138004279984176) (lf 66526426882121) (lf 66526426882121)) (lf 1153058410315055288)) (node (node (lf 1187981) (lf 1053968763756265483) (lf 1187981) (lf 1187981)) (node (lf 1396180759362289686) (lf 1026940568519524410) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 122610245099727) (lf 8191020978444014092300) (lf 122610245099727) (lf 122610245099727)) (lf 3293463)) (node (node (lf 1777801) (lf 8265105201110486532124) (lf 1777801) (lf 1777801)) (node (lf 1026937276495052932) (lf 9150566961834990714964) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266394278) (lf 909828290133966874) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260753)) (node (node (lf 11476983971) (lf 1008926169741606952) (lf 11476983971) (lf 11476983971)) (node (lf 132506252353743) (lf 138001058430984) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507191877809) (lf 111063426596938) (lf 132507191877809) (lf 132507191877809)) (lf 3424633))) (node (node (node (lf 9740205152083120300038) (lf 125351036928011) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11879702695) (lf 8412670160794827784246) (lf 11879702695) (lf 11879702695)) (node (lf 16711950553) (lf 1130517869235929162) (lf 16711950553) (lf 16711950553)) (lf 7986864223)) (node (node (lf 12013707411) (lf 1116978477548240924) (lf 12013707411) (lf 12013707411)) (node (lf 1414163272302936090) (lf 963886874261880904) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 17248821471) (lf 7453250294686092181516) (lf 17248821471) (lf 17248821471)) (lf 3260711)) (node (node (lf 981871590655615114) (lf 8486529180390187106332) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1663051) (lf 8634058128869695373398) (lf 1663051) (lf 1663051)) (node (lf 13355938164155175485482) (lf 7969786163542802956324) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3473755)) (node (node (lf 125905692565637) (lf 8043600165833586163756) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295916691) (lf 138001461182484) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 127557845844056) (lf 974947) (lf 974947)) (lf 3408255)))) (node (node (node (node (lf 548875) (lf 1080949679992307723) (lf 548875) (lf 548875)) (node (lf 1333091880732508196) (lf 1080958476085690412) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 121510330671253) (lf 792723702222815268) (lf 121510330671253) (lf 121510330671253)) (node (lf 958549) (lf 1044949476315889738) (lf 958549) (lf 958549))) (node (node (lf 139275) (lf 1080980466318344203) (lf 139275) (lf 139275)) (node (lf 132503030833297) (lf 9150593966940080570422) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956382669815962) (lf 1044926382142177288) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3449251)) (node (node (lf 1220741) (lf 85766739279900) (lf 1220741) (lf 1220741)) (node (lf 1597507) (lf 1117012562409111624) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 7969930265536739541004) (lf 1876069) (lf 1876069)) (lf 3359035)) (node (node (lf 2080595991) (lf 4832313384) (lf 2080595991) (lf 2080595991)) (node (lf 12249052440094292082700) (lf 9150593986731289870426) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 62129856929895) (lf 7674728331454972461094) (lf 62129856929895) (lf 62129856929895)) (lf 3424615))) (node (node (node (lf 1089541) (lf 819749693805658123) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 8855419034664868462636) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134423) (lf 1130522265135022122) (lf 14430134423) (lf 14430134423)) (lf 16577781943)) (node (node (lf 1695883) (lf 1117012562409111563) (lf 1695883) (lf 1695883)) (node (lf 12416606357) (lf 963886874261880890) (lf 12416606357) (lf 12416606357)) (node (lf 15101304989) (lf 5534689831825006821388) (lf 15101304989) (lf 15101304989)) (lf 3244303)) (node (node (lf 963870386419851410) (lf 1053928081825792028) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 6778560579) (lf 8043744303011894837332) (lf 6778560579) (lf 6778560579)) (node (lf 13208400242012121219110) (lf 828753601236353050) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424585)) (node (node (lf 1843357) (lf 963886874261880872) (lf 1843357) (lf 1843357)) (node (lf 1695947) (lf 9150639028225121796196) (lf 1695947) (lf 1695947)) (node (lf 1974385) (lf 972878686393663536) (lf 1974385) (lf 1974385)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 1008906381418037302) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907620) (lf 1026920777309962294) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526963769417) (lf 138002669437008) (lf 66526963769417) (lf 66526963769417)) (lf 2056411)) (node (node (lf 11879456905) (lf 1080992560946429963) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841239) (lf 1117012562409111610) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008928926708908190) (lf 828747003226963980) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244315)) (node (node (lf 1269787) (lf 9150548916650155622428) (lf 1269787) (lf 1269787)) (node (lf 14362984642) (lf 8855446078252865290324) (lf 14362984642) (lf 14362984642)) (node (lf 136905372803301) (lf 909831588668850202) (lf 136905372803301) (lf 136905372803301)) (lf 3391829)) (node (node (lf 15235113123) (lf 1080983764853276712) (lf 15235113123) (lf 15235113123)) (node (lf 131955422773392) (lf 1130525561388253192) (lf 131955422773392) (lf 131955422773392)) (node (lf 141303419314353) (lf 15570813112) (lf 141303419314353) (lf 141303419314353)) (lf 3539321))) (node (node (node (lf 221195) (lf 128652189450298) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 9150539923744552026166) (lf 12819226795) (lf 12819226795)) (node (lf 51133398278171) (lf 1130534361910591562) (lf 51133398278171) (lf 51133398278171)) (lf 25636487262)) (node (node (lf 12013756563) (lf 7822194192156302082076) (lf 12013756563) (lf 12013756563)) (node (lf 4094124077) (lf 1035944469373550664) (lf 4094124077) (lf 4094124077)) (node (lf 17248821465) (lf 7969786150348663422988) (lf 17248821465) (lf 17248821465)) (lf 3522857)) (node (node (lf 15944730714125) (lf 9150620974244193681436) (lf 15944730714125) (lf 15944730714125)) (node (lf 129207314800843) (lf 8486511197877514797142) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962059) (lf 127555698196516) (lf 131407411962059) (lf 131407411962059)) (lf 3211615)) (node (node (lf 56628540153895) (lf 94562832302124) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698569923) (lf 138001461198870) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 936856487383924804) (lf 811059) (lf 811059)) (lf 3539327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94560953106443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 8634031084182186917932) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990909030104334484) (lf 1130496976098770982) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147479) (lf 1044957173300052048) (lf 8121147479) (lf 8121147479))) (node (node (lf 253963) (lf 1035945568885194763) (lf 253963) (lf 253963)) (node (lf 1080961229026328720) (lf 8855491097756464660534) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 761947) (lf 7969786148149640167432) (lf 761947) (lf 761947)) (lf 3383707)) (node (node (lf 117108525670533) (lf 1008892084880883740) (lf 117108525670533) (lf 117108525670533)) (node (lf 6644392003) (lf 1080987063388209224) (lf 6644392003) (lf 6644392003)) (node (lf 1603345245796859940) (lf 1071984264059142156) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3506491)) (node (node (lf 1302679) (lf 128649974464552) (lf 1302679) (lf 1302679)) (node (lf 1495245659191148556) (lf 9150612001129799385178) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 7449960527) (lf 855780697632538666) (lf 7449960527) (lf 7449960527)) (lf 3441003))) (node (node (node (lf 4630585349) (lf 981879286095626284) (lf 4630585349) (lf 4630585349)) (node (lf 90671650296583557193433100) (lf 8855446056262632734764) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16577650839) (lf 101166881873968) (lf 16577650839) (lf 16577650839)) (lf 1693419988264583256)) (node (node (lf 927837191354318986) (lf 1053965465221333003) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12349489300) (lf 1080980466318344250) (lf 12349489300) (lf 12349489300)) (node (lf 6510338139) (lf 6272559594774731063308) (lf 6510338139) (lf 6510338139)) (lf 3178773)) (node (node (lf 1237129) (lf 8043735265026314502172) (lf 1237129) (lf 1237129)) (node (lf 6778691653) (lf 8634040113371674230868) (lf 6778691653) (lf 6778691653)) (node (lf 135805726957799) (lf 7674611231267590848538) (lf 135805726957799) (lf 135805726957799)) (lf 3375437)) (node (node (lf 2617548835) (lf 1053958868151468072) (lf 2617548835) (lf 2617548835)) (node (lf 1958095) (lf 9150666053121420951658) (lf 1958095) (lf 1958095)) (node (lf 1657386792661942320) (lf 127556100948016) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 3391859))) (node (node (node (lf 73735) (lf 1116992772475125814) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 1008906378532159542) (lf 1433647) (lf 1433647)) (node (lf 136903762043093) (lf 138002266832970) (lf 136903762043093) (lf 136903762043093)) (lf 208914994659388)) (node (node (lf 14027202705) (lf 819740897712603164) (lf 14027202705) (lf 14027202705)) (node (lf 1515703) (lf 1080987063388209210) (lf 1515703) (lf 1515703)) (node (lf 53332690051161) (lf 8191048000041778364428) (lf 53332690051161) (lf 53332690051161)) (lf 3391773)) (node (node (lf 85232590831888008332066826) (lf 8634058096983858167836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 126458200178882) (lf 9150611997831264501844) (lf 126458200178882) (lf 126458200178882)) (node (lf 136355549880550) (lf 8191291202118238208026) (lf 136355549880550) (lf 136355549880550)) (lf 3359063)) (node (node (lf 55528357437477) (lf 1080989262411497512) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728595) (lf 1130496974353940492) (lf 1728595) (lf 1728595)) (node (lf 8892402629997261095088) (lf 127556503666756) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3391869))) (node (node (node (lf 1269899) (lf 116553870278667) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 8486466144289054965814) (lf 16040583343) (lf 16040583343)) (node (lf 12765570287955624935450) (lf 1130534363252768862) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 141303889133792)) (node (node (lf 1243008891726479364) (lf 8486276978811053899804) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4094009373) (lf 981902372551442504) (lf 4094009373) (lf 4094009373)) (node (lf 6913040483) (lf 909828289194442764) (lf 6913040483) (lf 6913040483)) (lf 3309867)) (node (node (lf 10478164998020038606868) (lf 94561892663336) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1053962173398212746) (lf 8486529212276024311894) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 9224444023324234498250) (lf 828755801064947750) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3342687)) (node (node (lf 88859811120685952352403462) (lf 1026915279751823404) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132995625029) (lf 1130496975293464602) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023651) (lf 127557309022288) (lf 2023651) (lf 2023651)) (lf 819740903416971292)))) (node (node (node (node (lf 1597573) (lf 119852807553035) (lf 1597573) (lf 1597573)) (node (lf 129204361715875) (lf 8265105209906579554348) (lf 129204361715875) (lf 129204361715875)) (node (lf 12618104422856315822162) (lf 138001461329958) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 974903)) (node (node (lf 647215) (lf 1117010363385823243) (lf 647215) (lf 647215)) (node (lf 3959873587) (lf 117653516124218) (lf 3959873587) (lf 3959873587)) (node (lf 6510321693) (lf 127555697967112) (lf 6510321693) (lf 6510321693)) (lf 3260681)) (node (node (lf 10256632915856606773254) (lf 1080949679992553500) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235326147) (lf 1080989262411497544) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132901) (lf 104465953882132) (lf 130307766132901) (lf 130307766132901)) (lf 3408193)) (node (node (lf 12819095707) (lf 117653516124200) (lf 12819095707) (lf 12819095707)) (node (lf 7449747535) (lf 9150639022727563657306) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090799) (lf 972878685991010346) (lf 132507192090799) (lf 132507192090799)) (lf 3162479))) (node (node (node (lf 4630814725) (lf 1080958476085461003) (lf 4630814725) (lf 4630814725)) (node (lf 11068316684945203691532) (lf 9150620983040286703660) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48934106603593) (lf 1130514568956166192) (lf 48934106603593) (lf 48934106603593)) (lf 141303956185305)) (node (node (lf 3288473609) (lf 1053967664244621323) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 1035945568885194810) (lf 1499191) (lf 1499191)) (node (lf 6376087631) (lf 7231790286609372577804) (lf 6376087631) (lf 6376087631)) (lf 3162391)) (node (node (lf 1515669) (lf 8634031075386093895708) (lf 1515669) (lf 1515669)) (node (lf 125358554259650) (lf 8412697198885266473044) (lf 125358554259650) (lf 125358554259650)) (node (lf 15638257831) (lf 8781415875692177211418) (lf 15638257831) (lf 15638257831)) (lf 3490125)) (node (node (lf 11208532131) (lf 1008923970718318632) (lf 11208532131) (lf 11208532131)) (node (lf 7583965257) (lf 1130493675550572552) (lf 7583965257) (lf 7583965257)) (node (lf 132507192074449) (lf 7969930285327948841008) (lf 132507192074449) (lf 132507192074449)) (lf 3539315))) (node (node (node (lf 40134926016521) (lf 117653516009483) (lf 40134926016521) (lf 40134926016521)) (node (lf 3154468903) (lf 1080963973643829302) (lf 3154468903) (lf 3154468903)) (node (lf 16711885015) (lf 138003609010270) (lf 16711885015) (lf 16711885015)) (lf 2105581)) (node (node (lf 1812127763) (lf 981870486713860124) (lf 1812127763) (lf 1812127763)) (node (lf 33539064422427) (lf 1117018059967332410) (lf 33539064422427) (lf 33539064422427)) (node (lf 1585320401457348696) (lf 7453232280287582666764) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195173)) (node (node (lf 120407060603027) (lf 8486511165991677591580) (lf 120407060603027) (lf 120407060603027)) (node (lf 48933703852041) (lf 9150666041026793046100) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630363545429098570) (lf 1044926384021225508) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3277145)) (node (node (lf 125905692565667) (lf 1117021358502264872) (lf 125905692565667) (lf 125905692565667)) (node (lf 102157552558725185994768402) (lf 138001461116940) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 974965) (lf 127556906319946) (lf 974965) (lf 974965)) (lf 3506557))) (node (node (node (lf 3020136461) (lf 126450682888203) (lf 3020136461) (lf 3020136461)) (node (lf 3288719401) (lf 8412697182392592056374) (lf 3288719401) (lf 3288719401)) (node (lf 121510733373595) (lf 7453115184498247565320) (lf 121510733373595) (lf 121510733373595)) (lf 3227907)) (node (node (lf 1220755) (lf 819740897981153308) (lf 1220755) (lf 1220755)) (node (lf 12819218590) (lf 1053959967663112264) (lf 12819218590) (lf 12819218590)) (node (lf 15772459235) (lf 882809989965053964) (lf 15772459235) (lf 15772459235)) (lf 3457325)) (node (node (lf 10537361557) (lf 1008900880973791272) (lf 10537361557) (lf 10537361557)) (node (lf 6241787979) (lf 8855473100950141190230) (lf 6241787979) (lf 6241787979)) (node (lf 9224444022773874507946) (lf 104465954029606) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3514795)) (node (node (lf 100067236438178) (lf 1116987273641410604) (lf 100067236438178) (lf 100067236438178)) (node (lf 51132995510293) (lf 909811794976522266) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056403) (lf 127558248546398) (lf 2056403) (lf 2056403)) (lf 954848888546885643))))) (node (node (node (node (node (lf 548869) (lf 1035913683047514123) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 1026915279751938092) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311307530437) (lf 1130525562596212762) (lf 119311307530437) (lf 119311307530437)) (node (lf 1126035161941164210) (lf 1044953873959813188) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 774698310208405636) (lf 1026937269984591883) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583703081) (lf 8412724203990356328502) (lf 7583703081) (lf 7583703081)) (node (lf 9224371956933029675162) (lf 7231871349203642138632) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3318163)) (node (node (lf 10537312389) (lf 8633895967397272535068) (lf 10537312389) (lf 10537312389)) (node (lf 2621500) (lf 1035947767908483144) (lf 2621500) (lf 2621500)) (node (lf 15504007331) (lf 7969876222341210996748) (lf 15504007331) (lf 15504007331)) (lf 3408183)) (node (node (lf 14832345229) (lf 981884780365135912) (lf 14832345229) (lf 14832345229)) (node (lf 6241787917) (lf 8486511200076538052698) (lf 6241787917) (lf 6241787917)) (node (lf 16175177901) (lf 999900283486847014) (lf 16175177901) (lf 16175177901)) (lf 3506533))) (node (node (node (lf 1597587) (lf 131950724382760) (lf 1597587) (lf 1597587)) (node (lf 1053937981793255562) (lf 8412697176895033917484) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16577667287) (lf 138001461362730) (lf 16577667287) (lf 16577667287)) (lf 16712130775)) (node (node (lf 1695889) (lf 1053962166686400523) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 128649974579258) (lf 12282388643) (lf 12282388643)) (node (lf 14832853205) (lf 7674755336560062316552) (lf 14832853205) (lf 14832853205)) (lf 3260685)) (node (node (lf 14429642899) (lf 1008892084880998428) (lf 14429642899) (lf 14429642899)) (node (lf 15235375299) (lf 1080992560946430024) (lf 15235375299) (lf 15235375299)) (node (lf 1062975421309026468) (lf 936849887629803542) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3547567)) (node (node (lf 15100797085) (lf 128649974579240) (lf 15100797085) (lf 15100797085)) (node (lf 1712335) (lf 9150639026026098540640) (lf 1712335) (lf 1712335)) (node (lf 1080995317913600174) (lf 104465954111536) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3408241))) (node (node (node (lf 10000375941) (lf 981884780365135883) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 954863182198292534) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287332425) (lf 1130534360165761072) (lf 53332287332425) (lf 53332287332425)) (lf 1121531562716496056)) (node (node (lf 11879456909) (lf 1080990361923141643) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 1035947767908483130) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245099679) (lf 1044916486805815308) (lf 122610245099679) (lf 122610245099679)) (lf 3326231)) (node (node (lf 1777849) (lf 8412679153700431380508) (lf 1777849) (lf 1777849)) (node (lf 125358554259588) (lf 8412724220483030745172) (lf 125358554259588) (lf 125358554259588)) (node (lf 132506789404901) (lf 936849887898239002) (lf 132506789404901) (lf 132506789404901)) (lf 3342673)) (node (node (lf 12013854883) (lf 1026940568519524392) (lf 12013854883) (lf 12013854883)) (node (lf 132506252353681) (lf 138001461084168) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 114361961480272) (lf 132507057856721) (lf 132507057856721)) (lf 3449251))) (node (node (node (lf 9664798852) (lf 125353654517818) (lf 9664798852) (lf 9664798852)) (node (lf 12819243183) (lf 8486457137089800208438) (lf 12819243183) (lf 12819243183)) (node (lf 1117015867454570708) (lf 1130522267282505802) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 210014640652382)) (node (node (lf 14161191059) (lf 6715389547731715719196) (lf 14161191059) (lf 14161191059)) (node (lf 11584825526706189451290) (lf 981901273039798344) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101305049) (lf 7969759128750899150860) (lf 15101305049) (lf 15101305049)) (lf 3309863)) (node (node (lf 981870491076804746) (lf 8634103132980131954716) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 6107553867) (lf 8855419057754612645974) (lf 6107553867) (lf 6107553867)) (node (lf 131407546245347) (lf 1044931881579446308) (lf 131407546245347) (lf 131407546245347)) (lf 3490139)) (node (node (lf 15369281669) (lf 8264961094718503436332) (lf 15369281669) (lf 15369281669)) (node (lf 14698602707) (lf 1130494776001740822) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 127558248497246) (lf 974931) (lf 974931)) (lf 3441023)))) (node (node (node (node (lf 286739) (lf 1116978477548142603) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 1116987273641525292) (lf 1400875) (lf 1400875)) (node (lf 990910679573217476) (lf 1130500274499485732) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023543) (lf 1044953874362466378) (lf 2023543) (lf 2023543))) (node (node (lf 253969) (lf 1117009263874179083) (lf 253969) (lf 253969)) (node (lf 97318457409680) (lf 8634103147273783115830) (lf 97318457409680) (lf 97318457409680)) (node (lf 1810525) (lf 828759097586614280) (lf 1810525) (lf 1810525)) (lf 3482023)) (node (node (lf 14295408773) (lf 954848888547131420) (lf 14295408773) (lf 14295408773)) (node (lf 5033730115) (lf 1026943867054456904) (lf 5033730115) (lf 5033730115)) (node (lf 1603345245797105732) (lf 8781587004781436207116) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3391803)) (node (node (lf 6375596059) (lf 119852807700520) (lf 6375596059) (lf 6375596059)) (node (lf 1495239061718728716) (lf 8486529214475047567450) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 7584211051) (lf 7969876236634862157862) (lf 7584211051) (lf 7584211051)) (lf 3457383))) (node (node (node (lf 872488965) (lf 94561892663307) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 9150566939844758159404) (lf 24741897609229) (lf 24741897609229)) (node (lf 16577716439) (lf 1130525563669954602) (lf 16577716439) (lf 16577716439)) (lf 16577650871)) (node (node (lf 1433759) (lf 1117012563684425818) (lf 1433759) (lf 1433759)) (node (lf 12013838485) (lf 1008922871206674490) (lf 12013838485) (lf 12013838485)) (node (lf 14832803997) (lf 5682263784414951669772) (lf 14832803997) (lf 14832803997)) (lf 3260687)) (node (node (lf 1237141) (lf 1080949679992668188) (lf 1237141) (lf 1237141)) (node (lf 5704851525) (lf 8265105231896812109908) (lf 5704851525) (lf 5704851525)) (node (lf 1612353544697692198) (lf 6494019610548032061466) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3457353)) (node (node (lf 1843345) (lf 981901273039798312) (lf 1843345) (lf 1843345)) (node (lf 14966972619) (lf 9150666049822886068324) (lf 14966972619) (lf 14966972619)) (node (lf 62129856716849) (lf 999900284157935664) (lf 62129856716849) (lf 62129856716849)) (lf 3506545))) (node (node (node (lf 13221666949) (lf 1053942377691824182) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693907596) (lf 1116992771199549494) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12691792317210438565960) (lf 16846225592) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 958557)) (node (node (lf 14026940553) (lf 1117021359777448042) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651925158) (lf 1026943867054456890) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008928926440472734) (lf 855768600991186956) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277083)) (node (node (lf 50031738724379) (lf 8265123215508996046876) (lf 50031738724379) (lf 50031738724379)) (node (lf 15436726466) (lf 9150593983432754987092) (lf 15436726466) (lf 15436726466)) (node (lf 1117024664621465828) (lf 936853186433122330) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3424597)) (node (node (lf 8338730055520019054755) (lf 1117012562409111592) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1080987069898670224) (lf 1130484879725854732) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132506789224625) (lf 130854635896942) (lf 132506789224625) (lf 132506789224625)) (lf 3187075))) (node (node (node (lf 352267) (lf 131948912001035) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 8043744286519220420662) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 1130525566220091472) (lf 52232909840411) (lf 52232909840411)) (lf 17249018097)) (node (node (lf 14161240211) (lf 7895981168451274506268) (lf 14161240211) (lf 14161240211)) (node (lf 4094124061) (lf 1053958868151468104) (lf 4094124061) (lf 4094124061)) (node (lf 17248821457) (lf 1044931879968833548) (lf 17248821457) (lf 17248821457)) (lf 3162411)) (node (node (lf 33537051025421) (lf 9150638988642703196188) (lf 33537051025421) (lf 33537051025421)) (node (lf 129207314768067) (lf 8634085150467459645526) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962027) (lf 882809991575666724) (lf 131407411962027) (lf 131407411962027)) (lf 3244383)) (node (node (lf 88858040197222780681601030) (lf 954857684640153644) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698569875) (lf 1130517865746268182) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 972885284402954308) (lf 679987) (lf 679987)) (lf 85764591550475)))) (node (node (node (node (lf 1138821) (lf 3892641803) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 8855392013067104190508) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990910679573102740) (lf 1130500274633703462) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8121147447) (lf 8781650092559614853200) (lf 8121147447) (lf 8121147447))) (node (node (lf 385035) (lf 1035945571368353878) (lf 385035) (lf 385035)) (node (lf 131953275027600) (lf 9150639002936354357302) (lf 131953275027600) (lf 131953275027600)) (node (lf 6241869853) (lf 1044931879700398088) (lf 6241869853) (lf 6241869853)) (lf 3178761)) (node (node (lf 14295474325) (lf 1026906483658801180) (lf 14295474325) (lf 14295474325)) (node (lf 1614019) (lf 1117015860944044104) (lf 1614019) (lf 1614019)) (node (lf 128108474425541) (lf 855774099086278676) (lf 128108474425541) (lf 128108474425541)) (lf 3522875)) (node (node (lf 1564831) (lf 131948912001064) (lf 1564831) (lf 1564831)) (node (lf 1695823) (lf 8855473103149164445786) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 7969786166841337839658) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3457387))) (node (node (node (lf 1409392645) (lf 1008900880973791243) (lf 1409392645) (lf 1409392645)) (node (lf 11068316686594672508964) (lf 9150593961442522431532) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 9076798002144061571222) (lf 138001058758704) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 206716307161204)) (node (node (lf 1187857) (lf 1080987063388209163) (lf 1187857) (lf 1187857)) (node (lf 101167016476820) (lf 1117009263874179130) (lf 101167016476820) (lf 101167016476820)) (node (lf 6510338135) (lf 6493920523659648335884) (lf 6510338135) (lf 6510338135)) (lf 3195157)) (node (node (lf 1515671) (lf 8265096193911231774748) (lf 1515671) (lf 1515671)) (node (lf 97926681115941660810297348) (lf 8855401042256591503444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 7969759136447480545306) (lf 16040927463) (lf 16040927463)) (lf 3391821)) (node (node (lf 2885984291) (lf 1080980466318344232) (lf 2885984291) (lf 2885984291)) (node (lf 16040845519) (lf 137997837049864) (lf 16040845519) (lf 16040845519)) (node (lf 202317723467824) (lf 1071961176730878000) (lf 202317723467824) (lf 202317723467824)) (lf 3424627))) (node (node (node (lf 188423) (lf 4832313355) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 1026920777310076982) (lf 3288719403) (lf 3288719403)) (node (lf 14564384981) (lf 138002669486160) (lf 14564384981) (lf 14564384981)) (lf 2105595)) (node (node (lf 1204243) (lf 85765799608348) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 1117015860944044090) (lf 16711622839) (lf 16711622839)) (node (lf 53332690051153) (lf 855774098549407756) (lf 53332690051153) (lf 53332690051153)) (lf 3473693)) (node (node (lf 85232590957989897410068490) (lf 8855419025868775440412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933703852101) (lf 9150621005030519259220) (lf 48933703852101) (lf 48933703852101)) (node (lf 136355549880548) (lf 1044949473094664218) (lf 136355549880548) (lf 136355549880548)) (lf 3424599)) (node (node (lf 55528088969221) (lf 1117018059967332392) (lf 55528088969221) (lf 55528088969221)) (node (lf 5839167571) (lf 792710508083281932) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107209818288) (lf 936859785516154954) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3416479))) (node (node (node (lf 1400971) (lf 117657073008712) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715651750) (lf 8634040096878999814198) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12765561280206010400794) (lf 5460866824533992112136) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3162371)) (node (node (lf 10182981046450943836164) (lf 8633850931400998748188) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015575691422) (lf 1008923970718318664) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181475939) (lf 936849886958714892) (lf 7181475939) (lf 7181475939)) (lf 3326251)) (node (node (lf 10478164998020038606860) (lf 94562832187432) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1053962173196812426) (lf 8634103164865969160278) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9224444023324234498218) (lf 828759099599880230) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3408225)) (node (node (lf 100617059360931) (lf 1035922479140782124) (lf 100617059360931) (lf 100617059360931)) (node (lf 51133264076869) (lf 1130500273828397082) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023635) (lf 1071971073275052112) (lf 2023635) (lf 2023635)) (lf 85765799510027)))) (node (node (node (node (lf 1204363) (lf 123151745089547) (lf 1204363) (lf 1204363)) (node (lf 783720904639398026) (lf 8486466138791496826924) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12618104419557713788950) (lf 1130514568285077542) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 7986798679)) (node (node (lf 81605370723245044590002182) (lf 1008926169741606923) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691405331) (lf 119852807815226) (lf 3691405331) (lf 3691405331)) (node (lf 761941) (lf 1071961174046523400) (lf 761941) (lf 761941)) (lf 3293449)) (node (node (lf 10256777031044682629126) (lf 1116978477548388380) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1663171) (lf 1117018059967332424) (lf 1663171) (lf 1663171)) (node (lf 128108474179749) (lf 936849887495585812) (lf 128108474179749) (lf 128108474179749)) (lf 3440961)) (node (node (lf 14966579355) (lf 119852807815208) (lf 14966579355) (lf 14966579355)) (node (lf 6375989323) (lf 9150666044325327929434) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 999900283755282474) (lf 131407411994831) (lf 131407411994831)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 1116987273641295883) (lf 9463472261) (lf 9463472261)) (node (lf 11068316686594672459788) (lf 8855491092258906521644) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 66526426882133) (lf 1130517867491098672) (lf 66526426882133) (lf 66526426882133)) (lf 141303956185273)) (node (node (lf 5435957257) (lf 1080989262411497483) (lf 5435957257) (lf 5435957257)) (node (lf 30239992635415) (lf 1053959967663112250) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376087583) (lf 7453151215494289850380) (lf 6376087583) (lf 6376087583)) (lf 3211543)) (node (node (lf 1777813) (lf 8855392004271011168284) (lf 1777813) (lf 1777813)) (node (lf 116561454579844) (lf 8486484175180238897236) (lf 116561454579844) (lf 116561454579844)) (node (lf 15504007335) (lf 7674638252865355120666) (lf 15504007335) (lf 15504007335)) (lf 3539277)) (node (node (lf 11476967587) (lf 1035945568885194792) (lf 11476967587) (lf 11476967587)) (node (lf 7584096337) (lf 1130494775062216712) (lf 7584096337) (lf 7584096337)) (node (lf 132507192074417) (lf 1044949474571059248) (lf 132507192074417) (lf 132507192074417)) (lf 3252619))) (node (node (node (lf 9740061023700435124228) (lf 119852807700491) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449468971) (lf 1116992771199664182) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930389) (lf 16846225598) (lf 136904298930389) (lf 136904298930389)) (lf 2105565)) (node (node (lf 5570256915) (lf 1008892084880736284) (lf 5570256915) (lf 5570256915)) (node (lf 32439015923739) (lf 1117019159478976570) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401323098192) (lf 828755799320117260) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3162407)) (node (node (lf 120407194820755) (lf 8634085118581622439964) (lf 120407194820755) (lf 120407194820755)) (node (lf 1477229061658452036) (lf 8265123247394833252438) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 1630363545429098538) (lf 7969759141945038684196) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3359067)) (node (node (lf 15369281699) (lf 1117024657037197352) (lf 15369281699) (lf 15369281699)) (node (lf 14430150867) (lf 1130514566540247052) (lf 14430150867) (lf 14430150867)) (node (lf 958563) (lf 972891881070067792) (lf 958563) (lf 958563)) (lf 3539325))) (node (node (node (lf 80999653353768227677749252) (lf 128649974579211) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288703017) (lf 8486484158687564480566) (lf 3288703017) (lf 3288703017)) (node (lf 122610245066955) (lf 7674476113383164837896) (lf 122610245066955) (lf 122610245066955)) (lf 3252619)) (node (node (lf 14295408787) (lf 7822239228152575868956) (lf 14295408787) (lf 14295408787)) (node (lf 105015575691422) (lf 1080981565829988424) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789635) (lf 909831587729326092) (lf 15369789635) (lf 15369789635)) (lf 3522861)) (node (node (lf 10537361549) (lf 1053936877918584872) (lf 10537361549) (lf 10537361549)) (node (lf 5436432397) (lf 9150621006130030886998) (lf 5436432397) (lf 5436432397)) (node (lf 16175177963) (lf 882806693175001126) (lf 16175177963) (lf 16175177963)) (lf 3375461)) (node (node (lf 126455515504802) (lf 954857684640268332) (lf 126455515504802) (lf 126455515504802)) (node (lf 102762974726248130400632900) (lf 1130514567479771162) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056371) (lf 130857454518382) (lf 2056371) (lf 2056371)) (lf 963856087935844363))))) (node (node (node (node (node (lf 155659) (lf 1053928081825431563) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 1035922479140896812) (lf 26940786663433) (lf 26940786663433)) (node (lf 117112149942421) (lf 138004279803930) (lf 117112149942421) (lf 117112149942421)) (node (lf 991349) (lf 7969930299621600002122) (lf 991349) (lf 991349))) (node (node (lf 774704907479523466) (lf 1035944469373550603) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 91882494582086001678942224) (lf 8486511180285328752694) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9224371956933029609626) (lf 7674593206973476683784) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326211)) (node (node (lf 1286293) (lf 8855256896282189807644) (lf 1286293) (lf 1286293)) (node (lf 2621488) (lf 1053962166686400584) (lf 2621488) (lf 2621488)) (node (lf 15772442819) (lf 7969903243938975268876) (lf 15772442819) (lf 15772442819)) (lf 3424567)) (node (node (lf 990878240020267148) (lf 1053942375476805672) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6241689613) (lf 8634085152666482901082) (lf 6241689613) (lf 6241689613)) (node (lf 15906676909) (lf 127555698212902) (lf 15906676909) (lf 15906676909)) (lf 3539301))) (node (node (node (lf 1597603) (lf 136347495235595) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 8486484153190006341676) (lf 1417261) (lf 1417261)) (node (lf 14564384919) (lf 1130514568553513002) (lf 14564384919) (lf 14564384919)) (lf 16712130743)) (node (node (lf 1302667) (lf 1053962168901124186) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 131948912115770) (lf 12282388627) (lf 12282388627)) (node (lf 14832853149) (lf 1044949471886704648) (lf 14832853149) (lf 14832853149)) (lf 3162383)) (node (node (lf 14429905047) (lf 1026906483658915868) (lf 14429905047) (lf 14429905047)) (node (lf 1613893) (lf 1117021358502264904) (lf 1613893) (lf 1613893)) (node (lf 1062977070777794724) (lf 127555698081814) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3260741)) (node (node (lf 1843359) (lf 131948912115752) (lf 1843359) (lf 1843359)) (node (lf 14966989007) (lf 9150666047623862812768) (lf 14966989007) (lf 14966989007)) (node (lf 1080995317645164718) (lf 882806693846089776) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 3441009))) (node (node (node (lf 11074117765) (lf 981884783653765174) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 981884780365168694) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769429) (lf 12752191605) (lf 66526963769429) (lf 66526963769429)) (lf 1153058409375531192)) (node (node (lf 14026940557) (lf 1117019159478976523) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 1053962166686400570) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008928926708973774) (lf 8781316788803793485836) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162395)) (node (node (lf 14564139145) (lf 8486466129995403804700) (lf 14564139145) (lf 14564139145)) (node (lf 15503909059) (lf 8486511196778003169364) (lf 15503909059) (lf 15503909059)) (node (lf 136904835916005) (lf 127555698114586) (lf 136904835916005) (lf 136904835916005)) (lf 3342675)) (node (node (lf 15235080355) (lf 1035947767908483112) (lf 15235080355) (lf 15235080355)) (node (lf 131956429430990) (lf 1130514566271811592) (lf 131956429430990) (lf 131956429430990)) (node (lf 132507057856689) (lf 118760007991384) (lf 132507057856689) (lf 132507057856689)) (lf 3473785))) (node (node (node (lf 1138699) (lf 126450682773515) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 8634031089679745056822) (lf 16040468655) (lf 16040468655)) (node (lf 1794139) (lf 1130525565817438282) (lf 1794139) (lf 1794139)) (lf 25636552814)) (node (node (lf 10403111059) (lf 774704901707366428) (lf 10403111059) (lf 10403111059)) (node (lf 1414162721943142426) (lf 1008922871206674504) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305041) (lf 828759097855049740) (lf 15101305041) (lf 15101305041)) (lf 3424553)) (node (node (lf 981871590588432522) (lf 8855464061865049227292) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 7181393995) (lf 9150566962934502342742) (lf 7181393995) (lf 7181393995)) (node (lf 131407546245323) (lf 104465954013220) (lf 131407546245323) (lf 131407546245323)) (lf 3539291)) (node (node (lf 1026915284114751620) (lf 8855256905078282829868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430134467) (lf 1130496975025029142) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 1071978769453793374) (lf 974899) (lf 974899)) (lf 3473791)))) (node (node (node (node (lf 548883) (lf 1116978478823964700) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 7896161321232462676012) (lf 58827831877675) (lf 58827831877675)) (node (lf 990910679573217428) (lf 138001058660388) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 991351) (lf 1044957172897398858) (lf 991351) (lf 991351))) (node (node (lf 647185) (lf 1117009265149542484) (lf 647185) (lf 647185)) (node (lf 131953275027628) (lf 9150611981338590085174) (lf 131953275027628) (lf 131953275027628)) (node (lf 6510321755) (lf 7231916385199915925512) (lf 6510321755) (lf 6510321755)) (lf 3514795)) (node (node (lf 1745045) (lf 963856087936090140) (lf 1745045) (lf 1745045)) (node (lf 5570601027) (lf 1035951066443415624) (lf 5570601027) (lf 5570601027)) (node (lf 1603345245797105700) (lf 1044953870201716748) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3440955)) (node (node (lf 6375596055) (lf 123151745237032) (lf 6375596055) (lf 6375596055)) (node (lf 1495245659191197708) (lf 8634103167064992415834) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 7584211047) (lf 7969930279830390702118) (lf 7584211047) (lf 7584211047)) (lf 3359083))) (node (node (node (lf 1409359877) (lf 94567328710700) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 8412724198492798189612) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967038103) (lf 138004279935018) (lf 14967038103) (lf 14967038103)) (lf 1117028512710705334)) (node (node (lf 1695903) (lf 1026943867054456843) (lf 1695903) (lf 1695903)) (node (lf 12416491669) (lf 1026937269984591930) (lf 12416491669) (lf 12416491669)) (node (lf 1826911) (lf 6051198665889813790732) (lf 1826911) (lf 1826911)) (lf 3293455)) (node (node (lf 12416376981) (lf 1116978477548503068) (lf 12416376981) (lf 12416376981)) (node (lf 6778593349) (lf 8412679184486756958292) (lf 6778593349) (lf 6778593349)) (node (lf 15638257891) (lf 828755800259641370) (lf 15638257891) (lf 15638257891)) (lf 3490121)) (node (node (lf 123155906789520) (lf 1008922871206674472) (lf 123155906789520) (lf 123155906789520)) (node (lf 16040714443) (lf 9150639029324633423974) (lf 16040714443) (lf 16040714443)) (node (lf 202317723713616) (lf 127555698294832) (lf 202317723713616) (lf 202317723713616)) (lf 3539313))) (node (node (node (lf 13221798021) (lf 1080963973643681803) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 954863182198407222) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12691900407449987498056) (lf 138004682702958) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 958525)) (node (node (lf 1450129) (lf 1117024657037197323) (lf 1450129) (lf 1450129)) (node (lf 9076653869361651925142) (lf 1035951066443415610) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1004422578034032798) (lf 7453178237092054122508) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3293467)) (node (node (lf 50031738740763) (lf 8412697168098940895260) (lf 50031738740763) (lf 50031738740763)) (node (lf 15436792002) (lf 8634103163766457532500) (lf 15436792002) (lf 15436792002)) (node (lf 131957033582820) (lf 7674755346455666966554) (lf 131957033582820) (lf 131957033582820)) (lf 3473749)) (node (node (lf 1351717) (lf 1080987063388209192) (lf 1351717) (lf 1351717)) (node (lf 1080987069898670224) (lf 1130488178260787212) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9445818464107210014928) (lf 909834889216999492) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3219847))) (node (node (node (lf 614411) (lf 136347495383051) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 8265105215404137693238) (lf 12819226791) (lf 12819226791)) (node (lf 12765570287955625001034) (lf 1130534362313244752) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 17249018081)) (node (node (lf 7748434236364146507923) (lf 8043555121041219354652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499757) (lf 1080980466318344264) (lf 499757) (lf 499757)) (node (lf 9445746397716005191888) (lf 104465953816588) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3195179)) (node (node (lf 51129237020685) (lf 9150666010240467468316) (lf 51129237020685) (lf 51129237020685)) (node (lf 981897982089117834) (lf 8855446079352376918102) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407411765419) (lf 972881984123240484) (lf 131407411765419) (lf 131407411765419)) (lf 3277151)) (node (node (lf 88859811084653856798556166) (lf 963864884029112364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8043744303020015894674) (lf 1130494776270176282) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13651122103079349665842) (lf 127556503715908) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 774704900767711243)))) (node (node (node (node (lf 1204357) (lf 9328721960) (lf 1204357) (lf 1204357)) (node (lf 129204361732267) (lf 9150539918246993887276) (lf 129204361732267) (lf 129204361732267)) (node (lf 1761367) (lf 101166210785318) (lf 1761367) (lf 1761367)) (lf 974951)) (node (node (lf 385055) (lf 1053959967663112203) (lf 385055) (lf 385055)) (node (lf 131953275011216) (lf 9150666024534118629430) (lf 131953275011216) (lf 131953275011216)) (node (lf 6510321749) (lf 104465953783816) (lf 6510321749) (lf 6510321749)) (lf 3211529)) (node (node (lf 14295408773) (lf 1035913683047759900) (lf 14295408773) (lf 14295408773)) (node (lf 13624713411) (lf 1035953265466703944) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425509) (lf 828753600833699860) (lf 128108474425509) (lf 128108474425509)) (lf 3350935)) (node (node (lf 1826975) (lf 136347495383080) (lf 1826975) (lf 1826975)) (node (lf 5436465227) (lf 9150621008329054142554) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090855) (lf 104465954062378) (lf 132507192090855) (lf 132507192090855)) (lf 3506539))) (node (node (node (lf 2483134469) (lf 1026915279751708683) (lf 2483134469) (lf 2483134469)) (node (lf 11068262641749675245580) (lf 8634103141776224976940) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1777753) (lf 104465416757296) (lf 1777753) (lf 1777753)) (lf 1693419988264583256)) (node (node (lf 1140957193) (lf 1117015860944044043) (lf 1140957193) (lf 1140957193)) (node (lf 11946721428) (lf 1008923970718318650) (lf 11946721428) (lf 11946721428)) (node (lf 6510338079) (lf 828743704692031500) (lf 6510338079) (lf 6510338079)) (lf 3227925)) (node (node (lf 1777815) (lf 8412670146501176623132) (lf 1777815) (lf 1777815)) (node (lf 125908377182403) (lf 9150548947436481200212) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777063) (lf 8191120065332397817882) (lf 131407277777063) (lf 131407277777063)) (lf 3440973)) (node (node (lf 2886000675) (lf 1117009263874179112) (lf 2886000675) (lf 2886000675)) (node (lf 1712209) (lf 16845881461) (lf 1712209) (lf 1712209)) (node (lf 132507192107185) (lf 7674728336952530599984) (lf 132507192107185) (lf 132507192107185)) (lf 3473779))) (node (node (node (lf 319495) (lf 116553870163979) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 1035927976699035702) (lf 3288719399) (lf 3288719399)) (node (lf 136904298930391) (lf 118760007442520) (lf 136904298930391) (lf 136904298930391)) (lf 2056429)) (node (node (lf 1543675923) (lf 85766739132444) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 1053967664244621370) (lf 16711622839) (lf 16711622839)) (node (lf 53332690018385) (lf 7969732107153134878732) (lf 53332690018385) (lf 53332690018385)) (lf 3490077)) (node (node (lf 87421711769747) (lf 9150566931048665137180) (lf 87421711769747) (lf 87421711769747)) (node (lf 44535120437257) (lf 8855491114249139077204) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 8781650062872800903194) (lf 1925227) (lf 1925227)) (lf 3490135)) (node (node (lf 10773096719422698307588) (lf 1080990361923141672) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6107603027) (lf 1130500272888872972) (lf 6107603027) (lf 6107603027)) (node (lf 9445818464106941382832) (lf 972888582535184458) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3441021))) (node (node (node (lf 1663115) (lf 123151745351691) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 9150548930943806783542) (lf 1450033) (lf 1450033)) (node (lf 12765570287405265141786) (lf 6272523563778688778248) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195139)) (node (node (lf 1243039678052057092) (lf 8855211860285916020764) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12819284142) (lf 1026938369496236104) (lf 12819284142) (lf 12819284142)) (node (lf 7181492323) (lf 972878683977744396) (lf 7181492323) (lf 7181492323)) (lf 3375405)) (node (node (lf 85837127663780156267462668) (lf 954857684640038952) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8634058124478159274122) (lf 9150611998930776129622) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234301610) (lf 7453277330577507614758) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440993)) (node (node (lf 127005875298467) (lf 1053936877918699564) (lf 127005875298467) (lf 127005875298467)) (node (lf 51133264076821) (lf 138001058578458) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023603) (lf 127557845893208) (lf 2023603) (lf 2023603)) (lf 85771235573788)))) (node (node (node (node (lf 1335435) (lf 126450682626059) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 8855401020266358947884) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564384979) (lf 1130517866820010022) (lf 14564384979) (lf 14564384979)) (lf 7986798647)) (node (node (lf 1187979) (lf 1008926172627337306) (lf 1187979) (lf 1187979)) (node (lf 1499315) (lf 123151745351738) (lf 1499315) (lf 1499315)) (node (lf 6241820701) (lf 7453367386077380771848) (lf 6241820701) (lf 6241820701)) (lf 3326217)) (node (node (lf 10256777044238822162438) (lf 954848888547246108) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1728707) (lf 1053968763756265544) (lf 1728707) (lf 1728707)) (node (lf 1062977070778040516) (lf 127555698065428) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3473729)) (node (node (lf 12819095703) (lf 123151745351720) (lf 12819095703) (lf 12819095703)) (node (lf 7449731147) (lf 8634103170363527299168) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 7969876238833885413418) (lf 131407411994799) (lf 131407411994799)) (lf 3309935))) (node (node (node (lf 10000343173) (lf 1116987274916986924) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 9150638997438796218412) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287348809) (lf 972874284387729456) (lf 53332287348809) (lf 53332287348809)) (lf 1153058410315186392)) (node (node (lf 5436219409) (lf 1117018059967332363) (lf 5436219409) (lf 5436219409)) (node (lf 65424633159703) (lf 1117010363385823290) (lf 65424633159703) (lf 65424633159703)) (node (lf 105784551419033653416149022) (lf 7674512144379207122956) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227927)) (node (node (lf 14564139157) (lf 9150539909450900865052) (lf 14564139157) (lf 14564139157)) (node (lf 125357547602052) (lf 8634058127770183745620) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911015) (lf 8191147086930162090010) (lf 16040911015) (lf 16040911015)) (lf 3178833)) (node (node (lf 12013838499) (lf 1080981565829988392) (lf 12013838499) (lf 12013838499)) (node (lf 62128917192777) (lf 1130496974085505032) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363537) (lf 1071984266475061296) (lf 141303419363537) (lf 141303419363537)) (lf 3375481))) (node (node (node (lf 9740205138888510980100) (lf 119856096297018) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 8043735279319965663286) (lf 7449468967) (lf 7449468967)) (node (lf 15101272277) (lf 138004682752110) (lf 15101272277) (lf 15101272277)) (lf 1941725)) (node (node (lf 10134659219) (lf 1026906483658653724) (lf 10134659219) (lf 10134659219)) (node (lf 1414163272303001642) (lf 1117021358502264890) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 15101321437) (lf 855777397084340236) (lf 15101321437) (lf 15101321437)) (lf 3211559)) (node (node (lf 711654513434574986) (lf 8855446047466539712540) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1477229061188648968) (lf 8412697199984778100822) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1630363545428901930) (lf 828759099465662500) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3391835)) (node (node (lf 11611185285) (lf 819749694074175532) (lf 11611185285) (lf 11611185285)) (node (lf 14698586323) (lf 1130522263121756172) (lf 14698586323) (lf 14698586323)) (node (lf 958547) (lf 127557308973136) (lf 958547) (lf 958547)) (lf 3359103))) (node (node (node (lf 95118293049477) (lf 128652189450312) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695672361) (lf 8634058111277509328950) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610245001371) (lf 828752500516749320) (lf 122610245001371) (lf 122610245001371)) (lf 3260675)) (node (node (lf 10537312403) (lf 8043600157037493141532) (lf 10537312403) (lf 10537312403)) (node (lf 105015575691422) (lf 1117010363385823304) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789603) (lf 936853185493598220) (lf 15369789603) (lf 15369789603)) (lf 3178801)) (node (node (lf 14832345243) (lf 1080958476085461032) (lf 14832345243) (lf 14832345243)) (node (lf 5033730061) (lf 9150639020528540401750) (lf 5033730061) (lf 5033730061)) (node (lf 15906726117) (lf 909828290939273254) (lf 15906726117) (lf 15906726117)) (lf 3391845)) (node (node (lf 126456052375714) (lf 963864884029227052) (lf 126456052375714) (lf 126456052375714)) (node (lf 102762974726248130400632852) (lf 936833392740794394) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859795) (lf 7969903274725300846660) (lf 1859795) (lf 1859795)) (lf 981870486713761803))))))
set_option maxRecDepth 524288 in
private def p30942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25f63248273075216ec2d248138fc21f7c76546b58d6a1f3c34b48119e0209dc32585fd0caa195c3248f231eb2313c12c8c0f12e625e44be8813102216342c9897f1d26175478e8bcb1eda3c1c1594bcb829e1bfc05d8bca9edb2fcc2ac8bfc981f3cc47918c190406081c6078bc31ed7032479b4f6984e60bea7b1c14f097a30127acc2731e113d0e1d480b29e0f03847834f15842a027478a86ee8ddb1f343764f2385a60bda779c64b0c923a4c613467d80ae096404e86ab0cfa1b8479e8ef29def01d41358649044a06c47914bd18f7a1b8234cc7bd0d312ef602b82071eb128f677b8f311e862ef462786570caa192c3248be51ec606240c5818f17de308478480731daa3c7c72b80b104d6009478c8bd10baa307c6098377045616b460e855914793d0e324806700d601b45f78c1303363d0a7b1cf3117ca3d8c02a8c4f1ece096404e86ab0cfa1afc17b82bb02353d9e3258649073e3a4c60e412180aa02747968120977b02ec0a08bbc9ec7035406d8f629ecb1f843854f639e0e2fba7b0c0af05fd3d7e32586491ebb01dc1b94f5b88322d8a7acc02f00b91a863e786a08dff1bfc1434f5785763bca723c5ef0ca6391c3d84f558cd23d4e3298e470fbd31b6717877c97a73a3c6364679808e02020f8c06f0cf2015c0cf8e8f185a063404e86ab0cfa0bdc37082bb03e119e605d8133177d0036113806f00ae1aa435586790cfa1b2437081f103de0aec0068ee705fe054c054816900f6021c5e94f5180da015c0db8f49042a1b7c3e786ee9e8b015c7a44e8f87623d125e3cc1d178e3d2405d8e8e9e9f02e411782869e9b196401e803f030d3d1e1d18f468d13027434486b09e971aac04e4f49836e07ba7a3c0710c9619241b94f458c963cea7a1ced504d63d0601182249e7f09ac1124f3d85760bda79dc42f099d3ce63258649073e3a4c61d4ef180e63bc279bc04100c93cd603b8f33874602ca798c1950e011a06340809c9e5f1ef435f4f2d8d7e1ef435546818d021ab2380c26f05f51a1634287009e5701ac0368bf29e532fd40c58be897cf2fcc0c58be69e4f1f3435d4f2580ba3bbe04e8eef0d291b363ce86cc8d031a04360811a9e47095c02b809d0d5619f417b86e1057607b2790c18b02353c7e0be8f0e9e3b17f409c82b28dbb1f3436e4f1b8f9e1b2278cc6570c920934128807504d63c5e0de82249e2b1f3c3544f13832a3c4613282fa9e1f192c786c07302c53c2e050828c9e13065417d4f0783363b52782c6c10f3a1b8a781c7cf0d69313e17b82d3189d3c063248ef980ea3be277fc6850dc93bf63f187918faa1e4277dc6e5013a1a143574ef18c963bc277cc26b04413bde16482f69deb1a8c35bc67d0d6e03ca779c1b703d93bc607381668dff027437f8eef8f9a1a9a776c64b0c920e74775ce9318d53ba622c84349dcf028405182fe9dcb09bc771c1bb03f53b8616a86409dbf09bc76ec1bb03f93b6e3f387a98b621a3634687a89db3183c718c6671c6218ca76bc0431cb13b563258e3380e6059a17cc60f1c650bde17c80ad05ed1dde32482730b5202bc17d470988960efc3bb46918d221c22769c4530c853b460e281c70c093b3e38c83049d9b049c1684173829a05ca765c60f0cd13a96752870a8d171f0c345871d06053b2614f82b29d8f189c16a86428d1f1de43478ec58e420c12751c66d1d453b0e0e080288d271a4c38c4ec1837a011c0f34ebf87ba114c7554ebd8c3619a275dc30505863ae638c87038fc21c0a75bc0b109993ad616c82b29d671364758c74b0faa1dd2757c3dd08aa3ab62568eab8212103a3dac7b50bdd1d363e2874c9d531d943bd87129d4f1d243aec7e10eb93a963f087be9d47152431f4ea1819e0a3274fc68b0e0e0b0a3a9c7e10ea53a76135821c9d371174337863e8eef18cc26c83d18f861f143bb43c7878e02941e84e998c360b0274bc60b08760f541fe4e95802e009419e4e61863a3982749c07707560c741bb46478cde191a748c66f0ce21552747c2870dba1f3437f4e8d814202942654e8b869a18a41a54e898f3a1b02743c34d1d0b14bc29c86049d0702ac0144e818c12144c73fc6530f021f143eb41c1837e07043024e7d8c520eac1a64e7b87560d2a73cc3b5016539de07283ee9ceb17cc2ff84349ce7188c3224e71855a18125e5c4671cae2f2a3b4c7cd0ed139be1d383ce9cdb02b40d74e6b81960192734c0cf0529399e07d8e6583b200a2731c2670b4d398603b83ab06dd397e2f884351cbd13b627684e70cc12f2e5e3846d1795397e3248abc9cbb10d43148e5a9cab01dc18b8e549cb70e94264c3150699131e26480af098d396606680649caf065c27083a7099539561d1836e9ca70e941a54e518ca60c0c3e987d50e35393e0f281dd0051393624983671c9711bc724c6530eba391e3f087d09c8b09b41104e4383860872720c6070c6a143c71fc7c10eff1f543bf4e3d846a38ee32986fb0f561f6271cc49306ce11d271bc60302220aca71ac48f08e138ce31a86671c631efc717c7e10fbd38b633782d71c57118c3214b35966a2d2c21e8b6e966b11042238b349c53181c30a86369c4f0ba4178891a9c4b0f841f180289c470a042da4e218536387e17482de9c3b12641c44e1b9c3629442258a6e9c3711042218a529c330a0411a4e1783d6082a319c6070c65) (ReplayFast.packedGroup 6 0x3a3c5f580db03163cb604e8f2d02393bbe1db8fa90caa195c3248fbf1dde094c2d285a90a6a1762777cfa91f7e192c3248fc11dde3a4c1cb8c529f8306247b44eef857e192c0c48fa9099e01ac0298c1b1872081c747842117d631640c5835b1ddd3efe32482670b4a16f47898c5c9f7b192c72b8c549f73114419e4fb18c9619241bbc07706ed3ea61d882be9f43096412f8c149ec7192c72b8c3c98e709c463985a497db09c429f4bd397a62fb277dc0530a52170c1038efa98e716a429b85d898d70624029864b1d1e0ec45f28fa9099d319e06780b2985b195432b864904da16942d4853506e6176215fc64b0c923a4c63582bf017631047898c5a984309847d042bf857e31ac6398c67073e316c7cc8c2d0ab23d8c7988c209ec70afc6358c731f3230b4035814b0c923e9462082070cfa3d8c4c94fa583123c427ccc1891ee309ac17d4f6d814a0a5251eca3d18313cae15d82fe9ddb01dc1d180d3016531ae324864b1d2611b415f8eed031a01ac6358f711e56309c629826f04ca2f3c7b64f2b9ee211b47954bcf81762f3a7b8c46d03120bec6294f6d983a30ec7adc2070cf93cae1358c5297af02ec05b8bd6979f3c4c61d43738cae192403a8221044a02cc0de8372857f0afc7d8827318b50afe3258649057e2f3a62fc22910212f3e2368f5918a50dce0638250857f01dc1d783728313192405680af0322062405d80b7017a0afc5fa8bcf18023d1c3858f6c857f06540cb8c5b1f3202b405782bf0a7e3cac7af8197032a064c32585f10c9217ec5f58c5f18a615647b884351eb631627b8c195015e062405e8f7118a93e6615f81951f293dc605084e907913cae0cb8195031202f405b8c5b18aa2f6c2368f7083130afc05780ad0c9619240c48e930a7e3db20c4c191057e3e047958189015e02b40298fb9032606540cb8fbb1f4a027435487cf0d921cc429f8fbd0c92192c7498c2518be2fac06d815505da0b745db8c5b18a63e641b44fbd82a6036c5f54f1d9d263c72358c6b101393ee60ca81971f713eee7ca825d0a7e317a618cef3073e30c27d2c0af015a192c324853f1dda3e943574eeb8c9619247754fb98c96192462d8e9308da314a7dbcc2504ba317a7d9c05302393db615f8f81032230260b18f6d18110da62ac83689f5b0aec0fd4fab989e317a7d4c41701b604723a0c6990e8114fe324853e9f33128433183130622391a7cacf8118493e26353809c9ee33d1c6294f2f9f52309277dc53518851f7e3258649073a3e8a372cc5f04be306a357ce9318cd0afe0c982be8b873bec0f742bf857e02b47848bea8603156461242bf832202b40cb82bf1e122fe215fc06b1f5a02b47d882bf040e08147848189014202b40298f711872304462e828d052a3e647c485bd1e5e089c6128bdb18be096c05b83a11e290afe0568fb11f5a02bc053864b0c923ecc2e18f9518920afc15e8f7101b6014c35781ef0dca1dc43678c53073a11b418046cf8c96192474946af815e14a43ef83508d0704542094301976e01ac0c480530d5e1a0c367809d02a602ec0b482f11f560c04009871b06220c4c3d9c7d50f6617ba7cacf710312014c7db8f9503d93ede05780ad014e192c32485c384ae096c12f8c39184a317c1128fa10b4a009c5ed85c306ee31547dac37d18a53ece0568f089f2b1b943b886c31f293ec67848c5a9f5f173414a4fad815a3c2460d4eef9dde018a7d5c0a1014e00ac016808317b53dc605680a70c9206c40db8f709f53095461c4fa785a60b3a7d2c0af015a19241cf8c730a7f14fc2d44fa39d26314a776c3a11dd93cbe7cc8c25015e028405680a70c96192414a85bd18be15641b98c529e2f3cbc36546f38ee21bca606c649181a308c03a8f169f3306f47cc4fa180e2192412082209f3f099c2e74f9d8d6a03ca7c0c0751f013e6e062828c9f33192403a823f04453e5e02980b700fa017c351c6990d453e5606d811a9f27066c788421380da084a7c8cee904161ba43e34ee98c0e3ba25fbc2ef08b309f4184416397ee01cc22c864b0bfa06440b1817b05a60aca7c7c2e906053e3632b864904a2093c13082249f0319247c04f8b8fc61c363ea870c9f130314123828c97ef11641698bf68cf301c406282470cf13e1e7898bf49f0b3de438e46898d121d127c1c1cf056d3e060e1826904493dfe13181fa9ee718d472fc6530f821f543e946e98f561ba23efc5f10bf604d40a284348e17170c2d2463784c63b8a22cc70b0c96192431b8ac70bf63c8c6078bb702320b6456f8ee90f7e1f843ef8ecb095e12e42598abd1cbe11645684ee98c1e18d251eca3d18291f0e3f1875f8faa1d7a385c5fd1ee6312231bc2e905ee303c5db8119189218dc14d82e10e161c543f087250f7e1fac3e182d91dd13df614283029dd33af4324864b173617c42fd84af097212cc5bf8ee917491f0e30a86348c6f19243258a7f05ee303c08c8bb705d217c42fd8f7b152a183c182871d0e461f1439287c30fd618dc7658437095e12e421a8a749ef70bdc16c8c489d9f2f2c38587e11d9d3de63e287c29eef1abc04e4c0f97f2303c5f5474b8faa1d2a7bac10705653dce1598f0717ed3dc61128c248d270c0c349870a9edf186425a86689e3b314c1cf8c5e9dab01cc32482230442008c0568ed49de306c41114c0f83323bc25e5c29b05c1)) (q (ReplayFast.packedGroup 6 0x314c2ac864b0c92004602d8b06801f001405d8c39000a02dc15f400d800a02ec00683a90e1630e2006c005017a3152002c14f031200140068395013607c416d8c4f1e62003c0088f67062630c4103805885b73f040f8c00d03e2192c3248f1c83e300341ca8bed176e0dec0f8800d0132026c1ca818900a6192c3ef8c1b18b6081c267842f082e2fac06d8fb30d761b043e6879d0d2a1b8c02e8f49006614a435741f1801a192c3248bd31e39004600683110c961924637839f1d26318a007cf3918890036002814f16c6003c0088c4f1e620b6c0068a3d00b3014c02c864b0c9226344e48591041e15642c68e93178d0036002800f00223cc416d8c4f16c60c440a7806b02960624029864b0c920c0418683131826081c4e485910b1a3bcc0f88be7013a003437f430d8312003c05882fa86033e6461440119f82003e5b18311000a053c03580530c96192433e830d1f023cbc04e86a90f9e1b24377873106e6198c62a8fab1d26314c180855906d2003c0088153042a05a4113822b17b6031c04346639f2a0c321b9c311061a19241388c55075216a429b8c5c861b0c4433e8b63029e01ac029864b0c92198c372809d0d521aac3e787bd0e621b841b98c5518363eac749820718a63d241b48529061a1abe72d8c5086e70c4433e806b00a6198c372809d0d5a1e743b786a70f9a1a545b18005029e062462a86af183630941b982070146303472d8c51006601841ac835118b20f2420b842109a212fc62d4c0d80ea192429485c30362088c11386ff0b560f2a5e9c3b3000a06246168c248cfb3ef433e4bb7862231525b1c00506f63c8c61a431384d60dca188c64b0c920c441cd83971dd63f047d14311876e00140a7864b0caa195c5db85d506223cc462783130b5a272c51ec20714790c4e0028bb706223cc462782db076e195432b85d500d6052c0c48053182a0c4c04e818d1e523a3c62043138312014c32486ab0f7a1b841898c2300ea09ac11282ff181a06c415d820503d90c4e324864b1d2630ec0a7855917320eec5834311876e001432a8657176e17540a7837b18222f4c0c4864b16c62edc372837b076e001432a86570baa053c03580530c923eac60d83130b5a0c4410380750a521bfc2e182271de12f4e1bd83b7000a195432b8bb70baa053c5e98c119f020c4e32586491f5630942d68e9306252f4e1d8867d0c92192c0a78bb7076e001432a86570baa0dec74986e5016202ac03580531f56306c62985ad040e2e6437f8559044e08846124bb79f820edc0028663076614fa331c1890c960ecc3318b63831619f479d8bea8cc70dec1d9800500d606240298649183630b41038257184a06dc77d85a90b4202a405185ab0dfe089c115822917b630440238084862316b4188453f8caa195c3248c7286f7001461c431398a615645cc43118c9619245cc859117290b6e3728fa1189d00160a781890c961924002826305b60e54188853f1f560e7c18980d30166164c45343139ebe318a188c39507360e5c5f68eea85b73c4c16d800504c6053c0c486af0a7e31547d580d31dda0c4405942db9e260b6a188c30118a50b6e16d800504c6062406780b300e201dc7da8bda85b73c4c16d42dd970e12d45b142db85b60ec433e42db800a3e043318fb7029e01ac029864b0c92027435487cf0e622edc6128fab1d260ec46298c5b0ab22f4c563831106260b7416d837a8cfb063462d4663814a0014131867d05290be630382f8800b3c4c3258649000a315433183950e163c72331c0050cc63ef462d4663800a31540698bb7029e01ac0c480530c9619240c68c1f0e161b947d5809d0d521f3c36487311d26314c18080b304c230942ac8369158e003c188831305ba0b6c33181530942391a180c64b0c9201d418088a68e171924133870a983f0014357c3a518a90016002839507360e5c7df8eea800b0014035818900a6192c1d884cf1f7e105c3728fc282ab01d413080b2800b053c03580530c9619240aa86af18b6306c0c68e9318a6307c3728fab013a1a9c35486ab0f9a1f3c3de86950e621afc5e9830b001e00141ad834b18b2105c213811d17d5307e32482670cfa1692357c64b0c920e641cb86ae8e7f0a2c0594155829e01ac029864b0c920e5462d8bb7031a3a4c1d98c530dca3eac04e86a90f9e1b243988bd3001e0c44189815502a60bb439f8c2505ba0dee331837b1c8d2fa61be8bda97a70da4612873f86fa30845ed40058c92192c7498c5300a60c2c002830d00c231441028c5d18221474027833e8cfb16f462e42bf97b63084612414f857e053c05d80bd1f7a3c4c7b1414f829e3cc439f414f829e192c15f84af17d230ac6358e5700d606243258649183e30f45e982071d26062c631839f0cfa3bdc6144c6b9f4a30ae5f485890c96192478e8fc697d33eac7e0873e97cb192c72b473f857e3ef40a7cfa9029e2fb47d5839b0e7e3cc461c82591f891cfe0a782631e263ea40a78bed1f560e6c7dd8fc4829f0edc32582bf03123ea426584d1099e105c32a86571dde3eac1cd8fc71e2617547d08e8f08423c241358be90b5a1cfc0c5814f17ca081c4ca473f8b5a0e6c0358053013a1a9c35587cd0f7a1cfc35f83c118d60d6c103867d18552fa6035814b1e522fa406d8f3d02413f1e3728fc5857e192c0c48fa9099e105c03580531f87) (ReplayFast.packedGroup 6 0x15fc5e3437b8a120dea60ec071030d3056256866098270c8418f860498230c6c19e4c0f81620f32606c3a5069930261ee840c980b09947504c0187ae11ba3edc2650fb52fd614f82b097e7034c7d74bef833e02ca5f6c69f0e8a0f025f5ceb906052fa627d851e8fb3096c0db806d00ae3d2c5e887d897cf00f40414be584ba3d2a5f1c28d17c302c41e44bdd808a020a35bc1510d6e1b2a5e4c1a117912f6e280857897af16640594bd386360d025e7c49d0ca52f261398e78978f13ec2bc4bc58afa15e25e1c18902a52f062e284ec977f047478281f2977b0e941e44bbb8b9217143304bb98146028417d4bb79eca1b925dac31506792d8e013833e80c70d6c0314a3d8382079a3f0c3f901e91f7e13985a68fbb0c541a947db832a0bd23eccf2b03d91f5e2158e868fab0ecc26447d38b02092a3e8c7230ca51f3e73f85108f9b00f43e2c0c301091ef635980f28f773bd403e47b9862a0cfa3dbc0c701091ed618a83408f63194c391830486370c6c18c86048f5703441e445c380ae170a3d0ce7d08691e7e0858e668f3b01a47cb479b84b63d42030c05300c10176029805c80bf014c02f406380a6018a288c6090a210546035815083db015c0f6421580da08520a9c06b02a501f6034807c83e7015c0f941ef80ae07ba08ec0550239047e02a811e8f2b0ef470e44038c16100a200c60b08010ffe30583fe8c6b181c31a46398c0e18e21fec60b07f91e3e1778e188a271824289450d8c121432287c6090a1d1e363e287b48f171f143c547558f8a1d52395c7c50e551c1e3e287068dcf1f1437347818f8a1e02377c7d50ddd1cd63ea87348df31f5437c46d38faa1b4a33dc7bd0cf51dee3e68f888ceb1f3433a47258f9a1e6a391c7250e451c5639287148dfb1c9437e46eb8e4a1baa36cc7250db11de63bd87788ecb1dec3b247578ef61d5a3a8c77b0ea11cee3bd873a8e5f1dec39746d78ef61b5a3c4c7ab0f291e0e3d5878c8e731eac39c472d8f561cb23b9c7ab0f051a1e3f086868ee31f843c747178fc21e221edc71707b51dbe38b87a08eb71c5c3b947458e2e1d123a3c7710f3d1cc63ce876e8e171e743ad46778f9e19da36dc7cf0db5194e3ee86528df71f6c32946ef8fa6194a372c7d10ca51b863ec86528d9f1f5c32945ef8f7617ba364c7b90bdd1b1e3db85ee8d0f1ec42f743db8e8e0f6a009c687002519fe33f80128cf719ec00946778cee004a33ac67500251b0606d80551e411afe2568ebe8d77189476946b980ea3a72357c04f00c90dbe03b836e811301c4044408580e202121b8c07706e10dd603b83748aeb19242ba422580ea089210ec0750439087e03a821e844301d411046ad80ea390a111c0750445121632584848af319242bc44878c96121a244c64b0911120e3258482810701c4041408180e20202043c071010d15de32485768af719242bd45738c9215ca0b0c07302c1057e039815e82cb01cc0b2448b8c96122a355c6231d451aa618e8e7a8d4f0104735467d819a3cda002c0051791198e0028bc08b2700145df453f800a2eea275c0051771133e0028bb486f7141c01443738f561bea1b4c0bb17790c4e312863e862300f40608064861b139427586608603160412642db81a20f2a15fc4b5143107c6789809a83131f34363409b9892001404d4167800a2f0a0b1c1930165046e0dd81e6813b01d4722409b82822f1202dc6ad0139016600c8064801b2f14002c0051e620032008c0b11e110016324864b1d2600340c4864b0c920044039816700463cfc008818902360034002816303e2313c04d8f1f1e32204402c855904562f7202cc64b00e606240b380d51e1e05a40068f070236016c0468be100b200bc7ce414f8f3a1ae2008c00d03123dc400681891ed2004202dc6cf001a016c0c4870080b700340a782bf1f26016a15fc0bb001a00147c3414f829e00340c4825305f5053e0a7800d000a058c0f88593189d07c67ac800c829f00340f8826b029e01b40378c26829f00140b1811b001a053c0f8826b04e6026c6278053013a1a9c3e6869500b215647ad8c1c83e33c24006414f823600145fa8bfd17de053c1ce8397180a2f94600414f840e00145fe806f001a0624029809d1dee1aac0088bf30f7a09cc3708f5705fd046e7d2800d800a0624325864917f201cc0b38025001a0dd4629400d800a303c5fc864b00e606240b380d50046003402d816300de053c60d8f81184a3cbc2ac8fab04e207c408d818f18b60ed472b853e8237014c08d809c83e30e545f6411b80a61aac3de86bf1f5a046a0a7c005181e2fe40c4814f031e316c7de8f1f17d1053e0068c39000a303c5fc864b00e606240b380e117c6016c5de86950f9a1aec353825700de0354029809d023a0e541ce8417099e316a04dcc3b18461564622405b83123c7c5eb40598c9601cc0c4816701c2308c5f08bbd1825003e1b3899c801b00140b1864b0c92003c7d5800d0ab23e8a006c00d04c23092008c0051811003e002818904ce2fe403983b318cd003600281890c9619245fc8c2500e63d040b340058312192c324814f000a02ec05e800d001e2f5c61e8f47179e3d6462783a50626308c2ac80111391003e789800d801e053c00280b7017a003462a864b0c922f6c7d58f4718a615644e4800f001a3eac0a78005016e02f462a8bdb1e8e))) (q (q (ReplayFast.packedGroup 6 0x198478f88b88def3c1411b438b871620e474786f6871721ec63582db071622e42c3866118c617ec2068886871721ec635806f00d2207c33085850b022314461832f07151bde43d8c6b05b6219c46386f7117218241a28887093a0cc46328c510e790d162068f5b0ec60dcc1a24c6590ce0b64463481f85b621ec2fd8c65081a0cc444346f790f631ac43388c700de01a40368d710c7e152c462881f04fe08e437b87711e3e3e5a6b8c87b18d60b6c2fa85f10cc2103478f88870f12342e305849d0dc131ae2548805110d319632488c309ea31bc28687810f25318e4028867118e19bc63088a30c961982630c06b00de39146224bdf8cda198239ece970c86189444947378c16125c2228c5108050d16034806d18d50b6e11b83451e560b6a1c6c5830bb10e2e1dd8c6f1df60e3216dc237068a102c193806f00d20e44399873d0ee21b6416d8337117231bc4618649071620e42c087370cc10e2e078806b00d20e2a16dc32700d201bc11b834507221cf436c87330ee2102c026833f05b62f7a1c5c38b05e63bd25efc867118e01bc03687370cc219242f888c30c7e3c747c2473790ce231c33788b118aa3bd21c5c1771de90d1611b804d064e03c443d806f00d2221c19e849d062e0e44035806f0e6e1ccc3a6875d1d2e100c6228893088a228c61188b085b701bc0348f1f1df60e4211bc87b1f12221c16d88b1092e08dc1c58f4706770cec00d8344871708dc43d8f89110e0b6c4588445100a219c463806907163e645ef86610cda23141df83c71a150e2e43d8f89110e0b6c4588445100a219c463806f18ca198433683b9078e381a11bc87b1f12221c196887b1f12221c16d88b1046e11144028867118e01a40368c611a0a367c12286610cda23141df83c71c0108de43d8f89110e0b6c4588445092e20143058867118e01bc0368839046e22e41988c6318c237fc6cf838b0cc219b446282ef05020efc683c6e10d1a16d21c5c06f00d215a446183b907163bec6374c639a0e08dc45c887b1f12221c16d88b110721114631806919ae01241a2423790f63e2444382db116220e42228497100a182c7a38e7b1f4208dc6b88d070a3d08de43388c700d201b42a588c5103e0efc13f85b5046e1be43d24fa190ce231c037806d09e217e427d8661118619b42b088c50f321bf43c74d07809e21ec7c4888705b622c4222806f00d20cf41dc83171a0e1edc7034d7180de01a466b8d710a4e3e660248f51862e0cf273dc867118e01bc03681cf1f32148473d84fb11860bbc7a8866d0b1a23127ccc1cf10ce231c15c82b70c7a17f43304e7b8c7e17cc2904e1d8a96387216dc87b1f12221c4028867118e01ac037866f1cf63114451864b05b619827cac6010a4931463a886fa85b721ec7c48887100a01bc0358e7b188a228c24e8867118e19bc034832d07221cdc399874d0ee23a5c62888930982308c27783a305b53c8633786609cf7219c463866f1f12221c402860b1c8a228c24e864b0ec61e243b28867118e19bc037806d1cf6231478e8f991186160479086fa9cf7219c463866f1cf539163b18789100a219c4638e45064e0cc445c8f1f1f2a3e663b1878900de01b47cbcf1d1ece230a722c4910ec21d344338f97118d201643388c70cba123440288b11c8a1d843a6832d1f2f3a5c44986251ccf0b643214805891a01bc0348f971cce20141dc832d07161cf436c8c549f2f123403780690ec61ce41dc832d07153e56462854b0a3e17cc31f4f8980d601bc0348f8111463e2424684a911623e4e1dc8ef30ec61ce41c74f899f02228c20783dd1eb6224c3b2861909723e1e3f486689f0b152c4624f81894a0f7c2074f698f823ba27b3c6490cc13d8e3a5877f0a1a17a41fe4f5f893a0ccc1c84f5b80d601bc1e983df07ba228c4498f59897211da75fc3df0825219e77487c10e1a3afc32888669e3f01bc03685830afe3c7c4624ebf9dd23de43038ebf0d9d3d5e0f082b69ea31b943b8855e9e9318b41674f4780de01b42c1857f118a230c6398f419df63c7279fc3dd08213cf637087890ac13cee2ff85210a3e013c18c833c9e730f742074f2f853e0ad2795c11509422012794c62d024e0b3a782c2f3020e2012433cf0510cd3c8e7bc86349e433a3c41c4f1f91863c762c6855e9e1f19c43304f0789f615ca782c06b00da0b8a77dc7710e653bc677888a307a60f941ff88930e9612d477bc77509b13bd608488049de712cc2394ef180d601bc62283d70ec23bbe3a683fe9ddb183c31987bf1dd738bc3344ed38f8218ca75fc2e910cd3ae627f84fd0051315624d8c549d470f7c241473f85121cfa622c49118893a767c283049d1f0bac4334e7d822a0ada73dcc510cc139e614082389cd70dcc3884e4580d601bc24684a309523912733c06b00de12b42538e45914631144434e438eca11d270ec4fb0a41386672f863298e701bc0348c5a98df01bc0368c4e98d708ec631c1d3103d316e1de838e98ab01ac03482f102e9314e1d383c501653146037806d0b0615f445c88c3189f13d42b04c4587ae11d2620c071018602ca61ec315069530ee29587830d8d30e60248082986314042b94bf384ca2fca616c4c307ca120a615c19901ce057a614c0eb02bd309e0658c2580860192611c3e5094613042414c2181c206440bd815e983f079c15082b2978f) (ReplayFast.packedGroup 6 0x80c64a5055895a0cf2829c23f051941462538660a09f081c1028d5ea09b161c0f08f950561412e00c81faa09325142208958a08f06cc12f81eea08b3a0c1a6504387660d32820c0a5014616a281fc31706dd40f676881faa07701540c78f768baf0c9430245d38ba6196c2eb456b875e15ac19283708ec71e243b1503982960b8281bc1fd003e02ca81ac7c10efe1432819c62d0c0940c61f0833ea05f13d4286502d85a63b22815c32f0a1940a60ca8ef09163125c4584f518a42147c0278f50a04f13ec10b8574a04b1b8439c8392a0470a8c08182b6a0430bbc0e9827d0479407e22f8f80a03b01240444bdb80ee01d45ed501b84ee16c280cc5910a55405e6b98d7f0ab236223d3c7810f4d40561de85b4a0270c9c208501186f235f2723c61f09ee391a807c4970c163efa806c5210c020ac2805c1d30a2540261dd85aea00f13cc3048e46a00b01dc03984a7090d400e3118640a003180c1594fff9dea136a22bc4571bad3ff63e086349ff738bc3334ff98bd20ae407884009fef0ccc28646c98d923fd63a883fc9fe7160c3304ff1829a2f2a7dfc29b1f7d3fbe2c486669fdb165c2e84feb8c0e3fa63778fe78f8218e27e8cfd10ca5346e03880750b0e346a7f2c07100e612b408a81869fc712a42288f3899d308b41148ce8909b02ac053807700e62134266848699ab33541158d609ee7181c7b94fe189ea143a7eac36708dd35061eb83fe908f01dc03984a5108d214e1b38560908f0f7c24448438e0e203e08c82c28fef211c42187f7003a029c09580a905ea214c09a880e915b152c31f480f9fc2203c176829b014e027c03b8d410e2a0b840a68fd51159350603987eb1fc622b40a68d409fc701dc03983e5091612bc75e4fe1814e027c22d8fe090a70074053812b013e214c22d81351fc3375c33781ae9fbf1e2438847a98f521b827eec6e10ee614327edc24d1fb302a404f82949a370784127484790861fdc08c8d1b108e1fca7ebcf530ccd3efe1758fbe9fab308c0d74fd38e1a1c1274fce9f0fc93f4638a8bca9f9f1a443e54ebb836e19d26f8c14d176e0b82435c4b308e1213603b807310970f9424448438fee0074053812b023201c40398137026a21ac426888f10861974425488f814e02a417a484d80e201cc32f884b825a061a421c07701363abc03a8107056619840d58601094e15e4421884785d2223a421c0771086212c423884d088e0d9c6f8488f8c2a0a6c75d486b803a029c09b812b1d5e1fdc0388073025a04d40c3865d091a375c447860b10b30ba43d847f79a361fdc083801d014e346c3fb813702563abc42c8135035621840388073030e197c32e84a710be21ac1594dd78c4a190a435c07700ea17dc30086430af221c4435844706ce375a68dc1351a353f3634686e09ddf3bbc3674c5198a20ff27e5c6071c31346e05380a905ea01c4039812d1a8233bc0b58d1a9f9309a40e181fc9f8f0a7c159812d059d3f161318edc9f87012404249b193620cbc4cc4fc18b221bbc3f18fb29f7f083c3728f6505bd3ef60e481cb0c093eee06983cc9f6f036c73d4fb582160ae27d9c6170ccd3ebe0678fad832a02ca7d5c0cf1f53065c0594fa587660d427d1c5cd074a0f2a7d0c261047e3e5e0de821c9027204c3df4f9389ea39027c4c5131f0b38fc31a4f6785de0c12755c4ab08a20f747554f5b89ea14427a3c37d06f232ea72fc6071c520bbc72f4f2d85de0a047284f2b8b623c7e34687c69e2f1f0c2384f0586de15ea37ac76f0de93bee132828c85fb099417e46a38d4601f277ac7790df51f8601c87e09de301d413580b29d1f09bc0fd46b586b20fe402f86b501e939ee02a8f2c82a3062c0a88f17023939c602780289c8b140c703c62b0c0935c612a81b50452085202cc0b1014a01640fe4c6b884e06660cc80e702551bde1d586f6852f0314042428f852e028c1474c659c5e1992631c4630c8d3186178890c918f13cc28748c59c5e3dba461c7170ef922c61ea88b091731de43f448b188723dbc1ff874d8e9a1f92451c2d91ee9224e2548660910f12a4206487b8c4e152c336864090cf0f94242480581c2057a3bac58d0ccd08de40282370eae219c463887b1162118422d8775110d21ee4338463118d20163f48805046d20e62fb8eb4900b219c463880510ce231c22d8f6f11251dd644984b507aa1dd240fc66f1ecd1dd621b8774900b118c45847758c32106a39ec3df08191cde22e8f8087170ba417143458afa198216dc3a3018e0f3211bc867118e01bc036887b046e03c416d83450cb61954337866d116223141df838b110e125c2228ef10e6e1dd43a5879107fe100c78e83d50662230c44988b909f6189473885248e6f219c46383450cde22c41c58887092e21ec222866d118a0efc26e46f7863a0d321c5c87b10ce231c1a2866f116219b446283bf0cba0b6c20683df07ba3d6c45188930ebe123c259843f1ded0d1643d806b00de01a41c588b1068a12344028887094a3e4c451434585b6219c463834510721bdc443840d0bea17ec31f86610b0e16142a746f7871622c41a2883905b621ec63084451146192c33085870b0a0f1c45c88c5065e0eec70043458dee0e2c45882db0e6e221c20683450bf622e433084991e8d1cde37b838b116208dc078887b0c16318424b88a30e6e1b8432583310f12)) (q (ReplayFast.packedGroup 6 0x13e470351b189322b9a435c3d710d546be30a861114c9420630d9080a3572a2c2228a5c9cbb04b472e51a9892e12445c551a794c2112452951a5875a1332865c3d518a12b8e8d390cb15c64692753c4911d4d469e8d591a9234d46b62478b42a3572cb45a6844315cd46a621e844915e9469e58a843b16e1469659b843f15e1468e1d69198a34306a47e181868abb13dc2c5855ca33f16346324c1d80e630728cec6130c2a29ba8cdc6e50eba38e28ccc31706e1465e1de83b9161146561dc8a0aa327151c3225191877238228c7c58317bd416682c86669e573cac774518d8a86462e1d9834aa313124c53c51878b1a156c2f18666a30b0ef403d838e8ec30c9428f475588361d543b051838882112c57d518184fa3e4288ac4b3222945fe2498499171545f631585050c0945ee25c84b316e125868bd8b8b092a25828bdc48f0936255a8bcc3b909b145de25c8b68a2eb38fc3195173894a0f7c2068f81062e013419f51718b0613e42a2851ea2df18a43024ec58dae3b128b6c4a1093225828b5d0e109a645a618290571d79459e24c916691bb128446e5167894225628b2c62b2129458e25283df009e012c209513984fa394277ec59122723bf47d9513f8b0644fa345c68b0c69458684285d29f0b3e148174ff5a05e1e167fa8784a2bf0f545b3515d866631428adc7810e3945661eb8c50a2af0ccc7b1515583a639028a9c3af0b9d45463c088c6a29f13cc3088e40a28316248a04f9f9f3e17628a6d0592209452e3ab861907aa12d420d51498c560b42189c45b062522b6312866d1159136e25a84da98a3182c62851478c5a049c21a51458a9219028a1c6110c6902260238088a28309dc2e945d78646175a89fc66d0a96173a89ec14b090944ee21e844716d144d605880a5226944e627b85910ab544de069828ca14f1e048535135851a448a899c07b0df61cec1c85131867a1492897c49d0942126449a512d808e020a895c4a1127d44a613b824aa24f080c1814fe79ec63f9a892c4f90a8a1482891c3a3075e1752890c3a306e13ffe25a8ffea23f0c741d58370928710f44a1511d89ea446e73f850ea23309cc2ea51178c3212e47aa5115896a2d7a889c44b08862db2172cea905c938663098e18a223098411243778046009411280b106ed43e605680af21f1443e135910d83360bea885c0231c6544261f38028a20f1dc43d151058c36199a881c1a3016544060a581869ffb13dc30887b31ff943fe7548c44a17b1d443c24f3d9e7a17742ef85610ec611d279ec6e51e7a1d7485e50fd864a0c5c28f50fb839606f429050f9844a009c1bb50f78b1e3b6287ac0d1079d41ce2a39072a1e7231c2d882030a5543c60698294a1df16342c88b20965712cc25a8b2a95c711042258ae2a1db0fa43024ea787ae311475383fca1d712e45b550e9974a12cc5cd43d189ba0f4431c456389ee16442b147938f1a1e4c2b044db9ede22e426d50e786623a5a592d0a1164943962c68ed8a1c7111421c8afaa1c33a7471450df83c6149286ec04f04a1436e3778f68a1b313d486950d78c1e3dca86ac2851a0d434e3078e40a1a3098414a50c18c124302867c43f166543360e182690449432e222844708722bfa864c61703d64202863c191035d43162c682f8a1873e2c33350c189ea3cf2846c26d0b4938662208e1899d30ebc8464cd599d2335285fc0cf035d1076309841c82e70bb40b940f581b203d233bc0570ced3e8e0698fa29f5f09947d7415181b605427acc3d91eb13bce2478ef28f3b00b43ce509b809e426a834c19d20d141e60ce9078a04f16048134e1d8b0638725fec06b0c92192c0378e9317f942ee3258f0d0336026a783c57f1e0d115e33784568d5b041c816424584d21ab210fc569048a42ec04280190036087c0588370a17b17a423a50bb8146029410f90b9804e0dc285bc3b1084230f285ac6f9047142ce0e988c6a163098c10050af837607fa856c4fb0afe1482855c5b51e3e18e2854c0c7010d31861748c60a14f0ccc7ad441d887a0f5420e50a58952103a851c62d0c560d3a850c58f0b1a2c7a84fc33316a91a8e01686a28f4f1e9c2d84be781822f9a84ec8f1066623aa84dc23f0a3a42660de81e6a12f0f7c2424173892a05ca84ac6050636424e282802898cb183c6325091862a394a847c535208542362b783708d4702dc351805ca11703b42408e32a0d30eb483450898cda421e16c8640a10b0a342c28294a10712ac2d1c671194916862d080b10b4542062c786670fca1c1c3c582c10bd614aa81ac61109e640d431a507f823a1af478180f6a0fb12441eb83fca0f71a2c31c4ef59dea137283cc47f02c141de1f786049bcf0c146ecc71d1ef23ba26cecde71bb215646ce50759f020cf233bc06d036e19da07ac03502d603d2839c4f90a3d1b1625f875b0d8941c61078e20a0df163c7d9472f8e5e0d722e1c1b70b853d1612d8f449027204c7744ca58b0a198262fcc5f0b2531f6652837f18f935062488d4098cb18cc63287be992b13e42904c8b992a322a397c72f0f9141b62aa855309f21492835c4f30a1941a623f84caa0cf115419e4683895a1a0a7dbc18b1f6d419625286609d6315f41b844db892e136a201ceb10805418e2c1851ea0c3123c7aa505f8b0e198282ec3d507f9416e75e90598606415e39187ea992b) (ReplayFast.packedGroup 6 0x30c7e14e31852e160c892804900e238c4945833703ba04027ccce4f25323e62718c29709f215142c19125009201c421b92ad095a0cdc204840525624a8c7e180a1014a03142e985d90b12165c32a91992376052c90880292532056c3028e070c1a38c44fd8a35145a45fc4f482e92431484601181bf1c66484494e92b2a5634ac414b52b58c560a9430252b18b06078489252ad852e119431484f9009201c435682f701360c5420f9055a5321812827c5d91f3e3e6a7ccc0ff05650a5e82a822700920a5c82a822700e2012495192b5257a14640ee92ad1f32413a956d2a3009201c42568337022a3f0c8dd80a5018a00a42e9815b20820dbc958504fa09e2f1c95685d2a57b160c95452bb95aa12d455f52b9805e017a95bc60b1f813a7e30d8e9f1d794ad628e804900e2041c15b926f862a4a62827c58304464aac7834c7fa4de31fc8278d58a5670f7c92e423384fa08ca948c44b153103a616880e90c0941560249291052e4152957c62d21d9415694892a3009201c42c190550ba6176432e92af1f320c5c1d7856b207e148408a8e4f02b646ea958c58309f615e487d92aaa55f41542c192912546174c02480712552077428c92ab255b410404252ab8af2166c10e52a98a42180427e84ff056e4a9e07f8028a54b280c915c44713f9415602480710a3a41549478f98a0ab415428e9291009201c42c1928f24554a6615082a3005148ae95180491f86028c050904105f6175432e867125320cf474a831924ba38cc9155299895e204c51f8a0d147616446fa83b914690a961529298a52716e49498660a54701243db52a1941a28d42228a1693eb27d42c889f69ffb181c7fe529f87ca497282ac5152522160c3248f070af216e42cd9054a50f28d42598a2ca0ab0874013804920a949be943926ea53b131c1ef926ca5370ea41e45299854e00a294bc3a707914a460f09290a52b09c40fe52938eee026a936c4c7094e12240ac84cd076a0e9c2e94f8b89320ee426e4b2d896a2d9a595cb2b16592a2e4098a8b24da0ba482d42e385d219a47c582e2a5230124038928b251f0cdc084928da0460adc1508028a51701245da4b399d7a2ce4334528995be164456e52878412080c641528585d24382941c11505714a0625a8812a0ab4154330527f993636bc93ec2071b0d38760f08e1c820312b471280290202103a787c4ab1e1d068e0c381a31c65451e8a383e7069949ee0f08250a4ef49dc55a52798cd63ecc5cb84b3174549de1968aa89d9b18b47665275820e0ae2939c6030599430e17490c305c546ae8d58a6aa4e344143338b398c2e2a42596cb2d09722ce2937cd75209e3232936cab515962b547598aa8a4d706143304a8b950629ac52e8eb3151549a638387e4a4cf12ac790526581c6039430252298c1e48a2931c4ad028a103a930c1a900c9497e0cb84cca20706a4881525d894e120a92dcbdf094e0dba92cc29b24af07ac74c5255850a416a929c4b31c032d0c7008b0aa4a30eec6834e0187723802927c3bb071d49361f68484a497099c14a5249893a3942700c32d088a3802923c1e10a4949161f58370a4870984148524185de3d5291fc3311cfd48f67179104a47718a42a1523989262c1a91bc4f520551a8e11786a2a46b185c5be5233862a0d3a918c4f50ab548be1d7920aa45b124c5a0522b820e46ea8ebd1d70dc948a630c861b14ed489e82b8666a44b3d4c8375223892612745a1522187ae0f6459b521f893a2d1290ec4ad081d38e617791388ec71d8c71c521b88822cba70cc6071c314866259861b1d7a1f8c7aa875f0bbe38d28cdc4932335424e31486050a07140c849517da2fa00a290bc4b91435485630a9154a427009c0f352118c5242528aac4f522a9483e2208447141d48361938414a38b0bbc8e247bd8cea1ef2902c6f90e3547561f3850322dd21ae1f38e448f87125c259886b0f863af2853d1d50ef91bfe05f85ad04b21bfa71fc609214d385e3198e3f1fc11e1e3bf874b1fc248141ff46eb8f0e1bac70b4ffb9ff61e8a903c2d5240d45362c6914c8f4f0a143d38fe09e2f18641ec84b91e2e19a2905c0770165482613e89aea28b19b431382d52289481e08a82b2a40b03c47c147d185de1f447b352038096046a900c2850b612d9625984b516c947fe24b8f54857f12cc15f51fd821211842074e7f9cfe40ba8f3d1e70b6947ee8f38302a3f313dc30f858b0a5707ac29551f7804e0fba8fac4530d55429e85386cea3e70c6c19f511d8c1244728f8c3331fe947be21a83b1099537fe1968e011bfe0df468251ed87760e228f5c0a5099947a608382b6a3cf1a3438f51e5815e0f228f1c27d1c2d47861f38e4ea1570a1485547ad8f5a13621e6c0af0799477e13f85b0a0db0c9c83651dd87ce18128edc58d1e55476616a8ec8a3af1d7423851d58eba46e28e9c11123a3079415b5195877a4652759c32d07721114759907c8f5b1de43d651cf850a25e28e6c049030d472e2c69104a3930b5c32251c7850216c28e2c27d20b5470e1d68370a3830cb474b467b8f7e18d2109c1b50cf61bc4109452389f2148a8dfc583224946f62c18526a36712748d9474f87ae0d9c222832d07720ff41c487390e9d45661969158a3771f140c34ea786ce3a9a8dcc3d71c7146de2c685aea36b0064013833ca36712642498b389c0f)))) (q (q (q (ReplayFast.packedGroup 6 0x1494545c3e31c9d27d619b83e108251f462cb85748e9f172c6028309813619820abc9f501a60a5c2c1815722e244942a2830888e318a4876430983ca13e46d58e951e763d4419e80210612358c325925d095e40cc238829f0552183617b8dc688e3381c84a82f70c1a315c92043099b5627ec50b8a35141a3be430582e90772497437784af1ded055e6ae8be313ea034c14b858308e2147c2938f3b0c0217cc27e84ff03ca36540ab924d091201cc014415799ae33ac6d58d6305de456407f874f030e055c13e80e7061247bc38c92351c5e4b1a238c29713ea2f8c6758dab1aba034c2c18c5f03ca4b8c88584710c9619842e58a8b055e0bbc0c3814b1a0a49dc95987d10e36178438682e09a0b34146cf44719b56358c177915901fe1d3c0c3827d0296498418480050e362eec3af86ef24a638042ef8470a217335c356910a98bf160c29285f90c0213fc3308cd70446172c62f4d5d8b06357470681e5176940ce2328cd72066442e15482f7188e1f42706d27909fa14826aec583052e034c4fa8be319d63a5428e85151b36088c6ae864b0cc2172c62f814524e935766d591590e9e09f49438f0b1c664b92675c9fb142e28d451f8a3b0c16125c1748fc097c727d406982970b06192427d866119d62f8c28f85250b720774958857500ee3572675c4fb0b0644942a28597256215d4122914697c7034c14b85831c1a2f8c19e831725624b425f1cbe303ca01348e982b9053e051417b8cea9c1b13ec4c086ad147627ec4f492590e0a1a4438687eb1c4249c410692c09b57127424c8b4c9b37160c8984051820a0142687d10b043934166dc822b1a092a2e6cd8dab045633da4fac29701a64b7454589f5257a07740f292eb1a1e180c15182ad183a49b40c34d0f820e160c4fa8f3b052e034c66b92dd15164af40f281dd25d630740c3926d1d2a343c706837f1c0949b60c88e3325b212bc9368c65098616243d585d2a5d7160c7a884fd1b294af62c192bd0a414b667198e4f07d6497229fced70a7d27d654589f49b2b0dd41b8924d1d052a2e2c184fb1b2a15142cb8a8aa54701dc96c4d9589f6160c6ca8db18a423d449584d958b06034c32486610b7235be37b8f069abb08740588d5d06de00946b1c1070345357692692a31c9d33ae6b78db1045e340266bc1451ee9317e62f8d9519d608b46b14c5f98be08a41178ce498bf335c1158d5c8a7f198c04d8c5f0a7d212e425848725d30e9c26652dd8c721f2c39192dca5cb041c0c352e1813e02a414652dd84ee0c1a93cc5210a4e18048e9833ca49b03fc0ad8186a28f48ec354500f82b64932780c0b11e013e7e13082670ae930fe27d8583224a165c7d0857497c713ec32485830cc2172c2e08a8b9ea23c1a0d4c2610439034e25684ab03522b8c253848d0cb219740698a8b17c64b7495082ef060a1f4493c871b0c161784944870d16b2083c16f4be38b0645c4892804f25d52a2e2c192e11fda1eac2ea858905f249e495040d395c610dc2c1827701a63c2c75080b11f3e132c2a2914717c62a2c96e92a121d21f4493c85910c162d520d4c1a9095612b4253848d0cba403c97291590e9e3be413e92e9187e051461952e58b064b847f691591df21eac2ea858924f349e496ad0571ecd403e0d484ab095a129c246827717c61ab48078a8a8353197425592d50b0606a45de92d70ba94b5625592d50cba160c0698ea11f3e27d631c87cb0e4615144fa52d5895612b4253865d0b0613ec5f192e125aa077496b92e4a5ab13ec2c192d125aa1492976c04324c14bae2c191710a8a13e4314833d1e761814010926ea5d3123471c52e58baa15d41e480a304394b7677487cb0e4627d64fa82f8a50f0bbc1818e510e36182c2f08c0b17aa1c3455a822d05bd479605091e4a09f41048274cef9b4a33bc1178d669fdb160c2a28fec9e1702b4785500fa2b24a1c259900e97c74b7497240d381a62f8a973c2ef20b14b9627d85830a4a14842de8f070aea0c5c130836f1e03029414645939e0220441158592a5c706f411152e18b0616648918f06a5bf083c71e52dd9f42160c27d92b10aea16f47a852db96ce0d9c5bf52d9862e00a296bc58905f14b5618b912306dd4a469488a9f08922ab2948c4472521403e5658b9b1686403c54152d386ea13f418b8524a5a33c1c2c184fb255644c600c802722614b3e4d781eb168d4b3606b811ca58b09ac1124ef9945a285c94392c48e9f26dc3a789da98bf192477c8c5ea597156410a52c986460dba963c6691ede45ec5b35159946a0bbc8ac51a7a34e112c90851e1a3c240ca8acd1b3162a2d348ac8b8a84670bbc11951e1a55e4782962ceb314194b0e1dc832d07254b062c48574a46b186491a52bf87de03941595247824e3b347a4826f03f946968d284888f8b0ec41a6415782ae064c0774297852e011c92387c4852f0a5c2c18525257b18048f449f5a5663d9c4fa52b385d20c12958c4fb0b063c1c2bc81bd25554ab61748bcaa0670a7c81952a386da3c1a923d2470c0207848f4529b894e4a6a923c583052e491a94dc3ed02b64a6c94ed1c309114a6e253925d090a0dc40ad8e82a2bf48848af8b42a5170564242474f939a1d3c4d45211949e294c2238a5ca09f176494d85d09c6326a41dc89d0852f160c14b91250a8a38c433881e12546413a718ce31044e) (ReplayFast.packedGroup 6 0xde465e537da13e2ea29bdc01b06990d0e02783428e8302f41ad83c10e82017a9adc2f126b54de631192878b2e4a1a9bbcd6b1b0e081464d5375a1624bac36d52278c2e489a9b9c57d1f3e166c2e8537185e20ba4485536f9f1e262a9b6c9fd093e23a2770c6271dc14dae17782f111d11d363a6907ca6d33d4419d447988f24c0a9b3c7231f1d4d961698f2e978b01dc03a8bc487ff0f5421e83fe9d4b38a47528e20912719c4449489f8926126444f430180e201d418053638c964d862518660a6bf3aa423a535d841e21c2453c0a9014e0bea42fc85f041e229a9adc49b1de94d660108015067d169605580a90b4a1aac2d453578b1a3caa9aac5f705614d4e2c28bdea6a31284377534f8c2645d68ba902ea69b12642508912a69712642498b86a69301d403b8bc6a1bf161c19c90dea68f093c0628082a44f489c959534585e6126c3775343866640ba3efc3af0fbd4d0606b818f02394cfe06383db87460f2a009c3db00254cf612b81eea67713cc7ee5339817a3eda74ec6151d393e367c685cea66f186c1768fd698db1dd46368fe0a66b1604999c5010ae914ae30f852a90f70b5443d512985d23884181820d22514cc61748e50a65f0d8c618532d83f60714158532b83a63f827b1c4210d5114fe175853e9da73d8c7694b6380322d8a994c2a105614c9e14793258b0e078464a53238b0e14827e7c3bb0b6936e61ab8db89def3bdc0144f8d876a3e32645c61519163f3c7745165865a12747f34d79876a0eb46184d65854a45926adc3e52591322e0f590f29903356c6458c809ab7356c10382051ac9356e6ad82091af14c864bb8285142941963259064a63f3f8c2548451263b013420647d185360b7a36fc3d91fa91b6e28087d083af1b7c36d81d6a63712b420953198b2e30c27a1c07504da3d0a939c5f524e534e6036806b1a714c5e05b80609ea74c5c3c4855b230e17747a953178fce1b842ed8666a62b0e941a846938d26388296ad2d522094c4e06884eea623182c24f86ee9e3f3c7c2da52fd80624bf2987c03100bd4c3610386e2a61700b403e530981b60472983c0db02a5086e2cf821b0ae94c167de821ca6070eb481f530188ce058297fcfbd0d714bf6104805ca5f700b402f52f9814202bc1e551998746466297ac01725e94bde036806b19914bd6012833e8dff0e6c11786fea5e706cc0f752f18b02499a977c9250966248a976c4f90a8e1482975c1c304d207ea972c3ab063a0d4a971c38504794b762c7906f25b30a1476d52d184ce3db473151ef8afe47ba162c05500ae0b12963c58504954b061388200a57b4a6401480fb0565034e169829f01a6491a192c5ff090a122419291c2a55f192c2538bdea5270bc4182528f8c0617dc21a5289822a3e02903c29f240d4a1e2808542a247448c2cc8572a4f31e0c3f3472f8e5e18ca93bc36d090549c68378c6d118d49b624a926185da1bba86dc60705da128486d4fe98c0e12841788fe8a4a7013c951524785a6491a799c19100e60344799524d8322057a920c53b099148d60c784192599072e110821d039615ca073c0e720f11ad601786b4a11b15bc84651fd818e0e8c041801b06dd47be27d8574a12f129484b51dd817601828e0d057256540e614d9038a3630d8c2b94f1f9e3e18d28d5c2990d0d43ce14d82c08f17163c83784f30fc61f943f3877f0f161a348794f2b84fe3caa8d3ce2f20dd45667de82248fa315f43e85131895a47f2639c49918e5055e2518156a01f129c8074d958b0e365239ec4a50e7938b63138e2c8d0301543404fb786ae00cc02f46e38dc61a6c02e800303dd22e60358fb68083010476144d989b222e4334512589261b3a4c3d0ab130d442e24e91c0a1db043c7cc5095809a0cf27a1c0d11e8540ce0e785129f33117c8524e9d9d3a18d27c6c2671f553cee2598ebc9df304a41684ef7854a4aba74ac5f50bee03ba722c4fd066e147a2e5c4a70b953866293852109fa0cf2706c0a9005136c630792349adf160c27d8db08343068417d45cba4ba1224616819d01650a5e24e91b08513469c8d54005852e00140f08d1b051235bc2e58d9b86724a3a6b7c4ad0b0600140f09125052e094470685bd051214546cd8d6f19ad0c1e39183069c03126470c4d9f832a3dc26cac4ff03b614826b1c1911c652cb68bd8b2d171535766bd8205192d172e2c1824f0512172c29090fb09f6335a2e5c583049e01d412885150b96366c7c686609a0b13fc6cd42898b06093c1288525051213fc27d822499d718b48ee4cd7849e09441448224820307947cc40d383763b32002c0d30b06001421b810122e244940278cd703ba04542078c1d1c49335e08091710b06449462fc04f17691d3e14f8e448203040400280d3052e1d3c0d592a105de041c35681872356052c7b3871b0e321c347178bcb220a162437b8f0725111d3e0d580051dd21f2c39192b32521198e107838a8b27166c7cf85d48a7f083c11a41578982219a002c53f0a8a45c42c181570ce23c3c976809b000a301427485d88a7f160c0ab80d3052e3c3c29f809b1772301479b84eb8cc6164c275453f8b063c3c2fc85250a4219c4949874f1e1e14fc2ea4c578212407a5f1c2290605055e0ab81018b06034c08a8c1d17c627d40804be3882617fc5f1410186724a3c0ee8f99028a04025f1c9f50826)) (q (ReplayFast.packedGroup 6 0xb3204cc2731f59018e3db801b224100ce131828c806316842d383af0af1000e65c80030146415417d4003800600c41d881c5198500c69c38c750062026465882071972415408f8cbf1de232cc03180330d2a1b747a2852925ca1f747a3403380c6047c65f938718ea00c404c8cb1040e00cc61e8cba80c7047c65f938718ea00c404c8cb1040e4c3c82a8cb91de232cc09085291e8a1b7434a8155084e018c6604155a70e31d401880991962081c08f8cbf20aa32e47788cb3024214a47a286dd0d2a00cc65d80031956062c0c78cad198601cc2148421016607bc1144121823e4e4c65f4003800632cc82a8f711971000e08f8cbf000600c404c8cb104ae4e1c63a8207261e014c82a806d0b863d2c2948699006632ec18a834d01621f6465c403380660d5c9c6411f874a33145e683cb17822ef2001c121197e000c0aa8cc7073e047a090c121198632e41cd8397198e32f403b8bc882ab41540018cc7073e32f479a839519723bc413486a8800704846618cb900062f22090ccb920aa0e641d0839d197e331c65e82731e6902669c58099197e41541d280b30042331429d8c0c8133331429d81c30a7641541d99036806332d46628031196214ec0904031847e32fc65a905504be00c41cd8397198e32f4133920a806332d4662803105ea331a018ccb504be415401882c9197900c665a803102aa32cc12d823f197e4e549c38c7500a602640db939b0491026612f8155196606dc65a8031198a415404c8cb904ca02cc17a8295051a01dc66385ab044e32f42ac86f484bf055465981b704b64e1c63a8cb7047e32fc9ca8cb50062014c058839507620eac1d98cc3197a331c1248135031e32aa124c55900da1ac47bb876f0de6165496585ab044e0a420aad38718ea05541028249195d055611f8cbf272a32d40189055196e09840aa8249072a0ec41d583b3195e330c65e8cc700de411c12f8eff058d098665b823f197e4e5465a8031198a4154659806d04b63d1477f939b04c202cc1ca83b119860b1e09a903b195509866598077104232f429785350af6331c2ac8822849308fc65f8cb5198a41540aa909b07563d1a11fccb51f463312018ccc5058e331417a8cc7049232c429486f7197a0e7c037825f270e31d40299055272a10b41308155051a0a541d8823f0b56330c6578205006212f46608f25031e04dc65544bd86b6135c5f6938c885b4e5466282f5198e092465885290dee32f41cf806f04be4e1c63a8cb3036e15649bf8cbb062a13241a787c501623c046619085044e15dc96584bd0de6330481d939685eb16f492542c980ee4e6c05942c79f4632fa124c529024107b676881fc80b3019402c937a8387070c9794121858e42c208fc6f71979035627d8524811f0c5484740038006007c00a8021198a14d48224009875a11fc1b74003859232ac0128bcd0006063c0c58cc3195a0ec4124400381aa32c4216808f001214a49c38c751972047c00182bb05e9047e132826b196a32cc98782070b8503567828008811f4e240478009198a14ec29a8cb1198e081c1cd8cb9196a1a2465f408f811e02641ca80090a520b24655842d01aa00941a58417023a3a243719398801300941a682c9195610b406a839507620eac1d28cc3197a32fc0c7806f272a39ec0128417069d000e00183b119860b246558395031e0e9465f939501aa10b41d58cbd00de1a02001c017000632fc0048e5918e900266338cb5261e00941a68529069610b408f8e89261a4e62001d38718ea000c6338cb4800700941a5800919861084660842d023e1b0c7448eff06b61a6c0f68003196100269ca8025069a14a41a583e9082e0b24655842d01aa2f340c78399024201ac0048cad196203ac29e41eda61e3edc65d92411989000e10391dd000607b208fc2c91956035420b811e98cf4e6c00e905518cd092607580ed04912fce294834c85930b240588025024a0d2a164ccb920aa0bfc1648cb68d132fcc662453d8a7a1504302442d9972094c78441c788ce39820e2c18f2705070e9ce8bcd085a330c0e281c7270233040e1802700320d346638cb304ba01b49ca80a5075632f42bd8559097a019463a44bd89ae0e6c029835b1622308c8508b07078212f4344539d804e0d3a8eec20723b90bd682a82f4a737099465c52cb84ba4b2a9cccf0519614e5e2138caaa72b02f49c45393869a1bdc18a8f479e8e32f2349c2e90d254e16280856f0a854c3e05d9388a5fb02ec97e52f38a7607f282ac19519710b1e65b82c719713c1629d8cc486a70ecc1a94bbf819e058a004c00700122efa134ccc70162028c1cd83a1073e32fc6618cbd068e447c28086db1e0a13041e742299956063c661818b195a14a465c8265196a09cc6638629016202a45e6834704523a4c65e8559270a32bc0e0802901d609267438cc4845302a45e6850120a907be2948cc104a6010c0278c75195e02f41ad930f0d2a1b740f78cb304d232c410292f283df32bc294820d03de32c41318cb5049208a4104897483df06d412d820503dd4e4629d805906994e3e18e8e529ce30c6c738538d817a01829c5c26f1971412e82580648deb097410a86f50b29170e03685c2a71331d49c3c141196d4e1610182290f353a4e23f8e92a70732ac09a8cb6a703109420f8604885b10a42168ed0a517129c945537f8706) (ReplayFast.packedGroup 6 0x3f40868028a11b2e0c5968b5d269e2e1a6b2c1231ac914ae252852a9f1b185c7c6501b8876452a36fc4930dbd3d0e2be91229e33008c8ee4ec18952406a751c2431d8114162a4937889d73c64275421b8a0a086a72bc64925e131c605b92fa98d300b498b4c43875e4232617c4a51d45301e0bd8caa97d315fc5f4497d8afa4c6242fc06925ed20461ee931e813319240ca80d10c9609cc917897d013231a40398c071cae31c42368f13188601c432b8f43049a204442f8c2ea407031c61c46c98c161b2259ccecb167103a615380e8a3f715f49554cd78b0a335a8f0ceb124b5461624d9184a3bb005c94d51d78212498a759c4971d65474617482e08b2715f42c94c5b8932316a8d6c3a510412bce57984b516011b1636292cca353030c61c519580963b0a8bec18b261145be115930a9de30c5c19f419b83363bc28b2c4a908ba19bc2774c8d8be618042fc8c8c840309bc10051639f06144a769c4990666111c7695157821e0bd2899c4990ddd3d162298f4489b312d426c51098c4a114c31f50a18b0a305284dc4b51fdd415631084f3208f07ac2965045896a3d5281bc66d06253bbe3058eeea06718647c790570cd1406e22e840ea03312540a691d69f6f12748ab473d9f6e4412295c73d23323a8a1d4c4f30a5502661d480989be30a6c6f84ffb85e21b3a3b1c763110d3fbe75e8fb7a0ae4a4a7d6c44922c928f632583df22c628f27d4d313079613ba0ebc1d7176216445d941d78b1a163c5d74037840606cc117803703ad3e8e16992bd02163b227c6c4f72031172e2e5836b01663c56262928a9c770bcc03d84a11c7608f272ec6090c162ba2503c5790ae609b42d345af9ff616ba500cf8d0bb122c60368f14904313a43d547639cba13ba363c4f922dd193e2a5860c838719940e141ed859e0b4413781ec83870b640e1460d8b0614820e1c60d038627fc3368cc6838727844f5829b0c1a19b408789fd03860f5431082b10bee19042a58549140a281c27986c70ee63fda306c10f1416193c31282d908b6115c3228a031cb22fd4306466585aa2fd2327ca0b13fe043c4fe80f103860b6493a936d26d6193c4588a030cde190c3119225140d193e4ff83d501e2070c21b8eee8c9b0ac42fb8642838719943048a05038615fc30589fd0c0e283441787630c1627f43048a0503ca20bc0ee8e251042052c3038a0d0c9a193c8ec89e11f463e048528a012432280a7d1c60b13fa181c2308a0c904319944178609140a182c4fe81c30c0e28344108eb50c1228140e1857f105e181c506860b13fa0a8c4f58e4f1c8a27d42a584a5095212b45008a03078e23a40a6919517fd20862bf87638c9242b415c82c90c7a1982332c60b021e27f20e1c5df0bba28243b186651402156c0e188e9029a27aa0e1c665140217742ef8609140a182c4fe8a090ec6156c0a584ad022a070c41091ba8ccb28243b1860b13fa12941ef81c302963e8c1b18ea313d612bc3b185e10bb6193c17087150fd619927d1c60b13fa12943258609140a181c5068fa3231e282a7d1ca090ec619343278f528ab70d9c2ad47638b1218245028607141a16442c68a07141615148df84f90c46150c2c1866d10f618dc2e841c38ec6070c50047638c1228143058fa313f9070e50485df0bba0d9c0e1855b8ec6156a0e1c82f0c12281430589fd13d6053447481c3022a27d42098e4f1b353e8e1ef90970912470c08789f49f2b18ec3304f77918a1d227a3c4f31fed3d161ee8f39081a3c9602687b89e0b0a7c8f04e599cb23c947a28f0512ea3d1c502854725ba281a7a3c2d91e8e142c2d5828f1e962fd48ec92030de53d2e17b8da49e8f10e44ff4f459cb248ac7a240d58afe0352792ce591e493d1626892a09e530a6c3d94f25850a25d2791c1cf17e93c164fe8e598b5611149908445077e16d43d787231cb13bfe7648ecda4062fd272ccf8f13d916ce7fd85b289b710e426d44f189e2178c7f7857484c3098431c4da785ae331e22d8dd6823f047c2a14cc588720712661c333065e2bba660c29f0c0932fe24c91788b6f17042db86608bdf13cc30e85ee997b14dc9604cbb85de0ba44734ca185e60bb44fd416582be05940ce8482993f32841be8c9e9973304c1a549b1936232e419689a08a07044407f850297a701345e94cb9866626c265bc0c3010d03e61fc80f8996b036435a4cb38096011c0c340e581ca4422658c74f22f91aee33686ba995f3ae40f08290995b07849464cab81c20592646cc13069d31d614c8f8298cf0784164c65f05922fb67ca82b697af19c41a24bcda532026c3024bc1991a36a41ab8da6970b008c00b81e69223272427a89c4868b19241a2459b8b362f5a411d299056d208630191d0856b0a7c169810b05691f760ef8111056d1f6614f82d31e511dbe1698bf48de70a7c1698ecc8dc747ec2d846dd85e20ba448846c3893e248a344c077075a3ea22e1cb61096a2e1225ecb65171110b62fa8603059d10a694a857487fb16141e542f588aa3ce2164c3370672102c94642c785e644ca148c5870a490a362c491ee84d312e477642618f961c8c959425f85de116412bcf230e39092616184191d7908fe1939032845310f40e241ef8b024cd41258589203507161ea8333093a0ff20e1c01701fe46ea0aac1df022e0ada090d1a9235a2d3208fc6010be6))) (q (q (ReplayFast.packedGroup 6 0xf5477751dda3ba0ada920c1151cfa180c98d523b822a39f4301840ea45f16042ba522b856e180c852521989462f5a75fc4a51d7d483e3388ff2a417119c1b751dd8c06104a235c58709d9004e235801297c70bbc5f18e20a39b045450d51b78b021982345c6150d15467e30a8f72a32f0bc425090d6a3233ab43018e7ca2f318cc8accfb70f81452e2c39266a0030454800931aa25712a4277501f821e407a891c04d2399446617582ed11f1307e0278c1e84db15cc2bc826d260912c613584b0a0970ee41de8aa69e271f243bc8f8a9da31aa47834a1b895a10522a0c4ff03761482137d20f143610f45084193807e019202ccf3100b23dac0c9834b014a07ee15a806483271f6402cc0590282064c0fd826f1b95064e02c8ef70282412c1a58f130622150476883e51cc2064a825c0b1014a412a7d3cb9309662e826adc3ab1ab61aa27a9d2691d793c4e798809a9def010c75dc0c900c9333e034806f199d11f623e83ad259139de0a68f169ceb16347a94ddd8e2e14b26d4c27d050a29026ccc6090c162d4a6a2ce25082533ae6758ef69a3b04342084c99853e3e9a3a7c07706463e8a1f6c64b0c0a0fae1f683eb00510c8e191874e989710f422389ba98570bc43d848dd93ba0a044c047db873616b41e047bd819e0a4a3ddd0f101623eea35cc135086919fe2038e768cef126446e4637878a175212dc1b704b608521e6c5810a1208642ba4059a72214ec0138059014607f21b4ce7524750c2e20c917c848f02841e641939bb633e41bf8dd282571f1473a40f38892111c50140b98942127448f408187ca10d202bc49d225500ce68e80330d7230ac6a280d91d920ae415987f7037e0a8c0408da90cf23e8431b8cf51b32360401a816b036e015c05c80f31932091c1858029009e37440c9812b084e1ad46ee424781b201ac3de40f3857202043538da8817302dc123408185660ae435c8ec90fee00cc6158d451a3a371404081df1dca4a646c0830b01e602e405d824782663262079c0331a3a00d467a87db225902e602b822701b201ac05c8cf5048636640db86770cfe1a5c0a7836901e6091c64c40b981b205ac3dd408185661ae46e285f70c060ae468e80331856351406c8c4b01024bfc67a8d99006a05ac05c822b0f753496061912c8d7300cc35c80c3225a0ae235cc2b91a3a33d401a8d2501ae00cc35c822705660a8c9268d4502d63aec6d480b90f751ae635c8da91d773c4c6e246b99d7606f435c8dc49d7733d468e80331b323aec0b58d45249a03ac1594ebb845602e468e80351a4a035c3dd40818066011c3ed808081f33b2417b403381f200ca3edc0a301423b2417f8dc4848f05a45f340f981923cdc15c40339932091c68e802f05660ae476481690fee00cc0be813719ea37748918c710d2e3c0c07c8dd1009e49ba123cd1d193200bc15c8ec902d2349406b80f3029e1a6c88c8d8106d237143ed8da880673b243fb8d1d1a8a0364035802f00a60acc15182b9037e05a407986b3229602d405b80bb19ea36a4023824700663e840148d811b320c2c75d514b9a3a00bc0b48d4501b203cc0a7869b1d921fdc15982b900be448c09b8ddca2470d64891804f1ba1448e1ac926f1ba144667728dc48ab70f640a6855aa11b16f48f7502b89e640aa0e6c21903993ace2598eb29fa718249304beb97d649627c3cbcb1d8b3f4c92c4ea98c1239fa71ac70d0ebe0b842f68e349c2b3aa47794b87970e1f02580c495160105ce76281729c1f0efc9ad4e09875e0dba6d1c2fb04ca44626d0c20d266932fe30085ff025203ba632c20d0db52e66027851d0f69221e1ee8886970f1d2c6a046df8dbe3f8a5b8c49b0f61257e3728f551eca179c8e847a1893212844af47579c5e3eca3aacdc51b4a16b46e6470987ca1c22397c52501aa0c92384c48307ca219c61587a08dbf30840ab44b18bee17f4301915882cb05942444269854209a216ec499096a45e2134c4550d520d2c058918b0c0217dc2fe860323ba0b7422f845508c209a220dc32f22e909a6354834b076230bc729843704d2106c21b84b31dd9106e20d92db15fe2cb48c8441b89620f6430c841b0eae3e1a134c6a906960ec4617843704d22e945b88b2d0c321b7a134c43704d2124c55b82e91fd509a621b82688dbf0f643aa86de85bb0b7422a834b0d520ec46178461086e1c247768b0a8e130b7422a834b0d520ec461780b1069e462c230845f086e1c245ae8b8b0c1e2e1c4be8f071712448c1dd872e970f30bc5c38cbf1732467c5c44b99970e15145cc8c64997f2e0c891934e9733383c2ac82251b451c2622a86a906960ec42308e5323160b741a7870912fa2e6421b86390f921de465f4b99985e02c45cd8da107722e647044da187723852384c6a906960ec461780b12316394c905870917362e741df858d1c291c26354834b076202c48c58e530c1e30bc8cb8e091c2a1c245ccc559044a3682384c4990e122e6216ec45506961aa41d88c2f01620d3c8c5846108be482c596860f05ba2bcc21b91b7097a452c596860715e618e43e083b924324234002894d094249845605219864e45c4891514b85ba183c8db84bd086e18e43e3872d06ba0c9c8b8914aa36f0eec21b86330f8e1a348db520b8c0217dc2fe860323bb15cc2c093050af5452e891832f2229448e1978b82821b) (ReplayFast.packedGroup 6 0x256a98cd12d04993e8e0ee8fa2825713f40955317814a02bc0d748f185de0bc4478515d87aa4572989c0270036079a8bbd17717054c3684b83ad01c13c561f28f148397072c2bb5183a3062c42070c3df094a05940708488a5ff124c49951eb814247aa977c57d0b2e173a96dc2f1121d4b0632583df0c0913ae0f884eaa4370bc49a85211a4362d124d5c9ab088226ba8ffc01903be0adc0228cd6a30b0bbc4f84ecd9d9a0aca266c4cd033a1222574caf7087a2ba265dc2f11975451e9a89125126543de19f8410a1c34c7420750618cbe19742e848879022114419f8886a07309f47c74fd1893e12444a7411f8c560994133811e9f530a049984f89853e40b4169879f05613e0e17893109ddb0f9c84949238942124c4914df189322c42527c327039e4902474c4a111d10fde5728aa9163a37c458a83f7125e0ba43048b7087ef2b946f88b1515522c743048a5d149e2bc455482e907ed293e304849705d2186c58090450dca3d545858aff1eca12bc5274df195ca2c7455482e90c1229740d5892f05ce3bb45858df115e13bb624f8e7f8c1230aa732c4af0ec70f74254876295e7114444347639fc611443b14ae582424dc46f34a5386da15ca090c1211bcd098657984b309722bd2090c2e9024206ac54f92811d5e2a6a090c12103560ba41304a4f894e0b1e81c886684c3181c7b482970ddd048609082f704c218545508a99058e4b048bc42c7895619c430a8345154a0b1c4f5915513150b1e2c2830884c3048452a8a4304c206ac52992811d5e2942130c2c724220982163c67109560d1452c8a4f0c0e39fa090c121058e2c7452e8aa90c122b9449782ed05ce2c2c6f8cd630dca126c80f8b149ac738bc7b28ebd095e1b0c5e54b0189664182572c2c702422aa41748b1d0c120fde52e83f70f2b45a476784af0d87052c84b43f796163abc98b848f03562c52173c14d092a3f42163c3f705ce0b1c09086c325fe043c21b8f810f2a204c86b84d316024bba3cac4a9214a105430183270c2a3e0c7c446c387ee0b1c87042e787ee0484163811505ce43821fbd313058f0b1c9b843f5a5d6451a163c2e9058d0b9e21b8d62858f04840e2930d0c2a2a9c1738437058e2a7408a83df26360c9c31c87c10e6a3bb42578c2f06c61aa43ca8eab153d0b9e08a84ad2476286c0e78e64858f18e43df8e2f1dda3cec25c8a9f1d562a6a0e2c2e91485048672e81211be20b9c5788b1d165229745548bcf0e2a1f4410681c5125e127c99b85890b1e16345918b270a0215ec99a833306c60b1c50641c595e2186c5e787151796052c25381c52632055c4338b15095e47fa0e2c61b1796052c24e8f550df612bc3a88867038a2bfa173c2e71be2048472e83f5086e183c36183f7149e2b9438a80b90ca52b9648f80b90fa208345778f55266e1b8425785890b1e163439c8aeb15da14042bd933506d615d41b189fd0cb6197c8c28fa915cd0fde09082e71be20fd43618e5d087a0fdc5728715179d2b962238bcb02962b9424f90d695cb4bdc0ab892487ef10dc1448a5109460fda361c43715324a4421e84a315360fde2608c23063a1c221face5d07ea18e43e083f70d86247c05c926087ef2ba4988892687eb2a64485849f1fd50b9e6f882e71d3a293a173c2e715ca37c417b833b233e041c1fb83f51a41368624e90d695cb06ac14442e795ca04846f882e71b42438452d4da18c1e18e48728ed921ee1f043e585890e1a1c8c8bc8a4f269e2bb45758da10fa10b9e58d863905ce1f2c8acc28126cd37c69b88df122030ba45544df185d22b92173c6390f821c34253887916362954502829b21ee439476c8eed162e2c642c484af266a0f34807820d24d20b9c03f811122012b965508a9915ca06ac9484ae5948618548bc46c3a2b23ba2090c12126e21b0c9b88ae48d8739745788a5d15522c2c49786c31be1048617b931f1cba06ac5728b291352048496d4ae595ca3ba298fc555261a4c7c19d83331bdd4d3e57789fd26430a041814ae59ef21f0472e86ef093a4494572531f85d22a6298cc1ab15c54c5e585911715fd4bde97b891ea627379c52e459f8b3a167c059530f8d5230c2172c20f05c93ef67de82229fbb18247ee4e8798263a1a3c9c20f0f250b961b383d9029a0b9423a5107809e3892736c2d31ba139961938f889bab043c79f4dd1821e3b226e7c4a10932249267ac41323ba0f8c1f081df1cc933c60518e6c98fb33d463dcc7b06fa0de46784c7b9b9e0e0c6794c7998f231f41bc838318f533d667a8dd506fe37426b1c4ad1f02103c20a83e307c2358c9875031895a045491d8a1b214a013c818455d841e162c2ae9107238d4c3e891833ea61b0ba4550530b841e1a4a984c2e905de27aa97fcb1d1d3a295297dc60319714bde497843d12414bce3098f72a5e3031404346eb83a642cc13e86ea801f003c4d252db850a3942965cc510bca3f2a964c6ad124d1e1624e83331da6178c2f287850a194b069488aa88d87124436152ab850a2682723c29b1c8d4a9e0e786649feb0f547fa4e7f866612741748e7ea3ef008c8fb42939f3e0314149529b821e104a945c5531ea149de5788333163949a61f592770051498e22a8f80a4b70a044ba524d850a1b8a925c20d05191a3e0878f8089bb1a3c26e50d182224a9a64fc0cf21a131e664f8c789ddf)) (q (ReplayFast.packedGroup 6 0x1f0438687bf22ea385c7b981cf272a0adc14c83f3189e45067be9336989f1614894832f1531084e6379231189e09741094b6985d2185431a87bf1c5e2da4318841b07ed223e8bc8aac81bb037430a810f0952117c20a83271f0a3e641f183e1149e12a420a922b1c9e14744478df6949f043c7cc86030bf617d4254845f082a407c3d0938d23e623c64788f728f43117c81840dd8c2a293c91b93c71ee6185431a8a4f246e4f1c0878c670f961c8c06e93210f41227e4fa91dd06724a32423c847113d037606e91710a8a42448a053c7821e4f2291bc101028a19fa5b4d3d51571293e527810f16d2185491b91671ee548de30a91751c2e467c19381cf091a47728b5c60718ea385a5b4c2f10c2a18d43df8e2f278e25147b78958949f1854527923716d228bc8cf4b69a46e185452793d716d245ac7f553d7a50a4f5a91bc615095a3f9408786350f821dfc31882e907ee48dc67a93d7064e3e1455c5237a46e27ca9ebc4ad1fca043c30a86350f7e38bc67a83271f0a4f567b78acca7a718c4498844325ed4f465ab919ea79f185431a8f790f82181c9a89125233e12644a650478c2a18d43e387831fd224e482388d8a79b0c446138250965f0ef41e84ae9965e2ba29e5d3cb16d2112c57b53cb88863dbc5864a2fa7164e0c51743ff87fe0c9c07893cb0521429608790a50bf6224a823c4f7208d39c60ec8e709047076441153cb8c023d5a9e4ccbb18cf319c68d81e1195e3d5c4fa833925314f1e31987c10efe48dc9b853c599763dca63acc75202713d43bf87b3205e0f4c809529d87be4a7484b4a4f9c2e293c7c253c3a24a25029e0c29922ed168e32584a30b454c6e5fb8a1293272f8c4c9430f82020c3a11fc23f25054b2e94c82b0a3d309f450f500183ba47a2080d0011fca0cdc0805111849e444412852a9877a2ab284ed17915653e360f58f8c9db30cdc94c4aaf955e307e174919e92b7081c6d2430fa506045460f900080774c7c0e98fe92139004e30a91751c521f0430384f50f660c3c8bc8e290f821e44637861522ea385c01d84f52356467c009939503a627b2162c499169108464f98f7281bb3b644ad40139c521efc38187c10e1a1854303829b255a3a941088f29058a037400952a1865a4b2a15ec3d50c2a0af28e9cd1b0b0e148430091d293df397c7f582e913dd3ff624c919e8a5b3fa449e441d85e20bbc47542bd89ee3ff429682bd0839474e8e992a8a2df128489288fe9f0f0bc417488fa91cb0bc417788e4995f408c65782910c020552656cd1b0b0e39146ca8527067232b208fc263023d1f6e1748f868f0b111c3c246378ce218da05fc0bf0fb5366e05b916e9517366c7f2931a8cff3f945454319863219fa3dec2650f79333e0358cce9b33181c6cc4f4d9e9a005c85d86590c9600f401f81a28493186412452478c121b3a1e8c65107a1172e1f285ca8bdf18242f751e1853e491a079c0f325413ec67d891e0a3e312748f84e3f893a38fa633cd1b18cd32be68d8cae8203040408852a5893229ba079d2a501e6112c50849439286111c2208930a77f0bcc50952db85d24b6a8d5c2ef05d227b23c3c4f50f0d366e7f28d9a8f0f0f548d5878693ef0bbc17489f69feb142c32882ef05e223b484e8ff511d54ef617782f111e94eee8bc8c6095630ba45584ab385d22aca97dc5f525f54ee617882e912314c362c28892900b03841b880af100a4c329d9d1b31fd547ce0aa91f296af4ecc9d144078c0a0c6c2039094847f08fc80043f38c0e13d47c283f30d0d2d465a88f8312cd29a65348b57142a4e0c5595321a1ca4c829dbc903092a29ea9dac49915094ece86293a4a643128499088f492a712842498952a76312844ae53af8c0e1b3c7b987810bc6184c30a850d14e14eb6178893ca7570ba4178891492b30bc44ac5395893a12644d7531b822a490498d81e527293b662c88ed8a753232c63788bca0330f6425c9018a71b12849c652ff89424bfa9d3c4a10926236a9d0c49d27414e96250849d12754bfe24e92fea74712749d142e785da0b9a9d1c4a1127945de08782b6a22b44548bb521181f60ada89dc49d274543ae89d92108b87170c25990ea9fab0f5c7ea521f8932487a9d1c4a1126d4e86250893891a30bc417788d091e70bc417788f294cb2a1c2238a64a73f0f9488f84829e333c64727539d89321274530411185620ae40889298a737434415b5399a1a24a6415949df85de0ba44ef4901894224028b5c65122d53a9e0a68ea6a28338a43e587231db245041814901893224024aec49912b923f624e84a111f94c7e24e931e8f270a6c3c9412b824a04aa98cd31904954e5e2549156a72b0774712523b86720cdc0144a8b895a04544fa923b1516103a572c63115c94e4e250849312a9241e2508906a723031c896538d8926253a517c499145d4e2e24c8acca7130ba417789f8a70f0a6c172416589460592597c44308922cba4f9c2e905de27ca9c1c20f1d494dfe1a3929898973f24625537b83ee0b329bcc4f9062a46329b6ce2508194d3e24c849d168d4cde24e849916954c76712931ca63f128446c527b8b0e49ea625c1fd04c6092a607c0a3181d26ae62589aa995b0434656531d821a3e6270cc5270a423864300804d1ead10a67e484288b33166481f4aab955611045564943928624d24adc4990942) (q (ReplayFast.packedGroup 6 0x2d5a137c01303560f4410986150c6a1f043bf826e87a300ec00981ab0ce216149cb8c61233e123433082bd85ee026a14ec4a309824e7a137d343275503760d58013807603740098cbb04dd0a5e246915680270374009803b0c2a3abc14b86350f821c347fe8213142241c45564297a356111c0eac2e92309037601d80dd03aa09be137912f233d09be8ee915683ab0374009803b0c2a0bc40ea826f126a1124492426f888e31820eac437021e3cfc19382111f0a4eaa06ec03b0026185475786350f821f2c386872301ba07542c381e122524a420eac6150c6a1f2c39187bf0e061f043bf8ffd233e4e541098b45155a3f8489390f281bb0ba401d8eaf2522004e01d861501ba004c65d8297225e084c14e401381ba00ec757801303aa084c8cf849914224e0c55641d58c620ba417789f1165e00149c440dd9c521f2c39187c10e6a1c3430a80dd04de161c0f08211225244bc7e58211225e0bc448982f1165e389c0f082111a0a0754486426f81ba00ec30a826f052e44bc7e54297821e498c9e7426f81ba00ec71487c10c2a0bc413793bb275509be328873508aa043c9318f3f22d60c9c4ac894f06ce0e241dc892681bb00ec71487cb0e461f043a5870d0c623abc08380dd0b0e07840908f57225218041488327000a4ecc137907d153a2b2456083bb07a109be55992a907a22ab206ec03b1d5e38a43e5872301ba09bc8cf9337052e4e52137c0dd00763abc2c28e290f961c8c3e0870d0c2a084c8cf8499168a1ecc44740dd80763abc30a80dd04de0af220dc1eb17190af61748753165e2b32137c2e90ca209bc75781691c521f043af874b00720cec561864b094e0bdc5668aa1065a0ee46f78bbb1bd500e61eb8d4120fa46e41b3846f007203640c686b684df19447578aae842712748cf41d599ae4dc403c92c28243078408382b70bfa161c2538661000a19ca06ec6310836048201dc03b03aa084c0d580dd04de0af49e88787233d0af617882ef083a10f4476426f886e043c7c0826f05e20bbc9b5844311d909be30a86351ef21f04303919f1246110c9a893c28427075401d86150c6a1f04386821304de0bbc838919f093a2aaa109c0dd007610dc0878f810cfe4f1c9e740dd83aa00ec21b86150c6a1f0430380dd0d0e06ac109841d053a44ec9a888f084271dfc7c1821281bb0374875826f242a26aa06ec4370c2a18d43e08607021e037415e84f518ea390206ec4370c2a0374296919083ab00ec0ea86150c6a1fe410887c10c62181c0d588f70892486c97b48f78c2a18d43e0860724364f4a3fcc211065718c45714211821e319a0eac03b086e185431a87c10efe0754108832b0d0e4f4417887f9042710f410947f98c2a18d43df8e2f23964eb2343c10f2456293c296c1cf1f250cae0d58211807610dc30a86350f820844246832b11ee0af2195c03b042219440ea84370c2a18d43e58723020e03747c28327143626ac7be8b3483ab089c01d84370b0a14b42d181ab214a4bfc60f86150c6a1f043bf860703aa10f490d8213a68625120eac6150c6a1f043c887bf0c0e3dcc17887f9126224dc46c893309ea3e1472081d507b20d9c19582130d0d14b601d84370c2a0844246852d22ce23de8978f85021e4832296c03b0422127421b86150c6a1f2c39187c10e1a041c06e84f51f0a390419381cf143644a45554211807610dc30a86350f82084415e84f51c823dcc0e782f11286181c08793c120250af6303921b2091084601d84370c2a18d43e0877f020e037427a8f851ee60c9c1748a1b1fee2aaa06ec6150c6a1efc71793ca8077245c15e852d0076037424f86150c6a1f2c391821121ca2fdc4704211a1ca23da06ec2bd007603748728a68807714b401d8917042203743c3c671091a4bfc3258ff28a5b0af448b80dd0c2a0a7430a86350f821d2c7b98e5f1f064dac88588ec853b10747b9403b922e037414e82bd0c2a44ec8ba803b1c2d0af648b80dd13de0af45ab86150c6a1f0438685870f961c8c0f091290e963de4296860707e63fec487452d8c2a3dcc29682f111b242ac1dd891e857b27bc0f08917042203743c391bf0c2a18d43e0870d0b0e1f2c39181e122521d2c303904707e60af496d935093df084414e8787122e03745ab4787891a19c465282f7189231640a3800c853b245c06e8787189d084e14e8212922f06ac1084753a13a2b621f9c1e107e50af630a86350f7e1d4c3e38783121e0af448b48f191b2485447547b39c2e073c89447878c2a18d43df87c10c0e467c630878725b50ffe178919e852f19447be421181ba18541088297225e4f1489786150c6a1f043a58f7303c2318496d83f387fe417214bc21101ba185431a87cb0e460a5c8cf9395228218c40024297852e19444f782ef05d2185431a87bf1c5e3dbc4f84297820e084406e86150c6a1f2c39187c10e1a18c40f085871eae44a43008525064e00141f9919f272a0a5c99b83bb21550fce31a87c10e9619441f9904b07a10fce556905d156d084606e861507e6004c89788f11fea3dca009c615002628bc1084013820e185431a87c10c0e13d470b81cf056e0a6400987b307aa46ac8cf9395242a380450843f381ba18541f9912f16d2313e9d5919e96d34eec7b943f381ba2da41f99285189d4776246919e989f4e2c8cf43f3820e185431a87cb0e46) (ReplayFast.packedGroup 6 0x23b43fc435590120d541ac835b1b6d0d566488355191d20264048c9293673d5c0f086012645264e84a82b6930f0bcc4b2c07b04792576297938092b30c547454953976a227a4a6c6490a0211c24a1c1b70de911c62388eed005124e637b90431e0d245e06b907e913f245c44f835906aa329a44fcca306b6380a164c2c9113d24d61dc83bb139d2436486833b26b22d8c08a9191220e103a48cc4b5133d245e7028e1106ae32a2487cb29077a2c52486c4ad06750fd62cb897d07ea1b6a482c9751352235c25082f321ad23de3a98077062e1a1a47ad2eb197a47ba478d0ef16491a1e94c868691b3131c46c457b8d52462c2bd48ef870633e2476c8ed190e0d646c548ed86b60d5464248eb8db647bc2a84031806215d2472c6a90a6a3c1a46cc2611bc1223e2ba857700ee0dea404cdb91b751fe66448d8d06ae363a1a0c51d068108b66ac8cd9045a35ca103c20718f11ece1c18d808f5b0dfc6bf47a1870633621a0d21306811e1e17690188f0b374c67c83831bbd1e0e6098e8319711d4e026804f05711d2e6ef8c9b06ae374a35bcb7709722e4a2d7c58d0b5d12f65b284bc8d0f043415945f5893e12444ab44bd96de12e425e45e981623d822acc7ad0b6914b63109044883b107457d8aed08722c4220ec41d21c610ec5b6441da19e2d22200c13d05650ffe30586e10ee60cc428685e918a10fce24e922c87a3365c6e18dcb0ab214dc6e642dd8932124c250894c858b128447542898942124c477412191b6124446c403b9fa22cec24a893680730f7c94e83170911004e00980390076465c482403b8356004c01c803b15262a241de812114ea3abc5338447130d04861de8441130d00ee0098039151200ec7578a670c621e140028a8c807700e40098a7514b22a2430984410c6600ec3e440398512004c01c8121035623f2144c0130512183c7c38f728243048401c801303560f4480f90d7047f128424988fe8243004c01c8121047e23f4144c1ab007108fe24686510c0e117c80f810f082a0c9c3d093b7205e1e048b74121847e00e400990d702420bc40d5890284df0ba452541218c1e3e141998120847f00e4009845f0952043c20a8327272e4ebc3d08f8682430ba45224039802608fc01c848d273a2404137884702120b1201cd0d705ba004c31882890c72004c7c387c10e960b7411f80130c62277c2c381e105d2291401c8121148d0b7686b823f00260b741e8c21111c90b76009810918ce277a11fc013047e4e744808eaf02124a94309826f1f023afc21b832722ea4ed2137c499231108fe86b823f00263e1a11fd0d70026277c00982e9047e29145248785149508fe0838fe5095a33d41938eaf0026183c31a8f850f92386c5388a8514aa00ee3bc82dc802709bc01d801303564e9480f89528077004c11f93b1047e004c01d83fe847f004c11f810704de123460e829d26960b1654589f51e3109be01d801313ee467a11fc03b002608fc1e893bd04de25948cf849f092a2d3c80f8b8e84df00ec00983d1047e185431a87cb0e461f04386877f080212341f9841d058a127c137441d821e117c20a83270a26402c4c94401802600ec1e883ffa77a467a1f9c8f5093e1254509901f14510f460d5823f8076004c11f93bd1d3908fe30a86350f961c8c01d8013047e3d9c51b423f8076004c11f42c58c2a18d43e58723263626ca11fc9f70c2a08fc7b9829d893a0b1211fc9f70c2a18d43e0877f047e467c9a583df23ad09be30a80130c6a1f2c39192b31231037603a80711fb500ee009803b0c2a18d43e080dd04de1c342c387cb0e4607848948919274a0ffa137c0130076185431a8f7901ba09bc17893a521ad09be9d289652772491a06ec0dd0c2a08a631a87cb0e464a4a06ec211101203744ae93b9233d084e3bf874b0a1a17a420040dd88be12a40878cf51f3248ac1f081df067d00ee0d580dd0b0e185431a87cb0e461f043868013007607848948ad0807703742c3803b1d5e004c30a86350f821f2c391874b0e1a18c424c826f088e0784090912900722b1a06ec03b1d5e004c30a86351ef2084c5a4849d01b9084e24c803b1d5e004c30a8213088e09ba109c4990076004c30a82131da63fac1748ad684273abc30a8ab11f9500ee01d849d0426185431a87c10e96004c1148b6d087a0fca114c49d0026111c2c386150c6a1f2c39187c10e961c340f083f322522af2109c6150c6a1f043a5803b0026084c5b68229173d084e30a86350f7e38bc7698f6f16e900ee009803b1692084c599426f95623dca109cab11c0103765cf924705d22b4201dcfe5095a042430a86350f7e004c67a80dd007610dc75691910bea17ec30183e31ce10376328934b0932358c568403b9fd60ba456886150c6a1efc7178f6f157900e66a0907d01e20c9c5f64013802600ec9cb80390c2a181c0d5829d0c6a1f047bc8cbb042500e601d801301ba06ac01c83d1233e185431a87c10e1a161c3e5872303c244a43df8e2f05e2472c48d40398c2a18d43e0870d007603742c387cb0e460784894801303560a749cb8f790c0e46fc01c82138426451a01cc6150c6a1efc71787c70f061f043af874b0ca20bc413791050b2224a44a88449007109be49c8f8d11b1037630a86350f7e38bc3e0877f0076004c9cb826f01ba0f448cf8c612686472c5a843d1a72e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x101c27b454d93b2265c5ba898889ef486402b8cbb1b321532203ccbb0c1e48648978f7285cb32ec27b41178c5e07fc15b80e105ee045c00982e51a0a042c6ee41178c5e07fc15b864b09f6101c06a40e18c96045c960837b01c115363c68cbd04fa2af227bc4f700ae290227bcd990c1e18d43e08b510ddd0b9614785a111ba075c6da41ff83fe0adc317917705ca042c2a6801316d213dc2f7454d8c920dec51742e5856e153415882f7197604fc97f8df71482299457441ff856e18bc65d810f1296004c2ad85f51302324c2c18d051946182c96981ff05ca1e4a4a5c649177513de8af898109ee252a627c27d1b2528be30283ef23ee175c51748dd9b5223725ddc57f09f62eea343cd990dc21dcc6278a3b0d0e285a6f0c27d20f507d605481f50aed377675c83ec9b8719741924301813e02a414a83009b77128451b4db988aa3cfa6dbc8f903a625a263ac2f116e12af66cc8e5094d72e4c1b38baa846b0bbc11a86c9a40a2fda2bbc0fb021600a21a9d2e506a615da1eac0130d9236ac6cc8abd15560f5437d86e514d61d44381925918e91b266d589ab0d92265a6c7ccb32375363615090008d9326244ea89c1136e276c14d83330d91362e59281cf1c7d336e1748ece995b182c79646118c223faa654cc2d123a2dc456a46118c223dca644c1e10aa632b262cc2e905e2235261dc203058129de4e090cb136d281e4b48a8f1726053476749098942124c4ab478d935632a230ec8e50aa910e60e98a3687ab2afc56f8adb15aa2ad41ea843923e113de27b8a4d12122a0c0a690a7268513de27a860b0c3a30b4503829b09ee1e343878c58940f0ccc27a8add03d641ac6ee877c89ef182c27b8f290e0a49622adc01300ae18746168c9322be182c6c5894b191213dc5038a77149a242454b855b1505281e6168a07053630ea644cc2d19b530ee61681eb09ee30ec3c6858b0e1e3222503ca0715b9362e00989db13b226247238996940f2b8450391f89aef07fc857932894d729ac3438a909a8308347524cdb976e3162343c333267518860aa82b103b21a1a30ec62114ee187454846218c3e18845be4cd7a6922b1c06a4c9b93f6074c56d45418afe07fc47a85409297004c54a894b12d9324e64d893e989f074c6498c4e8243048424a849f1359324e859937c930320246498980997b32ec47c8b71146926ae4d589d1138210e44db4ca993aa27048ae89b6994f3e5c682821c992727344718495139a276c47189c113124e1c4cb494b99262b7a3c9c957129624744b5890912da48841b3861d0f250b96651827d1936329c654829b192641c476282e49953297453b8a83152a0cb421d8ea699272e6c6498bae994f2b745268acb15be07ac1b3807b1aee4bc466d4ca3930227a451d89fb11f2324c5164ca19c4a3e6264dcb4314d62d544db8ab5192705343ed479389ee1e4a648c33316992abe0d18aaf23411b2631083d509ea1b22647c0a3079d2eee5dd8524991325bc5708a971fe22e72643c27315ad3216250896a94eb29d493b47cf8c121f3a172c2e515b931d65be8b55198a2e8a62ccadd12d62e5c7f88a90957b2eac56d8a8f1f7e28e2402cabd1755141e628910b16fe141c53b441388262a3a283ca2120e22afa172c96b16fa2e5c1728a3a88272eac56d907114710cfe2ff8507067e104a070c8050bae0382019c3bb00652cde50b807b127d17be5358b43166e2d545a98ab518a2488414d87150bdd31465358b59142e41c455a4c4f8a223d6c2798bae98930864542455b8b16156a616c2f105d2247260fc5750aee141c1b74beda4ca00a25f1d37f11d9039601480e501be10d25e5c33702192eee18d907695af44340d0848494a7223c03a837b14a600a2081c103022e00a418d8ad6940f1c5c37249ed8bc628da1dac3b5140d239e473849f13d9299630386cf1ee61e042f18ff7235d1846308861514c92abe0248aae973f12745564b758536186c30486531eaa401c38a84af07a644f45e54b6fa08218da5b4cd9900262eac5a98ba9151e28e42c8849d0c3e0bbc7eb4b65964e16445914b4f8c124cea538cb2706ce2c2a520ca71175a18245204a71948218245388adb147245643f54b2585d21bbc329871b0e2a44a2520caab164a2d3c37786cf0ca61c6c3f187810e2a41bc5208a9715c22f8c4634b5185f24e842c793a2969f2ec47968a3a964b2c9451c4b3585d22b7a597c6f70faa15ca592cf2d17592aae1778aaa95cf3e9498a85ce951b3cd42bb41cb8dee072c0138a8c8acb14242b24ad7822e4db2563c3391db12b0617b8dc0957b2b6c1078a388acb0dec2b28075111d2ace80283eb09092ac619d8a751b812abe0d18085014238ca555c2e913f52a762fb8f749527192c82845a78bc63f5a2b2c5a106f615b42b280a90b4d2a362838a2e951316345ad4a85a68e092a53ac32f065a2d4a2fac5f51686125449f44c189821c22538cbad20de2ea2534d35d107d243e1dd890e94cf03542bf92a304d9293e230840f0cba190a525c4850916197c890915306e129161a787c5251d28de304911a83970d3482186f70162072a517c57d23f615ca0b2c36d02c9169e283888f1d06169a509d1a5090927de1b58c2c93eb160c29249ef822207640ef939893bf0ccc57344eb89d6026a476cbdb1299202688c8ca112391d4e3a9926e8ff3) (ReplayFast.packedGroup 6 0x2da64978b5114190a5e98a83511f4a0a5a209c93f142e104c13e8e3b17b230145ea4b5184fa38ea596c1e117e92c0e73b8ada91f73b2447d8bf495d3093c64f82508c5b161c06a9110825317fc2fc84fd0c5a0a94094802889ff161c27f81db0a492af62ff90df1c49281e3168a06881b12a422f931d1c4a0cdc2064ab39f9a477a542cc8d2466147a3f4d01b0fd110a60dd842894ef12cc581490183762402532c58106da0ed42cd4a538c1244ca520c62b0db6091494345038a0607641f648fb8c4e19b48a2864302620a7c47d8c98945f3bfc3794a07854e3be24f6c4991745260624c849d1421208e1998822921f243c5d383b91651257e354897c929708642cd491b8c9246da089c07f0225241e3248581064630c2480d2951f8a175247ec649064625f247dcedf05a116e696290cd05990cfe2c2833f068a16e41e685731de235122d4c0ad015e16a247ac0b10695236e938934e918f14041fa43b5876a15ca2cdc4a7201e166a449c1ad0ba91fc628587f08fe73e842e847f181c2073c77487c10efe144c1978ae48eaf4efc49d472d918e1d5c3be40e182ca03843f8872d22ce435a3f8c16501c24eaa396c0e102ca435c89d901f27190e4e6a086da849338bc381824886bb03840b2839306ba4e5c8b3439382ca038489d835d82ca03849d590d6808b0114888423f970e18e209fc07b204103863b780e102ca3e1c17882e90c2a1944009864918b232ec2c08ee90f821f1c39a872d027e318411f89131126246c1c98ae4847f0d749b8413f9f5a4dc2070d0d70942126409f823f0c2a18d43e087cb0e1a1c8c24680130c920c0c5fb828501c216043309129122619c448d40e18c621fc4070423f8c62240411f87f31dd21f2c47d80e10e46168c7c78285120d23560878db891a7083470f413fa1ae4c7c250849311a6236c30a813f11a9239e2ff848490470cbc575479389e636ea109c0f104251e362538ab28073129401c46f58032208a362c1e123a51b0e0f08cae85db16ec6b7417385da05ca343c2e912bd19ee60e91028beb3b54982412b89f204aa2f7c67f2061166e2cd926889b3186426c4225893a0cb411245a193da3dca1aec44b07720cbc1ae459d8666144a2cdc07300ee121a2ccc49d1331156e24e8449254104a609481ec80a301fc0284225a01247b42c491b0808b0114112454da226460a299c3dd08aa3472283c4fb0afe15e42cc91ee822712b400b8113034513de24c8d0687270eec3188f1f04ee0944125807906224bac1c9906d1901101e18b8f0687f712841c8431b9ace35ec1018da4835b069c0d6859a84cb398478341cd8b3e294a0b2c1650b0e07348df82650c020a7c1488b2f00250996158826502ca07348df858709f609b659780d484cb0b4c0094225950a2f740518224839b059468d81cd0522180427e84ff0aee0ada0e6c76f002613ec136804d02ca4c8c1328d1b002623d4937864901f601349918d1b039a15dc951831b0a663c1a136d36502ca4c8c0098f5704ca346c29a926f266a012464f927a84cb059499186310aa507fe132829482cb18c40b286ad020e045c15b80131b1a0b1c30185fd0bee0354856857f000a09b42a983d5094e07fc2ce903e87ab19840d58672858f180427e84ff273505963b78164855719c49b142979e0217520fac6f30fb207d478441b1a0463ae20b2c1170c62038208bd349002503860708117080e123465d8ee90f821f2c409870d0e4612bc14b88fd17ee0a2416388e6822f101c2469157263d038608b816503620aac07042c589461212155c2f700ae20246cc86530e2a0a6419d8a7507aa37041628db70556348464d82e102d632dc67d41b182ca045c07082990c0606c4484901f22d906c69148809021e3e640d88609151e2b6c3ca8a068363194c7aa8ca90e2a12bc59686c305c106a60d4908c82cb045c0b280e105ee180402b81b10b06149480e84f7237e48a440486530df63f5c38a875107f6141c5b243fb8c02160c29282a105320fea27bc60b166e2f62209c07b142d0fee40486531fae1c542c491ef03fe083490c82df19510b164e089b7135210ec53b41b185ee202427b416581c218043018ac70a4a197c94d411781c2045c0d886030532004c17b8cbb05460a8477490d70f821efc3e5912f263e23f489d92ff0efe1c0c39181651d320c0c5fb857704060b1428983fb1a2906c60708603021e32ec7cc860f0c6a3dcc3df8901269a358c16e411781c206c415182a10c0217dc2fe8603002603542bf826d022e4b5c9874117802615fc945801305f2204c2c484af23de07fc653836b014602b40af84850cba128c08b42e59aba359a0d8ccd7002504fe6b1867a81c34844070412f831e1b12070c0e1056e45dc0d8854d00ae20241728d9905ee015c40486530e2a0cec53a8dc1025e04fc9148d991eaa0cec1fb8a751a5237b4354841912fa104c628923f16fd153617b8057101246fc27bc28f11ba30dc72841b1a2ee0adc07085290c1e042c65d80130aae101c246931f11fa4bfc31a82f910261f043e584af07421c34391926906062fdc0d8828511ce1bd43e844079976435a1eac33b14ea35b2172cd9911ba39420ffd1ef1e0e0874058903e822f0f242c940e18c5e07fc15b80e1022e0b9465d8b6907aa004c25180570d0e1532172c2b70c5e07fc070811705ca)) (q (ReplayFast.packedGroup 6 0x12d4259816f16120f9437b84828ba7188c5c3431b941607842c392ed1aee0c6a160c61b1ea60b022e0c4f90a8e188c8c688f51dc515ee8e08f6e8a0f07840b244318862162428382f91645141e21885890a0e0be458e450782de186427985ff1c8215ec59344318aa210c41698de8886305bc30c8b650c6a1f043bf8431162e183458f443182de18645b286350f821dfc4788591134a2c648598a092502204c58884b90b462c1a0b7c16f15f206f428382f70b82162418c859108622bea18cc99b02de2be428382f725ba2bf418c88fa8b83266c0b78af90a0e0bdc96e8afd06320be447d8afe8af7164439645078a0e05bc0de83191b96154447d854e8a0f0c644cd816f15f229441c6c1eb1aee35ea0dec319133605bc57c81bd165a35dc52881eb05ee35ea0dec99b02de2be44ff82ef04fa06f45288beb153506f64cd816f15f24b745fb8afd0e3a21ec7bc81bc86330b4c0b7899b15f2294416c8aff19162a6a0ded14315fd05be0b781bd14a105be54d82e906322bf40b78589220a1fac3918f7d133506f64cd838d037a0c6457e8af702de162414285b10f4a1e8c3bf8e2f0cce178c953850e871b06f418c838d15f90c660b7858903fe0be457f41ff8c46152484441bd82de162443a81ff0c56266c0de89ff04fa0c6457f8165039e3cac7c88afd03d215149bc917086330a7c31584f9228a151c16a828f17ea30d45c381dd03ca381c32d83ed0a3e0c648ec41ff837a27fc528816f0b124b520dec1e1264a151c0b28afe82df266c0b78a5103fe27fc177827d037a188c2838afb0b82422457e91cb20ae2fda283c16f03fe27fc177899b04fa3b4457b860903a62fdc11a8e510e361c7c10686f90d1a1b6c8108afd070a388a0deca510d162bfa0b7c50702de10c42bf930e82df0a7c31585070c921404302899b10ea0b548a2856b13fe058c1478ed115ee074c6af81bd03ce30cc0258e37008e34644908ce7153605bc99841bd8a02009c0de857a8ad70b5428086490c563b241e689070cca012c5f6450793362bec2b58507228a151c57e8af70b1a4a9c3d3450793362bfc28389ff0c1e4d5c8aa8afd0a8a2bda2b5cafb0ad62bfc77487c10efe174c57b860d9fc217fe0e7876e8ba718ac4cd84f9264a05942a189ff039e07a48c0456b85aa451457e858d1bd107fe528856b15f6004c57f86230b8242244cd8afd050a16345578dbf1dce07fa2e0cafb1336152457e82850b1a16fe76d91ca8ad7160498745079dd21f04386850714a2004c99a820d1c422a6a283c6311dd21f043bf876f039e078457b84311fc22bea218c38d15fa266c57f8af70862154477487cb0e461f0454d82e91f1e09dc8308bd714a62bd2218c6491dd21f043bf843113fe161443a8c3106463e22218d32b21662bec57c857d261d0e3657f899b15ee16ac57285551dd21f1c34692010b12163c2c68af915f61404315854303d21aa4618858113fe09fc0e98f9086eb180c75a415d945609f44e5410d895e0b1201cc58302ba43f401c837506de2fa485680b1014a0ebc28390530ba500e62c1815d0072174c2b5852120c6013c87e83af06e2165c1c6866d00ee16fc2e085ff07be425c0ee8bcd1c9e043431784311d2917fe2c190fd02ba00e42e9856b0b061484831804f067917062c1815d0072174c2b5852100ee43f47d145bf82ba00e42e9858321fa15ac29085bf00ee3e8a2dfc3c502ba00e41c6865d0cda00142e9858321fa0ebc1b885970c9615ac2909063090207043178f5120d2115438441b183c6076c01440398b0643f40d88fa10c9600e423d85b723de0dc40f08f00884712d481941b18b0601dc306852708460ce40d844238b06183487e86011326149a01cc5830846148401c84238b0643f42ff84fb2386370c5254039807217042c190651ea100e62c190631f4247bc01c8f50878b05742c186710b9e0ebc2b59063055640fa0aec0770b060e8c2df84fb17d242b4211903f062e1a9c33883c526d24dcc84b8f3502ba393a353c3a30f5519f67f788d6838318140e080eb24a516fe89091990ec1108e5f490ad009e01dc18b84fb0cfa1a9c974847d0b7e108c5e646a78ce24dcc62945bf87462fa481f858309f64da47c08be90b0613ec9b4864908f216fc5f4807709f6160c2ba90fb179519f65f484790c9219f42dfc5bf1fe519f605690ad09f6160c2ba81e11f2d080e2c182030a4a3b5c61385d4840719f435385d4806f06cc01b820326792abe2c68dfc9087210c21a433f867e257e356801287eb12b47c0921d14360f8c557433f867e0fd4280862b0c9233021fac3dd12bd0cfe28083f50a1614044be8ca7178a051408a84ad061e4a0c0ef833e994f45cc7304ca3a08630342e74c9b86f615ca278c5eb09e1324e304849914a61f3c32987e30bd61c54278c8d309e1320665b8bd498c34d9c3d743878c121dfc37c86ef20160e1c11e4c5985d21b825fcc14d17f11916312864498a314d47d24c4f8cda153a14ac0ad01420a52614c217049d08d613e8234983b02c47b64be1a4320dc25ecc4ad19e929a67cf8e68919b0284614442d81462f82148cf5703c218041484163850a47a2059c0b302c60654216483f87720eec5194829a5c201d4414883f189e29a446641299d92012c0ee81291e092eee7b88f1104992e1e2a3864096eb26dc4ec92b713b5) (ReplayFast.packedGroup 6 0x3772192c6270a06076c65983ed09f60c92281c6270b0e192c2818c110e5d140e00c807f224618b20f7d33703de1234426912f0cca140c0e788da8a1f12645cf45038c4e19948ec829f0096140a0f7d395266e19449ce81ef095e49520f7d39d225e4cdc9ca84c5269e186c28781cf0a221f9c34681ef053a163490041ef8986327c0f74511a66e44bc3ba8667053a16242618c9f2669143e9ce912f272a13149a786230c3612344268c6d053a160448d85010a1e1f9c3338589266a15cc975836d270a18f44f7450f8ee6144c24c832f13bd131630d878a8987160412887d300fe252a24bc981225e12349a983e78bfa228a1c0ce4f02c90d9e6ec903886ab188c31f428d83c24c8a139c4ad022a33d20cac19515b9080e1b38e74832b276410181cf04e625ac0ca8a3b03a62ea45458b55000a182c5d8849d1e59065610181cf13b20ba41468ba90c120d5438d87e31f1e3df413b8bb1258e16140ca8fc9174627b47b78b2516fa1bcc5484355851a2ea430489d905d21dfc38686ef13da06545d882851efa1c7c38c868d1c5e16d42d881d70b0213c41c0850c851b09cc4b586c5000a154a139c169190a4acc38d828d147609cc1aa8fd317510a3695987191c5e1c6c37c8169190a080c4ec82e903a609f403d8ba924c208e42ed820d041e199c1468bae84e74acc38c8e2f0406073c13984af0ede2ce2101c9d905d2080c4b583e7147640e413e871b0df225921f3c20312d60ba446483e70b0a06545d192b30af61c6c38c8b7d0e1a38bc24b8b9704e612bc26184c5167219a439f85e705be0834069824a84e706545d1850f02960ba4959871b092e2e5c84b82728a1f4acc38d870d23a2178463a44978966053471a43e7840625ac4ec82e917623df438d8355175232147e9435585d227645d88f7d0e363224139d31116a9080e4ec82e9040609cc0ca8bb1050a0f9c1aa8c8924922d521f3c2e913b2080c139819517623df438c8e2f0e361c343bf8ba91fc2143c5d7858109e109ce10189d905d22e8c1398bb11efa1c6c1f38a5317510f9e2a986c484e700145d482030b0a0ba44648273175e13d41f38b55022a2f6419389ed0f9d0f9e5d482e91c7d09ce5d4860917460ba41398b55092e194c36786ef0e2a1e043f184f1213e1442139cba91746080c17488c9022a2f641938c928407276451d903904fa1c6c38c877f0df21c34717853f175e080c2be84f1000a143c5d442039476276413e90390e361be429f8baf0c921c6471782e911922ec4147878f041a08f403c820309f647bc5e385890fbe41648828cd51b623c14548420393b240e438d827d05d20e1c5d441958ce2161429b859f0eee420c56e85850b3e09cc0ca8b5512d6127c2d182f717720bec5cb83e70b52053413b8f1726322df410c91e0832b167c2c28671095232945dc8777032a080c2e8459f8ce217e44b5859f16aa12a456e85a3194a18dc5cb459f87e2167c2c285a71752078435585bd04062dbc3ea80d48d57078470c45a78bf225ac24f83f10c1217e44b582f10b3e162484f85a71fb918de85d8bf88bf300142a88c5d2105167e33885850a6f06542e8863704071544002927b17ba30e4148419595ba19c42c282770b462e5c0ca80af0786368c2e7820321060f9c4b542038ce217e400682030aa1065633885850a6e25ac2558195061114de56e82770b460f9c5cb41959192065439f43e79f1e1c6c38682e9029a47442f0935086ab182c6448b548683186c58042078e9a3cea0d6cbdb0b3d05ce2c4867109de06b40b986ab1d8e12ac1038929244e242a103c2f1060a1c6471791051f66295a0b9c1ad25ae19c427784ab0b1224bc0b9873d14b905ce33892d7035a13bc255892f09462c2c1698ec901e205cc55441ad8ce244ac0d6820702833dac0a0420786760f9c29b41418272050415c41ad8ce213bc32f81ad237e081c3ea91bc840f023c29284fd211d06b696b867109de12ac8958d251ed607840f286b912a60d04138854512a6128c73085bd06aa1fe42558809102612340d6820716e914de29b833b113d14de29a855084e314dc1388edc90270054010908f12a51ae635587d507cf227c628908f1bae18941f386b88f57482c0a9479f815e0f2484192f88ec301b45f2472d88ce131a1dac3b509051c2600d86a705ee0032353c0651dce026a32ac65125c5191622d864486eb043c1ba8a4e8c5f19bc7154459a15a2fa4027857f03ba2f8a124c249165218bc496845905de282c283865488b309245948ee90d4e1f2c39189a704922ca4283845914151a9e1248b290c5e24b432ac6ad15c918be1249197165117be97591ee863712e40b742498bde2c4c1248b1b063605bc7b787e314a60ba4553431b863618bc4968eaf04922c6c661833b05b22b0218dc31b0c5f17bc589849b049239fc58d45ff85b2116c6eb865523b2199414f8a2f10d61e7a2f7c4630cde092416c86470c86178e311854e89b711742f742498492189c16c84db1b4e116c8c989a71642178c30b86690fd61c8c5fb8b2d1415136e1248e2d162605bc2ff84db15dd17fe124838d85b2374218dc6ad1259092616c8a5b154e0a6c17b838d02de0c6c38c8e2f04923dbc6e3846316250c6e4d382f7154e0b647c7903904ee0c6a1c6c9a705ee296c16c862508b6464c1c68b208bc712bc32e866f1626))) (q (q (ReplayFast.packedGroup 6 0x167a05fcc71017d013609e8d81074a013403e802d18321ee490783ca827b04f466c831501c602d403e837d1afe0eac73084c1069504f601680b517b9038e0b68d81027a35f4204813d1afa02d40168c39212a038c66c416d89d201f209ec09f016b02d40c18cd881b7309464140d19ae6366c6ba40b5816a03446be804d02d201f40bd81a51a56036c065411d9b02320c1ad84271b05036e0c580db09c213a46c28d8306161af478d930708ce11b472a8d7e81b7036c0c58c83016e014c0348d8102da3c9c09e811d072e105c152416d9b02320c34a837d18e235fc1ad83171b063ee4354413d83163c9c3bd86c104a60aec17f40b581a202d46be40f39b1209646ba40d1870636041bf8d7f223e39841d2807d005a48641e540c58272320a05fccd9005a2f7204fc02d07062f7466c407d827a01f204bc5551b0d01f66c1807d013e35f404b8c8306b202fc1fb810f00fa360c3798ae2817f02fc087809f00fa025c6be8d8319060d645718187005a305c82686f301e635ec7968efb049235d48b8827d0c2226a205fc09f1afa360c04b8c8306b2041c826936a80fb027c6be807d018a02fc6c083791afe0eb492f40c580fa027c6be802d082e375c3368e6f1b02025c64193390d2a3c9c2178d23032e45f40d7817b1a5501f6318802d1b0a03146eb86250cda01f4067c193190501f66c28d8300fa135c1e38d8080fb360c20b809f1afa0d64227812d0eb2348c0408f2700f903166c1809f1afa04e40968c831a460d6420c816e81830de45de8d80817f0e9c92f40b5809a00b4032409f809a043c5da4097805a064a03ed17d180e34aa030cc8300a635d4034808f173236246ac8c7f0dfd016e09b8d22805b028405180a51882336401680d11b020e0c1be8d7d207e35fa016c0c508ce00b402d8d2b018633640b58d17019e032404f8603090a197416290970bee04b4156813d18fe360c94786431355016e062802d02d22332016c0d11b02027c6c28399018202d40618cd90192033c6418d7500c2135c6c18097026e348c0169307017e34aa016c02d00a601a436586cd0d321a9402d8c6904f201f205fc0cf1aea032464180c102da1e7204bc09f1b0a03446c084d71b0603140c6818f1a56348c6bd82cb18d501860618cd9013e02fc04b8060817f02d40688d810182027c6c28399018633640648c83019e35d40df83831afa02fc25f41bf805a1db43b587310d321a843a18c6900fa09fc1e040bf814a02fa071c3170961027e1188d7d013e02940518fab1aea02846208cd90192320c06285f70c0603040688d81183231c434a86ed06fa35fc18b8009238634ac2ab81bf0f3a05ac68b80e3009a00a48ca81c91ab235c46b941bf818a028c113822f045635646b981bf043908c605280a30142310412a416d818a17dc30180a3044e08ac2fa8d72818b16a404f80a5018a028c7d58d750192320c25780c101a2360460b837d070a0e0c6bf8d7d062e468c00485571a5611e46c4839b04b216b463886950e4a165430b8f55046205b43ce4479818a03446c0837d1afe0e0c6be930308fa11e46438d7a884b0e0c6be425599b203443d940c581a236040528c191b0a031426b8d831b0e09541a892fb1d090956212841f1d0d032e0968d22818b17e429b8d7f063a032c66c80c504a9032e6c285f90a6e35fc18e85351906032c12acd7504b209546c48ce91ae514d629b8d7f012e03446c08399014a187c34a87690706398429a8d7c8c3f0304638453781a236041be837919b235f40628d7504b214da2fcc0610b53030c66c406181a236046c28399016a029403480611a4601540c786b10eb60e0c1be8d7d1afe398429ac467097e02fe20b8c3c80c303446c080c1016a0294051809f01922efc6418d75005a14d4030869f07061d146be80bf0a6f36240478d868a6b320c6ba80c101a2360493e8c710d3e1d1405f83831b12023c6be44b186fa35fa152c6a91afd03060688d810182360c1ad80c9190503066c380d11b020294152808f0a6a14dc37b80c118f50a960528c190b5217e46be84c9062a30f4294895d084e348c15280cf1ae90a9605080a3013e12c466c8049054a0bfe17f8d7a896303446c08d890b5a09646c2839b016a0294034903b0e8e35ec2ca855709620dc480b45f981a236041ab8c8301821e822d4c0d11b0242dc7b18d7d0b4f0de46bf459f862a425229fd0991ae514de6418d8106ae13246be42c7858e193a287c6090dc9140e147849785b2369214ec66d2005078e8ad90b2830f4e540c38dab03c609f477487cb0e463e3c287418783c64e5413e91b30c9612343288187039e074c90f8665231e4e7499b83030e361c7c386868d092e42b42a391df0b1e4d3a0c3c1e3272a09f40c3829d0a1e14fc1b9871f1f1d061e0f1939504fa089c897848d0ca21ab49ce8303046a1c6c10686f90e1a08f403c850f17d64ab49a7814b0db6061c14782f7055f35841578da4892f078c14e90710a1d0c9630f858f20b1078e19281e31b56194474e939c83c7078c4c043258d5a44ba0f1d1b3092e078a0f7c2d913dd078e9ca933703de487c2c38325273a078c83990c9269d078e0f7921f225e0c540f1833c864b07bc90f848d225e213414f832483c7161c03f81e315d10c9631385110b0e0c940ad85031bba01fc5744511a36a13fa281c1db03c6) (ReplayFast.packedGroup 6 0x2bc0588c05210a09045dd404380c2010c6c080091afe0c540408eaf017d018603980431b02361c18a805d19063064919834b02de14e429783b106b636146c1817b0a92151c23087b5026e01246918cd9031e3074030407380ba320c0218d81001235fc6c3808f1b120e7c0268d17005e134403985ab0e82360c18a845f017d01ce03980431b0e023c6c4804d016a0c547f1845706922e6419d893902ca075a039c0431b020c540048d7f009a0d2c7f180be8087361c02e802d074a2ef402183ca80bb06946be807300b9020e393814f01ed02060048d7f06f235f41be91a919b101f61d2807d177a0f2c787808280fb0ff43db407380121eb202fc5cd0b7603ca02ec31119b1016e26684c6808f152414e40358ade0272004c009019e360401a86a8807b013468b80d700b500d601a8d7d001200f434a9339013d00f60048f27084205b46c24035801204bc0718cd88013013401a8cd900ba00f400481bf1af9002602f8169063a0eac0048d2b008e36140c6804d1a2e03646c187e10d6606243d5405f806a336402e803d005a020a02ec0471b0a00d466c836300ba01ca023c3ad009a345c0048d2b01b200d466c8d83005a017c6be8047010e02143e681690036320c3f08cb506de1acc04684671785011e02f8d7d006a3364016822700fa006c01e80472386320c6ac85570d12094c10b8d73036a08543788699267201ce0398d8080fb017c6be83ad009a345c0048d2b01b200d466c8d83005a020c0b487e10d6606240c2807d1eba119c0a9808d03161ad46918133190501f62c0847d075a01dc026802d12361a240cb84e3042e35ec5e48575111e307c5098cbf05ed017e01a812f19b1002602f80091b09017e01a8cd902fa00d466c836300be36045f3805d990602f402e405f806a33640168c190746017c0b480832152006c1b8858109da431a02fc05f08f601347c08c19005a00d466c80091b0a0e8c6c183631a2e01f45f380832152480c8968c8300ba006c6be80e101760dc41fc893f1aea160479093531f7501f601a817d19b1017e01a8cd902fa47f2004c47f033a00240128e32806b0d8c02f807d1b0a320c6c1804d010234ac04b803502d2039c0a4409789c241a2040c31d016e013468b816b196a032c0688d7c80bf00b402f81c880470c741d586a91d16008c83c808102c1008e18e83ab1d161bdc35480770046005c07680eb086a2534749407d990602dc02e405f863a0eac730805f079501ce0168e61063a0eac99f805f97c20f2202ecd831afe013468b8c83005e01746c0835b09ae017c34d870b012e01cc6be83f9089a105c7308f8100f9025e1d58d7e80e7360c02e8d8109ae320c1ad8399009a345c017805f0d361c2c3a085ab207e3e04117405d805a0e8c1e484d11b06013468b8c83005e01cc02e869b0e16036c6be835907f2025a06dc3a3009a0c5c72a91991f02036c0218eb126d213ec19d40db805a0f6a039c3a31906013401680db1caa3e0403983da81b713446c1804d1a2e00bc6be835907f2017c34d870b012f113420b938e80e70c5c0218eb126d20cec28c93768087320c0218d59005a16ac2e685bb1aea31fc6c480bb04b24bf434e86851e9e0a1c66c82271f85010e0168c190a3a01cc1e186710b8a010c33040738a3a013c026833b26b22d8c7128ec1012d010e1e484a9067500d66c380431aea08b464180db02ae013c0268d17006a036469580d71a461474039879d044e08ac29f40739906013c0398d8118320d6c08e83151732360c1a78199080a3592021c22d0326089c02187bd1af508b606d8157005a1aba0abc1c90086055c0c9cc83009a345c01a80d71a4636043ce835b026e360a01ac0db009a345c01a819301a207246418f9d18e1055e1138079005a055c921822c845f09240df833b0d520ef4027841702ca113a0e4c1a501b506fe18b90751cc1064e2588d8081b710946c040439b0210946c084b1062a064c6c185ab1b02013468b803501b6361426b83990e82320c730804320e9036e0688315005a036c065c07718e2398400480ca834b00b461241939b020e0c6be837d1afe038e07186a8819734ac23380ca82f70c54232840504d218120b6c04d1a2e105c21393411a45055e6418d591aea31fc351412f805a30e403b831713de3f0a071c317082e013468b80d11ec6109c6c28d23031e4b34744869b18e2320c021906681a300b407180d101b5038e0168d85025e3094071412f862e0eac74586f70d5201340168c191cc2447c6ad846708f614040e0812f1b020f6c1e491bf1fc60cea097c417009a345c1db839902ae348c1dc812e82af0134213811d1e72010c19e40e39906034437b831707561aa41b88501005a39840ab909710ce2ef419e833b0cbe360402792ed1ea205942a2890e81a31aa40168f631b060d6c6c08e5508fe055c94b40cb809a345c0b580d90d2a1a5c0c486a10196054a067c3a31041032e0268d1702d600b40c68d851af60eb48148faf01a103162338e5480fb360403e83150d5235fc05fc37d067a012466c40b58d5235fc6c0802d06fa06ac61c8cd8813f050c641407d9afa360435485a6809b032c0268d7d01c6360c016807d06b2033a03ec04d1afa02d403e80bf1b0a138404f8d80817f308469580e31b060c2c744869b018a02d405f413d86f23602026c04d0816)) (q (ReplayFast.packedGroup 6 0x181478680af1d1504be430923b1ba903b60878ac70821038e566860901c62b547748f7901da1ab448982f1269a1b3a076c98f01c62b5477487c1027603b2071c98f159a2a7c0bd8157025e00bc0b681ff156e038c567412f826a04ba0abc98f02ae07fc09a417b8c4e04dc54f8acd005e061c43086ad12260bc40b98ab708760ffa0b9c2d51b4e17fc627864482db263c0b68acd02e62b5422d82d90c8a00f409a854e82e729240178615252245e20b6c98f02da2b54283929113e207546f0416d931e04f422d8acf115a4b7456941618e061df20abc153025e263a0a9c153159a2b3c524898f153e40ac3be82d90e2e1aec82a8ab682a719b42a5858322122a120a4d06b234e1df209ac14915a22b4c2c6813d159a2b4c142814915a213d43d385b1039e1e943bf81350a1a0bc4193891324824d0c01741499492053c5698285029216242d8923d0f4505260a781490b02140409e8acd10c215cc18e813505e207bc489414f8cda15242be85970a0a4dd42e8414983aa04f409a8acc827b151c079932513e20a3c13e82f71b6504ee5248ad50c2a04ec566850704be27c209dcad500261404524861510c21fc431a82f90f9616243918bf713e216041e6922f0ae6085c1d58e61063a129c868867a826b29245698285026a1a2c56a41358c4604d409bc2d906e904d656982850c12017a097cad31492131456740f38cda160c8b8831501ee4424079411d8c4604748448ad2823b292417b811d08c200bc54f812f159a0cc419d8dee825f0474230802f08b62adc54f818705b2174c32d9073064e3a5c3a48e2f2396441456885891da1047616c8e7281ef170464a40f38b060182076cacd153e2b3c3bf902a81d71894336845b1ccd039e142933081c7127487390bd2055036e2a3835481b30ea4461906a81a34d443e040cb8a96001205ac5911f1a49e48824099964e29c477e40898132160c2a280cb0a3a19c404484e709ca137c0b985d5016a12ac25484a3091a034406d8d251ed6073c0f08c051e023d741698cbb002606545ba80d9082631e46ff832d06b637aa06dc0990b06032c28e86710112139c27284df02e6175405a84ab1a4a128c0f08f011eba31f205fc20f0469022606581e10196034400280891ed613ac90740998b0619c404c84e909ca02fa04cc5830ce2026427084df017f17642e781f10b6d02662c180db0b0619c427680bf013207c42e840db8ce205cc2e740d18a96034427482d90c8d03462c1854b016a19c489f85d903e203442d28a0102e50346272918e8197032c327854b0ce2033e2f990868197069c05a86710196139c27284df02e6160c0a08165237e368c068813502760adc94780ce8197160c0658143028a059c18640cb8ce2160c8df80db09de0ec406540db8b0646fc6068e5b018103665b29227155103466e68dc5192e371c1ad8b64819f48cc646852481971f1426480c189fa149205fc5830ce2139c18440b5817e19c47f680b509f63d0c1a840bf817e02d435440bf89f6160c2bc8f070b7a3e8485640bd9e023d0a05ac5830c9202d40f084fb26923c1495882f7078a07740d48bd70ce2139c44940bb92b6325a05ac4fb0ce202d42c1826c816f15f43f991ee816b30fc7f6409f89f6180c2fb82a314cd02763048e810df63f740e787511ff1025e5ea8089181502363f48f6e81034d244538828809b189c8e4403d8cda375a017c03d005e0b5447d8b4b009a2844017803d05aa2cb40408b44810f1c6c7be40739aee0022030d07318be4bb2017c073169600f40ff8b47010e2d140268a1100c200ba043c04d142207840398b4b007a193c2f9854b211101ce530803d009a28440408b450b0e078497680728103061c4d782850c124cc4556407d85b20ac2039cb47259e4202030c03d14c242bc96782d9001100f65a6803d030e435a026c187009a2d143048e39135d0136904804d14c22ab4177861b20b21a4c2c4820d041e47bc5a4405f830e3942026c04d155901769258e3c809b0bbc0c3804d21ae2d32026c04d16960a04113818705aa0a3c6198fa8809b01344d782ef030e21ec8a28b45168e014e2798438809b2d341b389ae8087163430c9058805f061c55682e9005e2d2c8d3850e805f26bc0178b4d0ede29846458aac807b0ba4556402f8cca29842c28609030e2c94556402d85de09f482c400980ba320c0048d7f00de013468b802d005e35f401e8417008636141ce805306b20d5c6c38d831b02109c1d284e91a460f3c06b818f00be173473d80bb1ae9014e0218d85007a00bc6be805d1906014c0b68e890d364ce48d68d8080a700f40178d7d00ba00246bf804d1a2e00b46c18f3f07f20524219837f19b2030431781ab15e234941ae4043807a0174026842f0842052201ec0431b0200f41a5801b005e35f40048d7f005a30641bf807d19b1010e0048d7f005e404201ec02f1afa00246bf83a5027900be0268d1700ba320c01783150086105c848834b231636040588395076236246c2803d1b06135c3a085ab0b5a39a46ba403d862a010c20b834b231648cc01e81370762361402e8c83082e42446c080bd1b120e5429480091afe01bc691818f00a601846ba82590d0235ec15d85e880a7063c02e8c83017a362402980091afe01bc0268d171ae6405c3b0825d0d3240ec95c874707761652030c02d1af6) (q (ReplayFast.packedGroup 6 0x21620d2c45b1b8d025e04b819d1316069490382bd01d90696174806102e6003c0e781a9133226c424e8e3f0ca61bbc3e789a50e2a1f8c2be84f081db19b4850809f85b20c3a007c0ed0492025c0ce81a9013e06944d2800f255e16144ba82ef1f82069a007c1a5134a06740768249001e3bf40d341a5833a03b412480970cca260c30d81a90c9215f493392af133e26740d28b0081db06743328983035203b44ba809f03721604592898a8373260c30d81a9134a16347eb81a585d2262a076c1a91e5a027e04b819d093a12644cc899f08ba4642030c19d05b2025c0ce80ed0cca260c40b810103520444384898b00c225d48a58587030e2c92030c0ed033a025c158898b0cca205c08887090036009c163806113460924113855d013e2692076c19d012e06a40f0897505de06940dc851b0a960924076828f186a499c0c5899e8373025c0d281e112ea0bbc0ce8101133206a424e86530e4606e4076936e837319b454e86408353025c0ce86090c1605cc4cc810185b2040204bc1a91306025c332819c8353235c0d4899f033a186c0dc8999037a05bc312845307ba19f49498c75095e1c742f08842837b235c0d489191fdd06e646b81a9133e126c0dac60b185506a60ce84630cde025c16c864c834b0b640ce4097839e235c0ce80970cda06944cf849b03523b1c4c1867d18562464304816f115a05ca0d4c8d7133e126c178819d086e06a40b789191ffe3fbc304898310f605ca0d4c45b033906960ce81a5034f07fc4d141a5811205cc1788792812f235c17881cf012e07840b98609034a2694250911c834b0bc40ce86490b022dc43d8899f091a3c8204bc97511ae01ec076828f012e38ea0cec9a9033a465c46b419d833a26944d481a5039e3ba43e0877f1fc205cc283800501da476c12441a5833a26944d4816502e6183c7c28327248226c20cec9a9033a073c0b283f7034a25d4177819d1352073c30780e1053e3dcc73e8598834b26a40ce81cf01c2181c77487bf0f963de4717872313160ba47658f8f224a12bc13b84c3133906760d28581033a05cc4d4860f1dd239043e087bf0e1a38bc278898a834b26a40ce8173229e268c280864912ea0bbc572829f0b4218ac24e84930c0a26641ef899c833b26a428389750c1e241409e80050491054e220816e80c3151c311806125da196c8434061833a054c2c191f500c1054e4c1861b0492054c0f080ed25ce25d20a9c62309f2151c2c4858d0a862694771902702a503de2a3858322e203dc19b8060833b06f44c186230a8e078484482d901da25d42e982ef20b619bc48c41998e1a234a0c7cb150af62aa20c5c3bd09ed05ce55082e9031605cc0ff818f03320bdc52a81730b0a19b417489a1162e49645f581eb0e0a1a4438382770e1a1fac38e8e211f6644a410685890b2242bc12685d504ea2c6460d80c727221e7c546419982e6064e16a88fa831f268450290390e361c7438c870d0e0e38bc0c9818f14a9064e0b9829b1c42495c838820d162e1b6c58c418f82e619b47168da7161a3dbc0b7417395420ba40b9818b9bce2c720b9c18b2592062c0b9818f154105ce0c58aa110f22c342bd817302dd062e55082e907ee06640c58193030e39743d84193961a1afc18c82492556108a0c5caa107ee062c12481a50c46064c58b419994aa249c0cc8b170c460674586818b034b19bc843419d85d23fbc63a8a770f2a3972021c285008506661248193a5ba26820c7d0db1c5a2c720c5c249031628141408f8f0e3a3de47748b1d051e38b40c6c2f7092d062e124855505d2062c58c858d25561b8a0c5c18b091a12a472e80e71341062e2c0881e816f02dc85641898bb641620bdc14d26be0e2a0b6c545118d0356280866d0afa152497780d50ba1054e28085470c4647bc1228542827b18d43e087c70df21a343c7924b238d04ee17486530e2a1a1c8e8838b097617b40dc919b116104be5d3935b12dd047611382ef1b422372079cbf705de42d438d40eda4b6092206acf9f226d017602e8ad501da061c071816503c2075486b405d81c601742a580d5159e21ec07940d58a52038c02e854b0cda160c81b8ae680bb04745678ad3025e27c44c7827f01aa03b4017860b030e038c09e81d502762acc02e8ad0827b263c56989f104fe0a3c16c8dae823b2b4c4c7812f13e209fc0718547023a0a3c16b8dae826b151c992412f95a6263c14280d5153e0b640978d5f0f760eec6b4412f83c2038a06ac0d5039e038c0b28ad502570b6493a40d5839e244c178898f025e2b54076802f0c16061c07180d50b0619945698135025503560978ad505b2035480680e281ab038c489812f15aa4bb456782f101aa04ec28a8b2f15a1035607192ed159e03542938ad1027703b4017860b030e038c2a5898f15a60a142c587a8825f059407140ed825e2b54076813b0d5a3fa4489413b827a2b3c4c7812f027504f60978ad5131e03b452486150c661f1c37480e30a0e05944f881cf23c504be09780e30cda152c2c191091c8a21ec07b815281db03b456a838d0279055e1428fce827b03b456a80e3131e04f40a9812f95a62a7c08782d900670f1c019412ba44a2b3a076c437153e110c55b915701c60f744308659025603b4363412b81c6059409581dd025d04ae2528eaf07ba009409580fd024a2914012865901de) (ReplayFast.packedGroup 6 0x5f45fe866d2142061c04582f30122217444182e90c161b92048c06b00de3bcc3b3871500da0e2c42b8eb310a9022e035806f00da227402e802f21fe0e2a03fc22701160244049809500d601bc036807f0262086c44e805d09260e2c09d87130bbe390a10dc06f00d20bcc3998c5a82630c2445a407f82fa129c03f821b061609241dc84a7043601ac0368d331a9a090c120826b02620684261430b894e01ac037806d077a353c6998d4d048609041358f7103422b5c05784c32489086e16d8247109501fe0be807f116a129c1858bfd00ce01ac037806d00ba0ba41c587110e2a1e243f58f1d20de22cc11b836d0a02086c3c683eb095e4ad475e884884371604035806d0432086c5f88d310342194c84b8186861701ac0378bfb0912121c1ef84af030e1a1c02e430980d601bc036886d115238541c542f380d601b47b282f305ff0e2c42e42f38eba01ac0378ef2858f0b1c1dc8131893201ac037806900da04c4436838b071e1cec389413180d601bc034806d18b61ccc7b2813105970e2c43442c790ee21f40988248858b43e41bb8e32855b022c003806900da31dc67286b519c10a1e9aa864084b320ac30d82e283af21048e28814836342ec5fe413180de01a40368f4118b504b60988ec88227368c48082cc812f142c31883f70362142c009812d012e1fc40248fe502261a0c19390350b02467402e86350f821f2c3bf870d0e46144c0e781d722522a1a0ebc631002604b404b87f1095a0ab448d412d825a1fc404b81d713ca280c30a832f0c6a40d43e38a310d1a0cfc519883f0b6a0a1412c411387c60f7c1f08287022600a2156c33f0ce5025e0eb802f0666061c285809715c9075e0d8850b15c906c62258f130c7106be1748e2121e63df43cd413985d20172096c2ef1bcd03f624c805c81333abc5798fe31022012419b809901fa4d242c381b1189200a204cc04901122bcc2288fe31cda0f7400986df035e0b1409c812d086a0ab431485e90766075c0ca8099193a37d41ad8df8858b39b402482bd08d506be25480491cda0af4271905e8093043c22a8fe31d5e0f7479f81af00924c5c15640499d5e3f8c98b8048854715546f940499e7e0f7475780491fc62d8c9ac8cf1177e0a8c18a90f6855b256421a41af832e3f8c7c08e8d1d5e06ba024c10f00e236e497a8b6300920c5401442a79b82325c1ab8dc50b92372a152d05f1e890a8e22a83dd00364384299865f21b90a1e01385810a120864143429d9d76059a143c5751c1215e213cc8e318ea2742109c3e9054e281c0b3853c83df3d3435341db96ee2c0c5c941538aaa15442cb88ea8213054c068c0d10c2610f40b1860700261ab431a87c10212486c49b410980260b4c0f780d1087a004c356810912760bc497940d180260a7c06881db16663ba410987c083b703440ed801283df13d479190d281a3004c35681630c0e251477482f101a1058e0b181ef089205ba0f7c16304f2042449890d705e6141c507416382c6431421e827903de141c3ab41ef82124bca0b1c1ef011209e40848163087a24f42838a1505e64bca0b1c0e1039e02244a480890c0e141c0468a1f02c638ea13cc1ab03df0cac0a9c10f205a004a084c95f0212054c25084931281054e084844312450426084901f0212054c89d808916ad076e77487c10efe18320a9c0e1274a073c86c410982120b740c384370d1d04260c3843725120b740ed8187091a10dc2a68ead02120f4c20a81ef0896054a0f7c60f064e3e140c384370c0e19fc3288e4d1705076e16e8279030e10dc0f78287222a05940ed8abd1d590a1e9a58187086e13d486981cf232109e67b484d304f20174386828708860982143cb5d16da11a43314279a42e288a13ac31b161509ce142896684db30cc7284269801e0a14124425f83c20ac212ec547264d0966140897a83472e140d142559fca09ca128cc630bc618ba122d145029d02de336854b016d08c624e925080733c1c17b803884271dfc24e83330426458a117c2852029078e0ec8250833b078c5fb411d850a476a065c0cb0d89025e2248fe6811b04744e7808d11c2092404b80f1021e26d4222849b1f160cb42014097812e277416c811d139e023447082f10936092475a85f706ea26d430584450339023604b89dd011a045416c82b30c0644c20cec249023a24d477a89ce811b067404b89dd05b2092408e89cf136a111417b808d1b8e116c4df41a9856204a609484f91e0906760ce89bf012e277422d809713ba19940ce89bf104a013406985470bfd067608e89cf0d5a23841788305118a1c6208ec8250356067447081a913ba181c3f889d302ca141c0e781dd03ca25fc20689b5023a38ea0d4c1a9132908b62498fd481ab165c06a402d8c3600b2115c581185108561778e78841f124460041f1803e1bd20f7c847030d072e30e855283930ba43ca41bf8bf64bea0dec5010ac906e62be81ca835306a44e581ab11c2053424a82d908ae3c5c4df41a98356238480f89b5093e182c0ce82f1035227743f889d302ca07844bf811d1ca106a60d588e1203e26d424f860b0946192c178866f08c60b64790864d0c86318c28d81cf0c461b3c4e9915113ad067671689dd012f3ba43e5872325662652007c19d05b2067400781cf00c2025c124817324e2268c31181a9026e18bc4c581a7830e))))) (q (q (q (ReplayFast.packedGroup 6 0x31ca03fc6090ca5018e020803500061fd400582e90e2a1c343f5871b1ede1ff43f68f7d01d6202a020c0070b0200d400181b10082019c02e4041800e01ac036838b008201ac036838b0e1a1c6c17480070b0200d400181b100c6019e337936080c73df440e40418e261b5c1748581006a000c0d8806b00d2018c02085a31002329440e848d02ee03c48ec8849029e1f6c11b4041a6c222d2003c06b00da001c033804110d2232c1c587130dae31542d188b28083001c033807f010a020c24d8040810b01ac036838b10d9020e035806d0716168c02e407f800e019c037806d0e221c4c3c486d718de158c11b8035026a22f462a85a3115d019e01a800300de01b4403880b00161c443c48c6f0ac6200c11b854b2649001e037806d000e3c743cc87970f121b6438a873b0002002e001806b00da0e2c3fa4007800601ac036880710d20e2c388873910fa01bc03484a1249d00060058007000201ac037806900da0bc425083fb1a160e3c86081770776020c19a40638cda19bc45a404180de01b41788c550daa1b643c48040806b00d44678003101a0bc443780310e1a021c41340358006203401a88b718aa1b447b28062806b00d44558089117e01b42d18827107a074c11a40358ce200d43b3871500c700c443740358006203424a806b00de31142398475111a12bc1ec8763113500c6035806d0715000e00180310d5a2142018c00300d6336c4374003835600c416a8031000601ac037806919e600d46a1403180060bdc035806f00d2352c0be8cfc8007019c17b8063006241a4257800300d601bc034806d00fe075c1c582e30e221c4c2f2861b199a0dcc3b28477043e085442292af109d01fe035806d04b220b2033c063006241a43138bfd00ce01ac03491d901fe0b5414f86651996175c7278ea280c700c4834806b00da018c17b8d3080c701ac03682d71a5d01062b085dd0ca500d60c091d88063018c0188181006a476416c82f700da365a018c03500d201b466f803105ed00d603180031daa00d4162848100823ef201ac06302fa00d4031910f00d2340a01ac00300c600d40488093048e0e8c76a908b00fe188c647930480ff08dc845807f181e17d4312858f0109024e2b4800323ca10b49578d0e812315c400180910cda164c10e8027017a3ec2048c091006a15a40018063051e000c03f910f1daa01a40498095016e16b4676817f1f2902de03f845b01090256034809309ae3402049c06919fd02460be8062806b018c0018569012605f401a8ed502fe3ccc5ef8c0e806b00d476a80691a1a135c688817f0cc218ec6894085896a2262031c00300c600d40018063010a088411180b121710216031800300d601a403685690ae202446698c031aae021404a8d53018e0a4c69f85ad061221b4253886705c6186444c4091816e024204ac3a3012902de00180b701aa1bda05bc3a321e9024603185710ad22ff4001806b00d202dc6688bff010a031c04882931a7a3554061818324d63f0c31d8a1b1aa20a0472c40c78cda17542c98f9a810b000c03f866d010902de03185710ad2000c063810500fe02dc4578609010904161de80910baa164c7504091861212d42538090818f1974336807f077a0c2425a809190ce226203fc06b00d201b40984063800601ac034806d10be34dc03f8063022234cc0488105018e34d426b813180ba20d445a838b1cd60852082c10500c5024603180030cda0242088c2db074615f460f8575094e239a082c06d00d634ec42f800301220b6c1478d331a5a16b441d827d011902462be92af226a307a042c06b00d201b40ea805d106a0e2c388871506e6194c10a848d068a22d2031c06d00d634ec03188b30b1a164469888b5046e451417b406380d601b442f800300c634cc03384d71a6a06140618183010a363c00d8145022101fe035806d1a6e217c0018589012219b416d8d330262041403f41318b1201ac0368093020b135c69a80c78c7634e2048c85f17fa000c048856724d5025606383c8812701ac034806d00ba20d4861838b0c2e1c4411b837301aa085445a4091875e217c061808500360dc203fc06b00de01b402e88b307163f7c2af4003812201fc0018ccf00d201bc0368ce319fa2ee40cd409180fe000c034806f0162333c8868cfc8083189431192e48007000c730403180d201b416b8cdc800701fc035806900da000c6648d9f1999000e049803100fe01bc034806d02b2000c6718f7119f900c60c3806b00da017401782e90716182c5db40038c96129c9a99069058e00c41f2862502b60564049864b094e4d4c03f816900ce01a494f836d0122172c04a822b042e409c02091950686000c22d82ac806300c48f58091814a028c0ad807f00ce04c492e836d0b02192c25393530cf604142cd81e304320f347318091049d04c603f84a700ce01bc034806d0902338c10c83eb020a19ea018c07f02b216045dd8031090201a40378cfc8063019c03f864b094e4d4c018801b0b0205640828095026248bc2b9821706d619ea098c5810a020d4c253891b00de01a42b88d090c7a33ca04ac58100de01a403681ad012a338c2b683b4812b16041b58c431cc60932018c58102b605640de80950052078c10c83cd1f3e06b401840958b02056c0de8159004e0734532409387be44c2048c623232901fe03f8585255e) (ReplayFast.packedGroup 6 0x1bc1698de30002313414f82b301f6012c736804d0c56073c00b800f053e01ac520811b0106160c27c81630a3e47540124083964e283405f8aa880df0b4c14f840080d749fc60282cc809f15440448552804b147472788a71b95006e70681fc802f0a7c00b83152146006c1698c991e620b4200dc01b002e3bdc18a90a3053e0b4c093812302ce1e0c02782b48037005c00d831521460a7c1698127187a48cc008937a80370c5400d83152146004464c401b869a0d2c0fb86f2802f005c190801b053e0084013806f013633ac012831f19620d440528007262a304c31382d30e9601ac2a8825f0b060a9c14b406f802e0c8418f801b004a0084013829f05a60a746758cb100220d4200bc2d3002d01b623884f903cd005e851806d1ca630340378167002e2ee404190a3181a394c0378167002e229c1d2829f03f202cc29e4083a1463034729806f02ce005c4538213053e452421580f9232a0ac2037c0cd000d01b603680c9000d005e14f8f49002e0b32036c29f02ce1d2c036806f01060a7c2a8834f069a02ac0d44083a1460a7c33691451d8e0d3c213841f03d901b63a5816700da020c2a7834f069a02ac042c1290cc9020e3a58167053e01be742853b24e645240cf842b11ea0bea036c74b02ce428c14f85530aaa13e4703853b04be03a4939828f114e2f041c088dc80d7189c29c855280d33b8c9964045851e3f649688069008a101c826404580b207842c3927505721444022406980d24b2c0ec92bc80d3077c7da406586a24c547d28ae7016202948b040638c12182c5314059826e043c41c405584023b9474791b50a45010625984b914dd00fe336854b050d00de19989ac806b0a048e7403182aa3892015c45b0c8a00f42a7402383d6006616c8072800303240004017885614f2000c0011bca019401f8c250622050c00b8dd31a3e378c1fc8cf90266349c91a86bd1e0603d46a38191004600d200bc00100ca3cdc00d8015062201041a6834b00b2005c0a18de2802f35ac67c8529001200dc6d78437220604cc13383688003019401f8f37002e0c4400c92750001006668f8cf902d205ac0cb815f1a8d00060008065007e347c6128dd31e6e35ac015801b002a0064018834b085e10843e285331a4e378c291805900aa035c1fc87e1126e002448f86b303660ca433a4031874e00c46ef4041984a374c1888cf90062377c1d1803586fe376a018cc251ba60c44477400b8c162f3a003cf3703f5000600087c100150006003870d0002010428380350062018c08781cf0e1a00d43af877f00d601bc024885b0a263d641938ebf10b9018e0008063056e180c14f8f99012d018e000811501c10106020870d006a1be40348031105a408440a403580d601b401a40418df20004034806d02ca073c018882d04662052018c70d0061001e0008607000e020c24e80850082059441b82ef0ddd010603586f9039e018c386806d00810216035870d000201b4283803481071be4000888502ca073c03185071061018e034806d05de08ea003c735000e1c34035806d0716215a01ac38b10c5002e7748000800f01bc0348f5e800718ac9328323005100060018001006a01ac0368007001620ac716883518aa1b447b28041871620b2005c007000201ac66d882c800f001c00182f1006a01ac034800b18aa05d40b8881d092a127c078881b0e6e2062005c6d70e424a4c001400780060bc4034806d04fa1b2411c400380061fb400087ef04fa01a403680f28003018c000800700160104017889d092a00d4035806f00da118402e838b02f63c5c38783d30bca17b4448870705c6189473684af086a203c424404187e2022a000c03500020104044800b00d601bc034806d05e2020c24a8085010e0e2c0bd87130e1a0f4c36b871b02ee03c4760888b1efa2062043c0350cde246c2548856810b020c24a82f100d601bc3058e491889020e178800700d601b440d80831106182c24f86e51eca0bfa041c007011222a401a866f08ba036c96e82368083000400580070106228400382f1006a19bc48d84a90082220a041c001006a19bc005806f00da1254041891b095222141eb817b10c5020e178849500de01a430480410df61cec1c8891b065e12a44394001806a19bc005800700d601bc03680830f2e1d940438001010a12541788f3c810b001c037806d11420bc425090c08003001c00580350cde020c3cb8765010e1cec3cc86d90f12022404280011151021600580830f2e1d943b8806b00de125423a85df05e21b92041c0350cde001c035806f00da020c0438f1d0ac6021411b808901b622a422e8c451115021e035806f114a12546228f5908e622247328896810b01ac037806d1e3a31bc2b193a9114208dc62286230a923a6c4424083806a01bc03687650106021478e8563275207fc11b4085800e229445d82f1092a182437d40838ece1c54035806d059600d4037806d0ac6020a005c00300c6200400580350cde001c00187ff036201ac0378c451eb21fec3fe84a90549018e003800300d601bc03187ff1de6002e3b387150015020e09a823680c7001c62a82f30da1010603780690666342c39c83fa800f0104035806d00c60bc424d8c550da21b647b2838b00fe218c0208007006a01ac036806318aa1b447b2838b0106387443640838082018c62a86d50e72)) (q (ReplayFast.packedGroup 6 0x2242598b1480e301c45068003001e297413e802d17ee162438d870d15520fdc3499071041a47bc59340718b0a22042d18b1500ee24bc17892930e36294c0b9803f807e01c203bc00301960fda00dc449003501d6255891a80e336540f089b30a4213f42bb40398c661f243bc803900e2279201cc1eb11e6379a000c00100260be42c4803880e3112c7c5406f832601c4037854b1e160bf416c8dca80e301bc2a5866d0b061744770831301ee1764044805905da413a037c66d007e033c146803f83c200fa027c3b909b100fe2a580050422341401f804f051630e42c385150a8a2cbc888404f807e152c00291a924f500fe4fa84fd09fe346c2bb8290803f013c0328b730b0e22540f08507032a00fc361801f158e0b64310403f80ca2dcc0278507032a26f40f085870a22312c16c904d007e01149e68c7e80d719bc22e9165123614aa032c003009e01945bd85850c1229cc30d806f0026065403887e300d62dac63a8947255e2d8458082e9157501ae7bd806a80e329cc75e807100ea06ac4a3407580ca2dec027858514e63af403882ab16c2182403a406f94e6013c0328b7b0b0a1824324806f1d7a01c484182ab128e2d8403ac2e7157501c6027806516f616143048b6b012e170c63a8195255e251a037c64914e6013c0328b7b0b0a18243f187eb0e4601ac5b58097252606544a392af15762d84174834080d7013c841930d128e3e0c5984065937a0a140328f8f157501964de8285009e182438e871f0e323de43468e2f1dd248042da81950b1a2de4324858100ca039c55d4065891a3c845b5818709aa0e3475e8a72809f28744de8bf70e36287413e804f16e6074c1778386809f2874177804f01122dec1408065051e0b6402c81ab18662cc44a3849f1ca101960328194809f287402781950c1e095c4de9039157501960b281cf0c1e26f408e813d16f1013e50e804f128e0bbc4de827d0d5a29cc032858320b64abc2e14065943a26f45bd828f05b209f46198b6b05de062a027c9bd16d62fdc38d80591662182c9a2404d8cde0b642e9404b89f217bc2a140438fe206ac04b402581c2130c2538f1513ee1cfa010c6710006004c3f884ab0689007e19b80c0803b2cfc2c68b408037112c017401583a6073c4f080150bfa0a643008a4325ba0ba4124858526a6123400d820d05be1c5403f401b8c2e092c13b90590b1216449178a58802b073c03e400785d2010a001c2d3053e0ac4001804b1d91000e0008017003e05bc001800f000e154402781e1031e004677487cb0e462fdc0324007802e00040038271037600447b58167003e0a7c31585310c0a0fb471292bf0002001c1388f6b02ce0a7c31580030bae005400088fd1e0e155200ac015000e07e40d0862b053e3dac0b385d7002e000413881bb002214c43028e2507da073c00f8003258a006c1598b2d01e205cc00e82751b3a2c9a00ec16f0c26034470b8aed047e2c1a00dc1cf03d2003c08d80830a8a09a47c840158c563f1a008c075002a00740108077114e004400d933507a221fa00fc0070006000414f801f165a2fd42a881d903be3dac298816719d6229c3ec401f9d92001c00b829f00221f645fa804b03763b7c14e806c8023003c453882f25c209f46d240078de61ab414f80010006013402791490c560b340cf801f002e003c602801117723dc4003816718fe06fc70381530049013676486ad0099019695989ea809b005c00f936b01e205bc001810f08ca2b8c0c38619196e33dc7e58eef166d007e0018001053e0acc5968bf5009615440ec862b22920b3406f88a7053a0132001c29f0c4e007c5fa82b30096000c166829d114e076416880df009b304c0144003803e2fd47b58167000209c40ec829f0566012c5968627002e013432d865d1d2219b431d80dd0206153c298856b19d60fb400185b911b2131c1308d9d083901365fa8f6b02ce0a7c3138001009a029c05680a1015e3b7429880b30c090136313829f009a1c04167404d8c4e04b4321401f8c4e0a7c00f828f0cda45141588001051e171c2e68f0b053e044a00fc01700d6005c0268173001e007c0e980650c4e000414f8d5f00de0b4429d8ede80df013400b8173001e007c0e98d5f262601945dc800702ce00443138001053e1f5c65c401f80ca2ee40088017009a007c0b98627001e0a7c15d89eb00e2073c989806f1f1e1c6c38e877f0dce3f8410581e905a2067c5f78f7104a6364412d81b70de22f445f981f280e3005c0e18f2e80df005c035c8fb04d101960268627053e3b34166401f803e005403888a7105e4b840f38cee809b005c43d828f04d201344538da4809b005c43d8269051e30d4042887b051e005c134829f056200043138017053e07940ee851707da38b426382611b59009600b81730c124dac0e7800f004a16845b44025a626005c6e780b9124628f4443862b0861000614f82d305620b4c14f82b31cda00043158017004a0924356800f189a01940f08bd3009a0a146d7404d823e19e4878878480030094037804d05a6005c007829f01a6000403281df03c20acc21880fb06020dec2c0842914d249fa032c28f04d236ba012c02501a601bc02682d31cda378c571867100c9009673682d3053e0acc315806f009a31346f1802503b207843a78bd312fa374c03591d503e901ae0848a74804b) (ReplayFast.packedGroup 6 0x1c3471787030e46441475e8bf707422b246458e21128643ca03bc0770502014c032860f0c6a1f043df87cb0e1a38bc38187230aae0a144c2906f035e263203bc0530c1e18d43e3868d1f9e003a036c50700a5019e197800e80a70084036805322fe488c08a845f07e9014e0368a2d139a09f40368a2d15960bac0338b93139a074c304805325be2e6a029c07700da28b456582eb00ce2e4c4e681d30c12014c71e8c65032901de0368a2d15960bac0338b93139a074c3048b9d04fe01fc7408d070dfa0e0c11e406d8042019403b8b431d5e01b45b34077959627340338b930c12127403b80e7173901de0328a8300ee2b2c0338b930c121614592407780ce2e4c03b8b430666488c0e78acb0c12021c3b98c58810f019c2898b92810b3ddc662407780423abc5b3800300db2a0c565802105d206ac0338b930c122e2c8bf852c80cf008403381e1139a032c5458b9d1686488c30580e71595019e0338b9d007a28b40338b9d05022b2c6308e2280cf001401040658d5a008201ec3bb001d008e53d806f150100860078021004601b45c9800315061b74484861b139a0cbc01dc60900fe39447ee8e810d2217ac61d4023801e01b436e805905b200ec21b802308761114032803d16be115c5c140659372115c4e1403d85b2000c0338047007a019400c81eb14d9019e007833105b209440c3809c80470b6402c8003001e01b436e89ad167618240118623008e18bc5a08187005e0efc86a403b85b20164001800f00da00ec59d89330046182431180470c5e2d04707802e804726b452f8023167900ee02c800f0dba00ec033812107fd019e01d82d900061b7403b88ff010a3df44aa804700ce01ca042cfb70e3501de24f800f00761b741ff403b80b201b44a7803b036900d601a815c80db01b4108806d1a36161c0108077010a00fc5ce4085800601dc036806f026a02345ca8023150101de03680210dba01dc0078003010a26b45a18a5f026a0a141928b3c810b1b74036860b07760cb4118902504ee01e493d4077893a1284499406d80da021403b9392810b000c0368077051e28ac046815d1c72020e17b8c3680ef00d4001800f0dba01dc7be871f0d1a3f3a03bc9850776186c2d985890b1a09944e4404b800627340468985006a0c9430d9059229a271c2c489c90a8e188c025406d80421b740378089145a255c4e68b8b12c2000c541861b238a2fdc84d84b70e361c7439187070df21b4c516827d00f64d14005898702f217840e88917058501ae4e28ac320722892010c06b0c1e03840e7802100da0a249c993a704fe18d478f87c10df21952010c06d05ba0224010938c80db1b7486b406b8a0e000c3f8806314f5019e0f5895080c7018c15d87f10026185431a87c10f961c8c033870d2526237c13989630db60834710891480c70aec0314067a7560c0a031c7f10c2a18d43df87cb0e061c8c94988df24b22452030c1db12d1017e570858d15bd00560b28631000601c40f081dd03ca045c15482f70136005403681b90aa500560e588e503710046558800f802201ac00a800f0cde118c16c86430be2188c02f80671609017e00a8011001e19bc16c84630c86188c02c8aeb00be24a424f8cc702de39dc551405f801e01ac00883e724cd003e001806300ee2494178805f0c360184035800f010609241428f7d229a416438d8b110b121c34999820d0fa20172041c1ff002101de030801100ee018c0418085001e039c02e4085810a061a041c0110c12182c0b98101005d018e007806100220b640238249050a018c7a5806100220b6402382e90f760a5417e904b1b89018e030801100b20b640078187008e0924142826d1ca2097472e405f810609240308087038a003c1428011026a0164031805e810f020c12489e105020bbc008828f00b20b640c3826c810700440ff8061810a061c00a8a5700c205cc3048b0f0c36003c04182e91545020e00a806b002239445808c75050a2c1449492af049101f63048e3880c3004402c8015002201bc124818715d6182c030828526622a8a00ac00f00fa14a4001808702e613cc00a81cf010607ac52182e9146d00560018011001e14a4011800305ee003c008801505b2359a043c01100de4b74124408380060064008407d891a004403e8083001e000c4f082f725ba09243368ca5068a17f400691ff0d4d020e00782bb0a52008c008407d80fa092496e800e80fb003c008806f033a05ca03bc1ff049101ae00780770022195c32f935304920a1400180770022195c32f93530492161c0b986090b0201f42c68aa514b20ba40739255093a37c491c84af00d62bb203ed2010dc61e8c1748e2f220a290a03bc0770afa01f40b986092612020c504808713fa342c1998773205d021e008865701da23a43d840838afa195c008800f00fa05cc30481d304fa021c5a88083125612740768aec810f003c03e817303a6195c00886092612021c5a88e3f121603b454c408783a602fa042c0590021020e03e81730c124c24728407d8cbe195c008918f00ef0a3c1348003031a0042038c00300250046008807100062b92008c07100c2141c0084071a202000c1fb80710492000c52e800f1efa1c6c386861b050a41642c4914d164e47bc1068e21155101c64408071141a1614001803f07ed01c60388b0b0006003c52e83f7238a))) (q (q (ReplayFast.packedGroup 6 0xd65d08eaf16a6275414d8033082e12cc79d87c320b63a7c3f1827b05061d7c45c8365041d00ce1748ada80633aac6cc402d921a4732012c4551811008e7c789d5050a40e45d685a31471006e3258bad05d2230438d87190e461c34717906f032a006c5d5850100460db40058b5307be358c547862b256a4b04408829916ee0b8430c814b021a19a2011cc2316ee186433484af185e002c5a9401b8e3238bc38d87910eea461c30c836318462dda003c9d509560ba43388bd71756001c00b801b147209f45fb80bf26161c8c0e78a8f00160a7c73e8b52800f12ac5eb80070e364aca003c49317560ba43c886ef0bb6177400388528043000c547401d802e25a424a81db013200740a6800314ea0cec17b8d491956348200ec14d01e240b466d8a8e801b07247368a8e800f124c23382e9000e2e847d38b010cd2177c3f1875f14d611ba003c00708ce201410682e90b0a00345bb86b700c2445c819908304ee093418884ce801b19c4402858526c6005c04c8b530922366410682e900062a3c17b8e5104ee0934188800d21060b9c4b4400793aa2eac1748bad000e16341428f7d16ee416438d85db0dde49b424889691d562d4a00dc5851525005614291e71ef900060018000802704942198ec28003004c0388507000205b40dc4001802601c400086310aa6045c0b281e503ba006a000c01300e2141c000860f0c6a1f043df87cb0e1a38bc391801d002a2fdc4f391050b1247bc1068e2113f10056007801300e200540008be9022e059400e850703ca0774307828f1796073c09e828519420f1c41f8dbc803b141c0b2860f039e023400e808d0c1e18d43e587230f7e1c0c71787c10e1a073c2ab813d20de06bc4b9401d827a25c200ac0150041006e2bf8be311c9005600a80710026141c318800f000a05b404485410c1e3ba400d80090f961c8c00e8bf7007100560098021002a0002010c0210026141c0078ee90f961c8c3e3868d02ae2fdc50a93890ab5008677487c70d1a1f0439a80130a0e0594038860f039e15fc27d800f003a023409e822512ed007600985070c62003c00280890cee234400d8fea8027010c00940198c0600c2009c01d1d3a27cc174800f0026006400e86150c6a1efc71787c70d1a2644010815715b100868828589079a3af425788650b02192478780e31ede12cc55c80170b36077c012401d9dd21f2c391826f06090066031860f0452240a00bc0530042006404f80210356005c00e8b3b0c16271400c8a25030e38e200cc00f002e007400c80530066008c0ff8b908047005c032801d14f6186c02980210046395c5c783bb0b5d008e00b801d1676182c4e2818701ce2b0a00ec01900a6008403781350a8e0134080801d0c36003c01b8023005a28ac4198a2308b20efc2d78a28805b00dc0108053020200740328019009a061c0378135006a097427c85470c460bbc0168bf70b121c6c2a18055186e1bba01bc05300de006409a863112f20bbc025402380a6006402684c70042040400e806f026a00d412e802314460afc16c8dac8047061c8e284bd195a2caa00ec06500a6006402680170046261452f81870c16039c523401980ca005c02982d900e6007400c841b14f5006602982d90042019417b801902550076032805300420bdc16c812b002e271400cc06f008a078401a8da4802f00843568019148e00843568019002e014c01086090a16261417b89e304fa074c81c8e39033a02fc38d848d14fa29fc37c824520420a3c03c8d61055e068a00bc00f05d200640298017003a29e402c8a5f030e11141ff401d8032005c4c282e900a6008472b806b14fe2a042c6924c80330aec02982f70032007401a850280670164029401d8032014c01080370932127403b8033030e26b43378075003a022a019c50b022a0954486800f05b21174019407780a600841f984db171100de029805900ee00dc043800e81174b648824087850a3f3c18387ae80ef00dc00c861b16820ccc01d82e9159100de03b8021064e095401b407780ee26e402986090a1600844c682e90a5a3f744e18e57122101de00c808d0042089c30d8eaf006e05244c6860905d21bbc3728ea90e0a1c6c7b281ae8033014c30480210cda01dc2c28019010e4d4c60a848d006e263417486ef0dca1f8c7b2808b09e23f72045c01900a62634174802100ee19b40439353091a18242c28c15135a362c4e4408785760af2035c2bd2105006615d806b0a5207ac00c805280d7008402982bb00ee021c246806a810f021c03b80530c360aec010806b095a208c01d82e91589021e0ff805280ef014c3368077091a021c1a28979145202d40ff8a26810f01dc0298087011601642688186810f014c01091c50dd6021c0d581ff0b8501de043802100ee022c03e81ab1445022e01081ab1385021e075805280ef134430484c700ee286471c89b880ef014c15d84b505b201b617b8dc880d74d4c17b81ef0019014e029808700da089c0108077000a01ac774406d80da022c04380530a0e2b0a036c05300ca004c324802100ee022c841808700da29ec5c1928116be27147578c8b16762e3422383928117021c03b8021000a2892043c07700a60194009857d0c920084787809680d71f2c391806a80ef014c03b8065002501de032855700a601dc0468a810c2a18d43e087bf0f96) (ReplayFast.packedGroup 6 0x2543ee90930052035c05a80d9000e16240578c9a8093013402e803b00020ccc001804900c50136356806a807f000c002803b007e366402b8858807f001401d8d9900d6069a01dc585007d001601d8d99000a032402b804d0dde1c6c037809f2072012a037c0050192015c01d8d990dde1c6c026800100de194c37e86ef0e3640e403d902080770014064804d011201f404380df04fa00ec6408f0b217d01f6002804d00ae032430586ef0e3600ec037d2b300dd00ee02b9138800b0014017804d000201f400080810c3602f4026849d066600ea040c081000a3662040c02f017a0134047800100fa1274040407d810e01840e9807d017e061c5eb8006811f02f4044818701030204356806281031bbc38d80f92072013601a860b093a2164022403f810200fa024c0e3040d00960f091290ede013200fc4b9003d004e0128059002600043048eaf272e015c066804901aa194c038872317ee01e2012c059004a0244757810f00ae03346dc8327011d02469cb83c6811f016400980011d52001c17a8db9013203145a780f2804b235402c8eaf00ae00940098001064e01242a880c91d52001c0098f25011e0bd432f8099038e30c2012c0130122026417a8f25004902460e3805900260004705809122ae0d1c068409188aa37547578013110e4bd40488d5508da384c1d88074812306449804013821e319c087809100b23f8c00980c7078e02e41478dbc8123043c048851d1b71024602c810f0121004e08780590026235428e809181020b22009c10f1b72115419c810f1fc63ce404c80cb0c520d2403a810f0b06391479c865d012219641ee8e6d086a1fdc00940cb821e3ce432e85831c8a328a048c583237e328a03ac197018500be04e84ad020a00bc065809100ea182c2ed8035010e19a482b9038819700bc082809d095a01843058074812300bc082809d095a032c03a860b0bb600c401a866920ae3df203ac48d1eaa01d404840cb820a027425680cb1b320004068802f00eb12343728e2f1eaa1794080402f820a12ac04e84ad091a12cc02e802f0c16194c391808b1c723df403c80750196040c00041058956027409c84b30cbe12ac09c80bd095a027424682e900c2041400080d1010a029c0b481070d5a008c0318f3b0f861f8c0a8875f1d3e08b414c80070fba23b2082c0450196019414283bd01c61562081c609091a2162080c48d0cbe3934725866b0b124cbc00340d181ae034406b80cd091a03fe0338b4e81a3123404e84ab095a034402e80610c2e12cc7a38eeb0ef9034607f80d105d22d3a07fc6170c120ba458040f98d5a014a03dc07b00dd03de04c801a81eb007404c840e81e725f406b400f86be003a078c361001d03b61ab800e81d70d6400740e986b6003a071c445001d033e23383ee8187119c2654017890a005a05bc48b002d02be1b68016813b129c00b4099894a005a04bc3e5002d02563258016805b19fc01640938926080a040cd1b0101024630b80d680ff12640454057819e015c80f80ae80ef012c7f7806280e30ee4007404f806e14b401c402182b6005a003c0070042084403b4021800e01dc0248091000218240108097009e02740388093213601fa038c0770b46005c3c38070809f038c24c800f087e013a010c021000e01dc024809100020a1404a809d0356024c2118070812b0084142860905e21284728407f9cda025203bc07700fe025c14082ef06061c7c346800f02ae008203fc0c3086e026404e8077000e01fc00180951fde1a3c05b40c38132027403b84a100fe024c061800e80ff12841778089000201fc37e813f0041030e17783b909b9026603b800500021824061801700e2026424780e38356024a061c07700e2001c00280010c12026424c8c570125026617786ef0e3640e401040078132127404c80c30c161ec2000c001000d0046000801080bf000402f40e180024aea06fc001166d0376000827881b7000409740818002020206bc001032903560008e3081a700046d440d180023242067c001121103360008c2c8193000440440c78002243a061c001166903060008a88817b000455540b98002237202bc00100ad02de00090e8816700048bd40af800245b2055c0011701029e0008abe814b000447140a1800225ba04fc00111f10276000896c813300045ac409780022eca04ac0011529024e0008ba4812300045bf408b80022742043c001142d01e60008a3480ef000451f407580022e9a038c00115bd01be00089fa80cb0004570406380022932030c00115690156000887080a700044f4404d80022a5a025c0011239011600089968087000451040398002270201bc001131100d600089b68067000449f403180022d6a010c00113b500761ef80168037120c00b400d9c5e13c2003c01d003625a44ea800d002e2b6c1748007175a3df439180211d5600c45a984910ca500864ea8adb003a006c4b48007175a0a140068b770d6e40ca00ec01b12d200cc01a8ada8037003400d8fa71fde008200dc169001a006c00e8ada8047009c0f8401b9472003400b849513aa2b6c0ed9039272e1c6c6cc926c801b2b6c00d896925661c6c7c1800d16a5006e56d801b006600d200dcadb000e006c011403596ee0ba45d086ad096a45a454740338d5a2a3c56d8033006a005c25383e522d212bc242814b19b5)) (q (ReplayFast.packedGroup 5 0x430486e10ee6019c817800c801f001400e80210002004c341832716c6000c016922905ee10dc0118585003200d403f800f0cd212bc00a91d711ed003e3f187e50fd61dfc39587230a26003c1048f8e806b0ba40008ea9001b001c17486090ca61b947ee87150019009601080010c12001406386fb0e76019c07f8ea90712035c00383630b020092010c0210ce20014254800305ee026c6528029805e00a2010c1ab004100ce01780bd0172015c7284031813e3fbc0294023878e031c1514019800a04547f280230032487421b8013014e017407e807109b100be002830f028a00b2010c0cd00ae00840008609000a004c88b80ab014e039c01c40218002182402b80cd0dc21a34002801d00420114032822f21da0172010c005003a0334000860900ae043c73690ed01ea008421b80e7018e036a014c0c900ae000430487b0804b007404c8013002a35e402d4021800a004c027808a802b007407b400b801601e2008c0ad1d6d002e25a8042800b00140088057001600c4050860b05e200540328f830ca61b8438d87150ee6008400393430002161c0124021800a002c008805700620284178801500ca3e0c38d87e30c161b843b986530e2a160427880251fee000200ac0050022015c005803101420bc4305808d01a63942005c00b0022015c0108035050a018400a80e71f1e16242f08d990e3606648f740218022015c3058021014a039c025402185e2182c00585570022015c7c186530e0a1c6c3f1871500063df47968045006e41bc30d81ae8017001c005800501820056008803305e2015c0308035050a0624073400b800e004402b860b0b1a002c06686ef0f4a4804022400b8022182c066800b1a161c543c4801100ae001c06686ef0fc616340738775230e024c33585e70c320d8c25791d1029602dc04b803880231ab4002801100c201943058045050a005405e9248802b00140088063002a01940228285000e017c2df40158b02192401783d4802300440d581868023001417488590c1600c401a803d00290016002803b1b3200fc0088057019a012c377871b25250046002803f008a0154030803b00021614026805d00920ccc3568063010a029c04b8107004600440148125004203ba008c005007600fc030804d030e012402e802f00020ccc3568085014e025c0318045053200443be87290e66014416084af00360d8c038838880a30ccc03880e301e208142ce4011800a00ec000803f008a0184026804906661ab4031829900d6035c2fb805d010a029c04b861b05ee015471787030cd20b0c257811926fe10d419d801103be051c028406ba0d6058492b4029812e) (q (ReplayFast.packedGroup 4 0x5c0e08dc10dee011c0a083cf192e001e0768dc4800b000405880ad014602a400580c3001a001417b8dc90026001c22d8dc7001e49d445187530029004e03980058002016405880a30016011c0a08005079e0bdc64b8dc501da37045cc8dca800f001c0f5801e801b000400680130146191422d82f71b8e003c93a8b99002b3cdc6e080eb192d003e0058cf0801b02b4058800b01860104036400b8002002c22b84630c5e188c0a082f7192e371c07592331b81002e7168000800b000415c810b00060014312845b198e196c15886030c020a8400584350fee1d4c0728525068e00aa005c00102564c5c03a400580020ae407d80590282059c00182f70e5a00146e48007897212cc4dd400580020b940028f7f2162098c0138623019e40f2002cc971ace08246d24001800a0004108800b001a00140878001000e0224009800f0166051407a400f800a004c00192290cd21fac391802f01920c12005c001000e022401780050006004c0058030801b00bc000800305ee311c003808900ae38e406e400780660a3c05c80030105000601480050026008400780b30e5a124c000800305ee008c6fd85850d5231442a8800d1862095400c8007064e0ba4754400f8052003c02b80cd004a1614006c021000a004c001800d01c201da006c0cd00ae) (ReplayFast.packedGroup 3 0x20b64001800500d200040068007008e0bdc0a080090016370400780bb183a30f2005c001000e011c17b8141192e002c07683c71b89003e0008047011a002c1e38dcb18a230f460e8754801b000417b8141192e00340008007008e002c1e3400780020bdc0a08c97000e003c6e080eb0349003e00082f70282325c0038e5b001b371407481a4800f48cc98a80071b81001617b800b19e2000400580051b920044663845b0cda371c05880a3001605041e78c9701d23712002c001114618042fb8603000a027493a80950162028c00584af0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30942 : (runProg 6 (evenMask 217) (s30942,get4 s30942 0) p30942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h31 h32 h38 h52 h54 h63 h64 h76 h80 h84 h90 h93 h94 h96 h99 h100 h102 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30942 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4095,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5250 u100 100),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z2161,Z6276,Z2161,Z2161⟩,⟨(R u121 Z2962 121),Z7808,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z294,(R Z4508 u100 100),Z294,Z294⟩,⟨(R u32 Z1197 32),Z5485,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2339,(R Z6804 u52 52),Z2339,Z2339⟩,Z3324⟩,⟨⟨Z473,Z4959,Z473,Z473⟩,⟨(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R Z5680 u100 100),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32)⟩,⟨(R u121 Z2544 121),(R Z7005 u31 31),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3550⟩,⟨⟨Z683,(R Z5071 u84 84),Z683,Z683⟩,⟨(R u38 Z1935 38),Z5814,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u126 Z2807 126),(R Z7592 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4172 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1073 u93 93),Z5283,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u99 Z2220 99),Z6440,(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z320 71),Z4627,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5526 u93 93) u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6858,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3373⟩,⟨⟨Z519,(R Z4993 u100 100),Z519,Z519⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5699 u100 100),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2608 u122 122),(R Z7137 u31 31),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3618⟩,⟨⟨(R u71 Z751 71),(R (R Z5132 u84 84) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1997 7),Z5841,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2872 u127 127),Z7679,(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4315 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,Z5310,Z1105,Z1105⟩,⟨Z2248,Z6524,Z2248,Z2248⟩,(R Z3119 u122 122)⟩,⟨⟨(R u71 Z361 71),Z4688,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5559 u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2428,Z6897,Z2428,Z2428⟩,Z3427⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z5021,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R Z1762 u100 100),Z5765,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u99 Z2659 99),(R (R Z7353 u28 28) u31 31),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3691⟩,⟨⟨(R u65 Z847 65),(R Z5163 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2055,Z5988,Z2055,Z2055⟩,⟨Z2913,(R (R Z7733 u28 28) u31 31),Z2913,Z2913⟩,Z3859⟩⟩,⟨⟨⟨Z164,(R Z4396 u93 93),Z164,Z164⟩,⟨(R u71 Z1158 71),Z5466,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2284 76),Z6616,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R u65 Z418 65),(R Z4918 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5584 u93 93),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u80 Z2489 80),Z6974,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3501⟩,⟨⟨Z647,Z5040,Z647,Z647⟩,⟨(R Z1844 u52 52),Z5791,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7513 u31 31),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3737⟩,⟨⟨(R u90 Z908 90),(R Z5210 u100 100),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u121 Z2117 121),Z6124,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2937 57),(R Z7763 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4108,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z982,(R Z5254 u100 100),Z982,Z982⟩,⟨Z2177,Z6292,Z2177,Z2177⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7834,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z298 u102 102),Z4575,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1212,Z5490,Z1212,Z1212⟩,⟨Z2346,Z6814,Z2346,Z2346⟩,Z3328⟩,⟨⟨(R u76 Z479 76),Z4964,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z5684 u100 100),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩,⟨(R u121 Z2551 121),(R Z7025 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3579⟩,⟨⟨Z705,(R Z5100 u84 84),Z705,Z705⟩,⟨(R (R u38 Z1945 38) u54 54),Z5820,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨Z2825,(R Z7596 u28 28),Z2825,Z2825⟩,Z3784⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4184 u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1077,Z5288,Z1077,Z1077⟩,⟨(R u99 Z2226 99),Z6476,(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z325 71),Z4639,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u90 Z1316 90),(R (R Z5530 u93 93) u100 100),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u126 Z2386 126),(R Z6879 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3384⟩,⟨⟨Z535,(R Z4997 u100 100),Z535,Z535⟩,⟨Z1715,(R Z5705 u100 100),Z1715,Z1715⟩,⟨Z2613,(R Z7257 u31 31),Z2613,Z2613⟩,Z3652⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z5136 u84 84) u100 100),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u71 Z2013 71),Z5855,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2877 u127 127),(R Z7692 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4343,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1123 u94 94),(R Z5424 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2256,(R (R Z6536 u28 28) u31 31),Z2256,Z2256⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4704,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1373,(R Z5563 u93 93),Z1373,Z1373⟩,⟨(R Z2450 u127 127),Z6920,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3443⟩,⟨⟨(R u76 Z596 76),Z5026,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u99 Z1808 99),Z5770,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2697,(R Z7362 u31 31),Z2697,Z2697⟩,Z3707⟩,⟨⟨(R u65 Z854 65),(R Z5168 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6016,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2921,(R (R Z7738 u28 28) u31 31),Z2921,Z2921⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4407 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),Z5470,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2299,(R Z6668 u52 52),Z2299,Z2299⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4925 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z5666 u100 100),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u80 Z2498 80),(R Z6983 u31 31),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3512⟩,⟨⟨Z652,Z5045,Z652,Z652⟩,⟨Z1897,Z5796,Z1897,Z1897⟩,⟨Z2755,(R Z7526 u28 28),Z2755,Z2755⟩,Z3750⟩,⟨⟨Z917,Z5220,Z917,Z917⟩,⟨(R u121 Z2125 121),Z6192,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2945 57),(R (R Z7768 u28 28) u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4121 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1041,Z5270,Z1041,Z1041⟩,⟨(R Z2186 u122 122),(R Z6368 u31 31),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3020 57),(R Z7844 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z307 7),Z4595,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R Z1231 u84 84),Z5501,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u62 Z2354 62),Z6834,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3339⟩,⟨⟨(R u90 Z483 90),(R Z4971 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u1 Z1677 1),(R Z5689 u100 100),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2585 u54 54),Z7033,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3594⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5109 u84 84) u93 93),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R u38 Z1949 38) u54 54),Z5825,(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨(R u63 Z2836 63),(R Z7633 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4215,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1090,Z5293,Z1090,Z1090⟩,⟨Z2234,Z6492,Z2234,Z2234⟩,Z3071⟩,⟨⟨(R u71 Z332 71),Z4655,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5547 u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2402,Z6888,Z2402,Z2402⟩,Z3390⟩,⟨⟨(R u76 Z576 76),Z5012,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1726,Z5756,Z1726,Z1726⟩,⟨Z2643,(R Z7334 u31 31),Z2643,Z2643⟩,Z3663⟩,⟨⟨Z811,(R Z5151 u84 84),Z811,Z811⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5866,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7701 u31 31),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z3833⟩⟩,⟨⟨⟨Z87,Z4363,Z87,Z87⟩,⟨(R Z1128 u94 94),(R Z5445 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2269,(R Z6572 u31 31),Z2269,Z2269⟩,(R u62 Z3193 62)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4904 u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1391,(R Z5568 u93 93),Z1391,Z1391⟩,⟨Z2454,Z6927,Z2454,Z2454⟩,Z3451⟩,⟨⟨Z620,Z5031,Z620,Z620⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),Z5776,(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7388,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3713⟩,⟨⟨Z876,(R Z5176 u84 84),Z876,Z876⟩,⟨(R (R Z2082 u100 100) u102 102),Z6052,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2926,(R Z7743 u28 28),Z2926,Z2926⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),Z5475,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2318 u61 61),(R Z6704 u52 52),(R Z2318 u61 61),(R Z2318 u61 61)⟩,(R u126 Z3304 126)⟩,⟨⟨Z440,Z4931,Z440,Z440⟩,⟨(R u62 (R u32 Z1516 32) 62),(R Z5670 u100 100),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2507,(R Z6993 u28 28),Z2507,Z2507⟩,Z3521⟩,⟨⟨(R Z673 u16 16),(R Z5058 u84 84),(R Z673 u16 16),(R Z673 u16 16)⟩,⟨(R Z1920 u102 102),Z5800,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2764,Z7553,Z2764,Z2764⟩,Z3756⟩,⟨⟨Z942,(R Z5228 u93 93),Z942,Z942⟩,⟨Z2136,Z6245,Z2136,Z2136⟩,⟨(R u121 Z2954 121),(R Z7783 u31 31),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4151 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1056,Z5277,Z1056,Z1056⟩,⟨Z2196,(R Z6412 u28 28),Z2196,Z2196⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z315 7),Z4611,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,(R (R Z5522 u93 93) u100 100),Z1235,Z1235⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6843 u28 28),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3353⟩,⟨⟨Z493,(R Z4975 u93 93),Z493,Z493⟩,⟨(R u65 Z1694 65),(R Z5694 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,(R Z7118 u28 28),Z2596,Z2596⟩,Z3614⟩,⟨⟨(R u71 Z742 71),(R (R Z5128 u84 84) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1986 7),Z5832,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2854,(R Z7647 u28 28),Z2854,Z2854⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4235,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1100 u54 54),Z5301,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2243,(R Z6500 u31 31),Z2243,Z2243⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u7 Z337 7),Z4675,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5553 u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u63 Z2413 63),(R Z6892 u31 31),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3417⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z5016,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1758,Z5761,Z1758,Z1758⟩,⟨(R u99 Z2647 99),(R Z7341 u52 52),(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3675⟩,⟨⟨(R u1 Z828 1),(R Z5157 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u38 Z2041 38),Z5956,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2909,Z7708,Z2909,Z2909⟩,Z3840⟩⟩,⟨⟨⟨Z141,(R Z4384 u93 93),Z141,Z141⟩,⟨(R u7 Z1139 7),(R Z5450 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u76 Z2275 76),(R Z6588 u31 31),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u1 Z392 1),(R Z4911 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5574 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2475 u64 64),(R Z6961 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3458⟩,⟨⟨Z629,Z5036,Z629,Z629⟩,⟨Z1833,Z5784,Z1833,Z1833⟩,⟨Z2735,(R Z7491 u28 28),Z2735,Z2735⟩,Z3725⟩,⟨⟨(R u90 Z895 90),(R Z5185 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u57 Z2095 57),(R Z6065 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2930,(R Z7756 u28 28),Z2930,Z2930⟩,Z3877⟩⟩,⟨⟨⟨Z247,(R Z4492 u100 100),Z247,Z247⟩,⟨Z1183,Z5481,Z1183,Z1183⟩,⟨Z2323,Z6723,Z2323,Z2323⟩,Z3320⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4935,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5675 u100 100),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u121 Z2535 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3528⟩,⟨⟨(R Z678 u16 16),(R Z5065 u84 84),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u38 Z1925 38),Z5807,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2770,(R Z7586 u52 52),Z2770,Z2770⟩,Z3762⟩,⟨⟨Z961,(R Z5232 u93 93),Z961,Z961⟩,⟨Z2151,(R Z6260 u31 31),Z2151,Z2151⟩,⟨(R u121 Z2958 121),(R Z7793 u31 31),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4099,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,(R Z5251 u100 100),Z971,Z971⟩,⟨Z2162,Z6281,Z2162,Z2162⟩,⟨(R u121 Z2963 121),(R Z7810 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z295 u102 102),Z4559,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u32 Z1199 32),Z5486,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2342,(R Z6808 u28 28),Z2342,Z2342⟩,Z3325⟩,⟨⟨(R u90 Z476 90),Z4960,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R Z5681 u100 100),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64)⟩,⟨(R u121 Z2547 121),(R Z7006 u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3572⟩,⟨⟨(R u80 Z689 80),(R (R Z5090 u84 84) u100 100),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u38 Z1937 38),Z5817,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u126 Z2809 126),(R Z7593 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4176 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1074 u93 93),Z5285,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2221,Z6452,Z2221,Z2221⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z321 71),Z4631,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5527 u93 93) u100 100),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u126 Z2377 126),(R Z6861 u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3375⟩,⟨⟨(R u76 Z522 76),(R Z4994 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1703 65),(R Z5700 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2610 u122 122),(R Z7217 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3619⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5133 u84 84) u100 100),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u71 Z2007 71),Z5845,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2873 u127 127),(R Z7685 u52 52),(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4332,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,(R (R Z5419 u93 93) u100 100),Z1108,Z1108⟩,⟨Z2250,(R Z6528 u52 52),Z2250,Z2250⟩,(R Z3120 u122 122)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4695,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5560 u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2438,Z6898,Z2438,Z2438⟩,Z3428⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5022,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R Z1763 u102 102),Z5766,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2661,(R Z7356 u28 28),Z2661,Z2661⟩,Z3692⟩,⟨⟨(R u65 Z849 65),(R Z5165 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2064,(R Z5992 u28 28),Z2064,Z2064⟩,⟨Z2914,(R (R Z7735 u28 28) u31 31),Z2914,Z2914⟩,Z3860⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4399 u93 93),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1161 71),Z5467,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2287 76),Z6656,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u63 Z3228 63)⟩,⟨⟨(R u65 Z421 65),(R Z4919 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5663 u100 100),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u80 Z2490 80),Z6976,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3503⟩,⟨⟨(R Z649 u93 93),Z5042,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1871,Z5792,Z1871,Z1871⟩,⟨(R Z2745 u61 61),Z7518,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3738⟩,⟨⟨Z909,Z5214,Z909,Z909⟩,⟨(R u121 Z2119 121),(R Z6136 u31 31),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2939 57),(R (R Z7764 u28 28) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4111,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5255 u100 100),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2180,Z6357,Z2180,Z2180⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7835 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4579,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1224,Z5492,Z1224,Z1224⟩,⟨Z2347,(R Z6816 u52 52),Z2347,Z2347⟩,Z3333⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z4967 u93 93) u100 100),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1659,(R Z5685 u100 100),Z1659,Z1659⟩,⟨Z2560,Z7027,Z2560,Z2560⟩,Z3589⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u38 Z1946 38),Z5821,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2826,Z7607,Z2826,Z2826⟩,Z3787⟩⟩,⟨⟨⟨Z35,Z4195,Z35,Z35⟩,⟨Z1079,Z5289,Z1079,Z1079⟩,⟨(R u99 Z2230 99),Z6480,(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z326 71),Z4643,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 Z1317 90),(R Z5542 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u126 Z2390 126),Z6884,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3385⟩,⟨⟨(R Z545 u67 67),(R Z4998 u100 100),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u38 Z1718 38),Z5753,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2635 u52 52),(R Z7322 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3654⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5148 u84 84),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5858,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2878,(R Z7693 u28 28),Z2878,Z2878⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4344,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1124 u94 94),(R Z5425 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2259,(R Z6552 u28 28),Z2259,Z2259⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z366 71),Z4711,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1379,(R Z5564 u93 93),Z1379,Z1379⟩,⟨(R Z2451 u127 127),(R Z6922 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3445⟩,⟨⟨Z599,Z5027,Z599,Z599⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),Z5771,(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,⟨Z2703,(R Z7364 u31 31),Z2703,Z2703⟩,Z3708⟩,⟨⟨(R u65 Z856 65),(R Z5169 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6020,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2922,(R (R (R Z7739 u28 28) u31 31) u52 52),Z2922,Z2922⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4408 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),Z5471,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2302,Z6672,Z2302,Z2302⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z430 65),Z4927,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1509 62),(R Z5667 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u80 Z2499 80),Z6988,(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3515⟩,⟨⟨Z657,Z5049,Z657,Z657⟩,⟨Z1911,Z5797,Z1911,Z1911⟩,⟨Z2757,(R (R Z7529 u28 28) u52 52),Z2757,Z2757⟩,Z3752⟩,⟨⟨Z926,(R (R Z5223 u93 93) u100 100),Z926,Z926⟩,⟨(R u121 Z2126 121),(R Z6200 u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2946 57),(R Z7771 u31 31),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4123 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,Z5273,Z1044,Z1044⟩,⟨(R Z2187 u122 122),Z6404,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3021 57),(R Z7846 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4603,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1232 u96 96),Z5503,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6835,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3341⟩,⟨⟨Z484,(R Z4972 u93 93),Z484,Z484⟩,⟨(R u1 Z1678 1),(R Z5690 u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z7036 u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3595⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5111 u84 84) u93 93),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R u38 Z1950 38) u54 54),Z5826,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u63 Z2839 63),(R Z7634 u31 31),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4224,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1097,Z5295,Z1097,Z1097⟩,⟨(R u99 Z2235 99),(R Z6493 u28 28),(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4659,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5548 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u63 Z2404 63),Z6889,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3412⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5013,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u38 Z1729 38),Z5757,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2644,Z7338,Z2644,Z2644⟩,Z3671⟩,⟨⟨(R u1 Z814 1),(R Z5153 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5869,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R Z7703 u31 31) u52 52),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4364,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,(R Z5447 u100 100),Z1129,Z1129⟩,⟨Z2271,(R Z6580 u31 31),Z2271,Z2271⟩,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z370 71),(R Z4906 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5569 u93 93),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2455,Z6929,Z2455,Z2455⟩,Z3452⟩,⟨⟨Z621,Z5032,Z621,Z621⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5777,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7389,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3716⟩,⟨⟨Z877,(R Z5180 u84 84),Z877,Z877⟩,⟨Z2083,Z6056,Z2083,Z2083⟩,⟨Z2927,(R (R Z7746 u28 28) u52 52),Z2927,Z2927⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4475 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),Z5476,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2319 u61 61),Z6708,(R Z2319 u61 61),(R Z2319 u61 61)⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4932,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u62 Z1520 62),(R Z5672 u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2509 57),(R Z6995 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3524⟩,⟨⟨(R Z675 u16 16),(R (R Z5059 u84 84) u93 93),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R Z1921 u102 102),Z5802,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2766,(R Z7568 u28 28),Z2766,Z2766⟩,Z3757⟩,⟨⟨Z943,(R Z5229 u93 93),Z943,Z943⟩,⟨Z2141,Z6248,Z2141,Z2141⟩,⟨(R u121 Z2955 121),(R (R Z7789 u31 31) u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4159 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1062,Z5278,Z1062,Z1062⟩,⟨(R Z2210 u35 35),(R Z6416 u31 31),(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z316 7),Z4615,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),(R (R Z5523 u93 93) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2364 62),(R (R Z6846 u28 28) u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3355⟩,⟨⟨(R Z514 u12 12),(R Z4976 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1695 65),(R Z5695 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2599,(R (R Z7128 u28 28) u31 31),Z2599,Z2599⟩,Z3615⟩,⟨⟨(R u71 Z745 71),(R (R Z5129 u84 84) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1987 7),Z5833,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2855,(R Z7648 u28 28),Z2855,Z2855⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4243,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1101 u54 54),Z5305,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2244,Z6512,Z2244,Z2244⟩,Z3114⟩,⟨⟨(R u7 Z340 7),Z4679,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R Z5554 u93 93),Z1341,Z1341⟩,⟨(R u63 Z2415 63),Z6893,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3422⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z5017,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5762,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u99 Z2649 99),Z7342,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3677⟩,⟨⟨(R u65 Z840 65),(R Z5158 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z2042 38),Z5976,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2910,Z7723,Z2910,Z2910⟩,Z3841⟩⟩,⟨⟨⟨Z160,(R Z4387 u93 93),Z160,Z160⟩,⟨(R u7 Z1141 7),(R Z5451 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2278 76),(R Z6592 u31 31),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u1 Z398 1),(R Z4913 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1455,(R Z5575 u93 93),Z1455,Z1455⟩,⟨(R (R Z2477 u16 16) u64 64),Z6965,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3489⟩,⟨⟨Z632,Z5037,Z632,Z632⟩,⟨Z1836,Z5786,Z1836,Z1836⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7499 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3729⟩,⟨⟨Z897,(R Z5188 u84 84),Z897,Z897⟩,⟨Z2105,(R Z6068 u31 31),Z2105,Z2105⟩,⟨(R u57 Z2933 57),(R (R Z7757 u28 28) u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3878⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z4495 u100 100),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u32 Z1187 32),Z5482,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2330,Z6725,Z2330,Z2330⟩,Z3321⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4952 u93 93),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5676 u100 100),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u121 Z2538 121),(R Z7001 u31 31),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3531⟩,⟨⟨(R u80 Z679 80),(R Z5066 u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u38 Z1926 38),Z5808,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2771,(R (R Z7588 u28 28) u31 31),Z2771,Z2771⟩,Z3763⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5233 u93 93),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2154,Z6269,Z2154,Z2154⟩,⟨(R u121 Z2959 121),(R (R Z7794 u31 31) u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4103,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z973,(R Z5252 u100 100),Z973,Z973⟩,⟨Z2164,Z6284,Z2164,Z2164⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7813 u52 52),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z296 u102 102),Z4567,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u32 Z1200 32),Z5488,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2344,Z6810,Z2344,Z2344⟩,Z3326⟩,⟨⟨(R u76 Z477 76),Z4962,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R Z5682 u100 100),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64)⟩,⟨(R u121 Z2548 121),Z7012,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3574⟩,⟨⟨(R u80 Z693 80),(R Z5094 u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u38 Z1939 38),Z5818,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u126 Z2813 126),(R Z7594 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4180 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1075 u93 93),Z5286,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u99 Z2223 99),(R Z6460 u31 31),(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z322 71),Z4635,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R (R Z5528 u93 93) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2380 126),Z6869,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3376⟩,⟨⟨(R u76 Z523 76),(R Z4995 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1704 65),(R Z5702 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2611 u122 122),(R Z7252 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3620⟩,⟨⟨(R u80 Z788 80),(R (R Z5134 u84 84) u100 100),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5848,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R Z2875 u127 127),(R (R Z7688 u28 28) u31 31),(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4339,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1112,(R Z5421 u93 93),Z1112,Z1112⟩,⟨Z2253,Z6532,Z2253,Z2253⟩,(R Z3121 u122 122)⟩,⟨⟨(R u71 Z363 71),Z4699,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),(R Z5561 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2440,(R Z6899 u52 52),Z2440,Z2440⟩,Z3430⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z5023,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R (R Z1764 u100 100) u102 102),Z5768,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2693,(R Z7357 u28 28),Z2693,Z2693⟩,Z3696⟩,⟨⟨(R u65 Z851 65),(R Z5166 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2076,(R Z5996 u31 31),Z2076,Z2076⟩,⟨Z2916,(R (R Z7736 u28 28) u31 31),Z2916,Z2916⟩,Z3861⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R Z4400 u93 93),(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨(R u71 Z1163 71),Z5468,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2289 u100 100),Z6660,(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4922,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u61 61),(R Z5664 u100 100),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u80 Z2493 80),Z6978,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3505⟩,⟨⟨(R Z650 u93 93),Z5043,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u38 Z1873 38),Z5793,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2746,(R Z7520 u52 52),Z2746,Z2746⟩,Z3739⟩,⟨⟨(R u90 Z910 90),Z5215,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u121 Z2121 121),Z6184,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2940 57),(R (R Z7766 u28 28) u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4115,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R Z5256 u100 100),Z1023,Z1023⟩,⟨(R Z2183 u122 122),Z6360,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3018,(R Z7838 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z304 7),Z4583,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5495,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2348,(R Z6829 u28 28),Z2348,Z2348⟩,Z3335⟩,⟨⟨(R u76 Z481 76),(R Z4969 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u1 Z1666 1),(R Z5687 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7030,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3591⟩,⟨⟨(R u7 Z720 7),(R (R Z5107 u84 84) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u38 Z1947 38) u54 54),Z5823,(R (R u38 Z1947 38) u54 54),(R (R u38 Z1947 38) u54 54)⟩,⟨(R u63 Z2827 63),Z7608,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4199 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,Z5290,Z1082,Z1082⟩,⟨(R u99 Z2232 99),Z6484,(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z330 71),Z4644,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1322 90),(R Z5544 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u126 Z2393 126),Z6885,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3386⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4999 u100 100),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u38 Z1723 38),Z5754,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R Z2637 u35 35) u52 52),Z7332,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3656⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5149 u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u71 Z2018 71),Z5860,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2888,(R Z7694 u28 28),Z2888,Z2888⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4356,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1126 u94 94),(R Z5429 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2264 u12 12),(R (R Z6564 u28 28) u52 52),(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u62 Z3189 62)⟩,⟨⟨(R u71 Z367 71),Z4716,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1389,(R Z5566 u93 93),Z1389,Z1389⟩,⟨(R Z2452 u127 127),(R Z6923 u31 31),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3446⟩,⟨⟨Z609,Z5029,Z609,Z609⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),Z5772,(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R Z2714 u84 84),(R Z7365 u31 31),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3710⟩,⟨⟨Z859,(R Z5170 u84 84),Z859,Z859⟩,⟨(R Z2080 u102 102),Z6032,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2923,(R (R Z7740 u28 28) u31 31),Z2923,Z2923⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4411 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),Z5473,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,Z6680,Z2310,Z2310⟩,(R u126 Z3301 126)⟩,⟨⟨(R u65 Z431 65),Z4928,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1510 62),(R Z5668 u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u80 Z2500 80),(R Z6990 u52 52),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3517⟩,⟨⟨Z660,Z5052,Z660,Z660⟩,⟨Z1914,Z5798,Z1914,Z1914⟩,⟨Z2758,(R Z7531 u31 31),Z2758,Z2758⟩,Z3753⟩,⟨⟨Z938,(R Z5225 u93 93),Z938,Z938⟩,⟨(R u121 Z2128 121),Z6216,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2947 57),(R Z7772 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4051 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4135 u84 84) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,Z5274,Z1046,Z1046⟩,⟨(R Z2188 u122 122),Z6408,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3022 57),Z7847,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4604,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5504,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u62 Z2358 62),(R Z6837 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3351⟩,⟨⟨(R u90 Z485 90),(R Z4973 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5691 u100 100),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2589,(R Z7086 u31 31),Z2589,Z2589⟩,Z3596⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5112 u84 84) u93 93),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1977,Z5829,Z1977,Z1977⟩,⟨Z2848,Z7639,Z2848,Z2848⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4227,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1098 u54 54),Z5296,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2238,(R Z6496 u28 28),Z2238,Z2238⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨Z334,Z4663,Z334,Z334⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5549 u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u63 Z2407 63),Z6890,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3413⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z5014,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1736,Z5758,Z1736,Z1736⟩,⟨(R u99 Z2645 99),Z7339,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3672⟩,⟨⟨(R u1 Z817 1),(R Z5154 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2023 71),Z5874,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7704 u31 31),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4375 u93 93) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5448 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u76 Z2272 76),(R Z6584 u31 31),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u126 Z3195 126)⟩,⟨⟨Z387,(R (R Z4907 u84 84) u93 93),Z387,Z387⟩,⟨(R u90 Z1424 90),(R Z5570 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2456,(R Z6950 u31 31),Z2456,Z2456⟩,Z3455⟩,⟨⟨Z625,Z5033,Z625,Z625⟩,⟨Z1829,Z5781,Z1829,Z1829⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z7390 u52 52),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3719⟩,⟨⟨Z880,(R Z5181 u84 84),Z880,Z880⟩,⟨(R u57 Z2086 57),Z6057,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2928,(R Z7754 u28 28),Z2928,Z2928⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4480 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1177,Z5477,Z1177,Z1177⟩,⟨(R Z2320 u61 61),Z6713,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3317⟩,⟨⟨(R Z462 u12 12),Z4933,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5673 u100 100),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u57 Z2512 57),(R Z6996 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3525⟩,⟨⟨(R Z676 u16 16),(R (R Z5061 u84 84) u100 100),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R Z1922 u102 102),Z5803,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2767,(R Z7578 u28 28),Z2767,Z2767⟩,Z3759⟩,⟨⟨Z954,(R Z5230 u93 93),Z954,Z954⟩,⟨Z2147,Z6252,Z2147,Z2147⟩,⟨(R u121 Z2956 121),(R Z7790 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4163 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1070 u93 93),Z5280,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2213 u35 35),Z6428,(R Z2213 u35 35),(R Z2213 u35 35)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z317 7),Z4623,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1251 57),(R (R Z5524 u93 93) u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6855 u31 31),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3357⟩,⟨⟨(R Z515 u12 12),(R Z4977 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5696 u100 100),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2602,(R Z7132 u28 28),Z2602,Z2602⟩,Z3616⟩,⟨⟨(R u71 Z746 71),(R (R Z5130 u84 84) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1992 7),Z5835,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,(R Z7649 u28 28),Z2863,Z2863⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4247,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1102 u54 54),Z5307,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2245,Z6516,Z2245,Z2245⟩,Z3115⟩,⟨⟨(R u7 Z341 7),Z4683,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1355,(R Z5555 u93 93),Z1355,Z1355⟩,⟨(R u63 Z2417 63),Z6895,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3424⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5018,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5763,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u99 Z2655 99),Z7348,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3679⟩,⟨⟨(R u65 Z843 65),(R Z5160 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z2044 38),Z5980,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2911,(R Z7725 u52 52),Z2911,Z2911⟩,Z3854⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4391 u93 93),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1145 7),(R Z5452 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2280,(R (R Z6596 u31 31) u52 52),Z2280,Z2280⟩,(R u126 Z3202 126)⟩,⟨⟨(R u1 Z405 1),(R Z4914 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1464,(R Z5579 u93 93),Z1464,Z1464⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6972 u28 28),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3498⟩,⟨⟨Z638,Z5038,Z638,Z638⟩,⟨(R (R Z1839 u35 35) u52 52),Z5789,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7508,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3733⟩,⟨⟨(R u90 Z899 90),(R Z5190 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u121 Z2112 121),Z6080,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2935 57),(R Z7759 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3879⟩⟩,⟨⟨⟨Z268,(R Z4499 u100 100),Z268,Z268⟩,⟨(R u32 Z1193 32),Z5483,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2332,Z6726,Z2332,Z2332⟩,Z3322⟩,⟨⟨(R u76 Z470 76),Z4956,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5677 u100 100),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2541 121),(R Z7003 u31 31),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3534⟩,⟨⟨(R u80 Z680 80),(R Z5069 u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u38 Z1928 38),Z5809,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u126 Z2800 126),(R Z7589 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3775⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5248 u100 100),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2157,Z6272,Z2157,Z2157⟩,⟨(R u121 Z2960 121),(R (R Z7796 u31 31) u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4107,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z976,(R Z5253 u100 100),Z976,Z976⟩,⟨Z2171,(R Z6288 u52 52),Z2171,Z2171⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7833,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z297 u102 102),Z4571,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1205,Z5489,Z1205,Z1205⟩,⟨Z2345,Z6813,Z2345,Z2345⟩,Z3327⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4963,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R Z5683 u100 100),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64)⟩,⟨(R u121 Z2550 121),Z7023,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3575⟩,⟨⟨(R Z703 u94 94),(R Z5098 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u38 Z1942 38),Z5819,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u126 Z2816 126),(R (R Z7595 u28 28) u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4183 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z5287,Z1076,Z1076⟩,⟨(R u99 Z2224 99),Z6472,(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z324 71),Z4636,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),(R (R Z5529 u93 93) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2384 126),(R Z6876 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3382⟩,⟨⟨(R u76 Z529 76),(R Z4996 u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1712,(R Z5703 u100 100),Z1712,Z1712⟩,⟨(R Z2612 u122 122),(R (R Z7255 u28 28) u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3637⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5135 u84 84) u100 100),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u71 Z2012 71),Z5850,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2876 u127 127),(R Z7689 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4340,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z5423 u93 93),Z1114,Z1114⟩,⟨Z2254,(R (R Z6533 u28 28) u31 31),Z2254,Z2254⟩,(R Z3123 u122 122)⟩,⟨⟨(R u71 Z364 71),Z4703,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1372,(R Z5562 u93 93),Z1372,Z1372⟩,⟨(R Z2448 u127 127),Z6900,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3441⟩,⟨⟨(R u76 Z592 76),Z5024,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u99 Z1805 99),Z5769,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2694,(R (R Z7360 u28 28) u52 52),Z2694,Z2694⟩,Z3706⟩,⟨⟨(R u65 Z853 65),(R Z5167 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6008,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2917,(R (R Z7737 u28 28) u31 31),Z2917,Z2917⟩,Z3862⟩⟩,⟨⟨⟨Z194,(R Z4403 u93 93),Z194,Z194⟩,⟨(R u71 Z1165 71),Z5469,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2295,Z6664,Z2295,Z2295⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4923 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5665 u100 100),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u80 Z2495 80),(R Z6982 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3510⟩,⟨⟨(R Z651 u93 93),Z5044,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u38 Z1879 38),Z5794,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2748,(R (R Z7522 u28 28) u31 31),Z2748,Z2748⟩,Z3741⟩,⟨⟨(R Z913 u84 84),Z5219,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2123 121),Z6188,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2941 57),(R Z7767 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4116,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,Z5268,Z1032,Z1032⟩,⟨(R Z2185 u122 122),(R Z6364 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7840 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4584,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5497,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u62 Z2351 62),Z6831,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3337⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4970 u93 93),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u1 Z1668 1),(R Z5688 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7032 u52 52),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3593⟩,⟨⟨(R u7 Z723 7),(R (R Z5108 u84 84) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u38 Z1948 38) u54 54),Z5824,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u63 Z2830 63),Z7623,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4208 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,Z5292,Z1088,Z1088⟩,⟨(R u99 Z2233 99),(R Z6488 u52 52),(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z331 71),Z4651,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1328 90),(R Z5545 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2401,Z6887,Z2401,Z2401⟩,Z3388⟩,⟨⟨(R u76 Z575 76),(R Z5000 u100 100),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u38 Z1724 38),Z5755,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u99 Z2642 99),(R Z7333 u28 28),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3658⟩,⟨⟨(R (R u80 Z808 80) u96 96),(R Z5150 u84 84),(R (R u80 Z808 80) u96 96),(R (R u80 Z808 80) u96 96)⟩,⟨(R u71 Z2019 71),Z5864,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7695 u28 28) u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4359,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1127 u94 94),(R Z5444 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2267 u12 12),(R Z6568 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R u62 Z3190 62)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4723,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1390,(R Z5567 u93 93),Z1390,Z1390⟩,⟨(R Z2453 u127 127),Z6926,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3447⟩,⟨⟨Z615,Z5030,Z615,Z615⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),Z5775,(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,⟨(R (R Z2715 u84 84) u100 100),Z7383,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3712⟩,⟨⟨Z864,(R Z5175 u84 84),Z864,Z864⟩,⟨(R Z2081 u100 100),Z6040,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2925,(R Z7742 u28 28),Z2925,Z2925⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4415 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),Z5474,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2316 u61 61),Z6688,(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R u126 Z3302 126)⟩,⟨⟨Z436,Z4929,Z436,Z436⟩,⟨(R u62 (R u32 Z1515 32) 62),(R Z5669 u100 100),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2501,(R (R Z6992 u28 28) u31 31),Z2501,Z2501⟩,Z3519⟩,⟨⟨Z670,Z5054,Z670,Z670⟩,⟨(R Z1919 u102 102),Z5799,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2761,(R Z7535 u31 31),Z2761,Z2761⟩,Z3754⟩,⟨⟨Z940,(R Z5226 u93 93),Z940,Z940⟩,⟨Z2131,Z6244,Z2131,Z2131⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7774 u31 31) u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4144 u84 84) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1053,Z5275,Z1053,Z1053⟩,⟨Z2189,(R Z6409 u28 28),Z2189,Z2189⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z314 7),Z4607,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5506,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u62 Z2360 62),(R (R Z6839 u28 28) u31 31),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3352⟩,⟨⟨(R u90 Z486 90),(R Z4974 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1692 65),(R Z5693 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2590,(R Z7097 u28 28),Z2590,Z2590⟩,Z3613⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5113 u84 84) u93 93),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u7 Z1981 7),Z5830,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2852,(R (R Z7643 u28 28) u31 31),Z2852,Z2852⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4231,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1099 u54 54),Z5299,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2242,(R Z6497 u31 31),Z2242,Z2242⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u7 Z335 7),Z4667,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5552 u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u63 Z2411 63),(R Z6891 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3415⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z5015,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1746,Z5759,Z1746,Z1746⟩,⟨Z2646,Z7340,Z2646,Z2646⟩,Z3674⟩,⟨⟨(R u1 Z823 1),(R Z5155 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2030,(R Z5918 u31 31),Z2030,Z2030⟩,⟨Z2908,Z7707,Z2908,Z2908⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4383 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5449 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2274,(R Z6585 u31 31),Z2274,Z2274⟩,(R u126 Z3197 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z4909 u84 84) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u76 Z1430 76),(R Z5573 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2459,Z6955,Z2459,Z2459⟩,Z3456⟩,⟨⟨Z626,Z5034,Z626,Z626⟩,⟨Z1831,Z5783,Z1831,Z1831⟩,⟨Z2719,Z7396,Z2719,Z2719⟩,Z3722⟩,⟨⟨(R Z885 u26 26),(R Z5184 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u57 Z2089 57),Z6060,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2929,(R Z7755 u28 28),Z2929,Z2929⟩,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4487 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,Z5479,Z1182,Z1182⟩,⟨(R Z2321 u61 61),Z6719,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3319⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4934,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5674 u100 100),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u57 Z2518 57),(R Z6997 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3527⟩,⟨⟨Z677,(R Z5063 u84 84),Z677,Z677⟩,⟨Z1923,Z5805,Z1923,Z1923⟩,⟨Z2769,Z7582,Z2769,Z2769⟩,Z3760⟩,⟨⟨Z958,(R Z5231 u93 93),Z958,Z958⟩,⟨Z2149,(R Z6256 u28 28),Z2149,Z2149⟩,⟨(R u121 Z2957 121),(R (R Z7792 u31 31) u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4171 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1072,Z5282,Z1072,Z1072⟩,⟨(R u99 Z2217 99),Z6432,(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z318 71),Z4624,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5525 u93 93) u100 100),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u62 Z2367 62),Z6857,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3359⟩,⟨⟨(R Z517 u12 12),(R Z4992 u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5698 u100 100),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2607 u122 122),(R (R Z7135 u28 28) u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3617⟩,⟨⟨(R u71 Z748 71),(R (R Z5131 u84 84) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1993 7),Z5839,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,Z7663,Z2864,Z2864⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4248,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,Z5308,Z1103,Z1103⟩,⟨Z2247,Z6517,Z2247,Z2247⟩,(R Z3118 u122 122)⟩,⟨⟨(R u7 Z344 7),Z4687,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1361,(R Z5557 u93 93),Z1361,Z1361⟩,⟨Z2423,Z6896,Z2423,Z2423⟩,Z3425⟩,⟨⟨(R u76 Z588 76),Z5019,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5764,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u99 Z2658 99),Z7350,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3689⟩,⟨⟨(R u65 Z845 65),(R Z5162 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2047,Z5984,Z2047,Z2047⟩,⟨Z2912,(R Z7732 u52 52),Z2912,Z2912⟩,Z3858⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4392 u93 93),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1148 7),Z5465,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2281 76),(R Z6600 u31 31),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z415 65),(R Z4915 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5582 u93 93),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u80 Z2484 80),(R Z6973 u31 31),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3500⟩,⟨⟨(R Z646 u93 93),Z5039,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1842 u35 35) u52 52),Z5790,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7512 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3735⟩,⟨⟨(R u90 Z907 90),(R Z5208 u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u121 Z2115 121),Z6088,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2936 57),(R (R Z7761 u28 28) u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3880⟩⟩,⟨⟨⟨Z290,(R Z4500 u100 100),Z290,Z290⟩,⟨Z1195,Z5484,Z1195,Z1195⟩,⟨Z2336,(R Z6796 u28 28),Z2336,Z2336⟩,Z3323⟩,⟨⟨(R u90 Z472 90),Z4958,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5678 u100 100),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2542 121),(R Z7004 u31 31),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3545⟩,⟨⟨(R u80 Z682 80),(R Z5070 u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u38 Z1931 38),Z5812,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 Z2803 126),(R Z7591 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3776⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5249 u100 100),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2159,Z6273,Z2159,Z2159⟩,⟨(R u121 Z2961 121),Z7804,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4091⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30942 ok30942)
