import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s9751 : Store4 := (node (node (node (node (node (lf 1204357) (lf 62127843418185) (lf 936823496263729160) (lf 1204357)) (node (lf 120409073868947) (lf 66527500738633) (lf 120409073868947) (lf 120409073868947)) (node (lf 7583703085) (lf 2089209) (lf 7583703085) (lf 7583703085)) (node (lf 13624729795) (lf 131952938975276) (lf 13624729795) (lf 13624729795))) (node (node (lf 13490069641) (lf 48384216547348) (lf 972881985465417790) (lf 13490069641)) (node (lf 15235113123) (lf 13503521126143666798638) (lf 15235113123) (lf 15235113123)) (node (lf 12282388643) (lf 3309935) (lf 12282388643) (lf 12282388643)) (node (lf 1026937276964814980) (lf 112162400469046) (lf 1026937276964814980) (lf 1026937276964814980))) (node (node (lf 14026940557) (lf 51683154083866) (lf 14026940557) (lf 14026940557)) (node (lf 12349390984) (lf 679987) (lf 12349390984) (lf 12349390984)) (node (lf 9076653869361651925158) (lf 136351925076026) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 57729796874249) (lf 136351925076026) (lf 57729796874249) (lf 57729796874249))) (node (node (lf 99516339626117) (lf 1859747) (lf 99516339626117) (lf 99516339626117)) (node (lf 26391299309604) (lf 16712130743) (lf 26391299309604) (lf 26391299309604)) (node (lf 8523341883) (lf 6863008536317934354460) (lf 8523341883) (lf 8523341883)) (node (lf 1053955576194228418) (lf 139652607492186) (lf 1053955576194228418) (lf 1053955576194228418)))) (node (node (node (lf 1597587) (lf 1080978823360118984) (lf 7969786150348663422988) (lf 1597587)) (node (lf 18143888236565) (lf 60480320978986) (lf 18143888236565) (lf 18143888236565)) (node (lf 11879686289) (lf 3318163) (lf 11879686289) (lf 11879686289)) (node (lf 14295834819) (lf 9371846808334429126708) (lf 14295834819) (lf 14295834819))) (node (node (lf 918820095555379332) (lf 118761551708308) (lf 8191264200311683235902) (lf 918820095555379332)) (node (lf 55528357404677) (lf 16175194287) (lf 55528357404677) (lf 55528357404677)) (node (lf 3557179428) (lf 1409068) (lf 3557179428) (lf 3557179428)) (node (lf 13490512067) (lf 119858981978166) (lf 13490512067) (lf 13490512067))) (node (node (lf 14027202705) (lf 122060489244826) (lf 14027202705) (lf 14027202705)) (node (lf 58827831877675) (lf 2023603) (lf 58827831877675) (lf 58827831877675)) (node (lf 136901614297269) (lf 1736788) (lf 136901614297269) (lf 136901614297269)) (node (lf 114912455614601) (lf 116561655005256) (lf 114912455614601) (lf 114912455614601))) (node (node (lf 810733704834072708) (lf 57731139264549) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11812577420) (lf 2039929) (lf 11812577420) (lf 11812577420)) (node (lf 139650796044470) (lf 8855274910680699322396) (lf 139650796044470) (lf 139650796044470)) (node (lf 14027432077) (lf 131956697071716) (lf 14027432077) (lf 14027432077)))) (node (node (node (lf 9463472261) (lf 696403) (lf 8191327234213792120864) (lf 9463472261)) (node (lf 4228128799) (lf 131407411765419) (lf 4228128799) (lf 4228128799)) (node (lf 3691421747) (lf 3244303) (lf 3691421747) (lf 3691421747)) (node (lf 15369609417) (lf 131953475846196) (lf 15369609417) (lf 15369609417))) (node (node (lf 1695889) (lf 5973385289) (lf 999903577860980798) (lf 1695889)) (node (lf 11745419427) (lf 9372026984762365821102) (lf 11745419427) (lf 11745419427)) (node (lf 12148162708) (lf 102266795671606) (lf 12148162708) (lf 12148162708)) (node (lf 48933703852103) (lf 131953610063926) (lf 48933703852103) (lf 48933703852103))) (node (node (lf 14161191059) (lf 17047478490) (lf 14161191059) (lf 14161191059)) (node (lf 129205167022243) (lf 135255098540210) (lf 129205167022243) (lf 129205167022243)) (node (lf 34088820293674) (lf 1966192) (lf 34088820293674) (lf 34088820293674)) (node (lf 14564270217) (lf 125358553464916) (lf 14564270217) (lf 14564270217))) (node (node (lf 1237015) (lf 16040878247) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 136905708208312) (lf 16040468655) (lf 16040468655)) (node (lf 507952) (lf 9372026939125384740892) (lf 507952) (lf 507952)) (node (lf 7449731147) (lf 139653681234026) (lf 7449731147) (lf 7449731147)))) (node (node (node (lf 1155205) (lf 14295916739) (lf 972878685722574886) (lf 1155205)) (node (lf 1319056) (lf 129207784521898) (lf 1319056) (lf 1319056)) (node (lf 12550840499) (lf 3244337) (lf 12550840499) (lf 12550840499)) (node (lf 14295867525) (lf 102266795671606) (lf 14295867525) (lf 14295867525))) (node (node (lf 5435957257) (lf 14564360392) (lf 972891875701358672) (lf 5435957257)) (node (lf 12416589991) (lf 132507191877809) (lf 12416589991) (lf 12416589991)) (node (lf 531458844581576742) (lf 136351656640566) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 48933166964745) (lf 9372062982216054931510) (lf 48933166964745) (lf 48933166964745))) (node (node (lf 46732801187861) (lf 1876195) (lf 46732801187861) (lf 46732801187861)) (node (lf 26941055131685) (lf 8121147447) (lf 26941055131685) (lf 26941055131685)) (node (lf 104466155389082) (lf 139654083887216) (lf 104466155389082) (lf 104466155389082)) (node (lf 129206375243971) (lf 125358956118106) (lf 129206375243971) (lf 129206375243971))) (node (node (lf 50031738724379) (lf 130857051930790) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819226791) (lf 69826907979838) (lf 12819226791) (lf 12819226791)) (node (lf 1630403) (lf 9371783753541599313964) (lf 1630403) (lf 1630403)) (node (lf 14966972619) (lf 7674737322161552801800) (lf 14966972619) (lf 14966972619))))) (node (node (node (node (lf 1335429) (lf 12396716465226540187664) (lf 972852293282758664) (lf 1335429)) (node (lf 102265051635858) (lf 66528037642313) (lf 102265051635858) (lf 102265051635858)) (node (lf 7583703057) (lf 2089201) (lf 7583703057) (lf 7583703057)) (node (lf 14161633475) (lf 136350985551916) (lf 14161633475) (lf 14161633475))) (node (node (lf 109960827576452) (lf 5906276372) (lf 999903583229689918) (lf 109960827576452)) (node (lf 1017911383730471075) (lf 16175194347) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 12282388627) (lf 3252619) (lf 12282388627) (lf 12282388627)) (node (lf 1026937276964864132) (lf 9150503894947532996662) (lf 1026937276964864132) (lf 1026937276964864132))) (node (node (lf 11879456905) (lf 50033282596890) (lf 11879456905) (lf 11879456905)) (node (lf 101166882275464) (lf 64877763379250) (lf 101166882275464) (lf 101166882275464)) (node (lf 9076626847213796245654) (lf 139650460008506) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 57730333745161) (lf 139650460008506) (lf 57730333745161) (lf 57730333745161))) (node (node (lf 117108525670533) (lf 15772442819) (lf 117108525670533) (lf 117108525670533)) (node (lf 26391299309580) (lf 2089207) (lf 26391299309580) (lf 26391299309580)) (node (lf 8523341879) (lf 100066027552796) (lf 8523341879) (lf 8523341879)) (node (lf 1679437) (lf 9372026973210245202010) (lf 1679437) (lf 1679437)))) (node (node (node (lf 1597603) (lf 941365585509941392) (lf 7969849200743446724620) (lf 1597603)) (node (lf 86322065875085) (lf 60480320782378) (lf 86322065875085) (lf 86322065875085)) (node (lf 16174686381) (lf 3178761) (lf 16174686381) (lf 16174686381)) (node (lf 14295867587) (lf 112162266251316) (lf 14295867587) (lf 14295867587))) (node (node (lf 918828891648401540) (lf 6376071191) (lf 7969930293024530235454) (lf 918828891648401540)) (node (lf 1368103) (lf 17114718443) (lf 1368103) (lf 1368103)) (node (lf 3557179412) (lf 1474612) (lf 3557179412) (lf 3557179412)) (node (lf 13893181639) (lf 9150566945342316298294) (lf 13893181639) (lf 13893181639))) (node (node (lf 10134659219) (lf 120410617757850) (lf 10134659219) (lf 10134659219)) (node (lf 102815948431523) (lf 1859795) (lf 102815948431523) (lf 102815948431523)) (node (lf 16711622839) (lf 1785946) (lf 16711622839) (lf 16711622839)) (node (lf 119310502125705) (lf 136352864600136) (lf 119310502125705) (lf 119310502125705))) (node (node (lf 954848892909928580) (lf 6980149346) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3288719399) (lf 66528440295513) (lf 3288719399) (lf 3288719399)) (node (lf 139650796044462) (lf 9371783744745506291740) (lf 139650796044462) (lf 139650796044462)) (node (lf 114362968260748) (lf 136354743648356) (lf 114362968260748) (lf 114362968260748)))) (node (node (node (lf 10000343173) (lf 6107603027) (lf 972870983906312228) (lf 10000343173)) (node (lf 6375612447) (lf 129207851638955) (lf 6375612447) (lf 6375612447)) (node (lf 3959857203) (lf 3293455) (lf 3959857203) (lf 3959857203)) (node (lf 15369674953) (lf 139650057355316) (lf 15369674953) (lf 15369674953))) (node (node (lf 1695919) (lf 8120901717) (lf 7969930297422576746566) (lf 1695919)) (node (lf 1368227) (lf 1974385) (lf 1368227) (lf 1368227)) (node (lf 12349513876) (lf 109963377180726) (lf 12349513876) (lf 12349513876)) (node (lf 57729796874311) (lf 136351656640566) (lf 57729796874311) (lf 57729796874311))) (node (node (lf 10403111059) (lf 139652943790286) (lf 10403111059) (lf 10403111059)) (node (lf 837765199746654370) (lf 2023543) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 34088820293658) (lf 2031736) (lf 34088820293658) (lf 34088820293658)) (node (lf 972891882211819656) (lf 131955623329876) (lf 972891882211819656) (lf 972891882211819656))) (node (node (lf 1237138) (lf 16577847463) (lf 1237138) (lf 1237138)) (node (lf 11745452199) (lf 2089087) (lf 11745452199) (lf 11745452199)) (node (lf 507936) (lf 6863008545114027376684) (lf 507936) (lf 507936)) (node (lf 7449862223) (lf 139654083887216) (lf 7449862223) (lf 7449862223)))) (node (node (node (lf 1220741) (lf 14295916691) (lf 7674701309857208188966) (lf 1220741)) (node (lf 2617548835) (lf 1957999) (lf 2617548835) (lf 2617548835)) (node (lf 12148170915) (lf 3162439) (lf 12148170915) (lf 12148170915)) (node (lf 1026937276964864194) (lf 9150422830154240180278) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 3288604689) (lf 16644776148) (lf 3288604689) (lf 3288604689)) (node (lf 11879637129) (lf 132507124760752) (lf 11879637129) (lf 11879637129)) (node (lf 531458844581576726) (lf 139650191573046) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 57729259986953) (lf 9371846811632964010042) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 99516339626131) (lf 15772459235) (lf 99516339626131) (lf 99516339626131)) (node (lf 26941055131661) (lf 1040503) (lf 26941055131661) (lf 26941055131661)) (node (lf 102816283967642) (lf 139654620758136) (lf 102816283967642) (lf 102816283967642)) (node (lf 129207314784459) (lf 128657491050586) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 102814874558611) (lf 135255098441894) (lf 102814874558611) (lf 102814874558611)) (node (lf 16040452263) (lf 572022031244836926) (lf 16040452263) (lf 16040452263)) (node (lf 1663171) (lf 9371846803936382615596) (lf 1663171) (lf 1663171)) (node (lf 14966972615) (lf 7969885227341442498568) (lf 14966972615) (lf 14966972615))))) (node (node (node (node (lf 1597573) (lf 132505178579145) (lf 972854491231846412) (lf 1597573)) (node (lf 119857237680274) (lf 1925227) (lf 119857237680274) (lf 119857237680274)) (node (lf 11216124826914795126800) (lf 2040049) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15235375299) (lf 139649520484396) (lf 15235375299) (lf 15235375299))) (node (node (lf 42334217805837) (lf 14295916693) (lf 8191246185913173721150) (lf 42334217805837)) (node (lf 55528894275619) (lf 132507192090799) (lf 55528894275619) (lf 55528894275619)) (node (lf 12550824099) (lf 3187075) (lf 12550824099) (lf 12550824099)) (node (lf 1630279) (lf 9150539923744552026166) (lf 1630279) (lf 1630279))) (node (node (lf 14026940553) (lf 423388398255423514) (lf 14026940553) (lf 14026940553)) (node (lf 12349472904) (lf 2023651) (lf 12349472904) (lf 12349472904)) (node (lf 9076653868811560468630) (lf 1638472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14027399367) (lf 9372026955618059157562) (lf 14027399367) (lf 14027399367))) (node (node (lf 117110136348821) (lf 15772442787) (lf 117110136348821) (lf 117110136348821)) (node (lf 24741830492172) (lf 17114783927) (lf 24741830492172) (lf 24741830492172)) (node (lf 69823216705591) (lf 9371765730346996776988) (lf 69823216705591) (lf 69823216705591)) (node (lf 44535388921869) (lf 9372063002007264231514) (lf 44535388921869) (lf 44535388921869)))) (node (node (node (lf 106663500726404) (lf 1080978823225868432) (lf 7674593214670058078230) (lf 106663500726404)) (node (lf 87971467575444) (lf 58830449360938) (lf 87971467575444) (lf 87971467575444)) (node (lf 16174686353) (lf 3178765) (lf 16174686353) (lf 16174686353)) (node (lf 15369609411) (lf 119858847760436) (lf 15369609411) (lf 15369609411))) (node (node (lf 1216014783430770704) (lf 531476438579724310) (lf 8191291221909447508030) (lf 1216014783430770704)) (node (lf 161631296610338) (lf 16040943823) (lf 161631296610338) (lf 161631296610338)) (node (lf 12349513906) (lf 125356405981236) (lf 12349513906) (lf 12349513906)) (node (lf 113263121064130) (lf 125356540198966) (lf 113263121064130) (lf 113263121064130))) (node (node (lf 10403094675) (lf 1826911) (lf 10403094675) (lf 10403094675)) (node (lf 129205167038635) (lf 1859763) (lf 129205167038635) (lf 129205167038635)) (node (lf 16711622837) (lf 131956025983066) (lf 16711622837) (lf 16711622837)) (node (lf 14564335817) (lf 139651667968076) (lf 14564335817) (lf 14564335817))) (node (node (lf 954862087049461892) (lf 6778798116) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7449485359) (lf 8121139304) (lf 7449485359) (lf 7449485359)) (node (lf 139650796011694) (lf 8855419025868775440412) (lf 139650796011694) (lf 139650796011694)) (node (lf 6376005711) (lf 139653278580836) (lf 6376005711) (lf 6376005711)))) (node (node (node (lf 1122437) (lf 745555) (lf 972874282441244708) (lf 1122437)) (node (lf 2214846493) (lf 130857656139978) (lf 2214846493) (lf 2214846493)) (node (lf 3959873587) (lf 3227943) (lf 3959873587) (lf 3959873587)) (node (lf 14295834757) (lf 9371972909123995729972) (lf 14295834757) (lf 14295834757))) (node (node (lf 13825851536) (lf 8120901705) (lf 936857581124190278) (lf 13825851536)) (node (lf 1433767) (lf 62129856913457) (lf 1433767) (lf 1433767)) (node (lf 1499191) (lf 1490998) (lf 1499191) (lf 1499191)) (node (lf 44535120453641) (lf 139650191573046) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 14161207443) (lf 17047478478) (lf 14161207443) (lf 14161207443)) (node (lf 1053937981860438178) (lf 8523817079) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 104466155454634) (lf 2080894) (lf 104466155454634) (lf 104466155454634)) (node (lf 58829979623499) (lf 136353669906516) (lf 58829979623499) (lf 58829979623499))) (node (node (lf 1491095) (lf 135255903977670) (lf 1491095) (lf 1491095)) (node (lf 12819226795) (lf 69826908110942) (lf 12819226795) (lf 12819226795)) (node (lf 393248) (lf 100067101294636) (lf 393248) (lf 393248)) (node (lf 14027448523) (lf 139654620758136) (lf 14027448523) (lf 14027448523)))) (node (node (node (lf 1188989885118226436) (lf 14698569875) (lf 7969786166841337839658) (lf 1188989885118226436)) (node (lf 11476983971) (lf 69826572574827) (lf 11476983971) (lf 11476983971)) (node (lf 12148170899) (lf 3178833) (lf 12148170899) (lf 12148170899)) (node (lf 1026932878649868420) (lf 109963377180726) (lf 1026932878649868420) (lf 1026932878649868420))) (node (node (lf 9731940489) (lf 16644776136) (lf 9731940489) (lf 9731940489)) (node (lf 12349472934) (lf 974947) (lf 12349472934) (lf 12349472934)) (node (lf 105015777091763) (lf 1523770) (lf 105015777091763) (lf 105015777091763)) (node (lf 57730333810761) (lf 9371900854828492554298) (lf 57730333810761) (lf 57730333810761))) (node (node (lf 117108525670547) (lf 1925347) (lf 117108525670547) (lf 117108525670547)) (node (lf 24741897609229) (lf 8523800631) (lf 24741897609229) (lf 24741897609229)) (node (lf 1564735) (lf 7379508363183486566428) (lf 1564735) (lf 1564735)) (node (lf 129207314768067) (lf 131956025983066) (lf 129207314768067) (lf 129207314768067))) (node (node (lf 120407060603027) (lf 135255903748262) (lf 120407060603027) (lf 120407060603027)) (node (lf 16040583343) (lf 17114718399) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 112161729380396) (lf 1728707) (lf 1728707)) (node (lf 16040714439) (lf 891787499989942280) (lf 16040714439) (lf 16040714439))))) (node (node (node (node (lf 1335443) (lf 132505178546321) (lf 7969759128750899150860) (lf 1335443)) (node (lf 1286173) (lf 60480320979018) (lf 1286173) (lf 1286173)) (node (lf 16174686383) (lf 17047683312) (lf 16174686383) (lf 16174686383)) (node (lf 13758963907) (lf 100067638165556) (lf 13758963907) (lf 13758963907))) (node (node (lf 9887797112474236461060) (lf 14564368533) (lf 7969903271426765963326) (lf 9887797112474236461060)) (node (lf 55528894341157) (lf 16175194319) (lf 55528894341157) (lf 55528894341157)) (node (lf 1482805) (lf 1277980) (lf 1482805) (lf 1482805)) (node (lf 1468216364308684866) (lf 9371900852629469298742) (lf 1468216364308684866) (lf 1468216364308684866))) (node (node (lf 14027071633) (lf 122060489244874) (lf 14027071633) (lf 14027071633)) (node (lf 1400875) (lf 2023635) (lf 1400875) (lf 1400875)) (node (lf 12416639157) (lf 1671244) (lf 12416639157) (lf 12416639157)) (node (lf 14564270279) (lf 9372062984415078187066) (lf 14564270279) (lf 14564270279))) (node (node (lf 117110136283269) (lf 1876069) (lf 117110136283269) (lf 117110136283269)) (node (lf 11812577450) (lf 2023607) (lf 11812577450) (lf 11812577450)) (node (lf 140200551866551) (lf 8043618171436002656284) (lf 140200551866551) (lf 140200551866551)) (node (lf 14027432139) (lf 128658162139236) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 2483101701) (lf 1728595) (lf 972878684648833046) (lf 2483101701)) (node (lf 86321998758028) (lf 131407411962027) (lf 86321998758028) (lf 86321998758028)) (node (lf 1080961229026328720) (lf 3162383) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295867593) (lf 128654940913716) (lf 14295867593) (lf 14295867593))) (node (node (lf 1433745) (lf 1777753) (lf 8191327250706466537534) (lf 1433745)) (node (lf 161631833538599) (lf 16040943791) (lf 161631833538599) (lf 161631833538599)) (node (lf 101167217918100) (lf 131953475846196) (lf 101167217918100) (lf 101167217918100)) (node (lf 1646665) (lf 128655075131446) (lf 1646665) (lf 1646665))) (node (node (lf 12013707411) (lf 8523604059) (lf 12013707411) (lf 12013707411)) (node (lf 102816082649251) (lf 1728691) (lf 102816082649251) (lf 102816082649251)) (node (lf 136351858475188) (lf 1867876) (lf 136351858475188) (lf 136351858475188)) (node (lf 14027399305) (lf 9372062994310682837068) (lf 14027399305) (lf 14027399305))) (node (node (lf 954862087519248516) (lf 1876194) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819243183) (lf 8121139288) (lf 12819243183) (lf 12819243183)) (node (lf 4228259873) (lf 131951865233436) (lf 4228259873) (lf 4228259873)) (node (lf 5302214727) (lf 136355146301546) (lf 5302214727) (lf 5302214727)))) (node (node (node (lf 10000375941) (lf 14698586323) (lf 999903577189629988) (lf 10000375941)) (node (lf 2214830097) (lf 130857656139946) (lf 2214830097) (lf 2214830097)) (node (lf 12282405043) (lf 3309863) (lf 12282405043) (lf 12282405043)) (node (lf 15369674957) (lf 7379535399074901999670) (lf 15369674957) (lf 15369674957))) (node (node (lf 2214731789) (lf 136903762026697) (lf 972886378143219782) (lf 2214731789)) (node (lf 1499303) (lf 16175194321) (lf 1499303) (lf 1499303)) (node (lf 34638307581975) (lf 131953610063926) (lf 34638307581975) (lf 34638307581975)) (node (lf 57730333745223) (lf 9150639002936354357302) (lf 57730333745223) (lf 57730333745223))) (node (node (lf 1220629) (lf 7181475939) (lf 1220629) (lf 1220629)) (node (lf 1053944579064422562) (lf 991351) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 104466155454618) (lf 136355548954736) (lf 104466155454618) (lf 104466155454618)) (node (lf 129206509478091) (lf 139652204838996) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 1269787) (lf 135255903977638) (lf 1269787) (lf 1269787)) (node (lf 16040452267) (lf 69826908110910) (lf 16040452267) (lf 16040452267)) (node (lf 5033746499) (lf 9371765739143089799212) (lf 5033746499) (lf 5033746499)) (node (lf 13893198023) (lf 8191210127429340741640) (lf 13893198023) (lf 13893198023)))) (node (node (node (lf 13490004101) (lf 5906276434) (lf 8191327243009885143088) (lf 13490004101)) (node (lf 12013887651) (lf 62129856929839) (lf 12013887651) (lf 12013887651)) (node (lf 12550856883) (lf 3318163) (lf 12550856883) (lf 12550856883)) (node (lf 1026937276696379524) (lf 9371846809433940754486) (lf 1026937276696379524) (lf 1026937276696379524))) (node (node (lf 10805715085) (lf 136354006204616) (lf 10805715085) (lf 10805715085)) (node (lf 11812520072) (lf 811059) (lf 11812520072) (lf 11812520072)) (node (lf 105015777091735) (lf 131953878499386) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933703852041) (lf 131953878499386) (lf 48933703852041) (lf 48933703852041))) (node (node (lf 117110136283283) (lf 1859779) (lf 117110136283283) (lf 117110136283283)) (node (lf 26941055082509) (lf 2040055) (lf 26941055082509) (lf 26941055082509)) (node (lf 4228341815) (lf 98966515908636) (lf 4228341815) (lf 4228341815)) (node (lf 981897982156300482) (lf 136354072559706) (lf 981897982156300482) (lf 981897982156300482))) (node (node (lf 120409073885339) (lf 66528037642341) (lf 120409073885339) (lf 120409073885339)) (node (lf 1450033) (lf 140204310257855) (lf 1450033) (lf 1450033)) (node (lf 1859779) (lf 128654404042796) (lf 1859779) (lf 1859779)) (node (lf 16040845519) (lf 7969930263337716285448) (lf 16040845519) (lf 16040845519))))))
set_option maxRecDepth 524288 in
private def p9751 : Prog := (q (q (ReplayFast.packedGroup 6 0x9c13e834e804f009c08c807b071e0dfc08f83e480f701ec0138119065501ee12b826d0651009e07c8149004e02bc1ed827d08e201ec1f8824f02010526194818301f1043612f81c08203085422b815d048103f6119834881f3009c17e832a81c708cc1eb40af80fe055c10b81c3048a0bfc14440a985ce02dc12f81a904f502460b680fd01f209e2043c10d040e0aea013c349061a0d4c13e8027060a0fa40da83d9010e0eb4013827d07ce059c1f6829d05c2093c16d815d05f5021e013827d060a0fa41f38301057e0fb2013c02706fe0b941c780a7036a0f6c04c83af02ce0fc4170803782ba115a013c027060206d401b82e102ba0c14043845701220e1201bc3050152075401b81bf076a0a841c9409183060e4a043c3dd057a0f8201bc38d05420ea2013c119050e04641948087036a009c180830503660d8401b815902020f5a013c3050602024401380a9870a0dd415f838081230464043c1490259009e0da8301060a0c5c13180c7004d00de1d4816307c1009e0f18257010e0b741468213036605d414f843b01c602440548037015e009a18bc30502ba0b761b081b387e60ec40d983dc83ab0ec4150839082ef07540bb4289889203d20dac301048a0b3c10b81b4848b01fc122831c836b01fc0da84430292056a143c0650649084e12b8288836b0a1c07a4101870a0fc4080821300ee0b740da42e58232053409642bf853a10ca0adc15b057e055a143c003000e0a1a0b3c16705c1084e1e6821307c109560188254851707e40f0424384360c641da42138426090a143c06d007d033e05180cf006908c6143823304610a1e1ea8235079108c611883ca811b023c184407b88ea01ec046408f846a0d12046c073050d00fe046803f011d0a1e08f816705ca11ac0a24245849607e412a4241880209020dfc29d049e06fa0acc29d048a07540ac424588660e820fec27b04ee07f40d6415985160a1c063815d02b20912170c2e1023e05540ab81bb00f6113a15ec29d062d09160b1824507510a1e14e8287057a0bda23ac11f02ce055a239c2d705d911c61bf83e707cb0a841d743ab8756058c1f2426d814e09b2237c2e704c30984168446d845e0c22235c1bb02a903d60ad815701ea03520fbc1f704f101a600d806881cf031c073817082570444117812b00ae0c82189c3130436015c117822888d3058c0b84447888e05c2233c16d02a9068e05381a30251056603b815888cb03540aa446385920b3413a446185ce050a22ec2e708b90c2e086830a88bf044409c444781fe0aea150c0a70131060e053844681cb060c1504025814e009407240e781fe039a22ec0b704f5116e08580e685bb05740b8420983ea082216ac2d505ba0eca22cc219045205ec02e800c88af0b6c21fc24f05f110de0bd800c886b093c22b443385ba058c17b4403816e09e2200c07702ad06ce1278292836306cc0d8430d84660c2202cc05906250bd602c8326858305840b9428f84420b040954245842a0912029c05300e5098e08c8154841b0a3c10640f381e610fa104c17b03c107660ff80f70069070e03f81c2837f0b6c17a41b58232055a0d9c1b5036506c60da84010362100a0dac1b5037d070e10b82488383098400641bb813a08220dcc26303b20a52013c30d004d05d60808174836b06e40dd81b5087106fe0e181bf038210da0e1c433038610d213ec25904dd09e613e82c504f1115e16a82f481d7076c14a409b813603aa22ac16107f90a4e0b1821e838b0a44149827481d703ac0e2445385960b3c0514451802200f401142a1830a0b420f7c1ef0541113e0398144889b047402f81308897058c0b9431f85b20bb2189c111025507be18f8312803b07bc00e40c9822a04aa050c0c902a1027e04f80a105a1112616880a102b5111e12b826c86c304040b84325829a04ba041c04d01050afe07a816c83470afc136419b833600140d14321842e08a2122c24f04890a2e14e828a863b01fc124431985aa0bba135c2bd04d50c4610b824686130b5c17742fd80ca04c2071c10101c5096e11982ee819b033414b41f184b609ba0d3c2d305dd05de12b828c815f07c41844019803200a200ec1770376069c057801c8573097414a426584ca0c7215ac1170259054e15c810e80df01ac037804f0259041608a8152815b03ac15a810506320c44056420b81fa0bf40b64099822204a2023c047041500fe01f8098836306fc0d84309864a0c2218fc31f064107de0c081f6863b098c0064045802a011218bc2db05ed0c3e0b183608617041c01a40af862e0c2a016c0af00590c26187802c838b0c2405640af838a02ba101c02d04060c7418740ef81de05aa191c16102e10c4e189802c8227044c095431b822a05940a943158226054a188c3230629071618a8323062106760e2819c862f0c9418d4309862e00b41848312888b0b5417b43ff85aa0bb21fec2d505f10fee08b812e87f305ac0198254843f0b7417c420d814203dc06a420981e603520efc2090062083209cc2dd02c604e20dec211043d06de0c081de836706dc1ff81b307f506de0d88401036e0fe20d8c1bd03620ff2221c119025907de0fb81ac88830b7c178431d864a0c720efc1f703bd011602281cf004510fe04e80d284870754121421b85b20bba10cc2190436003221ec11502be054221dc10101c1) (ReplayFast.packedGroup 6 0x5ec054403982d200e208ec20b03b20552037c4330765010e111804280cb019403740db83120032032c06501b61104077c0cb06a5036e1138132807300e4210408581ba034c15180da80d702140ad406580de04b40998443023600340328169015e0944100842280d30844110406583ba01a2011c2d505f1004e01180130265006e03280ee8013006c0cf4005801200140354113844e03be0c580ee80df01bc0994049807a0d52003c0070092044a077c0ef025d041e16d813a80df006c037405585c60152021c2490085015608680548203006c09940ef83320472040c2e7010101ce05b8072819701ec2394081816e05d203dc001066a01ec06580ef0326020203dc07b06a101e603c834c816702cc10c40ef85d2032410d40cb84fe0d3a059c0cb0165037e06482ee81870194097819503120472054c12d0266018408e407b86060ba400080a901920d5419a81b700f502a618c835480f70a4c219824d05360aec0d9807a8007046c0014083825209a404182c2811f0ba40a94083841e0c4a040c08f05b2020404182ee811f0204000833281070ba4047408184fa03ba038c3030485013e027806a8033006415d400184fa000202ec18900b901a610b808280ab0864168400d80ce0032029c24f06cd011600d8228805b0aec02280be800307141818001005a037c10e838905020e52016c001038a0cac05b82e7022e051c22180c302810006046830906aa0ba406482eb045e015409381c505ce02dc0ea82b300a6057409e813f00020c9c01680a9042e0c840c782d1010201a2016c15d06aa0ba406483f9067a05cc0d780b7026a025404b80710646115417b834b01da08ac0f981e7036600b42064001800202a603d83fc80a70b9c05b81d5035e0acc09a80a9064e040419e811f00a504060b0817302c2025404b832303c6115417b80ed069609340f981e7036600b420d40a9816e0b9c0908001067a01ec22a405585d202dc1738355063208bc06480a900aa050a054c0a9032a0402077c281069d030e077816b01860aa408381c9080501c61278215016e10d417c829b02ba100c0a281a500e208b20f1c24f08a907161a7818d84fe0d42006c05f001905d60a38073828601cc02583fa8243047c0c681568003085c0908195031e0624006817504ba0002029c15700a60512026c04d00d506de07f846880ff01fc08c815a8347054c1e5416785420dea0a9c39d011e086a098c2ad055e00d201cc15302be059c1cf401d80720072059c0b308a500560608015017900fe029803e8007000c098418584d60bb20a7c14f036e068a040c081030905260308148826f019417e82cf045103de09b840e813f0a5414c80f7013d04960e2838c81130494044836a838b093c1c9408f811e0f2a0a9c167077501e603c831a824b0224187410582be0412044c16102be0d92024c0890581001e0b083148003001c00040418092054a00cc0410031033e09280ce80fb07e41294001800201f2090c12108dd06760bc819c80ab01cc0258055045106fe0ff82b0836706fc18841a787c601e41b841a385560ae2051c0d10145060e0c182cb040d000e001800700d500a600b802882cb06cc1fa40fd81a603740db81c4819b0a8c06640c981fa0d4a01bc2c70412095c01b8319045e08a411a8065069e068c195403786520b1c16482e30192091412b8209063208bc0478189032a0d2c02e80cb006e0552064c33d0496082417180c902ca080410f40c98496095c16381a7045e08a40f1832b00ae032211ac23503260d1212bc2d301fa0bba09dc13b0456087a125c2e70669082617183548307076c14c40af8306058c057415381e2054a101c1190261070613881c083db0974148827683cf07b410141bf83ce0822050c115014106d60da837702be0de2057c0af030706fc19d405180a2060a0eac2a303a909260b081630731059e0b1816680870e9c0af83bc802b010c00a8022818702dc0614233816e03020a7c2e304ba053a0f4c2e304c100660f48018840301ec1aa414585ce05120cbc25d05560a5a073c15f01ce10f201ec03d069e0c0c1a8830106a6064613f8472831b014c0a240838106092a0a7c2ab04e900f60a78259032e0d240c68191040208cc10d803d0669053e1808353029e090616b825b03260d220a7c30306a20d140a782830401053e0a7820186020d4a0a7c34706060d441a2820103be0ba411e8345087206bc047402b829e02f2008c0110055037612e80dc843b051c15a40d385460ae204fc09f01a501b6009806c840f076c1254159829a05620c2c2cb0492092c0c2828a83c7019419041d584ba09da09bc419026e1082066c25d019900c616682c5028500be01780310561041e08382a90575070e08382a5057500f617380b703f900ae01e802a838309cc16841bf82c20cc206fc08f0631035e15182a901ad0376151829681b703cc0fb40d981b2107420480dd0829036606d80d901be101a06dc40501b6104a0dac16302c20dca0d9c24f07bd060e1e3815f077105be208842f02de107a03ec21d00fa060c145824a8307092403e800c82eb0b9c08082d082cf05841cb415984de0b34096414980b6003208ec11b023a0032080c1210246003207cc0650265017610c800d00ba08a2057c15f068501ee127834a80a3058c0b0839a809f013c02882d0804f)) (q (ReplayFast.packedGroup 6 0x1241798001060d004e18683488023058c2348173020604442198293013204e40f9800f8126026a004c46d046e0d4a000c2e9030a01ec000828104ba0374151800903aa09d404e81a3032a071c02e400985a60614177822f00f6000406e80d30012003c22c809d006e0752007c063008a0c8416380fc801b02dc00a400b816e000c005806d0181002e091804b016e1182004c00b00120a040c7808e8013005c004400b85d20324038800984ce0082002c003030a0634181800901960014151825d01a6033406e80eb018e002c10282bb01fe0034007846905420e12007c12505260e4a006c387001a0dd2005c0cb030a0a0413f828503ee02ac1ce800b08be059a005c35d00220e22004c00f030a09fc06580130012065c063843d077d0026009800f030a09fc0658285000a002c00480190036069c082401b84fe01e200cc27f00220f12004c009067d004e00781850502023c06580050606081415180dd0576031c07f843d08d20f0a007c00f0309002e0c2800f05b209fc06580050112002c1b88369001210fc1b6400b80160374063843d06d6014c149400f84fe003c18183b0801f09fc19b80050196003c0ed83b5015e115c1d4400f81a6032a005c1db01a500160018005000f00042394005801e004c005800501960eb40888007029e0fb2009c00f0016001416b830d05de0f4409583ac801f002c002832c800f0c640b18106800b00140008184800b001400181850026001c16c827f06de016400783d2802709fc1d8400784fe0cba002c007000a0c0c1e6400580060ba41d0838b02220a841be810b000a02ac09c4007802e0064003801305b20bbc181800f01c5004e08882a1013202940b18469027210cc0b9803b0159001e00c8013019603740638363000e0e64066802506e900660658003070e0064181800307250066159828500220d7a00bc3ff063e004e18183b48023112c0b18171012a025c22283fd01da07cc0f7400f8222020a006c0a701c100160158003801a046404080030602003c02b80050022003408c8003001e019c02f8055044a07a2007c203001b00340a682df0602000c08b8072801b003401e82b5000500360a38003060600140a3800f001900460648010801b0d5c0068382802301a41ea400f8782039c1d9400d86c20d040af8338800b0014005c1f10195001610e800480130414004843c800b000c18180208007003c0a6800303e203ba001c00f029a000c00280cb00a20fbc1e083b30142039c1c140058026001422d80c7001610f419a400b80060cf2004c0c700ee060a002c00f029a000c0098005001201441a083b3022a054406380dc801302bc069808505460374079827903da0b4c17780c9032a067422340058026000c06982a3010a075c1028087038600d2001c00f0232004c0a680090196000c002810b00fe080c074808b02ae05940ae802306b500160018009004d000e00980090196003c0a680050006042c10180e900160a6c03783f48017021c15d82050051000e002801304fa002408c800f029a00bc00682a9054e119c06380d50006002c0c781e101960fac008831104aa0472008c0cb02ca0fd416a8010801b00240028013023200bc13c81ab0352021c1018003089a0034033810d019d004606583f505f2006c00e81770755000e1018119000603d4026830b003d00160098119000a004408580e90406114400b80bf04e6070413880b3009d004608c8009005e004c00282a908ce0354005820d001e07f4169827d018e0a6c065814d06b60044065821300360bda008c0cb07d50016009800502160064074400582320024017800503ee004c13c8119089a01ac18881fb061600b2002c119001200bc13c81190406000c0028011035900260098119001e053406e80d301a2080c0048033001a03940ee82d307ea059417c8163076500ce0078009029a03240de83d48013004c00480dd01a2080c06d82d7001e053406f40098082003c0a680130546034c0fb80b901ba034401c823f04620aec0fa820303e2002403f803300fa06e40c08165008e02440b74041801e053400980d301ba034401c8231048500e6101844d00ce10da019c11900c2016c0a48265014603440588466803f007c05f402f816a06ec233402186a206441a7401d8746058c1e7401b82c60eda008c03300221192009c00f029a0c1a004c00500110046019816c801f110c03280a9001e05e4231812c801f0194054817900ca003c08f8011060a0adc0f5801b0152061c0d18451047e06c2008c0650152003c18384410226061c11c400f80220c14008801302b20194061811f02d204040d0817f02fa04cc096805705920bc411781d1039a030406280fb0042042409881bf048e010c100842d07ee10a42128431082e003c00e4021813e00bc08740138022056403280f903350046008812d02360c1c06b845a8023004c032812102d2047c01081cf002204dc099812d0082015c16782c9059a02ec04f80cb00ea032407b812680270194090801300420adc0e94021826e09f40cd40138242047c0098039002200840e780f10083019409b80c9008202f407980d881e303c4087404182d206d4213842b081607941be403983a60104062401380ca048409b823103be00e40d8819b002607c4017412784460e92090c065047a030c11d411f80ca) (q (ReplayFast.packedGroup 2 0x2dc22e803f0061001e0008003001a00241a4832b000208bc0018006801b003400a4007800e0a3a00ac00f00060cac024833500220d42000c4410001004e0a58000801f0c14000c353011a0904000834e800f0d2417a832a800b10cc14981f302c604440b88173013204e401d800e8003001c009800505d2) (ReplayFast.packedGroup 1 0x1e00f41aa80030656001400080110669001601e800306560d6400283370003004c000823300290006003800d002a000400481cb0016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9751 : (runProg 5 (evenMask 217) (s9751,get4 s9751 0) p9751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h48 h51 h54 h58 h61 h64 h76 h79 h82 h84 h96 h98 h107 h112 h116 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u3 := (R (R (R (R Z4021 u12 12) u48 48) u76 76) u112 112)
  have u67 := (R (R (R (R Z4022 u12 12) u48 48) u76 76) u112 112)
  have u5 := (R (R (R (R Z4023 u12 12) u48 48) u76 76) u112 112)
  have u69 := (R (R (R (R Z4024 u12 12) u48 48) u76 76) u112 112)
  have u32 := (R (R (R (R (R Z4831 u12 12) u48 48) u76 76) u96 96) u112 112)
  have u43 := (R (R (R (R (R Z4869 u12 12) u48 48) u76 76) u107 107) u112 112)
  have u115 := (R (R (R (R (R Z4884 u12 12) u48 48) u51 51) u76 76) u112 112)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s9751 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z2042,(R Z6876 u116 116),(R u65 Z21 65)⟩,⟨Z644,Z2680,Z644,Z644⟩,⟨(R u32 Z1197 32),(R u128 (R u126 Z3291 126) 128),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u65 Z1698 65),(R (R Z5295 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7737 u28 28),(R u84 Z186 84)⟩,⟨(R u65 Z856 65),(R Z2848 u51 51),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z1276 121),Z3824,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u98 Z1763 98),(R (R Z5457 u48 48) u112 112),(R u98 Z1763 98),(R u98 Z1763 98)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z2318 u46 46) u61 61) u173 173),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R u57 Z2947 57),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z1389,(R (R Z4824 u12 12) u76 76),Z1389,Z1389⟩,⟨Z1837,(R (R Z5570 u48 48) u112 112),Z1837,Z1837⟩⟩,⟨⟨Z483,(R u121 (R u115 Z2548 115) 121),Z483,Z483⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R u121 Z3048 121),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u32 Z1557 32),Z4952,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z1920 u69 69),(R (R Z5822 u48 48) u112 112),(R Z1920 u69 69),(R Z1920 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2077 u112 112),Z6988,(R u65 Z32 65)⟩,⟨Z653,(R (R (R Z2741 u54 54) u61 61) u181 181),Z653,Z653⟩,⟨(R u84 Z1220 84),Z3326,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u98 Z1740 98),Z5362,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z2185 u110 110) u122 122),Z7784,(R Z295 u69 69)⟩,⟨Z883,(R u115 Z2858 115),Z883,Z883⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z4777 u12 12) u48 48) u76 76) u112 112),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u115 Z1794 115),(R (R Z5481 u48 48) u112 112),(R u115 Z1794 115),(R u115 Z1794 115)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z2344 u110 110) u125 125),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1032,(R u121 Z2957 121),Z1032,Z1032⟩,⟨Z1424,(R (R (R (R Z4861 u12 12) u48 48) u76 76) u112 112),Z1424,Z1424⟩,⟨Z1851,(R (R Z5665 u48 48) u112 112),Z1851,Z1851⟩⟩,⟨⟨(R Z487 u76 76),Z2564,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z3071,(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R (R Z1602 u79 79) u96 96),Z4976,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u98 Z1963 98),(R (R Z5840 u48 48) u112 112),(R u98 Z1963 98),(R u98 Z1963 98)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u57 (R u43 Z2086 43) 57),Z7483,(R u65 Z62 65)⟩,⟨(R u7 Z713 7),Z2761,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u57 Z1239 57),Z3385,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u98 Z1750 98),(R (R Z5400 u48 48) u112 112),(R u98 Z1750 98),(R u98 Z1750 98)⟩⟩,⟨⟨(R u71 Z322 71),(R u43 Z2244 43),(R Z7794 u116 116),(R u71 Z322 71)⟩,⟨(R u84 Z944 84),Z2875,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R Z4799 u12 12) u76 76),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z1823,(R (R Z5491 u48 48) u112 112),Z1823,Z1823⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z2450 u79 79) u107 107) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1067,(R (R (R u121 Z2964 121) u122 122) u125 125),Z1067,Z1067⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R (R Z4886 u12 12) u48 48) u76 76) u112 112),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u98 Z1859 98),(R (R Z5768 u48 48) u112 112),(R u98 Z1859 98),(R u98 Z1859 98)⟩⟩,⟨⟨Z493,(R u115 Z2652 115),Z493,Z493⟩,⟨(R u71 Z1165 71),(R (R Z3121 u116 116) u122 122),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),Z5055,(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160)⟩,⟨(R u7 Z1993 7),(R (R Z5849 u48 48) u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R u121 Z2117 121),(R Z7593 u28 28),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R Z2770 u118 118) u125 125),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨(R u121 Z1268 121),Z3547,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u98 Z1756 98),(R (R Z5424 u48 48) u112 112),(R u98 Z1756 98),(R u98 Z1756 98)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z7844 u116 116),(R u7 Z341 7)⟩,⟨(R u84 Z1001 84),Z2914,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z4811 u12 12) u76 76),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z1827,Z5508,Z1827,Z1827⟩⟩,⟨⟨Z459,(R u121 (R u115 Z2535 115) 121),Z459,Z459⟩,⟨Z1077,(R u57 Z3022 57),Z1077,Z1077⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z4902 u12 12) u76 76),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z1903,(R (R Z5817 u48 48) u112 112),Z1903,Z1903⟩⟩,⟨⟨Z609,(R (R u115 Z2662 115) u116 116),Z609,Z609⟩,⟨(R u71 Z1172 71),(R (R (R Z3234 u61 61) u64 64) u191 191),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5234,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u71 Z2018 71),Z6864,(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2055 u48 48),(R Z6879 u116 116),(R u65 Z22 65)⟩,⟨(R (R Z646 u69 69) u79 79),Z2683,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u32 Z1202 32),(R u128 (R u126 Z3292 126) 128),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u65 Z1703 65),(R (R Z5296 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R Z7738 u28 28),(R (R Z189 u67 67) u76 76)⟩,⟨(R Z859 u82 82),(R u115 Z2852 115),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u121 Z1277 121),Z3854,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u98 Z1764 98),Z5462,(R u98 Z1764 98),(R u98 Z1764 98)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z2320 u46 46) u61 61) u173 173),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1391,(R (R Z4825 u12 12) u76 76),Z1391,Z1391⟩,⟨Z1838,(R (R Z5571 u48 48) u112 112),Z1838,Z1838⟩⟩,⟨⟨Z484,(R u121 Z2550 121),Z484,Z484⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R u121 (R u115 Z3055 115) 121),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u32 Z1560 32),(R (R Z4959 u48 48) u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z1924,Z5836,Z1924,Z1924⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2078 u112 112),Z7005,(R u65 Z33 65)⟩,⟨Z683,(R (R (R Z2743 u54 54) u61 61) u181 181),Z683,Z683⟩,⟨(R u84 Z1221 84),Z3351,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u98 Z1743 98),(R (R Z5366 u48 48) u112 112),(R u98 Z1743 98),(R u98 Z1743 98)⟩⟩,⟨⟨(R Z296 u69 69),(R u43 Z2196 43),Z7787,(R Z296 u69 69)⟩,⟨Z917,(R u115 Z2862 115),Z917,Z917⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z4792 u12 12) u48 48) u76 76) u112 112),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u115 Z1797 115),Z5486,(R u115 Z1797 115),(R u115 Z1797 115)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z2346 u110 110) u125 125),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1054,(R u121 Z2961 121),Z1054,Z1054⟩,⟨(R u84 Z1429 84),(R (R (R (R Z4876 u12 12) u48 48) u76 76) u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z1853,(R (R Z5691 u48 48) u112 112),Z1853,Z1853⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u7 Z1135 7),Z3079,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1603 u79 79) u96 96),Z4978,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5841 u48 48) u112 112),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z2089 57),(R Z7508 u82 82),(R u65 Z63 65)⟩,⟨(R u7 Z714 7),Z2764,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u57 Z1242 57),Z3388,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u98 Z1752 98),(R (R Z5402 u48 48) u112 112),(R u98 Z1752 98),(R u98 Z1752 98)⟩⟩,⟨⟨(R u71 Z332 71),(R u43 Z2245 43),Z7823,(R u71 Z332 71)⟩,⟨(R u115 (R u84 Z947 84) 115),Z2878,(R u115 (R u84 Z947 84) 115),(R u115 (R u84 Z947 84) 115)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R Z4801 u12 12) u76 76),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨Z1824,(R (R Z5492 u48 48) u112 112),Z1824,Z1824⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z2451 u79 79) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1070 u69 69),Z3018,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R (R Z4887 u12 12) u48 48) u76 76) u112 112),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z1869 u116 116),(R (R Z5771 u48 48) u112 112),(R Z1869 u116 116),(R Z1869 u116 116)⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R u115 Z2657 115),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u71 Z1167 71),Z3211,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),Z5208,(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160)⟩,⟨(R u7 Z1997 7),(R (R Z5851 u48 48) u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R u121 Z2119 121),Z7600,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u1 Z814 1),Z2825,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z1270 121),Z3642,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u98 Z1759 98),Z5429,(R u98 Z1759 98),(R u98 Z1759 98)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z2291 u76 76) u107 107) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1002 84),(R (R Z2927 u116 116) u118 118),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z4812 u12 12) u76 76),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z1828,Z5531,Z1828,Z1828⟩⟩,⟨⟨Z472,(R u121 Z2538 121),Z472,Z472⟩,⟨Z1079,(R u57 (R u43 Z3030 43) 57),Z1079,Z1079⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z4903 u12 12) u76 76),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z1905,(R (R Z5819 u48 48) u112 112),Z1905,Z1905⟩⟩,⟨⟨Z631,(R (R u115 Z2663 115) u116 116),Z631,Z631⟩,⟨(R u71 Z1174 71),(R (R Z3237 u61 61) u191 191),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5257,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u71 Z2021 71),Z6865,(R u71 Z2021 71),(R u71 Z2021 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2068,(R Z6955 u82 82),(R u65 Z23 65)⟩,⟨(R (R Z647 u69 69) u79 79),Z2719,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1205 u20 20),(R u128 (R u126 Z3301 126) 128),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u65 Z1704 65),(R (R Z5297 u48 48) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩⟩,⟨⟨Z267,(R u98 Z2171 98),Z7779,Z267⟩,⟨Z873,Z2855,Z873,Z873⟩,⟨(R u121 Z1279 121),Z3866,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1765,Z5471,Z1765,Z1765⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z2321 u61 61) u173 173),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),(R u121 Z2955 121),(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨Z1393,(R (R (R (R Z4842 u12 12) u48 48) u76 76) u112 112),Z1393,Z1393⟩,⟨(R u98 Z1845 98),Z5585,(R u98 Z1845 98),(R u98 Z1845 98)⟩⟩,⟨⟨Z485,(R u121 Z2551 121),Z485,Z485⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R u121 Z3057 121),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1566,Z4965,Z1566,Z1566⟩,⟨Z1928,Z5837,Z1928,Z1928⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z2082 u112 112),Z7222,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u84 Z1227 84),Z3372,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u98 Z1744 98),(R (R Z5390 u48 48) u112 112),(R u98 Z1744 98),(R u98 Z1744 98)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R u43 Z2215 43) u171 171),Z7788,(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R (R Z940 u3 3) u20 20) u51 51),(R u115 Z2863 115),(R (R (R Z940 u3 3) u20 20) u51 51),(R (R (R Z940 u3 3) u20 20) u51 51)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R Z4793 u12 12) u76 76),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R Z5488 u48 48) u112 112),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩⟩,⟨⟨(R u65 Z418 65),Z2401,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1058,(R u121 Z2962 121),Z1058,Z1058⟩,⟨(R u84 Z1435 84),(R (R Z4880 u12 12) u76 76),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u98 Z1855 98),(R (R Z5737 u48 48) u112 112),(R u98 Z1855 98),(R u98 Z1855 98)⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5033,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u7 Z1986 7),(R (R Z5842 u48 48) u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R u57 (R u43 Z2095 43) 57),(R Z7518 u82 82),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u32 Z761 32),(R (R Z2766 u118 118) u125 125),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u57 Z1248 57),Z3501,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u98 Z1753 98),Z5407,(R u98 Z1753 98),(R u98 Z1753 98)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R u43 Z2250 43),(R Z7825 u116 116),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨(R u115 (R u84 Z950 84) 115),Z2885,(R u115 (R u84 Z950 84) 115),(R u115 (R u84 Z950 84) 115)⟩,⟨Z1341,(R (R (R (R Z4806 u12 12) u48 48) u76 76) u112 112),Z1341,Z1341⟩,⟨Z1825,(R (R Z5493 u48 48) u112 112),Z1825,Z1825⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z2452 u79 79) u107 107) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1072 u69 69),(R u57 Z3019 57),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R (R Z4888 u12 12) u48 48) u76 76) u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z1879,(R (R Z5772 u48 48) u112 112),Z1879,Z1879⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R u115 Z2660 115) u116 116),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u71 Z1169 71),(R (R (R Z3232 u61 61) u64 64) u191 191),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R (R Z5215 u48 48) u112 112),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160)⟩,⟨(R u71 Z2007 71),(R (R Z5852 u48 48) u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R u121 Z2128 121),Z7639,(R (R Z164 u3 3) u20 20)⟩,⟨(R u65 Z849 65),Z2827,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z1271 121),Z3689,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u98 Z1761 98),(R (R Z5447 u48 48) u112 112),(R u98 Z1761 98),(R u98 Z1761 98)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z2293 u76 76) u107 107) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),(R u57 Z2939 57),(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨Z1368,(R (R (R (R Z4819 u12 12) u48 48) u76 76) u112 112),Z1368,Z1368⟩,⟨Z1835,Z5550,Z1835,Z1835⟩⟩,⟨⟨Z473,(R u121 (R u115 Z2544 115) 121),Z473,Z473⟩,⟨Z1082,(R u57 Z3031 57),Z1082,Z1082⟩,⟨Z1553,Z4940,Z1553,Z1553⟩,⟨Z1914,(R (R Z5820 u48 48) u112 112),Z1914,Z1914⟩⟩,⟨⟨Z632,(R (R u115 Z2664 115) u116 116),Z632,Z632⟩,⟨(R u71 Z1175 71),(R u128 Z3246 128),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5261 u48 48) u112 112),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u71 Z2022 71),(R Z6867 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2075,Z6978,(R u65 Z31 65)⟩,⟨Z652,(R (R (R Z2740 u54 54) u61 61) u181 181),Z652,Z652⟩,⟨(R u84 Z1215 84),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u98 Z1739 98),(R (R Z5320 u48 48) u112 112),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R Z269 u5 5),(R u98 Z2177 98),Z7783,(R Z269 u5 5)⟩,⟨Z882,(R u115 Z2857 115),Z882,Z882⟩,⟨Z1288,(R (R (R (R Z4744 u12 12) u48 48) u76 76) u112 112),Z1288,Z1288⟩,⟨(R (R Z1788 u3 3) u51 51),Z5472,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z2342 u110 110) u125 125),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1023,(R u121 Z2956 121),Z1023,Z1023⟩,⟨(R u84 Z1422 84),(R (R (R (R Z4852 u12 12) u48 48) u76 76) u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u98 Z1846 98),Z5586,(R u98 Z1846 98),(R u98 Z1846 98)⟩⟩,⟨⟨Z486,Z2560,Z486,Z486⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R u121 (R u115 Z3059 115) 121),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨Z1592,Z4971,Z1592,Z1592⟩,⟨(R u98 Z1951 98),(R (R Z5839 u48 48) u112 112),(R u98 Z1951 98),(R u98 Z1951 98)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2083,(R Z7253 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z703 u94 94) u110 110),Z2758,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1232 u96 96),Z3382,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u98 Z1749 98),(R (R Z5399 u48 48) u112 112),(R u98 Z1749 98),(R u98 Z1749 98)⟩⟩,⟨⟨(R u71 Z321 71),Z2242,Z7791,(R u71 Z321 71)⟩,⟨(R (R (R Z942 u3 3) u20 20) u51 51),(R u115 Z2864 115),(R (R (R Z942 u3 3) u20 20) u51 51),(R (R (R Z942 u3 3) u20 20) u51 51)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z4796 u12 12) u76 76),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z1818,(R (R Z5490 u48 48) u112 112),Z1818,Z1818⟩⟩,⟨⟨(R u65 Z421 65),(R u43 Z2413 43),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1060,(R u121 Z2963 121),Z1060,Z1060⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R (R (R Z4883 u12 12) u48 48) u76 76) u112 112),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u98 Z1857 98),Z5752,(R u98 Z1857 98),(R u98 Z1857 98)⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u32 Z1614 32),(R (R Z5039 u48 48) u112 112),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u7 Z1990 7),(R (R Z5848 u48 48) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u121 Z2115 121),(R Z7536 u82 82),(R u65 Z66 65)⟩,⟨(R u32 Z772 32),(R (R Z2767 u118 118) u125 125),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u121 Z1265 121),Z3505,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u98 Z1755 98),Z5419,(R u98 Z1755 98),(R u98 Z1755 98)⟩⟩,⟨⟨(R u7 Z336 7),Z2282,(R Z7828 u116 116),(R u7 Z336 7)⟩,⟨(R u115 (R u84 Z952 84) 115),(R u128 Z2912 128),(R u115 (R u84 Z952 84) 115),(R u115 (R u84 Z952 84) 115)⟩,⟨Z1358,(R (R Z4810 u12 12) u76 76),Z1358,Z1358⟩,⟨Z1826,Z5504,Z1826,Z1826⟩⟩,⟨⟨Z440,(R u57 Z2512 57),Z440,Z440⟩,⟨(R Z1075 u69 69),(R u57 (R u43 Z3021 43) 57),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z4901 u12 12) u76 76),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z1900,(R (R Z5773 u48 48) u112 112),Z1900,Z1900⟩⟩,⟨⟨Z599,(R (R u115 Z2661 115) u116 116),Z599,Z599⟩,⟨(R u71 Z1171 71),(R (R (R Z3233 u61 61) u64 64) u191 191),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u1 Z1672 1),Z5221,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u71 Z2016 71),Z6853,(R u71 Z2016 71),(R u71 Z2016 71)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),Z7727,(R u84 Z183 84)⟩,⟨(R u65 Z854 65),Z2829,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z1274 121),Z3756,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u98 Z1762 98),Z5453,(R u98 Z1762 98),(R u98 Z1762 98)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z2294 u76 76) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),(R u57 Z2946 57),(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨Z1373,(R (R Z4823 u12 12) u76 76),Z1373,Z1373⟩,⟨Z1836,(R (R Z5569 u48 48) u112 112),Z1836,Z1836⟩⟩,⟨⟨Z476,(R u121 (R u115 Z2547 115) 121),Z476,Z476⟩,⟨Z1088,(R u121 (R u115 Z3046 115) 121),Z1088,Z1088⟩,⟨(R u32 Z1554 32),(R (R Z4945 u48 48) u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z1919 u69 69),(R (R Z5821 u48 48) u112 112),(R Z1919 u69 69),(R Z1919 u69 69)⟩⟩,⟨⟨Z635,Z2677,Z635,Z635⟩,⟨Z1182,Z3256,Z1182,Z1182⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5294 u48 48) u112 112),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u71 Z2023 71),Z6874,(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9751 ok9751)
