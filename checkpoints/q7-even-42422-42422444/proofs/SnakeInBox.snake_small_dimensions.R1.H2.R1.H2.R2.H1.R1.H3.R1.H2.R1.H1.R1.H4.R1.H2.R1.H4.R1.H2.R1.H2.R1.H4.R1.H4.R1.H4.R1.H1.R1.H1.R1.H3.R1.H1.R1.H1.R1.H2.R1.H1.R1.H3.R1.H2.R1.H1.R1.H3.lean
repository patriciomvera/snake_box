import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s25120 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918820093004709916) (lf 155653) (lf 155653)) (node (lf 12148056227) (lf 1103458883646619656) (lf 12148056227) (lf 12148056227)) (node (lf 130305886871693) (lf 882782498147827724) (lf 130305886871693) (lf 130305886871693)) (lf 66528373178456)) (node (node (lf 1155085) (lf 9150449850652492824628) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 16845553686) (lf 3288719403) (lf 3288719403)) (node (lf 4353854988144777773126) (lf 96767761055776) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3293467)) (node (node (lf 14161240211) (lf 8855464076158700388406) (lf 14161240211) (lf 14161240211)) (node (lf 3691405335) (lf 134701583761450) (lf 3691405335) (lf 3691405335)) (node (lf 15504007331) (lf 972874283515314224) (lf 15504007331) (lf 15504007331)) (lf 819754097556504628)) (node (node (lf 17594132414476) (lf 9150611986836148224064) (lf 17594132414476) (lf 17594132414476)) (node (lf 125908377182341) (lf 87970057289736) (lf 125908377182341) (lf 125908377182341)) (lf 7449960527) (lf 1080969471201902603))) (node (node (node (lf 1204363) (lf 9150395803058917769260) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 1130512367248523272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 87970862596116) (lf 6375989319) (lf 6375989319)) (lf 2105533)) (node (node (lf 385035) (lf 8855419039062914973748) (lf 385035) (lf 385035)) (node (lf 1071953480082866342) (lf 137999044706330) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 52232909840411) (lf 972867685371740196) (lf 52232909840411) (lf 52232909840411)) (lf 3178801)) (node (node (lf 14295408773) (lf 112155958018106) (lf 14295408773) (lf 14295408773)) (node (lf 12953559197) (lf 2007120) (lf 12953559197) (lf 12953559197)) (node (lf 61029942616135) (lf 122059347443786) (lf 61029942616135) (lf 61029942616135)) (lf 1116991672963498036)) (node (node (lf 2214846491) (lf 9150611993433217990732) (lf 2214846491) (lf 2214846491)) (node (lf 1035941177349128326) (lf 7969876220142187741192) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129789599792) (lf 1080980468130512980))) (node (node (node (lf 4630814725) (lf 7822338316140471222316) (lf 4630814725) (lf 4630814725)) (node (lf 11812503688) (lf 1130500272888872972) (lf 11812503688) (lf 11812503688)) (node (lf 663569) (lf 7453250300183650320406) (lf 663569) (lf 663569)) (lf 3187075)) (node (node (lf 7600842271574581133446) (lf 1080963973643714614) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132504104607917) (lf 1130534359092019232) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832804045) (lf 891803991053746214) (lf 14832804045) (lf 14832804045)) (lf 3219847)) (node (node (lf 10805764245) (lf 119853881704506) (lf 10805764245) (lf 10805764245)) (node (lf 4362477601) (lf 134703462613062) (lf 4362477601) (lf 4362477601)) (node (lf 62129454243941) (lf 107759119499332) (lf 62129454243941) (lf 62129454243941)) (lf 105562444922938)) (node (node (lf 1318945) (lf 8855473099850629562452) (lf 1318945) (lf 1318945)) (node (lf 7046995977) (lf 82472767504396) (lf 7046995977) (lf 7046995977)) (lf 2023669) (lf 1080989264223535204))) (node (node (node (lf 1237127) (lf 9150611975841031946284) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 1130494775867523092) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 8781397861293667696666) (lf 48933972254741) (lf 48933972254741)) (lf 3162383)) (node (node (lf 11879587985) (lf 9150503894947532996662) (lf 11879587985) (lf 11879587985)) (node (lf 12282388627) (lf 1130512369261789222) (lf 12282388627) (lf 12282388627)) (node (lf 122610177917086) (lf 891806190077001770) (lf 122610177917086) (lf 122610177917086)) (lf 1116978478823964700)) (node (node (lf 85231410240267290920763402) (lf 8412670166292385923136) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161600707) (lf 134706147213392) (lf 14161600707) (lf 14161600707)) (node (lf 16175177957) (lf 1071978764487606352) (lf 16175177957) (lf 16175177957)) (lf 136348502523962)) (node (node (lf 6644129827) (lf 8855464095949909688410) (lf 6644129827) (lf 6644129827)) (node (lf 120410282221763) (lf 7453232280287582666764) (lf 120410282221763) (lf 120410282221763)) (lf 2007269) (lf 7527091322972686172188)))) (node (node (node (node (lf 155659) (lf 8855392004271011168284) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 1130488177992351752) (lf 15369347237) (lf 15369347237)) (node (lf 1062962225558880396) (lf 8191264172823892541452) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1153058410315284696)) (node (node (lf 81000833945388945089052676) (lf 9150503893848021368884) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 1130525562327777302) (lf 3154468903) (lf 3154468903)) (node (lf 5973401685) (lf 111061412429856) (lf 5973401685) (lf 5973401685)) (lf 3244321)) (node (node (lf 46732801187861) (lf 1080963973644107830) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617260679318) (lf 16845766704) (lf 100617260679318) (lf 100617260679318)) (node (lf 57731139018789) (lf 13153992772) (lf 57731139018789) (lf 57731139018789)) (lf 864790093830291508)) (node (node (lf 88521223397517) (lf 1080969471202246720) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026937276495052932) (lf 8781397851398063046664) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 131957436235950) (lf 981896878281670732))) (node (node (node (lf 1597587) (lf 864785690750566444) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 137997836746760) (lf 15503581351) (lf 15503581351)) (node (lf 14966972619) (lf 111060607123476) (lf 14966972619) (lf 14966972619)) (lf 1941725)) (node (node (lf 1302673) (lf 9150620987438333214772) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681342992) (lf 1130534358689366042) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 51683154018330) (lf 8781415882289246978086) (lf 51683154018330) (lf 51683154018330)) (lf 3277119)) (node (node (lf 117110136348821) (lf 112157300195386) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362559543) (lf 2007144) (lf 4362559543) (lf 4362559543)) (node (lf 65428391780391) (lf 852048) (lf 65428391780391) (lf 65428391780391)) (lf 864791193341919286)) (node (node (lf 253979) (lf 981901273039814740) (lf 253979) (lf 253979)) (node (lf 4765294601) (lf 891787499989942280) (lf 4765294601) (lf 4765294601)) (lf 1153054011731837104) (lf 126450683002891))) (node (node (node (lf 13221568645) (lf 8855355984270085161004) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 1130512367516958732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5704933443) (lf 118757322850326) (lf 5704933443) (lf 5704933443)) (lf 3260675)) (node (node (lf 5435957261) (lf 864791189785149494) (lf 5435957261) (lf 5435957261)) (node (lf 16174686353) (lf 16845668388) (lf 16174686353) (lf 16174686353)) (node (lf 6376087639) (lf 8781650069469870669862) (lf 6376087639) (lf 6376087639)) (lf 85765799510027)) (node (node (lf 14563942551) (lf 126450951569466) (lf 14563942551) (lf 14563942551)) (node (lf 140750441906336) (lf 138001997692998) (lf 140750441906336) (lf 140750441906336)) (node (lf 8121032807) (lf 972886377069412422) (lf 8121032807) (lf 8121032807)) (lf 119852807700491)) (node (node (lf 106113677910173) (lf 9150666041026793046100) (lf 106113677910173) (lf 106113677910173)) (node (lf 7047159817) (lf 6125012663782550487052) (lf 7047159817) (lf 7047159817)) (lf 2056439) (lf 126453166194790))) (node (node (node (lf 1188959098322862084) (lf 819754093999734836) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 24741830492172) (lf 1130512368053829652) (lf 24741830492172) (lf 24741830492172)) (node (lf 48384216432660) (lf 107762474844186) (lf 48384216432660) (lf 48384216432660)) (lf 3293455)) (node (node (lf 1812111379) (lf 8855392018564662329398) (lf 1812111379) (lf 1812111379)) (node (lf 3557179428) (lf 137999850209318) (lf 3557179428) (lf 3557179428)) (node (lf 6308954192) (lf 999892582744703018) (lf 6308954192) (lf 6308954192)) (lf 864785690750451723)) (node (node (lf 87421711769747) (lf 9150539929242110165056) (lf 87421711769747) (lf 87421711769747)) (node (lf 8338874188302428700867) (lf 134704670769240) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15906676909) (lf 954868683447631936)) (node (node (lf 15235063971) (lf 1080983764853407834) (lf 15235063971) (lf 15235063971)) (node (lf 981897982156300426) (lf 93467883945996) (lf 981897982156300426) (lf 981897982156300426)) (lf 991351) (lf 8855256896282189807644)))) (node (node (node (node (lf 548899) (lf 1080949679992782876) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 1130494775062216712) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695823) (lf 8781650055176219508748) (lf 1695823) (lf 1695823)) (lf 2056411)) (node (node (lf 112710479093893) (lf 8855392017465150701620) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 1130493676758532122) (lf 7449468967) (lf 7449468967)) (node (lf 729173) (lf 93469494558756) (lf 729173) (lf 729173)) (lf 3211559)) (node (node (lf 14295408787) (lf 105558888153146) (lf 14295408787) (lf 14295408787)) (node (lf 135252212498582) (lf 1103500667773452336) (lf 135252212498582) (lf 135252212498582)) (node (lf 57181383196708) (lf 130855037943876) (lf 57181383196708) (lf 57181383196708)) (lf 1035926877187244043)) (node (node (lf 88521223348365) (lf 954875278302806092) (lf 88521223348365) (lf 88521223348365)) (node (lf 5839118407) (lf 107761266884616) (lf 5839118407) (lf 5839118407)) (lf 131407076245678) (lf 1080976068271767563))) (node (node (node (lf 872488965) (lf 94565114003500) (lf 872488965) (lf 872488965)) (node (lf 11208532105) (lf 1130534357481406472) (lf 11208532105) (lf 11208532105)) (node (lf 16040845519) (lf 130851816718356) (lf 16040845519) (lf 16040845519)) (lf 974959)) (node (node (lf 1433739) (lf 864791188308705334) (lf 1433739) (lf 1433739)) (node (lf 11879702701) (lf 1130500274231050272) (lf 11879702701) (lf 11879702701)) (node (lf 9224371956933029675210) (lf 108862791794726) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195211)) (node (node (lf 10256632915856606773254) (lf 1080980466318344250) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 532535) (lf 1103490773510832196) (lf 532535) (lf 532535)) (node (lf 131407143297191) (lf 130856380121176) (lf 131407143297191) (lf 131407143297191)) (lf 100064886964278)) (node (node (lf 778271) (lf 8412697198885266473044) (lf 778271) (lf 778271)) (node (lf 7047159879) (lf 972852293282758664) (lf 7047159879) (lf 7047159879)) (lf 140753663525040) (lf 1035947767908483083))) (node (node (node (lf 11074183301) (lf 9150539918246993887276) (lf 11074183301) (lf 11074183301)) (node (lf 783720904639398026) (lf 1103500665357533196) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839151123) (lf 6125039693076896153626) (lf 5839151123) (lf 5839151123)) (lf 3178761)) (node (node (lf 3288604689) (lf 864791191127326774) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 1130525563267301412) (lf 3691421747) (lf 3691421747)) (node (lf 778319) (lf 7969786166841337839658) (lf 778319) (lf 778319)) (lf 954848892238331932)) (node (node (lf 14563844233) (lf 136347495776314) (lf 14563844233) (lf 14563844233)) (node (lf 1597507) (lf 1103500669518282826) (lf 1597507) (lf 1597507)) (node (lf 8121098345) (lf 8781650087062056714310) (lf 8121098345) (lf 8121098345)) (lf 126453166161978)) (node (node (lf 106113677893777) (lf 1117012562409111638) (lf 106113677893777) (lf 106113677893777)) (node (lf 58829979639883) (lf 8191048000041778364428) (lf 58829979639883) (lf 58829979639883)) (lf 2056419) (lf 1117019160754192486))) (node (node (node (lf 106507) (lf 9150404814656219037748) (lf 106507) (lf 106507)) (node (lf 130303739125901) (lf 1130525562193559572) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510330671253) (lf 8191246166121964421146) (lf 121510330671253) (lf 121510330671253)) (lf 3211543)) (node (node (lf 10134659219) (lf 1035927976699150390) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 16845717546) (lf 103915996881045) (lf 103915996881045)) (node (lf 1859683) (lf 11811815472) (lf 1859683) (lf 1859683)) (lf 954857688331354156)) (node (node (lf 981871590655615114) (lf 105560230510656) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 6778691653) (lf 138004682096744) (lf 6778691653) (lf 6778691653)) (lf 62129856929895) (lf 981890281211904064)) (node (node (lf 15235113123) (lf 8855473108646722584676) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 8191120057635816423436) (lf 44535388921925) (lf 44535388921925)) (lf 974935) (lf 981870486714007580)))) (node (node (node (node (lf 1335429) (lf 8855464061865049227292) (lf 1335429) (lf 1335429)) (node (lf 30239724199971) (lf 16442785800) (lf 30239724199971) (lf 30239724199971)) (node (lf 7449747535) (lf 84672327663636) (lf 7449747535) (lf 7449747535)) (lf 2056381)) (node (node (lf 7527046280383705464964) (lf 98963160743988) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 16845586458) (lf 16040468655) (lf 16040468655)) (node (lf 16711885013) (lf 7969786163542802956324) (lf 16711885013) (lf 16711885013)) (lf 3162411)) (node (node (lf 10537312389) (lf 105560230330426) (lf 10537312389) (lf 10537312389)) (node (lf 3959775259) (lf 16443277380) (lf 3959775259) (lf 3959775259)) (node (lf 1099004218327990436) (lf 13288407110) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1080962874132037643)) (node (node (lf 8117414157133615939724) (lf 1080976068271849548) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 113263053914246) (lf 122054918258696) (lf 113263053914246) (lf 113263053914246)) (lf 62129856716849) (lf 981901276328181844))) (node (node (node (lf 1409392645) (lf 864785692227010604) (lf 1409392645) (lf 1409392645)) (node (lf 11812520100) (lf 1130491476795719692) (lf 11812520100) (lf 11812520100)) (node (lf 7583965261) (lf 87970996813846) (lf 7583965261) (lf 7583965261)) (lf 17249018097)) (node (node (lf 1695879) (lf 981884780365168694) (lf 1695879) (lf 1695879)) (node (lf 132504104607919) (lf 137999447359520) (lf 132504104607919) (lf 132504104607919)) (node (lf 9224371956382669815962) (lf 122056931524646) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3318163)) (node (node (lf 10671546515) (lf 126450683002938) (lf 10671546515) (lf 10671546515)) (node (lf 483375) (lf 1130525565414785092) (lf 483375) (lf 483375)) (node (lf 1071983720075411622) (lf 891820483728162884) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 100064887128118)) (node (node (lf 10671579287) (lf 9150566961834990714964) (lf 10671579287) (lf 10671579287)) (node (lf 7047094341) (lf 7453151215494289850380) (lf 7047094341) (lf 7047094341)) (lf 811091) (lf 1117012563684425818))) (node (node (node (lf 188423) (lf 1116987273641639980) (lf 188423) (lf 188423)) (node (lf 95668988559498) (lf 1130534357749841932) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698569923) (lf 8191075029336124031002) (lf 14698569923) (lf 14698569923)) (lf 3195149)) (node (node (lf 10805715085) (lf 8043699250522946633782) (lf 10805715085) (lf 10805715085)) (node (lf 12282405043) (lf 1130500274633703462) (lf 12282405043) (lf 12282405043)) (node (lf 122610177917086) (lf 118758665027626) (lf 122610177917086) (lf 122610177917086)) (lf 1035913683047514123)) (node (node (lf 118757323341960) (lf 8412634137495366893632) (lf 118757323341960) (lf 118757323341960)) (node (lf 13624713411) (lf 134704670638160) (lf 13624713411) (lf 13624713411)) (node (lf 60480320979018) (lf 8781650089261079969866) (lf 60480320979018) (lf 60480320979018)) (lf 9329000506)) (node (node (lf 2617548835) (lf 1117019159478976598) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385855918090) (lf 7453205258689818394636) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1859763) (lf 9150359765465805717532))) (node (node (node (lf 1155211) (lf 7822284277342989189172) (lf 1155211) (lf 1155211)) (node (lf 8707655931444491223180) (lf 1130493676490096662) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002017000365523092) (lf 972862188887408666) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162395)) (node (node (lf 10403111059) (lf 981884781439172662) (lf 10403111059) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 1130514568553513002) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15504023779) (lf 130853695766576) (lf 15504023779) (lf 15504023779)) (lf 1035922481624170540)) (node (node (lf 18143888236565) (lf 981890278997311552) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182403) (lf 7453160220494521352200) (lf 125908377182403) (lf 125908377182403)) (lf 7584211047) (lf 1035933476740448320)) (node (node (lf 55528894275619) (lf 9150666049822886068324) (lf 55528894275619) (lf 55528894275619)) (node (lf 43985633099844) (lf 9395896332) (lf 43985633099844) (lf 43985633099844)) (lf 16712130743) (lf 8043645193033766928412))))) (node (node (node (node (node (lf 286725) (lf 8855355975473992138780) (lf 286725) (lf 286725)) (node (lf 15369281699) (lf 1130480481410842632) (lf 15369281699) (lf 15369281699)) (node (lf 130305886822541) (lf 7453376395475658784780) (lf 130305886822541) (lf 130305886822541)) (lf 8121139304)) (node (node (lf 42334217707533) (lf 7822338320538517733428) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719399) (lf 1130512368188047382) (lf 3288719399) (lf 3288719399)) (node (lf 4353854988144777773078) (lf 7305703374689027883040) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3326235)) (node (node (lf 7748434236364146507923) (lf 9150611981338590085174) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691307031) (lf 138000118644778) (lf 3691307031) (lf 3691307031)) (node (lf 1035953273856082082) (lf 8781650074967428808752) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 98959939239947)) (node (node (lf 15944663597068) (lf 1035933474525855808) (lf 15944663597068) (lf 15944663597068)) (node (lf 1026937276964839618) (lf 6272640657369000624136) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 7449960495) (lf 1080969473014235200))) (node (node (node (lf 1335435) (lf 7527091331768779194412) (lf 1335435) (lf 1335435)) (node (lf 12282290339) (lf 1103492968507588616) (lf 12282290339) (lf 12282290339)) (node (lf 7449731143) (lf 7453205263087864905748) (lf 7449731143) (lf 7449731143)) (lf 2007277)) (node (node (lf 81605370723245044590002182) (lf 9150566944242804670516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1103500666297057306) (lf 1450033) (lf 1450033)) (node (lf 50033349713947) (lf 93469628776486) (lf 50033349713947) (lf 50033349713947)) (lf 3211569)) (node (node (lf 14295670933) (lf 981896874993221690) (lf 14295670933) (lf 14295670933)) (node (lf 12685058221) (lf 2056272) (lf 12685058221) (lf 12685058221)) (node (lf 61029942616103) (lf 13556842570) (lf 61029942616103) (lf 61029942616103)) (lf 100059450884107)) (node (node (lf 2214846487) (lf 9150621000632472748108) (lf 2214846487) (lf 2214846487)) (node (lf 5436399685) (lf 882780300735184904) (lf 5436399685) (lf 5436399685)) (lf 62129386946608) (lf 1117009265149542484))) (node (node (node (lf 9463472261) (lf 918828887755554860) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 16845471756) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 108861718052886) (lf 1728595) (lf 1728595)) (lf 3195139)) (node (node (lf 1140957193) (lf 1116992771199549494) (lf 1140957193) (lf 1140957193)) (node (lf 132503030833297) (lf 1130494776941264932) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832803997) (lf 8781541983078813581350) (lf 14832803997) (lf 14832803997)) (lf 774704907143184412)) (node (node (lf 10134659209) (lf 1080983764853276730) (lf 10134659209) (lf 10134659209)) (node (lf 4362469408) (lf 138001997496390) (lf 4362469408) (lf 4362469408)) (node (lf 7047274597) (lf 972885278631592004) (lf 7047274597) (lf 7047274597)) (lf 112159514787898)) (node (node (lf 4362346525) (lf 9150621005030519259220) (lf 4362346525) (lf 4362346525)) (node (lf 7047159889) (lf 7453160222693544607756) (lf 7047159889) (lf 7047159889)) (lf 2056437) (lf 1117018060974129252))) (node (node (node (lf 1368199) (lf 9150620983040286703660) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 1130496974890811412) (lf 26941055082509) (lf 26941055082509)) (node (lf 48384216547396) (lf 6494019610548032061466) (lf 48384216547396) (lf 48384216547396)) (lf 3211535)) (node (node (lf 792721505079361672) (lf 8043735279319965663286) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 819754100241744018) (lf 1130514568285077542) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6376071249) (lf 8781541985277836836906) (lf 6376071249) (lf 6376071249)) (lf 810742500255236140)) (node (node (lf 85232590831888008332066826) (lf 8486457142587358347328) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235342531) (lf 138004682096720) (lf 15235342531) (lf 15235342531)) (node (lf 16175177933) (lf 999917871512141912) (lf 16175177933) (lf 16175177933)) (lf 136347495383051)) (node (node (lf 11208532131) (lf 9150612001129799385178) (lf 11208532131) (lf 11208532131)) (node (lf 120410416439491) (lf 8191102043237306908684) (lf 120410416439491) (lf 120410416439491)) (lf 2007253) (lf 819740899860201500)))) (node (node (node (node (lf 286731) (lf 9150539909450900865052) (lf 286731) (lf 286731)) (node (lf 12148056197) (lf 1130491476527284232) (lf 12148056197) (lf 12148056197)) (node (lf 1062970472097464460) (lf 8781559983183671934988) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 140754200477940)) (node (node (lf 81000834017446539126980612) (lf 954862082821095476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 385067) (lf 137998776467478) (lf 385067) (lf 385067)) (node (lf 66526426882133) (lf 10738073632) (lf 66526426882133) (lf 66526426882133)) (lf 3277089)) (node (node (lf 10182981046450943836164) (lf 1116992771199942710) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135252212596902) (lf 1130512369932877872) (lf 135252212596902) (lf 135252212596902)) (node (lf 57181383442500) (lf 118760409858116) (lf 57181383442500) (lf 57181383442500)) (lf 954862086377865268)) (node (node (lf 103914654638235) (lf 1116998268758081600) (lf 103914654638235) (lf 103914654638235)) (node (lf 1026937276964839556) (lf 93467615510536) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1080995317645164718) (lf 1026932874555457612))) (node (node (node (lf 1597603) (lf 918828887084318764) (lf 1597603) (lf 1597603)) (node (lf 15503646887) (lf 1130525561388253192) (lf 15503646887) (lf 15503646887)) (node (lf 16040714443) (lf 9932767252) (lf 16040714443) (lf 16040714443)) (lf 1941693)) (node (node (lf 1433745) (lf 1080962874132480052) (lf 1433745) (lf 1433745)) (node (lf 11216124826914795126800) (lf 1130493677161185312) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 50033282596890) (lf 7305703377987562766374) (lf 50033282596890) (lf 50033282596890)) (lf 3350935)) (node (node (lf 117110136283269) (lf 1117004865827602490) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362559535) (lf 2056296) (lf 4362559535) (lf 4362559535)) (node (lf 61029808136231) (lf 15972810832) (lf 61029808136231) (lf 61029808136231)) (lf 918834388870463542)) (node (node (lf 6375596059) (lf 116555346788436) (lf 6375596059) (lf 6375596059)) (node (lf 5973352519) (lf 8191264170624869285896) (lf 5973352519) (lf 5973352519)) (lf 132507124990128) (lf 131950724382806))) (node (node (node (lf 10000375941) (lf 9150503889449974857772) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 1130514566540247052) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933395) (lf 122055857782806) (lf 5704933395) (lf 5704933395)) (lf 3285391)) (node (node (lf 2214731785) (lf 8043645207327418089526) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607889) (lf 1103489671851704356) (lf 132504104607889) (lf 132504104607889)) (node (lf 778331) (lf 96768432144426) (lf 778331) (lf 778331)) (lf 85771235573788)) (node (node (lf 14563860617) (lf 1080990361923141690) (lf 14563860617) (lf 14563860617)) (node (lf 1153027620096835744) (lf 1103512763877933126) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 66528037642341) (lf 108858631127110) (lf 66528037642341) (lf 66528037642341)) (lf 119856096297018)) (node (node (lf 12953329823) (lf 1026940568519524438) (lf 12953329823) (lf 12953329823)) (node (lf 1663051) (lf 6272586616372495335436) (lf 1663051) (lf 1663051)) (lf 2023651) (lf 1080990361923141643))) (node (node (node (lf 1122437) (lf 8043600170231632674868) (lf 1122437) (lf 1122437)) (node (lf 97318390292645) (lf 1130514567077117972) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 111061009776666) (lf 119311307530437) (lf 119311307530437)) (lf 3178773)) (node (node (lf 1812127763) (lf 9150539923744552026166) (lf 1812127763) (lf 1812127763)) (node (lf 3557179412) (lf 1103512761730449446) (lf 3557179412) (lf 3557179412)) (node (lf 6308954144) (lf 107763951239216) (lf 6308954144) (lf 6308954144)) (lf 864785695783780396)) (node (node (lf 120407194837147) (lf 981890277923536960) (lf 120407194837147) (lf 120407194837147)) (node (lf 1613893) (lf 1130534362850115672) (lf 1613893) (lf 1613893)) (lf 15906480301) (lf 105558888153099)) (node (node (lf 11476983971) (lf 1117012562409242714) (lf 11476983971) (lf 11476983971)) (node (lf 981896882577490058) (lf 7305676342096147333132) (lf 981896882577490058) (lf 981896882577490058)) (lf 8121147479) (lf 9150404801462079504412)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978477548617756) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 1103475376321282056) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465227) (lf 5682272796012252938260) (lf 5436465227) (lf 5436465227)) (lf 2105595)) (node (node (lf 112711552966797) (lf 9150539922645040398388) (lf 112711552966797) (lf 112711552966797)) (node (lf 909359) (lf 1130494776270176282) (lf 909359) (lf 909359)) (node (lf 8120901717) (lf 7305676355290286866468) (lf 8120901717) (lf 8120901717)) (lf 3227943)) (node (node (lf 99516339626131) (lf 981890277923356730) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107986125593821334) (lf 1130525564072607792) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 125909316706469) (lf 13288210502) (lf 125909316706469) (lf 125909316706469)) (lf 1035926879670681652)) (node (node (lf 6936696433977169445004) (lf 8855392030659290234956) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6912925767) (lf 108860778528776) (lf 6912925767) (lf 6912925767)) (lf 1974385) (lf 1080976070084001868))) (node (node (node (lf 1409359877) (lf 1116987273641410604) (lf 1409359877) (lf 1409359877)) (node (lf 11879637129) (lf 1130484879725854732) (lf 11879637129) (lf 11879637129)) (node (lf 1071978770998051014) (lf 972858890352525332) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 974943)) (node (node (lf 1695883) (lf 918834384642457654) (lf 1695883) (lf 1695883)) (node (lf 132503030849709) (lf 16845635616) (lf 132503030849709) (lf 132503030849709)) (node (lf 9224371956933029675162) (lf 111061815083046) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260747)) (node (node (lf 10256777031044682629126) (lf 1117009263874179130) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 532527) (lf 1130512371275055172) (lf 532527) (lf 532527)) (node (lf 135805189808295) (lf 14899019870) (lf 135805189808295) (lf 135805189808295)) (lf 981884783653765174)) (node (node (lf 10805829787) (lf 8486484175180238897236) (lf 10805829787) (lf 10805829787)) (node (lf 5973270537) (lf 8781650052977196253192) (lf 5973270537) (lf 5973270537)) (lf 974947) (lf 1035947770391609434))) (node (node (node (lf 13221666949) (lf 981879282807259180) (lf 13221666949) (lf 13221666949)) (node (lf 783720904639398026) (lf 1130525561656688652) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698586323) (lf 6272613645666841002010) (lf 14698586323) (lf 14698586323)) (lf 3227913)) (node (node (lf 5436088337) (lf 9150449851752004452406) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 134701181108260) (lf 3959857203) (lf 3959857203)) (node (lf 778271) (lf 108863060230186) (lf 778271) (lf 778271)) (lf 85771235803164)) (node (node (lf 14563942537) (lf 1117024657037197370) (lf 14563942537) (lf 14563942537)) (node (lf 5033730115) (lf 1130525565817438282) (lf 5033730115) (lf 5033730115)) (node (lf 61030076801099) (lf 999910174259544138) (lf 61030076801099) (lf 61030076801099)) (lf 7114014727)) (node (node (lf 12953329809) (lf 125351439925334) (lf 12953329809) (lf 12953329809)) (node (lf 58829979607107) (lf 8781343810401557757964) (lf 58829979607107) (lf 58829979607107)) (lf 2056403) (lf 131950724382826))) (node (node (node (lf 221195) (lf 98961818337332) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 1130534358286712852) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834406084) (lf 8781541976481743814682) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3227927)) (node (node (lf 10403094675) (lf 1116992771199778870) (lf 10403094675) (lf 10403094675)) (node (lf 1098981675319574692) (lf 1103489672254357546) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6913040483) (lf 118759067680816) (lf 6913040483) (lf 6913040483)) (lf 981879286095626284)) (node (node (lf 981870491076804746) (lf 1080969471202082880) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 55531042086981) (lf 7305541231908302716936) (lf 55531042086981) (lf 55531042086981)) (lf 7584211051) (lf 1026926274868150283)) (node (node (lf 8338730055520019054755) (lf 9150621013826612281444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 8781415867995595816972) (lf 44535388921869) (lf 44535388921869)) (lf 974903) (lf 1026906483658801180)))) (node (node (node (node (lf 1597573) (lf 9150611967044938924060) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 16845438984) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5302214727) (lf 7453178241490100633620) (lf 5302214727) (lf 5302214727)) (lf 2105589)) (node (node (lf 7527046286980976582794) (lf 1080962874132316212) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 1130511268944838682) (lf 11745452199) (lf 11745452199)) (node (lf 16644776148) (lf 11006509092) (lf 16644776148) (lf 16644776148)) (lf 3195179)) (node (node (lf 12147990677) (lf 1080969471201902650) (lf 12147990677) (lf 12147990677)) (node (lf 32438948806682) (lf 16443293766) (lf 32438948806682) (lf 32438948806682)) (node (lf 9003074083391570215076) (lf 130855172161606) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1080962875944468532)) (node (node (lf 8117414155484147122316) (lf 1117004865827684428) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035941177349128326) (lf 9127657480) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129454063665) (lf 1026937272601968724))) (node (node (node (lf 2483134469) (lf 8043645201829859950636) (lf 2483134469) (lf 2483134469)) (node (lf 96768164659336) (lf 1130493675819008012) (lf 96768164659336) (lf 96768164659336)) (node (lf 7583965261) (lf 8191075027137100775446) (lf 7583965261) (lf 7583965261)) (lf 17249018049)) (node (node (lf 1433759) (lf 1026920777309962294) (lf 1433759) (lf 1433759)) (node (lf 12953460909) (lf 1103500666699710496) (lf 12953460909) (lf 12953460909)) (node (lf 14832853205) (lf 11140923430) (lf 14832853205) (lf 14832853205)) (lf 3285391)) (node (node (lf 12282159251) (lf 136347495612474) (lf 12282159251) (lf 12282159251)) (node (lf 483359) (lf 134703328591940) (lf 483359) (lf 483359)) (node (lf 1108012517094375590) (lf 7969885260326791331908) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1080963975456096310)) (node (node (lf 14966579355) (lf 8855464092651374805076) (lf 14966579355) (lf 14966579355)) (node (lf 5436383241) (lf 8781316788803793485836) (lf 5436383241) (lf 5436383241)) (lf 811059) (lf 1035953265466703883))) (node (node (node (lf 319495) (lf 8855419034664868462636) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 1130485979774369812) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 91269800181786) (lf 14698569875) (lf 14698569875)) (lf 3244301)) (node (node (lf 11879456909) (lf 8486421108292781178934) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 16443031590) (lf 12148170915) (lf 12148170915)) (node (lf 14967062686) (lf 122057199960106) (lf 14967062686) (lf 14967062686)) (lf 1035913685531148316)) (node (node (lf 1269787) (lf 8855355995265201438784) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 138003608223824) (lf 14161584323) (lf 14161584323)) (node (lf 60480320978986) (lf 999917870841004112) (lf 60480320978986) (lf 60480320978986)) (lf 131948912001035)) (node (node (lf 2885984291) (lf 131948912394326) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 7969732107153134878732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1728691) (lf 9150395794262824747036))) (node (node (node (lf 1269899) (lf 864790090273521716) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488486540) (lf 1130494776001740822) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834291348) (lf 8781650062872800903194) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195163)) (node (node (lf 12013723795) (lf 8855419040162426601526) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319459988) (lf 138000118448170) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15369789635) (lf 8781541988576371720240) (lf 15369789635) (lf 15369789635)) (lf 94567328989228)) (node (node (lf 18143888236557) (lf 8855419045659984740416) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377247941) (lf 84671522357256) (lf 125908377247941) (lf 125908377247941)) (lf 7584211023) (lf 105560230330375)) (node (node (lf 55528894341157) (lf 1117019159479009382) (lf 55528894341157) (lf 55528894341157)) (node (lf 43985633099788) (lf 118756651761676) (lf 43985633099788) (lf 43985633099788)) (lf 16577781943) (lf 864776897476165660))))) (node (node (node (node (node (lf 548869) (lf 9150503880653881835548) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 1130484879457419272) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062970472097464516) (lf 8191246158425383026700) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 8121139288)) (node (node (lf 42334217805837) (lf 8412634130898297126964) (lf 42334217805837) (lf 42334217805837)) (node (lf 401455) (lf 1130514567211335702) (lf 401455) (lf 401455)) (node (lf 1777753) (lf 107762877497376) (lf 1777753) (lf 1777753)) (lf 3178785)) (node (node (lf 1220629) (lf 1035927976967716918) (lf 1220629) (lf 1220629)) (node (lf 7986405399) (lf 1130534359763107882) (lf 7986405399) (lf 7986405399)) (node (lf 1876069) (lf 108864805060676) (lf 1876069) (lf 1876069)) (lf 98965375107124)) (node (node (lf 17594132365324) (lf 8855473088855513284672) (lf 17594132365324) (lf 17594132365324)) (node (lf 954875284410613892) (lf 91268592222216) (lf 954875284410613892) (lf 954875284410613892)) (lf 132507192058063) (lf 1116998268757737479))) (node (node (node (lf 1597579) (lf 819749695953223724) (lf 1597579) (lf 1597579)) (node (lf 15503515811) (lf 1130514566271811592) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 8781370836397368541204) (lf 7449862223) (lf 7449862223)) (lf 2007261)) (node (node (lf 1187979) (lf 9150611980239078457396) (lf 1187979) (lf 1187979)) (node (lf 62126769446959) (lf 1130525562596212762) (lf 62126769446959) (lf 62126769446959)) (node (lf 51683154083914) (lf 7305676356389798494246) (lf 51683154083914) (lf 51683154083914)) (lf 3309873)) (node (node (lf 99516339626117) (lf 1026932871938015290) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058205) (lf 16443441240) (lf 12685058205) (lf 12685058205)) (node (lf 57731273252903) (lf 14496235600) (lf 57731273252903) (lf 57731273252903)) (lf 100064886734902)) (node (node (lf 270367) (lf 1117004865827848268) (lf 270367) (lf 270367)) (node (lf 5973270597) (lf 891787498379329544) (lf 5973270597) (lf 5973270597)) (lf 141303419363505) (lf 119856096297046))) (node (node (node (lf 10000343173) (lf 8412634126500250615852) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 1103489670241091596) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839167571) (lf 111060741341206) (lf 5839167571) (lf 5839167571)) (lf 3219847)) (node (node (lf 2214731789) (lf 7527136373262611120182) (lf 2214731789) (lf 2214731789)) (node (lf 12953460881) (lf 1130496975964553252) (lf 12953460881) (lf 12953460881)) (node (lf 14832738461) (lf 8781559997477323096102) (lf 14832738461) (lf 14832738461)) (lf 810733704162213916)) (node (node (lf 14563860629) (lf 1117012562409111610) (lf 14563860629) (lf 14563860629)) (node (lf 106115489988768) (lf 1130525565549002822) (lf 106115489988768) (lf 106115489988768)) (node (lf 66528037642343) (lf 1071964470836527172) (lf 66528037642343) (lf 66528037642343)) (lf 5771837451)) (node (node (lf 10625612834976808796176) (lf 1080980466318524500) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5973352457) (lf 8781325796003048243212) (lf 5973352457) (lf 5973352457)) (lf 2007267) (lf 1117018061242564708))) (node (node (node (lf 1630343) (lf 1116987273641803820) (lf 1630343) (lf 1630343)) (node (lf 26391299309604) (lf 1130500273425743892) (lf 26391299309604) (lf 26391299309604)) (node (lf 48384216547348) (lf 93468823470106) (lf 48384216547348) (lf 48384216547348)) (lf 3244303)) (node (node (lf 1204243) (lf 8412670160794827784246) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 137999850012710) (lf 1482805) (lf 1482805)) (node (lf 6376005665) (lf 999892582073499690) (lf 6376005665) (lf 6376005665)) (lf 94561892663307)) (node (node (lf 85232590957989897477251082) (lf 954868681233039424) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161633475) (lf 1103503968992739416) (lf 14161633475) (lf 14161633475)) (node (lf 16175177901) (lf 1071975465952804952) (lf 16175177901) (lf 16175177901)) (lf 136348770959418)) (node (node (lf 11476967587) (lf 1035947768177016922) (lf 11476967587) (lf 11476967587)) (node (lf 8043708269824413548682) (lf 8781397853597086302220) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007221) (lf 8043600157037493141532)))) (node (node (node (node (lf 286739) (lf 981870486714236956) (lf 286739) (lf 286739)) (node (lf 15369412773) (lf 1103472077786349576) (lf 15369412773) (lf 15369412773)) (node (lf 8707854107422429315212) (lf 972854491232206860) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 136905708437720)) (node (node (lf 112710479126669) (lf 8043735278220454035508) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468971) (lf 1130534358420930582) (lf 7449468971) (lf 7449468971)) (node (lf 729175) (lf 130852622024736) (lf 729175) (lf 729175)) (lf 3178789)) (node (node (lf 10537312403) (lf 9150666024534118629430) (lf 10537312403) (lf 10537312403)) (node (lf 135252212596886) (lf 1130514568956166192) (lf 135252212596886) (lf 135252212596886)) (node (lf 57181383442468) (lf 122058944790596) (lf 57181383442468) (lf 57181383442468)) (lf 98965375336500)) (node (node (lf 86322065875085) (lf 9150666030031676768320) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 7305676339897124077576) (lf 1630279) (lf 1630279)) (lf 131957436039342) (lf 1035940073810214988))) (node (node (node (lf 7158066364012550996100) (lf 981879282807029804) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 134699302060040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972615) (lf 118757188632596) (lf 14966972615) (lf 14966972615)) (lf 1810621)) (node (node (lf 1695889) (lf 1116991671688314932) (lf 1695889) (lf 1695889)) (node (lf 91882494649641645491191824) (lf 1130494776672829472) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610245001371) (lf 8781442903887011250214) (lf 122610245001371) (lf 122610245001371)) (lf 3227975)) (node (node (lf 7822230220957683957892) (lf 116554004594746) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 532539) (lf 16443621486) (lf 532539) (lf 532539)) (node (lf 127008828350631) (lf 122060286967896) (lf 127008828350631) (lf 127008828350631)) (lf 954863185889493046)) (node (node (lf 253975) (lf 1080980466318360660) (lf 253975) (lf 253975)) (node (lf 7047094343) (lf 972852292208951304) (lf 7047094343) (lf 7047094343)) (lf 1153054011731837104) (lf 136348502523990))) (node (node (node (lf 11074117765) (lf 8043735273822407524396) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 134699570298892) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107619411) (lf 130851950936086) (lf 6107619411) (lf 6107619411)) (lf 3293443)) (node (node (lf 3288473609) (lf 8412580088802280210486) (lf 3288473609) (lf 3288473609)) (node (lf 8855301943827497320592) (lf 1103490771363348516) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 778327) (lf 7305703380186586021930) (lf 778327) (lf 778327)) (lf 864776894657298443)) (node (node (lf 10805747849) (lf 1117019159478976570) (lf 10805747849) (lf 10805747849)) (node (lf 140750441808032) (lf 1130534361642156102) (lf 140750441808032) (lf 140750441808032)) (node (lf 7584161893) (lf 1071965570347958342) (lf 7584161893) (lf 7584161893)) (lf 125353654517818)) (node (node (lf 10805813393) (lf 1035947767908483158) (lf 10805813393) (lf 10805813393)) (node (lf 58829174317131) (lf 84671790792716) (lf 58829174317131) (lf 58829174317131)) (lf 2023635) (lf 1080990363735162982))) (node (node (node (lf 1187977) (lf 819754095341912116) (lf 1187977) (lf 1187977)) (node (lf 97318390292621) (lf 137998642053140) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 118757591285786) (lf 117112149942421) (lf 117112149942421)) (lf 3227925)) (node (node (lf 3422773267) (lf 981884780365398070) (lf 3422773267) (lf 3422773267)) (node (lf 29140413874196) (lf 1130534359494672422) (lf 29140413874196) (lf 29140413874196)) (node (lf 6308888608) (lf 108863462883376) (lf 6308888608) (lf 6308888608)) (lf 918828891043889196)) (node (node (lf 120407060603027) (lf 1026926274868330560) (lf 120407060603027) (lf 120407060603027)) (node (lf 5704884293) (lf 138003608305758) (lf 5704884293) (lf 5704884293)) (lf 1080994217999302828) (lf 105562445103168)) (node (node (lf 12013854883) (lf 9150666044325327929434) (lf 12013854883) (lf 12013854883)) (node (lf 981897982089117834) (lf 7453250294686092181516) (lf 981897982089117834) (lf 981897982089117834)) (lf 8121147447) (lf 864776894657544220)))) (node (node (node (node (lf 1138821) (lf 8412697168098940895260) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 1130496974085505032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465223) (lf 6125012668180596998164) (lf 5436465223) (lf 5436465223)) (lf 2056429)) (node (node (lf 6346382602072256233604) (lf 981883680853770292) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 1130496975293464602) (lf 11879702699) (lf 11879702699)) (node (lf 8120901717) (lf 7969759141945038684196) (lf 8120901717) (lf 8120901717)) (lf 3260711)) (node (node (lf 117108525670547) (lf 1026926274868150330) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840811) (lf 138000521297968) (lf 3959840811) (lf 3959840811)) (node (lf 1099008066820260036) (lf 118760544075846) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 98963160465419)) (node (node (lf 8117288054694580748428) (lf 9150539935839179931724) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821735768159698950) (lf 9127460872) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856913489) (lf 1117004867103031372))) (node (node (node (lf 2483101701) (lf 7527136367765052981292) (lf 2483101701) (lf 2483101701)) (node (lf 11879620745) (lf 1130485979237498892) (lf 11879620745) (lf 11879620745)) (node (lf 663631) (lf 5903651740395191353366) (lf 663631) (lf 663631)) (lf 909407)) (node (node (lf 1302663) (lf 954863182198292534) (lf 1302663) (lf 1302663)) (node (lf 12953460911) (lf 1130512368859136032) (lf 12953460911) (lf 12953460911)) (node (lf 9224371956933029609626) (lf 11140726822) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293515)) (node (node (lf 10256777044239291965446) (lf 119852807929914) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 532511) (lf 134703328395332) (lf 532511) (lf 532511)) (node (lf 1108016365720846534) (lf 130856782774366) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1026920779927552054)) (node (node (lf 10805829783) (lf 981901274113589332) (lf 10805829783) (lf 10805829783)) (node (lf 7047012361) (lf 6272559594774731063308) (lf 7047012361) (lf 7047012361)) (lf 974931) (lf 119856096428122))) (node (node (node (lf 13221798021) (lf 94565114232876) (lf 13221798021) (lf 13221798021)) (node (lf 95669055742090) (lf 134699570495500) (lf 95669055742090) (lf 95669055742090)) (node (lf 14295916739) (lf 87971265249306) (lf 14295916739) (lf 14295916739)) (lf 3293449)) (node (node (lf 5436219409) (lf 7822338321638029361206) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 1130534359360454692) (lf 3557187619) (lf 3557187619)) (node (lf 6376087639) (lf 111062083518506) (lf 6376087639) (lf 6376087639)) (lf 981870490002604060)) (node (node (lf 87970997764232) (lf 7822338327135587500096) (lf 87970997764232) (lf 87970997764232)) (node (lf 5033746499) (lf 138002266128458) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 972888577166475338) (lf 61030076604459) (lf 61030076604459)) (lf 9060565050)) (node (node (lf 864779649745649808) (lf 1080989262411497558) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 99739700883462732043010058) (lf 6272613637970259607564) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056371) (lf 136348770959466))) (node (node (node (lf 352267) (lf 98963160514612) (lf 352267) (lf 352267)) (node (lf 6936768500368374268044) (lf 1130488178931875862) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002018649834406036) (lf 972862187813601306) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3277079)) (node (node (lf 12013707411) (lf 8412697182392592056374) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675319574676) (lf 1103490771766001706) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 7181475939) (lf 122057602613296) (lf 7181475939) (lf 7181475939)) (lf 1026915279751708683)) (node (node (lf 981871590588432522) (lf 1116998268757917760) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289283) (lf 7305577260705321746440) (lf 117111747289283) (lf 117111747289283)) (lf 62129856929871) (lf 1026926277485690944)) (node (node (lf 1351717) (lf 1080989262411546724) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 7969786150348663422988) (lf 42336231399437) (lf 42336231399437)) (lf 7986798679) (lf 1116978477548388380)))) (node (node (node (node (lf 1204359) (lf 1116978477548781596) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 1103489669972656136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989323) (lf 8781343814799604269076) (lf 6375989323) (lf 6375989323)) (lf 2105581)) (node (node (lf 7527046286980775231620) (lf 1116991671688151092) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 1130512368456482842) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 118758262374436) (lf 1794139) (lf 1794139)) (lf 3244331)) (node (node (lf 14295474325) (lf 1116998268757737530) (lf 14295474325) (lf 14295474325)) (node (lf 12953559221) (lf 16845946950) (lf 12953559221) (lf 12953559221)) (node (lf 1099008066820014244) (lf 13556645962) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1116991671687872519)) (node (node (lf 8117414157133615890572) (lf 8855419052257054507084) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 126457193447558) (lf 130851011411976) (lf 126457193447558) (lf 126457193447558)) (lf 62129789796432) (lf 1035944469373550603))) (node (node (node (lf 2483200005) (lf 864785693569187884) (lf 2483200005) (lf 2483200005)) (node (lf 11141415048) (lf 1130494775330652172) (lf 11141415048) (lf 11141415048)) (node (lf 5436448785) (lf 91269531746326) (lf 5436448785) (lf 5436448785)) (lf 17248952513)) (node (node (lf 1695903) (lf 1035927976698921014) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 1130525562998865952) (lf 11879686289) (lf 11879686289)) (node (lf 14832853197) (lf 130853024677926) (lf 14832853197) (lf 14832853197)) (lf 3252619)) (node (node (lf 12282224791) (lf 1026940568519524410) (lf 12282224791) (lf 12282224791)) (node (lf 11732417493144888000542) (lf 1130534361507938372) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1108016365720617126) (lf 891820485338775620) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1116992772475125814)) (node (node (lf 14966579351) (lf 9150611997831264501844) (lf 14966579351) (lf 14966579351)) (node (lf 7047159877) (lf 5682272791614206427148) (lf 7047159877) (lf 7047159877)) (lf 679987) (lf 125353654567012))) (node (node (node (lf 581639) (lf 9150566939844758159404) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 1130488178797658132) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 7305658335394219212826) (lf 1744981) (lf 1744981)) (lf 3260685)) (node (node (lf 10805715081) (lf 918834386655871030) (lf 10805715081) (lf 10805715081)) (node (lf 12148170899) (lf 16845684774) (lf 12148170899) (lf 12148170899)) (node (lf 122610177917086) (lf 130853293113386) (lf 122610177917086) (lf 122610177917086)) (lf 85771235967004)) (node (node (lf 50031738724379) (lf 9150503900445091135552) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 16442523728) (lf 15235326147) (lf 15235326147)) (node (lf 60480320782378) (lf 118754235842640) (lf 60480320782378) (lf 60480320782378)) (lf 131950724382778)) (node (node (lf 2886000675) (lf 136347495776342) (lf 2886000675) (lf 2886000675)) (node (lf 113813212455107) (lf 91268860657676) (lf 113813212455107) (lf 113813212455107)) (lf 9224480056518695862450) (lf 819740897981153308))) (node (node (node (lf 1400971) (lf 8043645206227906461748) (lf 1400971) (lf 1400971)) (node (lf 8707709974640019669132) (lf 1130496975025029142) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 91270202834976) (lf 48934106488855) (lf 48934106488855)) (lf 3244315)) (node (node (lf 14161207443) (lf 9150566945342316298294) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 1103500667370799146) (lf 1499191) (lf 1499191)) (node (lf 15369789603) (lf 972874282441506864) (lf 15369789603) (lf 15369789603)) (lf 1080958477897957420)) (node (node (lf 15944730714125) (lf 9150566950839874437184) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 7305604282303086018568) (lf 117111747289221) (lf 117111747289221)) (lf 7449960551) (lf 105560230330379)) (node (node (lf 55528894275589) (lf 9150666050922397696102) (lf 55528894275589) (lf 55528894275589)) (node (lf 43985633050636) (lf 122055186694156) (lf 43985633050636) (lf 43985633050636)) (lf 136356019617974) (lf 8855301932278463594524))))) (node (node (node (node (node (lf 548871) (lf 954848888681562140) (lf 548871) (lf 548871)) (node (lf 12148121765) (lf 1130485978969063432) (lf 12148121765) (lf 12148121765)) (node (lf 990904631520952460) (lf 8781541968785162420236) (lf 990904631520952460) (lf 990904631520952460)) (lf 8121024600)) (node (node (lf 80999653353768227677749252) (lf 8855355988668131672116) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 137998776270870) (lf 7449485359) (lf 7449485359)) (node (lf 5973401685) (lf 108862389141536) (lf 5973401685) (lf 5973401685)) (lf 3211553)) (node (node (lf 29139004465171) (lf 8855473083357955145782) (lf 29139004465171) (lf 29139004465171)) (node (lf 531454995955236886) (lf 16443113520) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 57731139264581) (lf 111063828348996) (lf 57731139264581) (lf 57731139264581)) (lf 864790088797028363)) (node (node (lf 88521223397525) (lf 9150620994035402981440) (lf 88521223397525) (lf 88521223397525)) (node (lf 1026932878448541828) (lf 7453232278088559411208) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 131957436235982) (lf 1116998270033264704))) (node (node (node (lf 1335443) (lf 9150404810258172526636) (lf 1335443) (lf 1335443)) (node (lf 12282355879) (lf 134699301863432) (lf 12282355879) (lf 12282355879)) (node (lf 13893198023) (lf 91269397528596) (lf 13893198023) (lf 13893198023)) (lf 2007229)) (node (node (lf 1187975) (lf 8855473082258443518004) (lf 1187975) (lf 1187975)) (node (lf 62126769446957) (lf 137999044902938) (lf 62126769446957) (lf 62126769446957)) (node (lf 51683154083866) (lf 7453250308979743342630) (lf 51683154083866) (lf 51683154083866)) (lf 3244351)) (node (node (lf 117108525670533) (lf 1035940071326974010) (lf 117108525670533) (lf 117108525670533)) (node (lf 12684992669) (lf 16846143582) (lf 12684992669) (lf 12684992669)) (node (lf 61029808365607) (lf 14898937936) (lf 61029808365607) (lf 61029808365607)) (lf 864791188308672523)) (node (node (lf 2080595991) (lf 9150666036628746534988) (lf 2080595991) (lf 2080595991)) (node (lf 7047012421) (lf 7969885227341442498568) (lf 7047012421) (lf 7047012421)) (lf 140753663541484) (lf 125353654517846))) (node (node (node (lf 11074084997) (lf 8486421102795223040044) (lf 11074084997) (lf 11074084997)) (node (lf 58827831894059) (lf 1103490769752735756) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107603027) (lf 10066984982) (lf 6107603027) (lf 6107603027)) (lf 3227907)) (node (node (lf 3288473613) (lf 7822284278442500816950) (lf 3288473613) (lf 3288473613)) (node (lf 16174817457) (lf 1130500274499485732) (lf 16174817457) (lf 16174817457)) (node (lf 1826911) (lf 1071947978161913894) (lf 1826911) (lf 1826911)) (lf 819740903416971292)) (node (node (lf 10805764233) (lf 1117018059967332410) (lf 10805764233) (lf 10805764233)) (node (lf 140750441906352) (lf 134703462809670) (lf 140750441906352) (lf 140750441906352)) (node (lf 7584161895) (lf 8781560015069509140550) (lf 7584161895) (lf 7584161895)) (lf 9328836666)) (node (node (lf 10805829789) (lf 1117009263874359380) (lf 10805829789) (lf 10805829789)) (node (lf 7047094281) (lf 5903651734897633214476) (lf 7047094281) (lf 7047094281)) (lf 2007219) (lf 126450951569419))) (node (node (node (lf 1122313) (lf 9150666019036560490540) (lf 1122313) (lf 1122313)) (node (lf 26391299309580) (lf 16845537300) (lf 26391299309580) (lf 26391299309580)) (node (lf 46734747664404) (lf 96767358402586) (lf 46734747664404) (lf 46734747664404)) (lf 3260687)) (node (node (lf 1543675923) (lf 954863183674900534) (lf 1543675923) (lf 1543675923)) (node (lf 29140413874196) (lf 1130525563401519142) (lf 29140413874196) (lf 29140413874196)) (node (lf 5973352481) (lf 1071950177185169450) (lf 5973352481) (lf 5973352481)) (lf 94567328596012)) (node (node (lf 85232590957989897410068490) (lf 8855392024062220468288) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 1130525566756962392) (lf 15235375299) (lf 15235375299)) (lf 15906676941) (lf 918839886428602432)) (node (node (lf 12013838499) (lf 8855473103149164445786) (lf 12013838499) (lf 12013838499)) (node (lf 927853687049044106) (lf 6494019602851450667020) (lf 927853687049044106) (lf 927853687049044106)) (lf 2023543) (lf 8486322014807327686684)))) (node (node (node (node (lf 548883) (lf 85769021210652) (lf 548883) (lf 548883)) (node (lf 15369281669) (lf 1130493675550572552) (lf 15369281669) (lf 15369281669)) (node (lf 1062970472097415308) (lf 972854492306014220) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 140754200461528)) (node (node (lf 112711552868493) (lf 8412670159695316156468) (lf 112711552868493) (lf 112711552868493)) (node (lf 385063) (lf 1130491477735243802) (lf 385063) (lf 385063)) (node (lf 8120901719) (lf 8191327234213792120864) (lf 8120901719) (lf 8120901719)) (lf 3162407)) (node (node (lf 12147925139) (lf 954868679756480570) (lf 12147925139) (lf 12147925139)) (node (lf 1107986125593821334) (lf 138000521101360) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 55531914428452) (lf 13154189380) (lf 55531914428452) (lf 55531914428452)) (lf 981883684142137396)) (node (node (lf 103914386186381) (lf 8043735291414593568844) (lf 103914386186381) (lf 103914386186381)) (node (lf 5839052867) (lf 8781415865796572561416) (lf 5839052867) (lf 5839052867)) (lf 1080995317645164718) (lf 112157300195339))) (node (node (node (lf 1089541) (lf 1026915279751823404) (lf 1089541) (lf 1089541)) (node (lf 11879637157) (lf 1103512759717183496) (lf 11879637157) (lf 11879637157)) (node (lf 16040714439) (lf 122055723565076) (lf 16040714439) (lf 16040714439)) (lf 9445858999802391134396)) (node (node (lf 1302667) (lf 9150666023434607001652) (lf 1302667) (lf 1302667)) (node (lf 11216124835161333678096) (lf 1130496975696117792) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 120410684874907) (lf 107763280150566) (lf 120410684874907) (lf 120410684874907)) (lf 3162443)) (node (node (lf 1237015) (lf 1026937269984591930) (lf 1237015) (lf 1237015)) (node (lf 4362526767) (lf 16846274670) (lf 4362526767) (lf 4362526767)) (node (lf 135805726941351) (lf 14496366680) (lf 135805726941351) (lf 135805726941351)) (lf 100064618528822)) (node (node (lf 6375596055) (lf 1117009263874195540) (lf 6375596055) (lf 6375596055)) (node (lf 5436399625) (lf 74773770665992) (lf 5436399625) (lf 5436399625)) (lf 140753663541424) (lf 1026940571136852058))) (node (node (node (lf 13221601413) (lf 8855392013067104190508) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 137998105182220) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839151171) (lf 972859988790345750) (lf 5839151171) (lf 5839151171)) (lf 3318163)) (node (node (lf 5435957257) (lf 8486367065097252634678) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 134701180911652) (lf 1466419) (lf 1466419)) (node (lf 6376054815) (lf 7453277332776530870314) (lf 6376054815) (lf 6376054815)) (lf 864776899690758172)) (node (node (lf 14563942549) (lf 131948912394298) (lf 14563942549) (lf 14563942549)) (node (lf 1153027620096835744) (lf 138002265931850) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 8121032805) (lf 972886378143219782) (lf 8121032805) (lf 8121032805)) (lf 126450682773515)) (node (node (lf 12953329821) (lf 1080983764853276758) (lf 12953329821) (lf 12953329821)) (node (lf 58829979623499) (lf 7453178237092054122508) (lf 58829979623499) (lf 58829979623499)) (lf 2023603) (lf 1117019159478976523))) (node (node (node (lf 1138699) (lf 8855256909476329340980) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 1103500665894404116) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307415701) (lf 122056126218266) (lf 119311307415701) (lf 119311307415701)) (lf 3162391)) (node (node (lf 5570256915) (lf 1026920777310191670) (lf 5570256915) (lf 5570256915)) (node (lf 3557064724) (lf 1130500274902138922) (lf 3557064724) (lf 3557064724)) (node (lf 5906235424) (lf 111062486171696) (lf 5906235424) (lf 5906235424)) (lf 918828891312324652)) (node (node (lf 711654513434574986) (lf 1035933474257289280) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 6778626117) (lf 1130534363252768862) (lf 6778626117) (lf 6778626117)) (lf 1957999) (lf 981890277923356683)) (node (node (lf 12013887651) (lf 1035953265735155812) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 7969759128750899150860) (lf 1679437) (lf 1679437)) (lf 974951) (lf 918820090991296540)))) (node (node (node (node (lf 1204357) (lf 8855419025868775440412) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 1130500272620437512) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 6272586620770541846548) (lf 6376005711) (lf 6376005711)) (lf 2056413)) (node (node (lf 7526974222789667537028) (lf 1026919677798563892) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 1130500273828397082) (lf 11879702695) (lf 11879702695)) (node (lf 991321) (lf 8781415881189735350308) (lf 991321) (lf 991321)) (lf 3309863)) (node (node (lf 117110136283283) (lf 1035933474257109050) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840795) (lf 1130534360165761072) (lf 3959840795) (lf 3959840795)) (node (lf 1099008066820260004) (lf 122059079008326) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 98965375500340)) (node (node (lf 8117414157133615939732) (lf 1026932871938097228) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127007486173379) (lf 118756383326216) (lf 127007486173379) (lf 127007486173379)) (lf 62129856913457) (lf 116557561380948))) (node (node (node (lf 4630585349) (lf 7822284272944942678060) (lf 4630585349) (lf 4630585349)) (node (lf 96768164659336) (lf 1130488178260787212) (lf 96768164659336) (lf 96768164659336)) (node (lf 663629) (lf 84672461881366) (lf 663629) (lf 663629)) (lf 7919747166)) (node (node (lf 1433735) (lf 100061329965110) (lf 1433735) (lf 1433735)) (node (lf 16174686383) (lf 1130514567882424352) (lf 16174686383) (lf 16174686383)) (node (lf 9224362949183415074970) (lf 118758396592166) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3342667)) (node (node (lf 84023517546408279781031942) (lf 125351037157434) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 483383) (lf 1103500669115629636) (lf 483383) (lf 483383)) (node (lf 1108016365720846502) (lf 15972810856) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1035927979182309430)) (node (node (lf 14966595743) (lf 8855419056655101018196) (lf 14966595743) (lf 14966595743)) (node (lf 5973352517) (lf 81373255860236) (lf 5973352517) (lf 5973352517)) (lf 974899) (lf 1080983766665396314))) (node (node (node (lf 73735) (lf 1080958476085805100) (lf 73735) (lf 73735)) (node (lf 94569476931722) (lf 137998105378828) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916691) (lf 7453205266386399789082) (lf 14295916691) (lf 14295916691)) (lf 3178765)) (node (node (lf 9731940489) (lf 918834385313693750) (lf 9731940489) (lf 9731940489)) (node (lf 3557187603) (lf 1130496976098770982) (lf 3557187603) (lf 3557187603)) (node (lf 14967062734) (lf 11409162282) (lf 14967062734) (lf 14967062734)) (lf 1026906486276390940)) (node (node (lf 118757994446996) (lf 918839882871832640) (lf 118757994446996) (lf 118757994446996)) (node (lf 13356277955) (lf 1130534361910591562) (lf 13356277955) (lf 13356277955)) (node (lf 58830516477995) (lf 999910174930747466) (lf 58830516477995) (lf 58830516477995)) (lf 7114014731)) (node (node (lf 1335331) (lf 1117018059967332438) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 87970325725196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1859795) (lf 1117024658312331376))) (node (node (node (lf 614411) (lf 1116991671687921716) (lf 614411) (lf 614411)) (node (lf 8707709976289488486564) (lf 1130491477466808342) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9002984002601856041108) (lf 999883785980477466) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293463)) (node (node (lf 14161191059) (lf 8486484158687564480566) (lf 14161191059) (lf 14161191059)) (node (lf 1098977826827436180) (lf 1130512369530224682) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7181492323) (lf 11812012080) (lf 7181492323) (lf 7181492323)) (lf 1026915282369413164)) (node (node (lf 1286173) (lf 8486484164185122619456) (lf 1286173) (lf 1286173)) (node (lf 125907840311491) (lf 82472499068936) (lf 125907840311491) (lf 125907840311491)) (lf 62129856929839) (lf 1035933474257109003)) (node (node (lf 55528357404707) (lf 1117018059967381604) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535388872717) (lf 111060070252556) (lf 44535388872717) (lf 44535388872717)) (lf 16712130791) (lf 864776896133988380)))) (node (node (node (node (lf 1335431) (lf 9150666010240467468316) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109417990) (lf 1103490769484300296) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449731147) (lf 6272613642368306118676) (lf 7449731147) (lf 7449731147)) (lf 2105565)) (node (node (lf 253963) (lf 8412697181293080428596) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 1130514567479771162) (lf 16040452263) (lf 16040452263)) (node (lf 52232909905995) (lf 11006705700) (lf 52232909905995) (lf 52232909905995)) (lf 3309867)) (node (node (lf 12147925125) (lf 954875276826345530) (lf 12147925125) (lf 12147925125)) (node (lf 12953559213) (lf 16845979722) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 118760812511306) (lf 1892455) (lf 1892455)) (lf 1116991671687872523)) (node (node (lf 1302559) (lf 9150566957436944203852) (lf 1302559) (lf 1302559)) (node (lf 126457663250566) (lf 882780299124572168) (lf 126457663250566) (lf 126457663250566)) (lf 62129789796400) (lf 116557561544788))) (node (node (node (lf 4630683653) (lf 9150449846254446313516) (lf 4630683653) (lf 4630683653)) (node (lf 11812520072) (lf 1130496974353940492) (lf 11812520072) (lf 11812520072)) (node (lf 925777) (lf 6494019608349008805910) (lf 925777) (lf 925777)) (lf 141303889133760)) (node (node (lf 1695919) (lf 100062672142390) (lf 1695919) (lf 1695919)) (node (lf 16174686381) (lf 137999447556128) (lf 16174686381) (lf 16174686381)) (node (lf 14832853149) (lf 7453376409769309945894) (lf 14832853149) (lf 14832853149)) (lf 3187075)) (node (node (lf 819742003734659206) (lf 1035947767908483130) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581121) (lf 1130514570432561222) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 972885277557784644) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 105557411708939)) (node (node (lf 999887088878043286) (lf 1035944469642133588) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 5973254153) (lf 6272568601973985820684) (lf 5973254153) (lf 5973254153)) (lf 64877763379250) (lf 1080989262411497483))) (node (node (node (lf 1122439) (lf 8486529189186280128556) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 1130491477332590612) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 8191102050933888303130) (lf 46734814781461) (lf 46734814781461)) (lf 3293453)) (node (node (lf 11879456905) (lf 8855355989767643299894) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 1103490771497566246) (lf 12282388643) (lf 12282388643)) (node (lf 14966964382) (lf 7453376411968333201450) (lf 14966964382) (lf 14966964382)) (lf 1080949681804935196)) (node (node (lf 50031738740763) (lf 954868679890862144) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624729795) (lf 16845176912) (lf 13624729795) (lf 13624729795)) (node (lf 58830449360938) (lf 1071975465952673872) (lf 58830449360938) (lf 58830449360938)) (lf 136347495383047)) (node (node (lf 3422904355) (lf 1117024657037197398) (lf 3422904355) (lf 3422904355)) (node (lf 120410416455883) (lf 7305658327697637818380) (lf 120410416455883) (lf 120410416455883)) (lf 2040053) (lf 7084369465202851627036))) (node (node (node (lf 1663115) (lf 8855301945472603127860) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488437388) (lf 1130500273559961622) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232641372183) (lf 7453250305681208459296) (lf 52232641372183) (lf 52232641372183)) (lf 3277083)) (node (node (lf 12013756563) (lf 8486529194683838267446) (lf 12013756563) (lf 12013756563)) (node (lf 3691405351) (lf 1130525563669954602) (lf 3691405351) (lf 3691405351)) (node (lf 15504007363) (lf 8191327243009885143088) (lf 15504007363) (lf 15504007363)) (lf 1116987274916986924)) (node (node (lf 18143888187405) (lf 8855464081656258527296) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311429) (lf 8191047997842755108872) (lf 125907840311429) (lf 125907840311429)) (lf 61030076833871) (lf 105562445267008)) (node (node (lf 10773348923200854310916) (lf 1117024657037197418) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713566560397) (lf 9396092940) (lf 112713566560397) (lf 112713566560397)) (lf 2039929) (lf 9150449837458353291292))))))
set_option maxRecDepth 524288 in
private def p25120 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd0473883370e7d39c66e981b314ee0d040dd8a891d3a067c05d80a30cc21afc35082af0b2639c2750cdd31d4228d401881bb15123a7414781b314ee032c0cf805701763a7c6e546418c821982750cdd303762a2474e828f036629dc065819f00ae02ec74f80a30cc21afc3288e611c72296a74fc07500e229f47468a349d3b184420e8421150a363c5414e9b82ee05ca74cc41d01453a5e1818a7e9d2b03ac0d3807506320c0c0b08e7f1bfa19f2325c0130146192c321469f8d721a7a749c2990b193a4614c85909d1f3a3c554426b83ca09aa747c31916093a3603c826d04a93a2e71480a29d131b0433180a28d670c6405186b302c13a1e14c85a69cc7032c0618aad1cc628f2742c0e901ce2a4c6e98a7a9d070c645774e8180fa0a6a135c07d04d6095a3aac5d10b921d5273fc0eb026139f618c8248894f113426484a69cf701d41244e79852a096273bc0570196068c0e281311bfa1a2273ac69f0d72197a14dc1eb05360962739c6b90c9939c66e980bd037616345448e6f8c6a2a32732c2d305d5234630986151cb520f619f88d11cc920c6418832d107939b646889189cd7016c6ea821b1c2a2a52734c22b0615234619b832d11a11d5629b853b085e16322e1ce690b862a642ea85c91ba60c3445f8755066224623aac7550eb218444a086190c2e184c30a8349056a0b1c16281b3129e37c406084cb164e10a42058b23087624a2734c5c31532374c30c85d50b92184c1a3830d1ccf2464732c331117d23e615785930b0d239e03d825704aa009c05d8dbc8b872a6419b832d1ba601ec30c86170b8618442ea85c90c26174c18688f911a20d240e081b302ea03cc26584a709d6111c242847511cd398e0d98df09ba706e46e94e6180f61844079818d02e5397e210841d082e38f454f419181b2064272eca950aaa2a7a6bccd791411396e2d8858c9cb317442e48e578a76164272ac43109b9394e210841d1c85394606b8e249b8702a40578dc2946739447298a3302f228da729c17f02f62972728ca5f151e05f451c4ac585a60ba234cc6bf0d3128ee5628a3b147d393e3088af91b1e2bda726c1dd0a560882725c6bd0d2539260988a7c9c8f03340638a02958b098c12f8ac48ca71af43294e4580b638e2721cae31b1e2b82720c059014637e409b4e378c2211fc71b4e3f81aa028a71ec6111b1e2d0a71dc0d1019a282a4c1c9830af2262251dc25d147524264848579120938e601980689c6f13745734e3595c614ac59f4e338d8219626e7cdcf055538c6570852115d138be2958523169138b65a18e2b16b536266c486929c5710b47044e298cc21afc32b4e27818e098c1554e2580f2010c04a4e238ae62522710c6190c2e051c70fc143032d387620f8423167d386e33280a29c33016c02e8ae09c2f087470ac1d704b1384e0ee821c8c9f193c34a439586aa11fc1ca4e11804e0962707cdf115613836308841f0846382e5868d8f1615374e03d8dd29c1318442704e0789ba2d6a702cd8f1689380e07586a49c0301a40008130855b0ab405142a9810e0aa4351c6590d821a8a6ffcdf901451a9635280a29bfb1af43394989931215f44c24dfb8c2a184c2d44df98ce6362635e86648d4b199c327cd8902610ab633482ad0c9e1a926fbc07300ea2a526facdf51591064603c81911b8537d612e8af09be7016401a80cb1b9701a40518dcb0ca119fe35d867e9be306246f14def80d200cc5394ded84fe37ae0f282589bd3184426b4de788521382359c67b0c971b04331464582c619ec33f86450c96198c35980a3000e0f526f2c1c50146372c3424de38c2205c603d81709b8b37140bd807914b11906320865100d1378610d8ddf8cea1aec34a466f826201a433786bf0ca1361603f8d849bbb19dc0ee821b0c9e1a5a6edc4f50ab1376634b80a30c9e19a26e9c6111ba5375e03d8dd29bab077410d4dd381f205d26e8c2a91b9f028c6e6c6a11b971afc3304dc98c22035415486a10c8219840518413082a36fa6e3c4dd16dd37160bb817902f629cc52c8dc3809602526e0c611084210746dfcb4d1b1e2d5a5d3c20d174d36f63088dbb80f605d26dcc42d09c1180e2f486029b6f17442e485369b6b0b1c2d84db3892e15443004db1887e13a2173c10503ea0b9a046c08d081d36a62f28da89b5f123c3024dad888a11926d5c5f5072612026d4c2d905e9369e2ef86390c1518362ef860c9b4b079c0164da3817e137a6cfc1cd1b3d36860e08d9f823a065a6cec63b0c11366e07f85dc8c13177c30442cb9b36177215cc2cb057203026cdc0270052140a6ccc29b04a5365e260856706f610126cac4891b2711142314d91885a360a6bdc35f1af5363e03f842706be0fb25d3c5e5063a0bca5d2cba5175a0eb45d34ba597522ebc1d88ba49b1b1a3c35f86a089b310b40de84d897530f0c1d58ba89b1701941cc4d898d7619d20f4c0b3017200b20f3c1e703d217726c3c065084e0e626c2c42907d9360e0db84d88c1f18ec3074d818bee18326bfc5df0c1d35f607082cc9af701fc21383e49af328942508a2a89b71794106851c89af136c05e84d69aef1314193862e9aeb13143174d73879e12926b8c29d04a909460f582509adf0f3c2ae4d6d8bda18122bbc45508ae00b22bac5750aee028a6b5c1eb053608b26b4c4c9089a12926b3c48d12e9) (q (ReplayFast.packedGroup 6 0x96c56a8035067a07fc2a18b708cbf04d45548073033e015c6e080a30cc61b0434d867b017a02a4057861106320774124825b1b8a05942508b571b1e0fb45a6835907522cf22bfc425052204d4308863515ce2a942bf8aff0632197c20f84230d1f38145a9465f8afe2bfc0ee8135154a01cc0cf80bd015e015c30880a30cc61b0434d824f0aaa2d4c6c783ed168a0d641d48b388aff04d45528073033e02f405d80b5015e015c30882590056075c1f68b53083e0cf428f852b07362d1217fc2ff0b7d15d62aa8940884b04dc0da8ebc867b376410e4137826e2a02148c137037a29ec2ba813514ea01cc14781b714ee032c2ea85c90626067c05e80bb00ae18442e88291107a3a6c19e8a8d0b22147c10e853b150e1a5c6c786b9150a19a420980a2867b15d409a8a7500e60a3c065819f00ae0cf434b86b90cd2028c1e88419084638f4542433d851e08742918a8a852304dc0de8a7b0aea04d453a8073051e06dc53b80cb0baa1724189819f017a02ec02b8611067a087428f82910b2229fc546852b1506363c542841f0146198433186bf0d82195c34d842514fa0c642aa824e852315d409a8a7500e629dc065819f00ae186430982a3069639b46c68a8d0afe0a422bac0bb015e075c0ee825914f90cf602b8137037a04d453a8a7b036e29dc065833d00e60a3c2ea85c90626067c05e80bb0c32184c34b868f0d721afc33486a10cbe3a5c1a582af1cda164c2ba858d1519197e0de8137036e29dc065813514ea01cc53d828f033e015c34b86b90cd2028c34986bd0d3a197c05e80bb0c2217442e4842514fa077418c824f0b022a342c8853b150e363c2098a84884b04d40de8a7500e606dc53b80cb017602bc12a8e8d04b6109451a433d80e60a3c0cf80bd017602bc3088e150d2e1a4c35c86bd0cd21a9c051833d063229f412c802b07da2a142098a86826f17542e4812f1bfe2b741898ec50d2a2c9c0758303051e02f405d80af00ae3ad418c8137043e086c28f81d70b22096431a8b04826f067c34b86b90cee133409b4ec98c22107c2118ea28d2b1a547624ec784b60952762c13515420f1c5534eb58c22260e75a88b885230a4402b80cd0146198433286bf0d7a1a8434982af043a164c2b8851f1305363614180bd017616442c6851f0b2608746c682ae9cff0964557469586060a3c0cf8057036e1a5473f4ebf83ba0c6412d82488d2b19d435d86951d553ae655281b7151d3ad626a88b69d4f0cc445b4e9b86623a9a465c61111960cdc4894e8589aa244273bcae709ca2b92530c05714c139be18c833c9bff04d40e08dfe9cc70d5c1cc4dff825e37a40df4a61806a01a2212c03102f6021a197cb0504d62b5209ac19f017a02ec05786110baa17246e981bb03663a6c737832f084a0c4c7318ae7155a3ac475a8ad711ce096412d8027005605cc1f6817715c601dc53083411d4e2b6409a8e8d0d7628f432e808694c33ac473181c51cee1a2c74286bb14c219747308087147910960d980bd01763a0475c8eb3084a37fa759c0751d6537fe75c81b31bfe3a04759caaf09ca2bea6ffcebf065e39bc0cf80571d660004098828b1bfd3b0e02b8dca9d67067c02b8ebf1d65190602b86409d8328e47308a5e9d7f06cc75ec0cb1d77033c55c4eb983762c9a197c1bb065e2c9a75bc0bd0176106c20f8b4516de37ce29885908d0f15545a9432f9d3606cc0cf80bd017602bc02b86111be6398c5568e531d623ad456b88e704b2096c013802b02e60fb40bb8ae300ee0cbc3608659010e28f47468ad906820a146e8432f8cc61a1c051832f03893ad674d8eb11ca6398c0cf805700ea3ace1458dca9d6300c40198a3d1cc22982729c6111ca537ce05e80bb1be61096212841708423704757c5910a622d0a756c293160937ce6f986ad0d7a199474081b3033e2bc403a805705162acc06580a29d43184c74fc6150b6137ce3088df3163e363c595cb2b076a2c7274ec3b5160537ce740815b0b8637cc2aa8af09be70bf473780571be63a7428f8395165e14c458e4e9d817a02ec05a822d0b22078c56a4df380ee3a0473781b3033e02f405d8e9d0b2201dc74080570a3e0e542988ab51be62bda74ecac1160a37ce1458df29cdf374c0dd8a891d3629ec73780bd017616442988a83076a2a2a74dc1b30376374c0cf80bb00ae3a8474d8a771512032c1478e9d1d5a3a7c05186650d7a1a4c70ac0bb015e375410d8e1514f93ab66e98e9b051e06cc53b80cb1d4217542e482170626015c30c8613069629fc1a087271ce13a6e0d980671d363ab40658e3b15613ab6750819f051e19ba755c0bb015e375410d8e15155d19be02b86550d721a5c10d800d000619ba74dcea10376067c05d80af00ae0a3c7558e9b0caa1ae434b8dd50436380670a8afe8cab015c32a86771c013aae1478ea10366067c05d80570196030c51c8e611d1a297c55780e70c9e375274dc28f1d42067c05e80bb00ae3a6c35d86670d2a086c10f800b0a3e028c2c88ea9884a370274dc4cb1d3536266c4821e9d371a2c33a8ea11ba617542e48217062606cc05e80bb0c223a9c31a88cb1d360b1c2c68ac09d4f1844752c32d11713a8e55b8d8f156904d633a819f00ae132409a4e9b833e02bc02b8611026207140728e9a9d430c0c0d98dd300ae18643098a7701960a3c750834b1d2e) (ReplayFast.packedGroup 6 0x10441d78e3d00e6015c30881a91666109405186630d821ac475f8d8f1e3e3c8c79283db87b63b3a792c63516a62bfc1ea852907e6294a791c3af00ae38f4599841100e606a421280a31d7e3c8433286bd0d2602e41a88011073a147c10e4f1f8cc61b0434d867b035201cc6df8eef060a3c7a790cae70c6a2bb278fc6630d821ac433d81a9082202b40598e3d00e636fc77783d506320fbc1f883f302ca2cf452c8177009e025a75fcb450c6a2d32599c1a9082202fc0598073085610bc59f8ae1051e028c33086630d7e1b0432b867b0d361ac459983d5000a0c1457b852904aa292412d808a96670a3c05680b300e60fbc1f883f316662924294804f15ee3afc04c4f1d95ae14a451e4f1b9d7a2bb278ccb6f09ca2b0278bcae709ca2ab278ac30b027d3c4e0518df902653c4606d8f049e1f1844786c07f07d93c2e4a58579129d252e711894a925316646e749278c2e185404083f3081624a42be89269e13155445f4f07885a2d0a782c063052e030276bcb4f16c6155476b4a4f949e14a457d4f03960a14a452c4e578ba2172472b41df8d36077a76bc38d0ba2172476b8ae49be70a7c6f94f018682246277fc5d10b920a642c88e2b0a753bf677c84e09df7015c09b4ee3835201cc771439980ae0e6277cc42d08622d320efc319051601cc0ef4ef78c6216fa545ce3515153bd614f8e5a9caf0a6472b4e3d9bd238f2779c43116c53bc609a8e089d3b04d43088e9d1b722bda777c6610d7e1944530832e8cdf0c0c3374eed9dda2cfc2098b429ddb106c20a8b4e9dd70a141478ad89dd3184c30a829d1cb5385e02b8ae115ee01f414e8e169dcf184409a8e549dcb184472a4ee381d60c0c7204ee183ba3b7e295833c9dbb184c30a85990b5a15f44a74edb8a42252276ccae716de17442e48b451daf14fc746c52b129114a614a8e8c85ff0bfc2cb8b6c8a4f154c2df42ff80fa0a4c05186650d7a1a4c6e7825b04ae075c19e821b0a52149c17f4ed38b362dc2768c35901b6103a75ec52516e138f62658b269c0b03340618a409657139455b41ff84be07fa1ccc591026f147c19e4135826a0e640678aa10732033c09b80bd0176184459581b71c0a38f475e8eaf1da23b4c5a98b6f063215d2769c635017602f409b8399019e38147578b629d7b0e6406780bd1c0a38f459581b7026e02ec7578ec51d9e2cac2508399019e06dc5ad4ebb96de11fc5464eb596c618d45ad4ea39d9e2d5a702c399019e2d261da8b5e96573af41ccc137026a02f405d86111b820e6454e8d8f1be638121cccdc1026a04dc7408df7033e02f405d805716920e640da81b71d763ad405186630d8219ec34d86b11da637cc3088ed31b1e387476a8ea316553b567518a8c9da72a0c57b8ea381d60c640b34b2b950a0c141ed43999bd204dc74083991d4637321cccea3026e370475a8b2f16563b443088d8f026a04dc7408df7033e015c05186630d821ac45a4839907b62c7a1ccc0bd016a0d441cc4ed1826e3b367408af08d0f18d43434dc39582371418c825b02ce00341244b499b8204d409b8e811bee067c05e80bb00ae18446e181b71d7639fc75a80a30cc61b0434d8b49163a363c7628ecd1d9f18d45a94ecd8632077e2aa81de9d972a242508a849d8b2dbc2508dbe969304dc05d80bd1b8237cc5a483c716853aee1458e8115ee37cc6e64eb788262d8a756c6bd0c8d370e6f481371b823ad47408e7f026a37dc0cf80570c220c6414580a31b86198c360867b0d363a8c0b0800d049e3ab45a28b6f1b1e1a1a756cdc11d593ad605e80bb0c223ad47548b451d6e078275acdf3168a105c5a14dc382ee04dc7408dc11cfe0a2c18c81351bee067c02b86110146198c360869b1d463ab45a28b6f157a363c0bc817b16a629c452985551b86096c1264ead894218d46dfc6111b7d3a8e6e08137017a02ec6f98b45156a13945a14e7f9c9e128457f4e77817a02a405786170c22185404a809b0036013c1f684049c3b2ce45824e1587520d6454d4e05826e3a0409a8e018b86397455443db8aaa0f6a6ffc63516ad376618b85be9b9b0a2c7564dc1876a0ebc5af41df849e18c425181de860b0a2c18c800f0022059c1e9824e86030c1418085be967318d457f41e19b1e2d4a0efc1e103be16fa34ec47f1c81197e70e8b4d08362d5a148c661014507fe1a08319105104de09b81b503fe2ab41488e7683ff197c05e80bb03fe164428f8137036a0a4409a80570d3a2a9455e807301962ce46c6c0bd0176164430885d10b9214ec5ad8d8f08262d4a59cc19f0146199435e8693017602bc19e8e131c011a7632f80bd017607fc2c8851f026e06d409a819f015e015c308869d151e032c72f8ad504b200ac0eb83ed067a01dc54f4ad59bee2a54545c1dd06791a7632f80bd017607fc2c8851f026e06d40cf80570c2201cc34e86a71d760cf420e84211d451a9e05d80af03ae077473f469d80e6197c05e80bb03fe164428f819f015e015c30885d10b92032c29d838d1b1e1a740eb800303ba0964727841d1b951a7619e84170d2b10745a7468d9b9a0aba32fc28f017a02ec0ff858d015e0a2c1428ad715b215fe15f825483ff07fc212c293051e2bb20ffc425026e06d41488135033e02ec05780570afe2bb45548ac116de370403980a30cc21afc346865f160a096412a81d703ca))) (q (ReplayFast.packedGroup 6 0x3af619b8e408d5b0a2c1478ad683c3383414c800f026a186430b86110d5a0784527caa1072b01ec6f18175003a03cc52780c083c33834356800f026a186430b8611075e07846f98a9d00f6378c0ba8f0501e6293a0f0c2991c1a1ab42c8851f072a0a2c121800f0b86015c30b86110c2a395c6c781e100f601e45498a9f0816104c1e7874306762b520f0ce0d0d5a395c0328299026a3bfc06080e1078e07845b646ad801e10c471e842f082202cc1ca828b00ea04d402b86110146198433286bf0d7a19443398b5f075e2a8455f8dd302ea1ab45434b5f801e04d402b8611153a05d40798e3914d11ab60728e088d3b0c0c34e43958532003c09a86190c2e18441ca8e8115f62a5403d8de302ea03cc3568f05149f036c070819c8d5b003c54a807b085e0ebc7084395853204d41ca8e570b1a01947938f2515f50e565278299001e02cc2158431085e3af47088e431c7a0a3c03b8411001e015c05186650d7a1ab41d78aa1157e2d7c6e98395150d384600781350c222a747088af69d7b003c09a86111526384456b4e43801e04d43088a9f15f2384670881749c7b06b40d88a891ba62a9270bcaed1d7a2d32527c0c3019e293a007c00f1c1b033c5914e0b8682244a007c00f1645232e74d88ca967b0d04465468f8c221a3a47cce0d162d1ac62088ee8882b015c034430584ae096c6e742af80ae028c33286bd0d26198435f86a11baa3bec19888f8801f003c20a841908260f6c7738dbe826f0c6418188b881db1844705400f801e0ebc71e81350c22390c0768e81026e18d47774137801e03b47408dcd00e6015c71e83af026e184c30a85ad0352028c33186c10d621a6c33d815b0c220c12076c1a9001e109403980570146198435f86a101da04dc30986150b5a38f43088b3d0b32250c19682ae967b003c71e83af026e184c30a85ad01da385c0328e430776398c59e4e4381da003c7788e811b9a06a403980570146198c36086b10d3619ec74081370c26185400785ad075e38f40ad86111e0e10b47214f078c222d3457b85990632250a778c1a9001e03b42128e3d075e003c09b86130c2a16b470b842d017e02cc778825904aa075c12d8f2100e6015c05186650d7a1a4c71e8dd104360bf474d4ef180e6015c05186630d821ac434d867b026e184c30a800f0b5a0ebc71e815b0c22390e2ba8635060b36fc5828e8f060a250c21c83d49c2f17442e48b4d0a7e3c7a076c137001e0ebc5858b1701da3bc478340ed826e10b4783400f875e04dc71e807300ae1844791800f1d023bd41428431085610bc0d48b3f168a03b457b400f835204dc30986150b6201cc02b83af1e460a1405186630d821ac433d8e171c7a18442c38f290632059c4a1800f001a10e477d83d51c853ca61d78f231c2e163414e8f25878e2c0a70bce3d00e6015c05980bf085e06a4570828f0146198433286bf0d7a1a843498e170a3e16242c98dcf055e096c74d825505fa375457b4e1795c2015c7098e169e4704dc03986130c2a2c2c0d4842f1dd237cc5778ad91dd6077477d85b10b0d27962b989e49e3f16647034f19962e3c1e31a8b129deb184c30a8ef49d5f2c4c23f8a7e9c0f18444f4857d13cd25de28f83518b62162209bc135026e0a5c1a8841112ee3c1c7578ea91c0d3c1e4bb84110842381e3088e069dab3c1c76a8f190c6a15d278ccb631dab10bc5a1435186a22c8a55fc43116b503b618c80ec86a32afc09b83af06a23b547408e3d026a1844777c4e10aeb18445a28aff16de363c18c857516a53b566f98ef116890d461d78ed5157e04dc14b8e8100c638f409a86111be62bdc2728319156a1d2c1a84ed5957e04dc14b8e8100c638f40ad81350c223afc07080c10e9618d47474ebf898e18d478c4e9d87e61e225aac61116a9382623f81329b1313945574abf835204dc7408abf1b9a01cc02b80a3075e38f430886130c2a3c7c31a8d89063225042b985a71285362657f842d15ed2afe09b8e811c7a01cc02b8611086210ac21781a9075e2bdc5a28b3f06320a2c076c9410146155c31986630d8219ec076816692ef104420a8e0907b51a56163858c884736240514399851237520f0c4e5157d04de09b81350c220e6420884e10c221a547548b6f0846107c0f08ebe8d2b10443088e571b1e1a545ad4399873204dc7788e3d0c2217442e480b3017e10b421884291de63c1c5728b4f0a7e14ac4f2893f0aaa0cb42b98e9d12ee279c5a4c2c104a90e660d48073026e2d2475a81351cae0a642c680651e4e2b9457d828f03ba0e625a4c13716923ad2077c1670aae18cc076c0ef01da16fa5a4c137085e2d245a14b5f8a4a2d7a5b5c07d052a0302599c07f07d1295e18c874a826f37a41d7813707b7184420b84130d1d04de59983af14ae109475f81371e410d4607080c0826f18446c780730352015c05186630d821ac471e83c5026e3bbc1ed81a900e638f433186c10cf63c6476a814916d504de03280730352015c1a88011026e0e6a777c6630d821ac471e80731e4a3bba52bce3d026a184472b82990b1a16440328d8f0a3e3c9c7918a5715ce2b5c18c8b55899a24d252bc1a91c7a01cc09a80570c220a3c05186630d821ac41e38b5516060f541f9831914ae1d2c06d80c09e473c8c1e38ae89e4f01f412a82c301813c8e00881a900e6015c147833c9667) (q (ReplayFast.packedGroup 6 0x373402b8077006e028c208841d083e371a01bc00f0b863a0402b86610d7e194401b85551c72298a01bc6610d7e194402b8dee805f0abc0f08035001e04d43088425005e374c01b81ad1c7a36e45414037806a07841578425005e296c6e98e0d03c2109401a82af005e374c2ea85c9062600dc034841f1d6d01a647380770c2201ec09a817501ca296c6e980570146198433286bf0d7a19443398e4301e209bc758806884df01dc02b80a30cca1af434986610d7e1a8432b825b001e170c1558dd10ae23a6c19e821f079e000c0ec8303011629e41378a3481e3015c53f8b5f15b100de308807b026a05d40728dd30cea3772017c00f026a2aa47088a97153e2a745498077083e00bc7158e3c805f033403e800f0b86015c05186610cca1afc35e86510d2600bc53a83030846086c2b881d7060900be066800f005e03c47228a5c805f019403e800f00ae29840348a91005e00dc0f2802d06ae2a6a157c1e1006a003c2e182af1d0238446e98a5b1dce37346f483e88d0f0d040e243e99c22184403d813502ea03946e9838d0cbe003c2e1805707d201dc05186650d7a19cc32a86870aaa3aec099468780ae382457f46559d7a2a321f4c05715f22a145a9807508fe3c4a1cacb0d15de155458b42af801e0abc71e8aa7075e3922157c03503c210941f4861100f604d40ba80e5004e374c52d82af09c20784212803507d201ec6e98a5b0c2204d40ba802701ca0abc1c6865f00ae293c05186650d7a19cc53481e1006a10941f48dd3149e184403d813502ea039452d838d0cbe0e5432a88e704b61a1a527c5c9071a174429f807716ae2a145a98e3508fe1ea2343c38d0b92174429f80571c9e37446e7852b1c460ca42114655961a3a5c53f8eaf00ee39021cac3e900f6374c52d8611026a05d401380e5055e0e3432f80570d0e3874527807515150abe05f82591c51078601a81e11dea078455381e1026a1844270803503c20abc52d88d1053a3bac02b839515ae3ac457380751ca6372a1cac03503c20e54157807b1ba604d452d861102ea0074468829d00523bac707866f074238140ee807500ae147c77d8e13083a1a5c54486b906061952337c66f1505383e3378a7c855f3bac00781350c222a7c54984e1001e3ba454a81dd00ee2a5c0668e3d154a397c157449f893e16fa1cac1e1006a3bd40f083e91ba62a9c01a8a5b1dd60e5414e86871c1b2b8c702c66f15092a9e00781350c22138471e4a5b826a032c0668e0f1c091a1e1aa841b00ee3bac308807b026a05d40728dd300ae028c33086630cca1afc36086bd0ca2190c33986930d0e296c534ca7b1c6e04ca52dc61100f604d40ba80f301ca374c02b81dd002600cc52d83031ba91a1e308807b026a05d40798a631c8a2b5a1f4c00f076a2a9a1cac38d1cb1078601a800f026a015c30880b3017e1044218842f1c1a38f40f08175004e03cc12c82b91b822cfc53480770066372a15cc28b050a2bba0f0c00f153100d60f081350c2e184430a803505723a0414b83951c2201fc1f483ed1da23c1215cc035001e04d430882b90d0e01fc6c783ed153a00a40ba4687857207842128035026a1844343839509c239726eec057151a2c1457681ad060637747214e5d852a003c71e8a4f0d1e19d6308807b026a05d40728dd3001e170c02b8077083e155456b8a7d060604c433a86bb0cce028c06580c3155e37c451f4a4f801e38f4308807b026a05d40728dd300ae2c145b78e4300ea3aa433a86bb0cce293c0514687801e04d454e8e1100ca01f414a8255057a030215cc035026a184427081e1006a003c09a86110d0e01fc1f680291b7a0ae2343c1e1071a109401a800f0b8604d432f83db072a0a5470e80750d0e393e308807b026a05d40728dd3001e38f45468ebb15da0c0c7208a4f8196030c52743958c32185c30883949c23003c7004035806a3844724c0bf0166003c2e181350c223bcc2148aa1169e05d42aa802704b22bea708c1e11d6a00d60f083af1c2200d4740800f0b86387472485550d1f18d43474e49878e2dc201ac00f075e384471e81e1084a00d2708c0bf0166003c2e181351df238ac2148e110aaa2cfa01ac0cf082202fc059813500ae184401a8dd302ea009c07282591c520f2c6c78e4f15c22a0c03a83030d4938a6208800f0b86015c71480750146199435e86731c8615545718b5f1509390e02b8a8d16be2bb2714c411017e02cc02b8e4315ae29f403b8303014637e47244035819e104405f80b3001e170c02b8611153a2aa46c78e5d153e09ac294825500ee2a4451b825b014600d41f98e2901153b9e0d68a8d150a3af62aa8a7c96bf0c0c0984a4f958237c452c49cd899a273249acb050a562b5a1edc00f05732aa431a8aa483c30a6400781350c32185c3088935149e24d40f0800f026a3a7475e8b5f1cae0ae471583da96bf0a645af858c85730a6449a858d0b22147c0f08e0d001e04d402b85d50b92395c0328e2b1e4e0ae471e88cb0626374c549828f15a93af614c858d071a2d7c72b4e9d8c2e184430a807b00f201fc51b840b1d3a2a7a5afc13505923c1249ac1e11c1a003c09a86110166104421584311c7a2d7c1d78aa1157e2d3c6e9817500ee2a1c072847f126a0ce475e4b5f801e10c471e842f082202cc706829900ae384403a828b0146198435f865116bd) (ReplayFast.packedGroup 6 0xd403e829504b2009c00f85d51e2903b63ee832d0fbd00de01a807d052a096429486170baa172430a840b01da10c42178037154a2a7454f8a93154228dc24f83f3062629d4181847f11ad00de01a80ed085e00da076c07d052a096400f8f270b1900de03980ed006a01f414a82590a5200dc776849f0d3a2b8c5428b3f169e292c5a9828f060603ac3a1c47f0192390234ec0370b9217541898e1900e614a403e829504b2075c12a825b04d618c4075869d09421a8615d88ca8d3b2d6c5a28ad114a619be1aa803b07e6032404580130c673ab432d46318c2a185c20586111d962a1c51a83f312460cdc46c449f804e007c2ea85c91e290f6e0078a111452283c501828f00760fcc06483159d16022a01ac03501da06a470040ed835238f47158036806b00d40768e01062a0f6c308849f16ae18d46dc8b52893f0c641c685d50b920c4c308849f0c6218cc4a086550aaa0c0c5764633871a127c30884e10a4d18c61c6842d0aeb149c2ba8635165d149e2508ecb06062b9a24fc3190c2222e445f84a10aaa3bf45b743db8b9203b42e8853f062a38042ea803506260c641ed8ae3150a2d5c71a830311790f6e18a80ed1c0217542e4803506260c641ed85c90ba214fc56e847d86062a0c54686551d190f6e2e485d10a7e22fc45e85551c2d0c560768e010baa172401a83130c222be456b8a7d160a0c0c1828db916710c1658286110ba2172457b853f126a22f447b890501e30c5c25186310a4d03b62ea85c9006a0c4c00786170c2a0a6407685c3153e28245498a9514ea2a8402f80df06060c1421780c100f203c474e4305952629d418185c30aae184401b8a9d154a11fc45b88ed026f18cc18a849e81db00d4076830500ca10bc71582990baa172418986170c2a04dc06f80c100f2102c30883190e4a1d2c3ac87431d960f3c1818ae2860b17542e483130d5a37dc01b8137006e395c18c83050cde3b2c1ed8ae3167e2d4c181847f116d0f6e76584a115ce2d1418188b708fa054c5b34305882238643378ecb07b603ac5718b3f16a60c1434e466f8c2222e45aa8ae706062a221edc41109423b2c5738abd157e03ac18180d30d4904de2ea85c90626003c3088a11140e35e409b40ed853217542e48313001e185c3088615142a2be456b8a7d00be037c18180ed085e030403c87390e6603c620583cf0e5503b653e8611006e2bdc57f847f094223b201acaf1006a3804076814715e200d470083db0cde03b43568e2b071a38046fb86a10d1e0c6471580df00c2184420f85550ea625043ac84a103be030455e86c10cc6028c06280f114a51a8618c8e2b071a037c030861115823b143a580c11c4203c43f8817b14b119063208b6e8cdf03b42e485d10a7e037c03083190cde2b8c59f8b570a56252c3a88675856e0302337c61109c203be18c80ef0aaa18d476c40ef8b92174429f8b4d16de128407746419d7e2d8a1edc03515e203b40a383da87db155478543db95e200d420886ad1bee0f6c7158e1907da2b8c59f83051dc22d5a1f6c0351bee2bc407683db1c56131c3568e19082202b430883190c820fb44a085551582034c05186630d8219ec34d8dc302c9190676b8e2c87db0c642e485d10a7e386420883ed0aaa077c4a486c10cc6028c0698aad0a562ad21f6c411015a2bb456081dd01a6028c33186c10cf61a6c124825b1b8a0584074814314e50f6e219838d1d46104435683db15ce2dbc55e8b5b0aea016c0698e8903bd0f6e2508ebf1da903be30883190c6a3c6c49f40ed801e18442e885c91422289451883190aaa25046bc8e2b0a7e3a34510403595e201840078299006a03840768e57018238ac0a38a09001e18446bc8a5681db00d400780ed028e2822076c431006a003c58f80ed028e28aa076c42f1c32104401a8af10d5a37dc07686c10cc6028c0a380ee855f14ec2c440ef801e110451440ed828e1a6c33d84a1001e28440ee831901de093a01ac6ad055e2a8454780d301da395c7158034855f0a6457886ad1bee0abc72b85911c56147c1ed8ae716a62af45ad805b03ba104c1f4c0d306790f6e1ed84a116562d3a1edc31916a90abe57886ad086203b418282af157a034c55f4305969e034c55b42af863209be2508b5481e3037c71082b11c4903b62188df700d203b40788a990862078617e88cb163e04d62508b2681e310442178e190146199435e869301660a640788e6b152503c6208842f1c32028c33286bd0d2610c42ea85c9061637545718ae70942232a076c299058e1d542c4406995f6362457f40378862395a01ac4e5154900be2188ef4801f00d400781350c2200bc0768e810572078407886111b1e01fc1e5800f026a00dc6df8a9d02ea00a41f684290d1d00de308807f026a015c01b806902ea296c01480e507da1044214826f014601d40388aff147e37c4759426f80ae199435e8673075e2a1c7048b5a806f003c6e9803683c310ac77a40ed8c2200bc007813501da03c66f38e3c81db00d47758611005e363c1e5800f1b8203b454e8ae1019a374c3374069801e00de01b8e151e1d00de21483da805f003c2e181e1005e3a047088dd31dce07840178e811c22184403d813502ea03cc01a8a5b1b9a015c01b8a6b15f200cc03a86410146104475484e116a500de0f0802f1d023844308807b026a05d4079803514b6)))) (q (q (ReplayFast.packedGroup 6 0x5ec25087f0832318445778a3f155e2bfc0bd834109421fe2077c00f0c22285450b8a0b1af20c6470540ed8c2203b472a8ad7063209bc57340ed806a03b40778ee5032107262098e3e8323016c77581a903920f6c18c81dd04de2d6c20980dd00e62c4c06a80a30cc61b0433d869b0492096c712819102ee29c4074816087b70fb457f41c98c32185c308861504f6102c0e48319084a0f6c5878b5b04be1284416442594a60fb625086190baa1724309830b068e232a1edc61107e620ac491825f09422c4a0e4c6110baa172451f8aff15f612841f98923066e0c2c46c40ef806a03b4775861101de39540b2c0d700b606a40398069063207741cd86630d8219ec34d824904b638940e4817702ca05840758eca87370cbc5878ab916b6034474c432f8826028c06a80d31561072606b86190c2e387c71240ef8c26186401a834b0c2e184430a840b0332395430c861504f618440348319093e12843f88923122620b404281c3147103b677581a900e6003c5088a29142a285c02d80d508260c640ee80a30cc61b0433d869b0492096c12f825d1406283c03c804d01da064406c8a05012a03a40bb816081db184472a8304806b00d405780bb033e03b454f8a9300ee016c14780ef1c022aa4135852904aa107c5488a3704b600ec0e48315018a18d475c41c987e62a82077ca93051e016c54f8077033e02f405d80af0b222a8428f8413039214a412c8a3703ae03ba0e4ca9f1542104c05d80bd0b22147c549819f065e03240698a37151e071c0e4432f851e016c56a41c9817a02ec318858c81df032419e40ed963e00d405d80af0392096401585c901de03b405e80b50ba214dc1cd41c9806a07242ea85c9065e0c4c077842507b50fa602d8e9487b717442e486130c2a169c29b83db06320fb42e885c90a6e184c30a85a715da2a345b88303117a151c46043db960a2b5c23e8523160507262ea85c9065e0c4c07780ed071a07241218529071a17442e4853707b5072670e83190aea184445f88b90aaa3b120dac6350c8103be01a819f017a02ec05785910b1a147c0778ae300b60a3c0da8a8501d60c0c0e481dd0c9e08820e4c57f15f106d65a781b5037a2adc2728b5281df00d405e80bb0b1a02bc2bf85d50b9203bc1898035017602f42c8851f0b1a03b4039819f0d5a07240db83e908fa0c642938a7b15ca2ab402c80eb0826034c05186630d8219ec0b081770c630afc73b45278a4e0c0c5404527817a02d430b86150c6111f60db8073033e2bec5578ad714fa104c069805b0606108a1f4c6190c2e1854205819907d20c640f0852706062b94556847d1479149e53b8a8708fa28d21f4cafb155e2b5c51f8a7d07e605ec18187e0839317542e480ef062603b41c68035017a02d430b8615037e0fa40e488cb1cfe149c18c863183c2398c20241c9817a02ec2c681c9058239da1f4c6170c2a18c420583e906320784319c30315b90fa63088afb15ae28fc73f83f306062362077c035017a02ec2c680af0afe00d40de81b500e61ab407780690c662b9c0ee83e88c6706d430c861309420d2446543e980b606f40da80bb017a164428f819f1b1a2af41f48b5a893f294c55e8b5b08fb05ec1f987ee860b003c5158a2909ca282a0f0c611117e22e41e788b281df17542e4830a81db172401a80bd1cae174429f80bb015e17540768ae316ae38d418280bd1cae2d5c0de8ece81db00d405e8e57084a17242e8853f0cbe3864039819f017602bc30c86170baa0cbc18980ef036e11f4076824304d614a412a82590332096c0eb81e1093e2b8453d8aad1e3a2b0c1aa80eb02f600ec06280130c66021a24fc303150629dc51a852b018a0cf20f0c1e11c6238bc0f0c611117a23dc0ae87e681db17242e8853f01da07845708ad715d20c642aa8eda88fb17242e8853f0c32185c3088aed151a2d341818b710a4a22f447b8e8f02ba14a40cc87e681df17542e4832f062600d405e8e57017602bc0778e1d0d3a0952197c5c9006a18642ea8613036a06f41858349026b04d4465430586262a1418188bd120a0c64196857315f2233c5a4890683c30c0c23e831914f903b6182803786323c2201aca9900e600dc01a807d052a095412d852904d6090c2ea85c903520cbc1c68e2b03c203b41898db707b61a3c5ab43db8c2618542d38617081618c41ed849f0a4e0c0c7038ae50b2a2ba224fc66f0afa24221edcaed060618445b18f031d8a0fcc46c41e1801e0f6c51240ed806a0cbc71585290c32185c2ea85c90c260c2c0a1814703360d2451981e101d90f6e0078a31083e284402d83da865f00dc21280350a52185c30885d50ba2172430a865f0a7e127c18986a1098e102c1978ae3150a2d5c71a8b4f14960c0c47b890511b603247718755889a35ca197c6150c2e14a4205807d052a095412d82590b92174429f8e1903ae090c197875515ba0c0c5438a35066e249a3aac529048619bc3ee8f1d0eaa2b92337c6110cde23da3eec52b168629243aac3f30afa2372337c905079e236a197c073151a2d8c781832f169a03ac33746a1806e3a8c01a807d052a095401b85c9093e1754189869d8d3a149c350469d8b92174429f86110d3a2bb45708ae715d2128429088f68d3b184434e88f711da38bc75d8b4c8d3b12842518b6f1c5e241445e8553062f0c5c77b449f8b92) (q (ReplayFast.packedGroup 6 0x6ec4148557026e28aa0efc077065e028c58780d1157106f60738130803b003c00e8233143503be01e8012803b00bc6e9807b0c2217542e48313037a06cc0ba80271cf21ab403d8611036605d40138e7901c237c40ad85c31ba6075c0ef801d0c2e185420580ee83bf06cc0e78de2803b184403d817501ca00740ad85c31ba6185c30a82990182102c2088431085e38f40c88af9150a2d3c5258b53167e01d43a141918322232a0ebc633150106f6017815b1ba617542e483130b861864309834903ae14a430b8615081606f20dac1b5119503be58f88cb0caa0f3c077830315ae155457641d78c32184c1a4802f1ba617542e483130d5a2c7c4658dd300d2056c2e186170c2a01dc1e883cf15e22a040d6863301de102c7308add1baa1a5c35c86690cee028c09880e714be034c53641bd91962c7c0dac3cf150218cc0774191879e03be07788c480d3016402d8a7a805f00bc54c403585a616fa017c069006a3a0430c86130c2a06440da8319026a08c413b8b1f037a16c401781d70c2618542d881b70b9217447158535165e2c8c76e894a83af2c541ca8b17161e16544a741bd863218445848b27094220b412e8ac8836b3b3401a4191806a08cc09ac00f143501a63098619037a0d2c01a8e810c2a01a45868ab715f20d0418c891908fa00bc0c88b5680d304d401a81bd0c2618641a58e811bd201a40da831916262af41a081d683bb03440628a40826b00d414f81bd0c2618641a586151dea10c41a8822b026906f66f4803504660c12078c42f1be500d601a8a98806f01f46b840358c2200dc01a81b7098e070459184eb09ba0eac2168b1c81df0cb40f040ed81461664346403581da3a8c07780ed006a077c78c863515ce17442e486130c2a16a429b8b6d0b2e148c4c4832d129503be30980350c320d1a01bc0ed006a3bac0d480730c3217542e48613069603c405780bb006e2b8c5868b57156e016c1a080d11bfe2d4c0de8313150a39b418188b1063216042b98af91d8e0ab201bc0f1017602bc3098619006a0d2c07685d50b92185407781bd062600dc12a81ff155a2b0453b830303ba20f419685a90ae623020ffc25b0baa172418988cb09463bac0d4807303fe0d040688e6d07a209242a9821d14f60c040ee424995da087602d8dd083ff17542e4831315b22c5c74b81dd107a0cb42b98ea11181077646584a303fe39b201bc5d50b920c4c309861906963bac0ee821d155a2abc5608a77060600da10ec8cb094606a4039834101a239b41e8865500b2028c33386bb0d5208742aa855315ae0c0c77188b10be2376210ec1a915da2c141818e6e83bb0e547418e6681df00d407781dd04dd075e3088913123212842aa8b6e81e300d40768eeb035201cc30880f115c62c3455b834101a2075c6ff8b5309c2104410e41d7961a2adc1a08b570c2618641a5861515f20c6448c81918ae616b448d40f18c26186401a834b01da3bac0d480730c2203c40eb81dd03222ab456084e100b63b2403e80bf04aa2ae412d80d5125107fe2a98317116106467758611068207fc2708aed0ba217243098615085a16b4572853f032107fe0688341035201cc30881ff083e138410ec05b00fa02fc12a825b1ba107fe1a081a900e61844270805b00fa02fc779825504b637220eec03501da07740ff83ed15cd07fe3098619069618441a081df03fe25e42b98dfb12f507fe06883ed0946107c02d81a900e60bfa0efc3ed16dd077656086351579075e77581a900e6184456c88f9162e0fb458984e100b62ac403e80bf085a09645878b0b03ae034c76f416580fa186430a8ded04a903c63098619006a0d2c0768eeb035201cc2e885c90c2a0a8410e80ef02ca017c078807901ae030421685ad1c3214fc0ff83190492072433186c10cf61a6c157800d03ba059c0ef8aec855f093c2aa8ac106823b4c48d41ff960a2abc57d8341032316644c440f1806a03b430986190696087430b861504f6066407881ff006a03b430986190696087430b819901e20c6430a827b07b603bc30884e103ba016c18c8eeb035201cc21681910d82198c19782499dae2d0a0c8c31900e61a6c0ef824904be2962078c611160a2abc51f834102f61fe43f680f10ff505960078a31142a282c2aa83191e0103be01a80ed0c2618641a5819101de3bac0b281b515cd08767758611072a2b645778e83162e1d4c4a089190c6a0cc40ef8b130d821a447158e4d161503b601a86190c2a03b403e829d04aa096400f81e504fe087406c82af0c2a00d4076829d0c2602f472d42af818210bc2e885c90c2618542d882ae843b03b414e807d04aa096c01a8eeb035201cc10e8ae3161a2adc02d834101a21ac46e8421d806a03b414e821d017a234210ec6150c3201f414e825504b2079413f81d7003e096c77581a900e6003c358821d0862030406b8527142d087677581a900e6127c29380d7018210bc70c821d1e2e2b9210ec07303523bac1cd86650d7a1a4c309861512ee0872293c00f1422282c71d805b0682374224fcab11626139458740ed81da02f405d849f0b1907fe55681ff1479127e30980351d3d03b60768b1e88fb18444898e8516a5109633380a284df0fb458941918c32185c30a827b0332064418c826f07b6128455e81ff14a50f6e3088913105a0d0412f8a3884df18445588a411626) (ReplayFast.packedGroup 6 0xc94318460f897e184432787cf0bbe19bc3e586390c1e18ba354c4310b1d1a9e32787cf030236743bb46a189521ec234ec6390c5d1a6e2dd850e871715842d843838706006c1c54697809e0ffc349c35907091a4625d845306251a3e229826e8d1b024c207468b841a0bda2d4c63d058e16a2323c5e90c8d1a162eb832f05ea01541ad83848cf70b6417b4679863a087233bc37b055d19be03b80750cdd19ce24584648cdf1f1c336c5730ab9193e32786628cd30b3c175466789fa00b2332c62b0c42169a254c4cb0951198e2f486048cc318f4163834e8cbf11942da86048cb3049c137465589fa13ec016464f891e1ea2326c45305f519262f586048c8f12143024645823a0c4a321c2a704cd190608481828c6708340f046318e9e1c4430cc2d306350fee03b807108760fea0c0c07300e2070c0c0461583820d22307c07700ea15843dd87c70c1713d42af44ab888e12aa2e1c077083e0a422bfc62b0c5a10122bac4bd05fd155e02180968aa706e407c816e8a7f15ac2064529815a02ac2c6452781fe05ba0f3c5dd03ce00b427d82148a3b06b418181308a37130c317451986c60d842ee428b80ea0a2c3594517864a07821ccc30301ce0e6428acddf0261138623983848973172c0ef44b785b2078225ac4c10c5d12ce02a8384896311cc1c444a3885a072224fc35708fb10b46c543f787ee022223dc3571b1511e61ab838488c300ac1c3427988c2042a13ac2790c5609d223bc0870cb6194c20a447586ae0e22239c35d06b61772211c2d105d10c4631c8d7e8553031c01d826305510c2618485cf06210fb603b8644855301c4154433d80b60cf21f5c05b08450f9e03a8e7c87cb125c6b341bd834606f21edc3c51751058603981608437016c10d408b80e2022a125c0750495058e039816282cf01cc0b3408780e2021a1ebc07707ad088602d8220843f016c10f413380b204ca098c05902610f5603b83d487b301dc1ec408980e20222127c075049d093603a824c873b1af41ce43d38d7a19b2148c6bf05210f4635f86ae87431aec345439b8d820e6a009c64d00250e7e3248012873b191c009439b8c86004a1ccc05b07310e562618d9e86a301f46cc434d8bbe36021a5c5df0c1d0d1603f83e4813b01e404e409980f20262197c5e10a2d0bde2f282f685f3179417c431780fe0f9a18ac07f07d508b6031822c84b301f412c425380fa094a12ac07d04a9094603e825084af01f412b43138bc611d2182c61109650c0630884b485ff184425b42fb8c2212c209fc061027d025e03c8096812b01e404a409b80f2026a17ac5e10a290bce2f0851c8573178428c42af8bc2146a156c5e308f50a862f184768537178c239426f8bc611e210ec5e505e907fe2f282fa83c3179417941df8bbe182a0b7c07b02dd05ce03d817283bb184425c41d780ca0e720e4c065073d06d61af8d86832b018c6b54193832a18b40c94191864615ac13b417582ea05ec0bc8bb882eb2f640be8c2282cb01941d04137836e137a077c61f0c5a0d1a051c34d0c420d12034c6ab0d6d00be32b801d8d7e19e2007cb1f001e00bc0d98de3030e37c403b815b0baa17246e9830d0b86184c00e8619068e072446583d1079e01a474082b9150201640d680a3046228ec5648a67148600f40638314814700745844069805e056c2ea85c91ba60c342e18613003a18641a3800f036637c430b861503ae102c0c8400f805e007409a807702b617542e48dd3061a170c3098619068e232c1e8800f1d0208c415c806905722c2455981ad00b203441a08df51ba101a603b8dd314ee29fc09b834103c1003e017815b0baa17246e9830d0b86184c00e8619068e232c1e8807700f601a40eb8eeb036a003c07780bb033e05945848175156637ac06883411ba2028c4588665048a1af45318673037905d601786170c2a398420541659ba629dc53f80d11ce103be6e9815b0b863bac0eb806911960f4403d861102ea039454081ad026237e40ef400f8c2618641a58dd300d217542e48313001e01dc0ad85c31dd6232c1e883d3079e04dc0d6821d017602a40b28ab1155a2aac18186a71d561a5c35c86690c9a028c0638ec101ce03ba0b2c1ad1dd6374c03481651cc207fc068834101463744330825b0d7e38943428177038905960ee816504de0d0451d8dd084df29045638aef04c200ec18a421d9ba601a4775813700f618440ba80e501e608745568aab14be0c0c0ec803d043609260098e730d2d0876308807b02ea03cc6f18177035a3bac6e9806903fe03441a08de483ff01a456c8a65158e3a5c0ec8de1037904de6e98a7714fe29e40d280d10682374412d825d11ce29f2007c07702b6170c6e9807b001e18642ea85c90c26285c50381c9050a01640d6834b1c76282c09b834111ce0a6c12d83131ba20f4459e41c980ee06cc6f1818702ee37c46e9800f142e281c7238a03140a0a1402c81ad007207fc04386590d82198c0e48a2883ff003c12d825f11ce28520f0ce8100ba1dec54180f10ca904de03b8dd3001e285c71d8a07141601640d68341026e281407381e1037628ac20e80a30cca1af4339813102660bf426488ca83c3003c6e98a0700b201dc3088de302ee071434586bb0cce028c208841d09c228aa09bc00f142a285c30c86110c2a39840798a0304f636f412f88311076))) (q (q (ReplayFast.packedGroup 6 0x1542074a7f821220ea53ec10908c929ee10982ae94f316ec1754a778b72118a53ac36b14bd207e40f8109139129ce0d980c094e30b0423b4a6d83ea0bba535c10905d529a608482ee94cf08241794a6584b20a742d54a63887e13ba530c2bb063e0d1a52fc10908d1297615f85b0857b0af413f4a5b88ca29662de82ea94af0a742c64001850a0002145c1a90515021e068808694630dbc49a41b180b606c21ccc1ad0731042e074810a807700ec518491b8ae6246a0b3c1ab02cd104e2b185b086a3104c1a8458983761622346c4c50d19193e18e864e8d230c943484a538a821ab2127c29f049d06f602c81bc949718440b9802902e202f4786800e84230c8c1084a4382361af2138c40104e2290c5258098949f2ccc18b845306b209ba525c0190036094c05f8316949301cc03a8618948702ac056825300560c5a520c11d04dd1e462f586008f1f1e3c3368790947b17c431b471580ee01d4336871494770dcc2cc4a158a9a151c2a889f287670ecc5d243db87662ebc1ed8bb087670ecc50a40c393860dcc4d140318062030a505c1d9051e086a2abc0d70aad16b6229830488ef18f42d6435186a60fc41ea41eb83d60d42061c0c308ed196e3a982588b1310a450545878b0e02fc2c443d3809e02521cec4c50339021e0bf8086843313041374131807201c407381a307a6031432d86571bfa0e741488219026128e669a8d210aaa336a043c263010d286e50d83bb0782352a51bc3c1166119f625e840a87a705fc0628088821700e40be810a807f0f4c33e402f807e00ba51ac4c106f628ce357826e9463098c0454a1b943634e2515c561128128a60e184ee87670ebc1da83b31ab9288618f827e942f288450b8a2900be2e6a514c05f144b0eb45ca4a17942e28860328a211a260ed46944a2180ca0ebc1e38d1894370f1c69e4a1780ca017c5c94a15942a0f141e38d4e942b35241e48d4a8d0313e4197453d8bca1a0229cc53d0b9614e2508c0330829283e2f48636941712b426e468d8ad61a32504c1d90679281e2238462940b04b40aa4a038ac20bd24c4c5f90e5925e62c6853c92ef018c03083088d730c9c35c4681864a35d22d7c4bf0c5d0fde27c853a867b0a0c19e402f819206ac0be84a107ee00bc0b043e78aaa1d621a2c0ad01561642155c3ff06b20d120b0c0e902fa058a000c31904be0f9c0b08001001a0aaa1f3c6810cfe1a7c32e83e70006021a0b3c4a102cd0aae14082aa84db0d9c2ee4251852e09b412845ab8b5618742d7494f81fa04fa4a5c42b06ce0c5a4a4c4f50a15246e48d85b90ab1117e2dc845f0a1d250627c82f4926b150c494c4f30a15249e19782f500aa1a4a491c02d0aee0444189491b8996129248cc3270ad6024c13d49138546167a484c5f70e59084603c807d0ad2084413e4905840e07fa47cc63b09321822395c07900f6073c0c947018e021cac3b287250bda237624b86048e571c0431d81df016602c42fb872b09ae1d1c3a884cd0eb216442be8d3491b7098c5f448d988721672468c4cb0f4922fe03f807b097e0c023d4c3210c761ea245bc5f703bd1c0619b87008f770d543254731887613a2396c63b03bd1cae05980af00fe01ec2e684df03b91c0603f807b0e561ccc3f0872d0e621eec35984c7020a0c040ee862d097e176c363821d02121c023ddc07900f6121c22284eb0382119408281930d8e05e43dd472b80f201ec45b86c7064222fc45b86c7064201e403d872d0e621cac0cd81050d651cae39884c90e5a111c262872b1ae61ce2465c37308c523161e78d689183131420548bf8986073c0cc48b782ba129c39848b3891e1e5a458c48f0f491f7e3e783190fbd09d61048274907b0c7c03c807d05821f7241dc2d105d520c60fd8ac48fbf01e403d87de905701fc03c840a905313d428647cf80fa1f3c414817b02fa307a414c7cf00f201f45da817917a91fee03f800e8fdf124c32f47ed879e15623f0c07f00f612ec3f047e7848a0f3c6208303194d1f8622982fe8fbf1f7c1818c13186a05fc5de47c786461f1a3efc07900f6314460a817f17911f762b2827a8f9f01e403e807b1796314c0bf8c168f970ca439547c7840e09f23ddc07900f631545e6817f18311ec624987988f53073c1a4479d804202bc09f46a7863e1a9a3bdc44708c91dde02780988ea707bc0f885dc83630a3c0d88e1a8e9f047c0ff45c3885e07222ccc4f50a1d0aae12f80871cea39ea127c5310459057e0648599002300ec1554007883e155414680c907e6022432b869907a20f5c1ec80070022170c0af824e84f300fc13c4743897e066a388c05500591b660ed82611cf51b062fd85dc85570fcc131808b0d460aaa35fc1b901f204fa35ec2d9064a087235dc08507f916ce2d9863684e709cc06d80988d731314049819c8d6f0fc427446b3888a121c23246b189e616fa356c4f30a191a9e15d834e8d23046c10e4679840e0782327c1230439183e2fc8da6895303cc0b741838306193c3e7848509321e743d484cd088a365435684e8830701cc038860f0db2060c08280770cf212a43ce86910f6119e630786d900e601c40c081830eee041408486a70e22173c33c46a186d6118a307c07700e6183c35046af8bae0bd2356c4850be20e8c24046ab80e601dc254466f86d611a2318c4530535183e307807300ea) (ReplayFast.packedGroup 6 0x33fa54bc341152d02de0f4802d016e2ee259fc4bf167d39a669686351a612cfe22d816d1cce371c17f4b39967e2ce2733c4bf1c320c1418b816d03d1398e71088d29cc3133449d4e5f86ae393a72ec4531c31396e4b4832d126503f618780fd0bb9396643b82451159395e1d683c71725395619785d903c1044e089802c9ca7133442c4e4f85b60b740164e4985be3922726c4d708a6391a724c2e100590fa666d8cb918960fa46374e4789ae12fc17f816b09be10c42d54e458c6e17bc4a68e43865a261a469c91d066e234a219c02d1c8a390c2194e45805a03040e38169032d390e26b8e3f82da0bfa71ec9510afa253271dc13b06112a0e2b0829d1506096271cc169021a071c0c94983930618da71bc4c30aee00b408a83129c6b22244498b1d114538c60ce819b038e36ea717ce2f1265260e198832d130538be1b6892a9c5b024c4604031972e00c45fd4e2b823607fa714c5db061538961968ea69c47124447548c7921e0cdc4634e2186620cb446140f581ea03dc2ee4e038bd2380a555c1cd1555387e0cc814f03353876262853e9c3312fc17d4e1792ba25f458e89689c2b116c1824887886e221a709c20904f926ae0268098892b12544d54e118bde2762707c223061d19162e686449c1b0d5c0eb4e0b8a8627f2704c3cf1335381e6fc81e09c0b219c0fd88ae9197277446589a49c0717c42f988f298a315cc6284b3f888e2cfa6fbc5410ae237da700c4f70ab5373e2cd8dce9bff07ec2864dc58a0237126fdc37504dd37ce6f984a6961f18f45874deb85de0ba408285bb1bd609ba6fcc201041600b26fbc8290b3e09746f14df5850e373a1cec091073937ce0ad81969be313242404def890e232a6f6c4c51bcd16ce2d9855a9bd70dac2874de9899613344e74ab3823a2aca681c573054e340a6f3c5630d39379621f854d0b39378e27a855a9bc310ac1368f0c9bbb150c3564dd99b3a0bfa6eac20d05712b862f884cd15c1374e06c8dd1809e066a6e6c4cd163d372e2e781de9b930a9c2cf4dc788520c5a6e2c2250a75370e2b086809b83158417940d9832e066c06c80989b7f006401583848d8317843604dbd879e0fe2360c4f90d8136e66d086629b6f083c1794db5892e12444494da18922125c6d04daf9b1614e26d0c48d135d0e56261811d072a1ddc0cd4d9f89ee15c42ad4d9d8852137a29ac53b0a6a08a42c64d99879e34e26acc4cb0afa0f3c6ac4d8d815a1dda6c4c61d065d361e03d80790335360614a82529af30dec1ac831692370f3c48d4bc989862f226bac4c30992129c275815b1b4135ce02c8e029ae312342754d6b899a359e24684e8947b133451e4d39886e354a690cd211a1a0fd45fe4b2f823a2cba653c5fb045613e429b4c81879e2be2629c5fb1cd1314626a8a3c988314ec29b8c25885e362a4e6c4cb13992f2624c8bc898470a9c5764c1f899a13a260ec2a70b41305e27c82b8982b098c1774c1386f6159c5b7431586b20c52589c5ef0af22c4a303c4850c0d2f661bd8bd18ace0bd25e4c11d05592ef624c834a977710dc35d4bb98b2216aa5dac2b7046d2ad62658ab4975323f41b2885c974b17ec28085dc96e3012c06d80949483130c5204b6f89fa0bd25b6c43709d128ce08e8a3296cf12143004b6387860ef41d88d38969b0bb45a6850e96bf13f4101832e96af13f4102832e96ab06d429c4b53890a2a2a5a7c36b0b312d361b5810504dd28260688a08969301441374a9f8ac22a7a5a2c63d1b6929c62b28a709687158454f831496130a8c5844b3f889a26ba59ec447167311144e8408d898a0232098c05b02612cbe0e7819c95c32b8431b469b8d360ba2595c49106e2118a593c05507112c7e2be85ef0c6d2c761b68491140d2c5e2e085c50a692b1e5868ac6962b0b1c2d54b13899a18da333c2f3065e0dfc33348dd8bd22372587c2c7068d104e31e8412961b3a1c2d84b0b9d2216c21edc5f1088a13341ed4ae989f217ec5744413858e104a584c1c1068519d61648674960b17e40ef4b038a9e25221b2c1fb084509b61b2826c95ff1a0429c8afb845e16aa571c60305de0bac2848ae295f313dc2be855895ef10ac3324aef8886119a134c08504d126ae24789aa900f202c2f48605091e201a576c1c306852ba6115853a95cf0afc5614ae582122962571c5bd08cd2b862b785a68a070d9c2814ad9983a30940bd8bba95af18f42d84a5994b2119a32fc1090cbd2b5621b83f895a310dc2774ac9890e2a2a465c44511952b1e21585909587082413b4ac18662238a55fc44513952af65e9863517a12ae62fc860c956f10ac2d54ab5899a272a32cc4c106fa1962559c49906252ac6013802904b202fc7864aa1817602f45504aaf820a3992556c2bf04fd2aae0e380c095530d9c7864aa786d61a32552c42b053a2a8254fc367153d2a0e0f88a82954309640158f0c891312244ee4a9f86b20bd254ec42b0b192a6e0e18184937f26fc4e24a998bee14d24dfc579137d2a5e6788c8109ca33d254ac5730afa2702453c5730afa229a1edc46309020e8c27443b387660f6a549c4cb13d514be29785aa9523070c275469d8bbe1a72547c2c10b6119ce2228672803f007c05b8258951b17ac6d74a8b899a13aa544c32d128d2a1e1b88d94950b042435947ef82121fba541c1e5065d192624586489503)) (q (ReplayFast.packedGroup 6 0x2dc28983770cce04342ec85d7092e038c09ac1030276198c73140e38ac200c405b851306ee199c27c85cb0bb217442eb8497059213145af85e101f2038c205818f031218bc186810d09ae075c09a849b0cc638bc5dc88d281c700c41bb85e11b0a378424d8e68816f158419780e303ea237405b40e380620b242b08b5f06ee00b412b828b0c42062c22d816d0aea1a5c1ef8b0d01c5062e07283ef02ee0dfc24d8da109ae062c66c8d2d1a3e31b420e81ab0942058c341806907aa0f641aa85551a2a3094698418b821a03e40c5815686ff2bdc786428b80620b242b08b5f06ee00b408684c50516116c0b685750d2e066a145c031059215845af8377005a0cbc12b84c5093636841bf84d7021a039426281770b0a065c1cc8147172e33646968d1f18da349402b80cf083a0a2a1ccc15919b231246168231073232da2c2c10d01f2055c0c488c086ff043434b8bdb033608d407c8158859315841bf8db681c701fc5f78e3901822aac16480e2892f15845a240318ac200c419382bf15ce2a0c2d5443389f20fa62fd822b1881035e06b8098872b13ec1bc82f4856f054c0ce413585920adc21940b985e60cbc27d8384816f1c8456287648063158405b803114560de409a80b916be0e541f48a171c6d0fa60f38e82872b00c405b8a2b06f204d405c856116be11ac1ca85851cee0fa47268e6687d302dc1ca85851cee15bc515803108de11ac242856101722b5c1bc813516be079c27c84c30bc23a0c06c800f1c2e03fc2ee86c10bce18144c18cf2872b02e42d540b7817215845af80b703cf18842d840b78bc2158401884c301723a0c50b85b10c2604d42bb80b705e60bd413785d90b9604540f340b780623a0c50b813506f238dc05c803106f20dac2f0856109862b5c74185b10c2604d424b848508de06740a9823f048202dc0318513167e0e542f3860512ee0cb456a41358ac20e046db40b98062158405c8a2b0d0213e41bc822f026a130c3228c40826b02e4515803108de11ac09a85610d0208bc11a820305921ddc1c0837909f239ec0bb8c410b9e17ec50b8c990316052408181e9005a04dc3f083e9099a234209ac56101721a0411a8135045e080c515803107020de427c8e7b058e130c2f08e830c5e169457f85371b5e2d54032842d0bce17ec71b8e5d090a181467f40b98ac217f405c892292ef262c4c384f712fa25d4440891d089a00d2491c2f305ea08bc73f40b98bfa39ec15b80310172199408e892281730e041bc8561016602e47248a9f06f20e040f4813b12ed19962c8866492ef0c24117832f0bb2172c186492387020de473d82b705923a0c0eb89771c92248c54fc4fd0406088c0f9492389860e043bb819d1d060de42b085e1124600b42bb8153167e04d45a1862f0867169421946858a921de22fec03109861584519803106f21a1450b82350406083c08e85fd090a38dc3ce81588bfb00c41bc81d70d0a08d42fe846b1d0d17f62b082b70bc200c4342820f040608d409a8a1706f2144c2fe83950c4239f41178e7b02ee177473382e301fe03ec71183e8872b3a0c1ca802d0aee366a342c0310986158419785d7023a0c4c24282c70cc6388467940319b4200c224bcbf5013100c62b08031156e16c42f0868516de36dc17982f509f6125c2e885cb0bb2095c4bb8e35021a00b403c8a9e9c6b25dc310861f1b0e079c09d830c892f2b5c0fa8496956f158401882f3045e0bd42e585d9061615840188db705e60b1c17a84fb03ea2dbc3428497892e2ada64cc193191f1afc0aa4ab7942e2adc59f8e6703d200b459cc0af09bd2ade74285e91671249e31b84798bd2323a018c92708f200c45fa80310eee2adc1018e711b422a7e54f85610d0a126c7238c991a5a198c7294ab78ac216c430985e1065e17642e584e100920902018c2c90eee39ec01844798ac21a0427c822b17f6083c23c40318062083c11a838506ae126c6d08e86806315840bb85e1065e17442ec85cb09c2012401849278ac21a147358e8903ea144c4938da11c8e2adc71a4e898bc21584340832f0ba217642e584fd09c2012411d822d053e16aa735ce6b03ea083c11a8497070a0d5c24d8e879a5e34541da8b969d0b181459c4e6b856e15842f08681065e17442ec85cb09fa1384116804904792fee2fd853a8063126c6d08bfb006233641308c9c9c6b198c7358e34892f36d421184969c47198c71740e380da038a24bc4971c4533fe67f8e6e9d07130c08e8d869cff17642e5830a95ff15842d28afe836706cc6dd4e7d8b4e10c42c84e7184d6299270bcdbb016a00b2686c27d04fe0acc12c4cf392ba25d41f28cd1886e307a167c2cf04392b564a8892b128a0f3c56a892a9673385c1968b38992318840ce48db9996236c6484c9999b233cc12f8bfa992b343431a8d1097eb0d142d54bef80fe39c254fcbdb153e371c55bc5610d0a386455b8e7697b72a7c55b8f0c84bb09746688bf504c2326212ecbdb04ba098c5f74bdb97b6097c64a4e1582da385273dc29504a939e626f83009cef2a7c18b4b39967224ca73ac1e504ad099612282649ce7091430c4e0993a238244ee4e7186b200b2737c9451cdb0cdc47e4e599cb22082735c2e9158a0b444614e2f899613344e84e11958a251267fce21099628e44c54c8f8be2384259ccb391c5e118a5dccc8f0682) (ReplayFast.packedGroup 6 0x2cc05784df0f16234c03f85cd00f607742fb80791afe1ef430e861f0815234e03f85cd00f6077405880230bee08b42e787010162029400a80230f7a234c315856b059a246c11c48d380f2005403e8023105618b4469823504f6246e10a81510439234e05880a500f201f45ef82388f7b161c3de478b802a02bc396802503be02cc30f84df0c3a20ac3c5838711a51e2e3c5854d0f25234e03f8079182a133469047cd91a6183c2fc80b3016202bc03f807b160a187430f858d09be0c045c1882b0f7b1e343de878b0a821e4a3dec07f0f7a1f4c6ac87b68f7b15043de891b0f5d1e363e687c90f66246c3c648d38f8a234c3eb85410fa217ec5c1c22b12f1234e46988db865a1d92469c7d5016602c400a807d00461e1c163883d0eca1bfc12288db11a608544c187d10b2215f464b48db8f0e0f9c18e8513029a36a239cc23111b50f9e39c83e717061f443a88989065a1de25c1c739002a008c5c1854117561f5c5d982c7107a0904376821497671d94196878697572624307878317130cb43ae4b838f8a1d344c4832d0ee91ce61f3873917252de618c87410e4b0cc4392473996f21ce419b875896f31e740588023045a02cc03e859116f22e0c2928b878e6e0cdc3a84b83970615545c44b798162008c116807f16f22e1c4bb83030e6d2dfe058858c92f302cc058897887cf2f345ed83e6967302cc59c43e78bee02cc05880af03be1cb431c858d09be2e2c03f807b182a13345d58b7f17660c641f34c159c4a1db25c5c07d17152fd605880a500f201f41208bdf84fa0b325edc5f716dd2f365cb8bb98bf62dba5cbc73d06621c043c34b6f845614ec2ec830a800305ec0004b6b8dfa1f4c122875c8ccf159c3334a5d8c4218ac52e4b5d805600a41714b5784560afc11c4b55840e16125a2c5650d39007e13e827f003e2daa460c02908b215d446082fa8a7f0dd41f0853e94f715a41c08a7a81b709f406d8096968713f41028408967f0c8c103827685af0b5c08382ea961728b45858b5c961b186c31185b096170ebc5a34aff895a360a57bcf050a6d2b5e2dd82e895ab0efc1e28b34956f012423a4ab38bc2178c23a4aad83ea2b1254fc0db033903b606a80ec8a37178c193851a950703d4016446180321182510c2090ad22882533c569065d0a6e260837b0535001e6608cc31956001c5ef42d5834e06840d58c3a851b0b541754289851a0a241408cac92470d0414282a8922f178c30884bb0c5d035e2658a0e8087010c06b41398ad204e20bcc917124605e2519c56705e503de07980f70609282e261826e922f05fc0bc421f851e087a467c5cd1c510fd648b8337119d092e13083f504950a7614e8258930708ac11c497792ee32fc2908cc492ef14942918d4682f32f5c0bc8bcc924705f462a48d38f8a1bfc0fd872091a305bc423c017108d23060dd816e909301d40398bca81db0a1c076484780520e1a422c02b00520b8c2394165884e0d7c0b2484386b2371a420c5610b51198e18f82bb068e187413b448f824607fa125c24b1096123c3314661839e0c84330448f9086092c247884a906b015410a48238c3a2502125c24b1afe208c24c88409047092c0ef8843088a17dc4238d7f090a13346d5424b8c3a18e431d8849106a15342a38845108e250442188490a9a21142a3884709f2092c198884110460de41f4424b899a17c4424848704950d761ae884b0972211446086390a9a2122460c35d109612e442281df0bee150c42344b9841a18cc0f0862b0c4212e419746338b9e17646c481de86bb0d742a4884686bb0d744118633108a152c42486ed066220d2377ce4f005a043c10e46ed863a2c3a319c20d1b861544424435d86ba212c2fc81df0c42369c42482d90c661534422435d8d82211c2a2835d10911b0616c8c528d7b083427c81e10d6b18ac197435d8c1e212c16c86ed0dde0d742a7884486bb15841068b5f09b60cbc17b835d00a6043c01646a582521af234cc57d0c6d0c1e2eb830505fe0d9c6e34133860e06b409946798c2212fc34e41cb8396028a33bc31d096d191618e841f841a12da1ecc9091312065411c43d7839e028a126c05517dd092e27485950c6d022e29585231a31001e2aa8287083e0fcc003825f000a000c1eb824b0d3e1ad2003c3f304be155414380d5083e001c04586570d320f44126815d07b10e7e1a98041073d16b625d85ac8bfb018402f85fc8c63085411d45fd839e04740aa45e782ba129a124c445090107660ec82491415021e01c80868b4b024c70e4585864a38aa289c31d0cc113762618ab2881b15a453344098ace19da01dc0c70075101e25f8e14873315a45ab437f897618c2187c0590d490b262048629080d011e0238da4851730541a1418b9c9e1a4209cc2090d0104d61918678816f2c2c2d340318ac200c4192820d1ca900c62b08031016e0c9c0498209155903e603c807f0819038e03d807f05fd02de01884c50ac202dc1bd8a32816f285c2b080b705ea13ec2ec85d716be00c424b82c9098a103c03c802d021a368409a810d0ac2131420780f90312126c0ab40b780620b242b08b5f06ee02dc2eb85d901c604e45f7802d00f615d209cc4c5021a38540b6810305fe04e41ef84de81c702dc27c80e3015e02c4059859109ba126c6d08e6881c73684071413b82760c3a071c5610062))))) (q (q (q (ReplayFast.packedGroup 6 0x1bf40428be88a270b64003807d0a8a144c2ba858b054e18141228cca8c0b1af43a8458b84221af437c45758d7a1f22289c6bd0ef1108e32287088513001c03f807b0cbe144c2118105051219f42ba84bd08860c04263866f0fae1ca42c584eb0c56070c3028d870bd61b4a33ec1750e6a159c106870c851301e403d87050dc6064c14487468a2705d433e86e30a2519f60ba870105b21c145d387348cdf01fc03c85670cf9197e00387050f61108e03f80790e0a1e6433782c882eb05d432f8423002a00840968b39117d1c3600387350f6e1a042a287b288471c3c0ba81050845197e00387e10d8a1f840ba81050e1e197c536870b8fc2001c6e185490f65197e3f080070aa21eda211ce650e9505d60ba8423000e07043f087430e16197c545870c8cbf1f843ba865f15161e5a3baca8b0da51d0e3f081c1000e22fc38dc4c70e1613aa38bc07900f61d0a385c49311651c26003854f0aa21f02382c4bd0d411b8e2b180af014a01fc03c8413081613140ea46c58a9e1eba211c1750382108c27584cd0f49108e458800682eb05d40038a8d0f4905d603c807b032605d4385871b0d8a1c5c3e784230e1220f437182450e0909d615f827489171f84368848b0da51c6e003807900f6064c38d80070fc21b743f7879e8e3701e403d81930fba05e43ba470b80f201ec0c987e1000e1f1c03c807b02f2001c38d87e10e1619cc386471b8fc2001c38d854f0f351c6e3398ae30f4d05d63f0807900f6064c05980b111a61c6c3e986df0f421f3c0ba81090aaa1f7a469c551000d1f7e2c68ad88fbb1f843e3c7c70da11ce62b387388faf001c3d0854b0f351f463f086d1000e1f1e32486d28d9f1f1436787410f9d1f1618e877f9b521c023a0c7410f7a1f14122877e8f8b144c37547bd80f201f42b287c68eb309143ac478d80f201f43e3475980fe01e403e807b010a2fb45e583cf02ba1d623a3c6d50de6097c3e7417580fe01e403d81750e8e315c0bf8bce8eeb1d1c3e780b3016201e403d855515b20bbc0fa8dc30b211d1e03f807900f605d460d473989820dec07c4735800e1edc2a587ae8daf005401186d68e53001c3ba854b0f051c963cc87b514761e22322c6450e011b5e15f82148d4302cc057807f00f639e234ac5f1090118c61228de28b171a8407c4007800e02cc0128d8a883b15ac6bb4289857e29742c54007883a1cd41448631083a1cd400387d10f0e191418e87c50a822c3c3eb4631883a1cd414488da863301fc03e807b18fe0c6462b43e780f201f403d8bc706322f52144c2d90bf22c1455c830d0c4205146d44007883a001c03380b3016202bc31883e70bee0a240ef822b0c3a188431c84df17ea1634103822f0d2a1d64196877e8d2b1a543a087470eba1b9c2668d028d2b1c9436b4631800e019c20e8b970eca0b641158135047e08f437f82a303ea09943ea441d800e019c05980b1083a1ca439c87870f1a1ef411586310d2a14e23dec007083a1e3437f87390f0e1d94033801500461f443de82c70482085442087d50ade1f3627b87ba8f7b001c20e87d10f1a1bfc3b287d70faa15c627b85710f7709142ad478d8e52001c20e87390f0e019c03c82bb107a288411f87d70f8a08ac2a087d08e73001c20e88da8c63005401185fb04560fdc3184729800e10745cb458b80f201f43ee441d883a0f9c3948725083b10741f380b3016202bc03f807b0bf22c143078b6f0c3e163426f83010b162e242a3832d0ea1162e03d87830ef21dc42bc84cb18f510761f3841d0e5217e43078b6f0f06151c3bc441d883a108e1968704883b019c012801508462c1455c861d0c3e126441583850839108e05883e7016601f4011879d0b1617dc1168591047a07d42118b790f99108e21187368b1702bc05280790042005403d860d03be126430f86211c3e0754502441d876a286a1f3c9890e010a262fb8da712f1077620d87ba8023159c41540078fbe1ef439a81dd016602bc03f807b0e722c14307861d0c3e137c180882b0f1a09d403f80b30162001c2c5807900fa0a241f3852105262e346708ccd17d6337c11885950192004464943e780fa338c1d68ce68513151c5b5425f8e9609143da400780f601fc18080b30162162c03c806f00fa20ac3c689770f9a0a2400383e7083a0174292841b18c22f946648cc7018e097c0d58dce883b01e4037807b198631cc6038d511a9a016c063825f035610746e7400780fa1f3403f897700f201ec2918521000e31723e6c8d30a461484652473983ba1f7c13a87bd00fa1f543e886ff0e721d9412287cc8e7307743ef82750dfe1f543b28245171601e403e87389237028c0a3830891a7234c67147df8f7a1cd405980b100fa1f7c4c482c705761f543e887650b161f5c37f82450ae22e3c671823311a7149465447df8f7a1cd40ee807d0fbe1f543e888d3057e1bfc3b28245123608cc3e6491b816602c403e8b8d0a4216445c748d38fbe1f442a387d68fbf02c4052807900fa2c14307861d0c42384c16647cd9946149466947bd8e6a2ba40ee478b8b9e14d23a6c639116d1cd639a8725865a1c9439ac7010e531d0438086d7866e1ca213ac07900fa09d21f3ccad0a4a33ea0eec3e70f9a2e5c0ee86390162008c0ef8d7f02a617dc0a58151045a1b5c2a18b868daf01e403d81930e6a1b5c3ef874c83bb) (q (ReplayFast.packedGroup 6 0x191c32685e9090a02da2f4c4850c0617a46c5842d015a02fc0eb8c25036a132c2ed8db31b321a543038a710e16265c2a787088e1718f42ea85db0bc613041be8563081618bc19080948d2b26646cb821913aa0dac581460383ae309405b85e91b66276c3898602816f0e3405b464d836a362c216864d016612141c680650e16113471786948e1719342ed870f06fa392449d833711e5191e6c580b30bb60e34032871106fa3924323870b1c4225d2385c4851c061c2a388c1b51b1610b43268485071a191c38847138a9e181c4e947118e1a1c3e704899b1c5e34e2386c4c9089a1a5205bc4d50bd202da385c44d1be1181e2ec85cf0c0d1c265078d570aaa096467445ab836a362c21680650932309405987050b56191c32680bf0bb627ac386870b06fa267c21b87091aa51c2e059870a8e1b02cc2ed8d61086e267c1be870b9c9239ba384c55504b23392303cdc315f614da2d5cd8b036a10b432681d7184a12642ec85cf1c5e181c2a785510a6e37a42d58ab5045e370a303c6071c5d1c160888121005914fe25d853e8dfb0f8446044a58b8a1292342c63d0d091bee2608dfa8df301e478846f78856295a326c4bb0c991bce0388848837306e46eb46f18b9217442c3853b0c22363c00746eb83822a5a023c05f008d1b9e5078e4481fb0b8407e46db8aca343228ec5f70a6d0b7e2b48ae682c30b7c5d2410b836a102a01fc161007e042a028c0511b4900366fe8e4b001a14721c3c04f06b20ffc1c34673875a34ba252c5cb0bb217443394447888e281c35b84a48a37159428d42c59132133436d86e31155074619082c503a20d3a36dc8990dce1b6c19b88748dcf2a3445641e583ca0a72371c43f1acd1b7e1938b44881313e420446dd8af2167236dc60f10d9197e101865e8daf0dec51546d58ad20c7c15d8ac28da71b4c4fe857d13fd1b4e2b9857913f514665ae85188da307842e786088d9f010c0aa46cb95ae1432363c37106de264a362c0651cbd1b0e0b7817303760bea35ec027005636fc33383888963014c25841dd80ee0772342c31f0aca245a341c04b012d19f66e5821c8ce714640eb466f9c4a23222a4ca150cde153c2a489f08cdf28544fc8505142a382a1edc48d07b5197e32a82b88cbb11541f446498c7a1594547437d86fa0862322c31d03fd181616c811f05ed17fe19381968b4b0c8c10384b68b17103c20583591e1915d630e862b068d15162e685db0619078e03181e28a5f15a4157451386d60f2c2d244938a9e1442245c61f0903187420244738ad638b2236ce2f0c6d0f5661b817b1781087e0bf892283b3039c18181d880d30c0c0de8ddf043d001620b80c907e612840b186830cfe01a432e83d5000a0222235c61f192110ce18e8da88847013c5f7421b87fe1dda0f1c1e304350fd62148afe87cf03fc08083cd8a5a14cc2ee435d88320a4c70d421b88e61c42006c00d04350cae2568d8e86330474254430f95122602171c289119a0cdc48a428986620cb445d427587ea0cc419688bc84cf25a43ff81091101099626284048187030c4f9425f81ce0c3a096c0530259097636b827c84230844291852516950846575852115bd05d60278ab282b32c2c1d683c7143d035e1b786ba816f113424040af87723522037c01900560e22003c211015e15840598007041a02da003c06f000e08442ff87391b7101be003825d02ea01bc12f83310a921cda037c17500de001c10880af002a009451583851b861fec059802100461e741718d8b02b209946d7856f01ad0996117852e82b313e42f083f70bba08c4236846b02b105d610880250866001c10880af0bfe00c413a806f0a9205d43e4425f8d0a001a05bce551b86188405b425d815e125c108c0070a9e0842041c129010508460038a8d0f4d05d637c86db0e261d440ae8e72815f001c2a88a8d0f55020e19284c31b0d01be05880a502ea020c3f081230e961f143b880af0cfa1cd43db82110a261ed437982cd0f3a01ba057c0830fc2001c362808302ea0834385408382ea020c3de80ae81d7046c6c340af82ea0a2400380af014a03ac1e6825d0de20d7437586e70d86075424981c314520f9c1f9831884bb03ac0038175079a0974151825f0656001c576848b0da21b2c36e8d6d04ca1b1c0fa867b020a19cc369425f800e05d414483cd04ba0a8c3c486d5010a097c13343cd864a046c52187170e661ec46b6432b8ed219243b6425d81d60a2405780a500f201f40ea825d0c3e1a843c486f30daa097c3b8808503862f5212ec175000e01e403e832b03ea0f3436a848b0d8635b412e86c70a8a19ea1e6c1750512020c0758007065607d41e680af014a075403c807d0846070c3b486cf092609742a2c1510481108e1c585b10b5618a42b785450f6a097c6f187ae879b001c378835d0dd6124c0e18ad0865705d4144808306561bec378835d14760e2c37b432b82ea0a2404180eb015e02940ea800708460f341c585b10c520cac2a2c07f00f61c6c18044238fa21b521e6c1c30ece1d0413440eb82ea020c18e863d01d60d1a195c7250f5d03ae1638083851205d400387090846144c2a8854480df01fc03c806f00fa01ec15387cb048a333c6318c3f17ce0f340d380eb01060cac194830e8a8b1e0c3ae83290e75144e05280b104220b3403c807d1486144c3c986df16d6) (ReplayFast.packedGroup 6 0x82c30243ed8ae623621f3c43b0d750f563a98256807f048c01f4273833a013c13940ef864e03ba1e6c5d70cb90ece50b86a2800b285c00242d5942e1162164ca1707a9014650b80508587285c38242b3942e19d2131ca170d79093650b84228497285c1264219942e19520c5ca170315075650b86ee8367285c55541ab942e2fba0d4ca171c9d068650b8e4882f7285c33340c1942e03020afca170aed055e0318b090d7105360848dac8227056c121861881f707ec36540ef8ad6024c13e40e5942e381a06bca170cbd031e50b8125022502d650b809300c60acc16184c50d72066c002847307be1b6c01381b2814f15f46f1406589761a3a031c327012615ac13f406182520c9450585db0439011e0298dd0807f178c22e831d0c9e191407280ef041636a419185db0baa173c2ec82dd03ea121424c80c71bf2011c032806100c6029c05a85fd02aa025429381c101ae03ec3e187ad09de13ac28883a30776133c2648b7d16ea00fc5b940fb80c6035c30085eb0bda1cba06bc23f0a760b1c2a440c7818e0c746d480d70dda03ec2a8854f066e240207dc0d7063a36a407284990dda031c07d854d066e243207dc0c70646039424c86450416193c2ed86fb01f6055a06bc3230c8a082c32785db0df603ec0728499018e053406b81579342275c430881b17760dac13784bb0bce278a06bc64f0bb61bec322820b064603ec0728499063a36a40ab882711c2035c3f54157866e031a0a6c64504160c8c32785db0df603ec18e8da9029a17ac2f688ef11ae20943f180d7886e035a0a6cb6701c903be18e81230efd039618e81231b521c04091864f0bb60a84189831d0c8a187c02a86c5068e08d41d940c78c9e173c47c85db024619140638a0b04320c8c106820b013a03944a3892b0fea20cc1b78437010a3002072c1230c8a0834191864f0bb6031c13784bb0542121410c8a0b03ea0394077814d0a9e10dc3f98937105e35a435d84c90d6d05362a7892481df07d42ed812304320a84242820d01dd039649e854f01c903be0728791126d03963c880e51241031e09183230246191402a831d1b521c0432782dd018e03bc0a6802d942e00b20a6c1230c8a01541b5864f0bb61bec1bc892501f620bc21b86bb0fe503be091864500aa0dac18e8da90e02193c2e788f905ba176c06380ef10661d8401686fb01f624ac5dd87f481df048c077864481f70c740918da9098603640e7819d0d7e1b3a077c36b03ea124a072c36f0925031e16d864e80bf159c51a404589860ab2000c0ef046208cc00081b5008a188c3138625080a032c02140459b1610b42088531046606d4007805f00d608940008079005a14b429980ef008a0f9c07d8177018e054c3898717093609940ef80430c3e17fa063c02d01ca0d340638da1029a342c1dc8d24829b350c6808c791aba35946b18d5501aa0a1c25081ab07e20fb207dc1b501de08c42ab8e510afe15ac065ce8104ed00be2a68952800300046c5400580f629ca000c225046601ac29880ef0462017c059842703d2003c0008153069a031c00283e71b422c92002c153029a051c2168427082200bc00240c78aee116a017c153069a3682002cd0b000a30341dc8c0e800b001463c83b918e900160178005077230ca017c071189e33f46ae8d5f1942032c02c81a7018e098c6fa40059a3e00bc1dc8d628003109c007822500d607a421680bd045603bc00081430296253c35f80fb069a0a841e68da114de2d445b28b3714a22d640178aa2800303bc2138233001e089403581e9016614b4299823100be00140a880450e0a03cc1a681d51b4207ac5888abb14a22bf455181a90001001611281e901ca109c298800f085a02cc29981570e261c5c38d861b0c4211ac1f3827f03d6057c002817a82f3223c1b68884800b0b2430b81790496068416a859700090b561dc8c688497335c6848c9b04963472002c0050772341a002c3f3000a28e4400417b976e30646158c2f184230a416a817b00091c6e0ab853303be126a38bc5e300ca15dc1e647138c3a18a40ef86a30935057e64f8d3719ee2ffc6948d23050e057a076c41901d9185e5fc8bfd09ca2f5a0eac6270c4608c4119827e81df3834115823100920d5c0778e0d0e222acc6c58143029602f409f80fb129e0c4c30b83cc81df3834119804915660d5c118805f0e2211ec05980ad017a109c112857701de003c1e640ef8aee1c140328e3702ae0c4c07781d48e230e241c285670d0102be1d380ae8e1f350c6a783a31ab9031606a80c48e1701c403b8bce8e1301cc6b940c581a6320a000c0c500011a8e2bb826e8d2b0dcc1fe445b8e0a0a8222cc6110bba0f5622d84590059068661c8c37188a2f0462583d5034200122cbc12f03460b540d78c58896b02b405484de835306b40d481a518690c8e1918904882b178c25a404580be0114541408b9a6e022c65d40cb9abe165c67e40338066032c20a46738ce63452326c07500e22faa1e9c40b07a61012323c3270fea0c7c19687fe8c0f15bc51e4603857e180a2c5c62d0c56162a301c621071500ee01d86a31c4d14be27c852e8bd307d45ab42cb8a4e0b2c0b745ab8c5a18ac18382ae853b211c05b41ed8bb2173c2ea85db0ea63a0414e8536816f1b0c17f40658bb2173c0eb806503da3102032c5ab093201946c580b30e0a))) (q (ReplayFast.packedGroup 6 0x295c2c688b7069a0a6411f861d167e046c021815308d5020e03f835f018d00a601f801f015e1314014800f0106379c37d41ff88d2117c2314083803e02bc0ff8587069a020c25c803f05c60f7454380da83ff00fc014800f003e02bc262863f0a7a161c0ff84030d22046c2ed85cf0bb20b747188e19086214d20ffc01f0d22046c2ed85d91b0e0da40634029815e007c01486fd1bda17246d34029803e01fc06383e1005210ac2c68587053e07fc10385f70651081e01f863f0de214f20ffc4c50802046c71840af803e1bf405781ed9b4e07a62e786908317031c0f480b10b2102be37e84b9015e007c0ff86910bb6176416d82dd09ba0e0c1b4818b03d22dfa0dfc0ab015a163a0c8c511061d04d602182b6824b0a6416640af803e1a442e780af1b4e10ac4a5878b0b0d02be00f807f018e0d64057801f00fe031c1ac8061093503961ee8dad01b719bc19b8e25122102be0578b6301b635041d58d3c815f1c3c0578d3f075a34ea06dc3b7074a352a00fc125026a173c37e860d024a04d428381ff024a007c2b5878d01ca0c8c09a82db040e1bf43858459069a07b40a78151028a135c0c8827d047a06fc37c839706e9007e09282070dfa04d416d832303fe0a5c368861d01b6096405580bb017e1a0c00f4297824a081c19181350dfa07fc14b8207116e18740f680da8a0f0b6c191820702a2180a25ec2e307ba09d43678371125109de2a486d30b0e351206dc0db04ed119e3808705137911962cc871287bb231c0eac32d066222d20d4cb3d08cd049601f86ef0dfa12e40d481d50622369c2b184850b92173c2fb869d043a078425e810503ea1b6c09284650ef62afa0eac03f0dfa12e4171803f0dfa07541a683dd0e2d07fe105874e83ab1bf401f84b905c61bbc37e803f035207540ff83dd83ea377413a41ff8dfa1bbc0d481d503fe078414bc15105b6180a0eac4b90bee22dc30e861f10560a5c100820b03aa1c2c27f8329091611d454c852907a50ca627f8d8f07b90a5e01f81ff03c2047c0a885d9048208f45b88297059a02b429a86c5081d06a637e84b90dde00fc0d4834d065106a637e81a91b4e17dc25c86ef007e0ca20d4c6fd090a17ac0fa84b90dde00fc171850d0b7213d42ff854d0a0e118c0d445ff8a22193c2ff45eb8dfa07842e785eb0c190c9619282e28c070904301823c8bd707fc0a886fd09721bbc1c185ea8e2f07842e7860c864b0c9413a47139196271a385c6bd0c0200840ea470586da0dc44d0470186de0dc44ca46fd807e1bee46e8e628ddf00fc091821d0bb6173c46e8e6309320c4c376c61f0c111b1e26689d886530b8c13a86cf064b13cc2858a3106e20c9446a832912a91436286854d0d8e143a375c2e30db709d436786ac8b6302fc2d846cf84ea150c17140a9817602a416646bf967a119235ec601097a1a84016414193721fb44ca40a38282028a35bcdd906091a8e35b890a8793311c1818cb4878b0f1435183c9077a0f0c5cf43c58d460f141df83b7175d0f165d183c51a81045e01483888107020c08b80608d7309540f946a38d461ae41dc83bb17611ae65d683c11ab9125626184c5070500fe01f84948d6f0cdc4a846af8d5e2e12290c5210a46149468d45219962148465e46af99620ebc65a46a39a8634fc1e38ba08cab014c1c444958dda1952244c4950911197623489c68cab237432e45eb8caa17ac1e383b9172117ae5cd83bb1a1d0dd62f58674822f11bc1ba81168d1f34ac68e855519ad19f623f8d1a8ceb2e6c69483af1a31199e2ec83688cbf152469b465d863a197424d8da1087e349232ec9df07b627222eac437134d0c761a5863b063a175433e44898912271a32acd29172a0f04684464f86e2191653b850a8c4f018c07782950cb5185e1b583fc84f7126c65b425d8aca01f403c825d04f5029605280b10599045e08b821c824f049c08a82188c0b1a340d58472814f09140534603852e08b226dc56109b5171e1bd8a32822f176c08b40b5864e02d20f6c5c703d9098e011826282f70ddc0bd403f863a00fa300c4bd0df90dde27d8376891f01cc38541d980b607621cfc4c70dd5077602e81dc84c7006413142bd80ee0e7a01fc48f007d023e2b5808f057917fe1b78990856309fc13e82b104b117f611482b10471124e05e849286fb0b34120432586e20dbc48f41a9864a23a208bc2db022e0df40d440e5835203921eec3dd0a6914b62b98a3c81cb075401380e48a2f18743108276864b0cdc498423b8ace14b2065c0cb0475049649788e506522582063c125041608040634125864a145c0ff81250351031e19280c703520872028c37b00a110562b584148bdb08342c2448f841a123a2f5ce57172a0ed468945d5829e0d222d8c0ad0599165e14c823885bf180c16f457f853208fa1bbc37717a115de27c83f706ae3102028c4c30ace017c519811500a1154608782188767083c101802c872b36a431683b280a30e542f0800705ea175c2e885cb00a114ce09e830887030e0410c452d86f61abc14d4527857e15942d844cf865a24e2250c321165d0d1e163834682830504184449380ca23442d643478c7a04ac1a341e7816e03cc17f412b8c56079a08bc12b022d117626f81bb05fd0146028826e88b70b64185445981e605ca08bc117005904ee170813a884f088c100823c8847) (q (ReplayFast.packedGroup 6 0x18744a086810c2613e42ef822b07ee03f4111c3570765087610a8835169106ae0d5840a841b207408489c68417214408487d8840f252428985588403185454541f386e207fa0f6c61d0c560d3a0dfc371110504960df812483c312ec0f041e9887e17520f3c4990699078622986b683b3126455c41b393461b1c5b641a9914e0b120c8c2cd1afa2a7a05ac1f5020a02d20a1c82905890506024838881ab0e2432a839c812313140488a80819b03540668b9482572a74239411982320e72094c2bb01c9049e2308847049900d6221803482470e0c687411f89e637fa011c2c71305006600c8022801b0c0c006411b94960b2a06bc03d03b1008e01180d6821f069c384400d851e003207cc57911b103ae5ae826c81cb0c840e7834e81c7175c0938a0a81b315f43e640c789861282061ce811cfe299a05bc151026902b605e8316804324cc243893a802b2164042899a801f0054360800e803f013c1584015815a12e400a85e5001e0b642fc801f0246108c0878b050c1a184c30f81510962109c010401f803e02b606180e511ba00540758105015a080410582f11b421c2c06380d901c502b6075810501ca02b400785a505b2237400a8da1018e038c087811f01b21af4111845b0b9602dc09540d98d7e0362075c015015a003c2d28da90cf60804105811b01d638ec35e40eb8c5a18842b185a7068a02541e9842b0b15039600785a5002a04a4056c8dd007e003c2d280ad01ca003c16c85a5002a237401f80f90c02043c08f80eb176600b207cc8dd0da600fc71786e681cb00fc00785a511ba19ec056c1f5041a02b4196894d128e294c4a940e390161acc40940d9935e179c4dc40c792661acc49d40218c3a122c07c8020802b0054061ca43001d02e61188308802b003c00a85f9097202e416c85e5003e030c100820b018e187c58240c78d420b2407282d48187003c0618014803f003c1038da8802b237405c800f0b4a005406c801f03ea119c6d0846503d1007e00f810f020a237400a800f0172036423384230c220b642f284b70c5a031c11180e3061a154c18382d50bba2bbc3d140e3844e088c3168467070609dc2e681e701c600b41f18664818f003c25b862d11ba02e400a80d908ce0e0c13b801f08b617340f380e30612154c0a1813d060a08dc21482b2816f050c184401f91ba003c2d280b9002a03642338423013a00fc6d4867b0c5a07d40c88e750236007c4678e3b016d007e0b280c7003d0366211861105b21794106841f0d16043c0f981e109c1005605c800f05b2048c3458014803f268440d886113ae27cc00f808507262faa05cc00f017217e4306800f0172087416c85f9028a0c32061c207096d02e601f88dd045a02e40fa820d018502e646e822d007e02e406c8e2f049e07b205cc00f096e18ac116821d028202e426d4141801e12dc31588dd045a16940d9821d020a05041b582af084615420a0c6d304b212240d4814084b31b4c35f81410cb908b6091821d801e36a43108b05001e19ec10681f5007e237411680c39c5e0874061824f88f218dc58f8e3d065a262a116c00f0cf623742d281b3041a082c10081f5072a0dac10ec0c701b1081e3108b04832315240c880c30d5a0c3a0f9c62b0b560abc03d821883c317342e785cb03c218ac31682af03ce36fc0d541ed93b2270c6f789a283d3268440d886104d2007e00f89f6802b114c25d801500c905064e184f7028106ce3ea86e10eca1bfc3ca87590f71062e2ca8558818f143c2cc84f313f502b64c68981018e261a025c40f0096025420280ad155102e602980b882572ed435c4129824636a431084c10d4a158c2d38345158e0f4a08dc22f025503ae11182391cf639fc0f940e58a06079a06cc9f7134227cc64089e2818f262c6fb883e810702fc1164015802a0a72030c5c30b4d00a624c8310804309b4016401f928e0914430400f801e007c10681f5007e1bac01f88dd0c42008200fc00f0c421bf400f800f0c421bf445b84b9007e048c25e401f9b960bda00ac3151086124c527400f803e00fc00780c701d6237426284bf0c3e3a0c0038015097222dc19240158f721e5458e87a2801f00fc00f800f03da1bea007c03f001e00541bb802906d609d41718543010500a600f8061001e0ddc00a803f11ba398c13a82e307ba13cc06d85f5005211146d680d90b7d02be54a89be81070b8c4948274802b0054007801f007e237473184ff098a2a6445b808306ae1202007c00f06ae0d8c6ea80af003e00fc46e8e63005209d406d85f500c20f7422282e301ca1ac406cc105059d02be007801f002a00fc46e8e63072e0d8c00d8025116e17dc30f853704522d5408d8585036603641188c8e801f007c2f6801f007e02bc007818b06b6179424a838302520c8c2b6862f09ba18fa0c5c0af003e1a442ed8666815f00541b386fd153212e400f835900c200fc17183dd04ea1b3c1b88d3d0726036a03ec6110b5d00a624281e90c19005600f80290106005426280eb018e0d5c03e8563080901f601f88dd06ae161c132861d004322dc7314015803e00a404180af018e008c03e801500421e7412780eb0c52187c25f878d11ba062c45b87d50f721e5437f87650fce1cf2057c029085e00ac12780af0dfa0c446d385cf0bee08742c881510afd02be014802b049e007c21786fd0b0e) (ReplayFast.packedGroup 6 0x2fc46bd864d08fe06da18ec07105f201d45f9830f0c6a2fc218ac1e1154a0b7c18782f900e601c455e430f83c2135a183c6351811078600781e105f2184425f86df00ee01c40958317061e0c1c605430f8c2212fc36f81e1062e0be4187858906290c5e03980750eae186416243158c2212fc36f812b00e20bdc2b98c11062313340db430f80e601c403a848f17961bdc5e982f1060f15cc17b42f18eae0cb43be41e18c2212fc36f82f0836f1dac1968744833312fc0cc85ad036e078217cc327060e159433c82f8860f024c17842f98d561dbc196874885e30bc41fd82f78f020cb43ad42f180ee01d43c742e397c630442958c0485bf2a845588dba85b739d412b82db05f10b7603880750dea1dcc32187be84bf0b64007825f05ba09e43a242dd84be292438a425f85ba003c16f875713121c8c2f9874d0e8a097c0c142df80e601dc03a8619058a2be43a6818285bb01cc03a875b063a186438c42d9801e0b3c38f42d5801e1c7a167ca490ec50b2e26b89cd1a650b2640281c312b90ade19b8946856b18f428d408399da0d04643402b83ae072401580828567003c0d34045898613b427481c1090a067402280810c2d0aae2a581b2853318e4293427b86de1a6a13cc48d0445097e266869884b30e4c6a44223887e307a103c1a50445009e39c82588033009c00c41a791ba22ba0cdc56116be0b7c15f8a64832304245348a5903ea0dac519417f85761b5410483d88187030c28b417d9bb616741f8850a82c715cc16241558c42187c0c84147865a263200ac0151025050e5168b4707522cea096c1f50045044e562895081eb15f416240ef89f60aba074c833065a20fa045c521011503862b9819a819f003c43740c9801e21a2044c5f1099a11142438a8b1b5a307c31b81a501a61064149825f0905015e26283270126044c077401b8056006c10a40538d96050a01cc0ab05322bda00eccb5019202241ab8d8b196a10b465c812d01120d5c6c58c25007231f40a48cb5011210b465c8c3d035e03845c280cf197a015c00e8cb300ee014c329835c80a703845c280cf00a6284461340e1996a03841718cb681c30acc01cc2b501c232e401c808984f632c201cc1c1085a362c1b084a3003a022401c80dd88ba135a044c053093e126c03284d9040e055201cc61f116d007665a801d195e0e8c15b401d803a014c613808917ba06d401c817f18fa054c357409788563a4a044c04f01ba0ffc04b801d06b20e141c38499006223740f48cb4803b022465b817d17ba00741ff80f4803b007400d8dc6803b210c657842900a6309c1558c5b01d205f45ee8cb701ba025c0bb82790cd600740708c7d166612740b181a7077e30f40a38b84855732dc0be8bdd059232e421484ad055632bc1d2832b196105f60298c2702fa0b2c63e417d996e014c6138cb5007205f462d83f505b10b2e0bf8038859332dc2718cb4856f06d46584207840e054c63e8cb5093e0b2a103ccb501930adc6574039807232dc1718cb4811332d416c8cb68073081c65a80c900a6309c01c827b196206d465983f30112195c1e882c902a6127c63e82cb89ca32e2164c1b5196632d46578351093a135c65c84e50567054c63e427b856632d2103ccb5040e2e12111c0d10d0d081e1e38cba825b138c65b4053825a05445c28053040e32ba096ccb700a603d665783b71969014e07a8cb700a60b2c65840f582a21abc029c053059e2b6c56e8475044604b470684f901ea17dc6d0827a825b003c096422385920434167805308ea0d5c016822304c50b3e16e8cb105aa0d5c65a82cf196e138c23e8cb885ab32d41678cb705ba32c41bf82d485c70f0c65d42dd859e0b2c65b42d989c632e216ac4e709c631f46c88cb8859f11bc6578cb502a20eec5c242cb876232ea164c00719750ade1dc8cba856b139465a40e1996e139c65a40dd896a32d465c84e518fa0374070823e85670eb465d4207878232ea0cdc4f5040d044e089819a85630b2471f802c83cb17e4185412b83ca0a6409541e580c6079448c417b86ee0ecc0bd42a181260c9c2b4820907320ac20d9c1b312990a2e31a84ec830b0a2c0c241b38366390a14fc2bb07ad09ae26484eb038237ca0d9c26b13b212340d9426b929a27ec00788a9053e0a8415989f310c609141358cdd092e161a159c63110c50ab62c38cdc8543003c454894d04d62b140fa8662853f1b4c14f864910c50a7e2b7894d158a07ec42089f284d70a7c4fe85630c9239ec01b847681473a04219867704d6028a14fc9fb0ae611e43638636853b29e42ad42979a6a19f4626428f801e0b12081c5d70bb2040a13ac8dd1219084e24e84d6834300b40d08e0e8417082c41041e388aa17342eb8c4108ae176c2e985e30c1209d430e81e30d0108161098205005909f62428d9284ef017403b841b1c35007e02a801e822f126426e85cd0c19005e00b811684eb0a8415685cd0dd909b62b484fd040a0aba0afc5d714f6057a04ac2431b3d013604a8017009a05ea07cc54701f10966609825884cb17ec1328a2a84d312346684265845615da12cc3770586017a127c4f906ee0fa207ec4f9194e08ac5fd842f01fa0ad42c640fd845613e42fd85e1194e1bc407e8bfb13060ecc1ab857505e9093621f822c846f129470682f481c70e04071422d8a8e1b72113c5f903be)))) (q (q (ReplayFast.packedGroup 6 0x5d60ba89ed10ba251400788a3037220c44f141b9837225120bac85d0b261ee400788a302ea08444f189eb01fa06cc2b88944842307ec708417582b2237447e85f302ea27ac2b9846c841b003c45180fb10b905d60ac817511ba27b20bac8dd041a05d40ac89e30c9205645d4420d82b2237424b89ec82eb003c0ac88dd114505660078bbd02b222540ba8279114105d644681eb150e227a0acc15902ea083410881eb139e2a1440b421182b205d44e58a85102908360ac817512120f6c12681b682eb2ef44d889a903d608320accbbd02b226a40ba820d84f226da0bac9091366150c08f8649109905661b88ae51b2a203202ac9cb03d6273a01dc03b0bc2178c5908b2907720eb458c8ab71635010e46e89ae807700ec0218b0c8077010c11f803b0bbe2374106403b9652010c583803b0b362c8201dca190bc2178c12a83b5078e2d0459a84750a620e0c0ba805516c20fbc5268acf050e00ea0a1c5410555018646e89c880872c840308043085e11ec10d8b288087050c59481590bc217142e085df0a76152415f8211143e2d0411a804304c1084659483ad1641050e0ac814280c30564030814384662862030c22f0bc2186c2ef8623028601842a48b28828708bc0a185e10bbe2ca42a48211057e06cc2a7885e845f17142e08537162e188c0ac86250bc2177c2f18233045e28bc5168a0d11ba0944085838308ce2872128c8dd02b206d451185e10bbe05d41288a1d142614242aa89f682b3056431181b50c4a094c145810a84a717842f183830bbe2b5424d825282b3019c58583c7076a2d020a1c5e10b8a17042f185e504b6056400d8235164e08bc62081d70285094e59b83c116d1050e0a18253146e287a129c3a7076a28720accb2104a6097c12d804302b205d42ef85e309360f12021c6250c46010c13881b5051705d4202427196360eb4594425f8c4a17842f18623149a097c52283830216102c5238359075e0e240248a0084bf0ee452a425587820ee451342538bc2178c31286230102096c12a825304e2098408583830bbe097c58c42618c4a17842f1862316820ee41e38b3104c2287a138c253010218942f085df0bc6188c5a3810b0706097c59d425384e20ed41d48253167509c659480810c4a17842f18623074e0eb459a8a2704c30e0c00b82630521094e14a85e304c6094a12ac0810c4a17842f1862304aa0e0c00b810b04e20a2c1da826304c20a4602481aa84c3284c1308a0c84ab0204312862304aa0a440858271074e0a2a148c5e10bbe178c12f428b95a609845804271959a098457a425f91ba119a12acacb04c22bca110c9530ae6254210dc3b9163108362c386d3165908162be8204840f27bc2b989f0840b15e44fa417d89ea05f20d7c2d305d639cc562810502b607d42b881b30d02305c31485671ba5025609c86d5012a06ca050c1af08fe0282048c091042907c64ee820d0d6507be4a381fb10ed07ae31c81df0b96280c1b581eb0052183c16380db1b2a0f720f5c6390715007e27d83990ad20814016801f05e507962e3849a83c30a2c2ce41b7836e133c4b741b7837e26240db88f0837f23740d941b7866e24e20b2c165036307840df8963118e06dc4b3800f02722ae41158961090a00742a681b712ce10fc43c81bf121e2b142748a630b46134c26881b083c306dc4b3883703c2258400788790a9a03ea0f0c165037e258c4638769044d06fe0db89670af217bc0df8636836f06fc0db89630bde1a644b241bf899a257a0dccaad1b8506de3a6816591ba25a2077c1a5050a081c1d0816481130de4077402589f203f401283e88013002404441b18012282206bc00901ad063e0048ec281db0024076418d8012192a0c4c0090679060e00481b0830300241cd41658012109209fc009052104ae0048e1a8027002400940ab80120faa050c0091c81027e2808c4080ef10fc443407586de06fa039c8b70c3a1a02038c4910c9d015e0078ac5114500de69985251a2d002e082805680132374005800905b2097c17b81810e7e0cdc307809e801701dc03a866d00150026004825f0d920cb4366400b84be0bc2004c00905aa0b3c004c25f00120284005807300ee01c45fb8c6b031e06346d48036801302842fc800b001201dc038807501562fdc66a818903d63224185834103de360467740ab80e601dc63540a182560284196812a8017002c055812b8e7e0cdc39340ab801e02ac19687028157002c52480a186621c8a005c009001e00dc00580a0806f1cfc52487068017002400581eb006e1624039860f065a1d6c15381e518ce07bc6c0400b806e16240054037862201d401b8cda81431ba419686e4813f1c9c1968722806f027c00485df00e2239c0f5803704aa0b7c05d816d095e0f542fc85f7027e05940c180a105c618d46038bc508fe036a050c00904aa095c0f882df097e02ac73a88e700ee01d4138818f031a086c34e82db055e0b743058316813f002400580370012002c0f5807304ae07c428e818302ca0c4463d8c5f0a5631c2005c07500e63192004c077025601c417c800918160c3c183400985f201c403b812b091e07840dc8bc3061e30240db847f1806170c03880770016002404f80a10a3e14c45f083030a2a0882095c30f03c20be418a831d064e01c403a8a3f064637b4095432380ea01c437981b9177e) (q (ReplayFast.packedGroup 6 0x93c02f41858386061202fc8dd00bd088646e822083df23740f741af91ba06ba16dc8dd1cc10b2646e82c8828f23740a3401591ba0052074c8dd01d1082e46e820a85b3237472c42d591ba3812167c8dd103d008646e802083d323740f4402f91ba00ba165c8dd0c8d0b0646e86d284cf237413342bf91ba396a15bc8dd1c790ad646e8720855b237438e42ab91ba1e8a153c8dd0f090a8e46e8786853323744ef429591ba23ca148c8dd12750a3e46e889c8517237448e428791ba238213fc8dd109509ee46e888884e323744cd426191ba257212fc8dd134d096e46e87d884b32374440425791ba21da12ac8dd10e1094e46e889284a323744c5424d91ba23aa11dc8dd10a108be46e88668437237441f421191ba2542106c8dd1255081e46e8832840b23744a941f191ba230a0f1c8dd1265072e46e8764837323743af41b391ba1ffa0d8c8dd0fe9064646e885882e32374410411391ba1f6a072c8dd102501c646e87ea807f23744a8803f005201c414788dd007e044c54980e513fe254418f8e65001604144d2843b03221cc2072c8dd022618f4160817101ca20720b8c8dd007e00a44a884cb02ba05dc08982c1039605c426b8c6e80e320742f389dc807f23740d9803f001e06c4162403f91ba2544038803f0226002c162407191ba044c03889ff036612fc4e38951134a10ec0e7800f058a06e404083fd0d2a0dac206805e8373044c18f8aaf033906ce46e81130d0a06e44ff411391ba003c16288650366017c0fd81128367237435188dd13ba1f540f189ff162603f40d941e391ba277431e856115c106e613c89dc836307c44e34191808a12220bdc8dd10ce15cc432416382c6069a0bac8dd03d234aa0b0c407005104b610282068253114c01440ef81a203ba081c10500cb01940144095812a0ad207cc2fb005103de2d68028812b184c094407d866e002202fc94713ae09e44fc84cd0be2017c5448981056e240c4fb8699158a04b40d9407182ee18f4323856500f9017e00788a48097040c10c4035809625cc01a8839053203aa01ac0eb009625cc01a860f119100d601a896d001e0d9443d404b887e00d44b6854d01d601c40b281e70dba06da01ac0eb0096255c007887b0eda017c3fb8035044e232419b8910806b03ac0f5897312e215cc0db8c81005213dc2f78637098e2be41e58911006a386202fc0eb03d625cc0258957001e21ec02f80f9036d017e075876d044e232453f80948097003c43d80eb03d625cc3b6856702f605843fb819102ca13041bd823b17b2017c2068485009603dc2638db082c303ac0f5897312e215cc2b38b5f0eda0a8441c891104ae091406d82270559002e5628e6503ea002a075c8dd12e900ee01d80ea82b300ec28c407d807601f2092c03b0c4d046e01d865a822f00ec08d40d980762112061c03b0839029601d84e0814700ec0b04057807618ba02ac03b0bb900a6014805512d6015c05283db036100a602b87a9005102560f381b080ab003c04a821b00aa003c198809510d6015c30788a102c60254198886b00ae183c6f288a0812b0cc402b8ea50c1e3a94051809500ae07644db8a87139d028e04a854d012a029405182a70186252428585b9165626d2061c02906d60dbc1b8898f0d1a2132052c057022e00a2051c0950686168c2cf80d306660cd431a85790af602ac00e86cb03fa063c26b8cf504662e6204ac0290146047402b8bc909ba126402a833111da0254061873303c610fc47b8e0d091a0962051c33100aa238c00488ec812b23d402ac0570146015430789e080ab00a4051809500ae07ac42d82a1133a10dc6b580548147025406c80a3087e164c09c85871a5234ac2a389e4814709e44294095812a028c05280d9887e35ac4e540a580ae02940038547065a089c49f40a5854e096c02b833f19ee029411381251a6e15e416540a3812a27843db8057044e279c10880d913d10256307805791ba0564051809513c627b42a68057133e0dbc0ba40a380ae267c04a89e306de07d401480a3064e159415f827f010210dc1fe4175929227aa0acc057133e02544f1800f04f6228a051c00f1146015c4cf809513c621740fd827a812b27ac0518095033627b204ac0a3128a02540ac40a38052217405189ed128a27ac00788a3065a25f419081ae814700a44a281b90366370c0fa833711fa2b1452188a280af00a402b89ed014600c44f140a3928a39b402b89ed02ea18f40518a6110b9028e01d8029098a05d402b89ed064227ac31e85630c5e251412288311146028c5784175928a0566196897c80af00a40ba89e30542159c4f5885d128a056434081f500ad05d62a68029041a03844f541598ae206ca061c8f503d623ea014c00f02b200a4117821a8053030c0ba860f02b200a419887e4805305d40ac80c3049a04240148ac0849b20ec73288b882b305d4061802902b205d40d881590ff2003c43e81090d6625aa117c1750c1e030a0bac15902ea23744be421b866221aa061c0c312860564196897a81870564061827912d5078621f848d09dd030e061832d0fe1030e0f081751846070c198832d117220b449e8343054608240618b0483c3070c21f854d03c105d619688dd128905660ac88dd02e9084649e81eb128505d60ba82110c9227b2108c27913a105d60ba81b3037321744a280d913d5) (ReplayFast.packedGroup 6 0xa62030c0b1062d010e1b780ea808304a41804029899618da009c0b1025200a2004c0bb1b45001e0078007051e17c40048593099a058a003c00703a2001c169801300fa29ac0724013801209e4021400780260a7c0034013802600242c98007008202640308063055603f419b824c813300fc02080090b26004c0038321035e08ba031c0130012164c03084f9000e124452d810500c61cac10780fd01320bd41b58d93061502660e783210c3a18a42b380990339018e0e783210d02305c314856704e607b2030c009045a06fa020c00903c6124421f82db09d1004e009800900be1534365401380be07ec103823b00fa0642004c013001201040fa82468013001c33080088083003c00480130082095c0fa833703e60954132805e808306fc004800f000e192401f82d901ea3802009c0070012125c02f800f0026094c324823b03f6368424d8c9c80270024003849700be0dc46d08d930012001c24b805f06e21924330800f058e11a410581ff08c6191401e81fb03ee16d42de844908960bdc15681810472008c338821702660952004c061040a01f414c40078012001c009806105660b3c35982988043124400fc3710385004e15f8013001e001c06a4013800e0afc031803f03e215cc08482ef065a0ccc0dc8a6b15ca0b5c146829d0b7601042ac8353057a004c33f869f0db216dc32081670c6d001e003803e801704e402f4007815a002c16f800700be0aa42b9854d02f9001e15480ad0042002c16f83ed065a001c1038209003d02b6010800b05520a8c10d82610516003c12c8ac503ea00fc2b980ad07da007e2b48573064e299c179868109e2007c1b586e70316099a056c259158a05dc056805e804303a4005826105520084145803f0ae609146b7855b0aba16cc2dd83cb098e0c3c18d40e985520024005832d041a0cb421c82211839018e19681848017003c03180e900160382074c03f00c60aa407481430df6055c27a82dc82af018c15485730f75050e01f8571037d018e00781e30516002415486fb04ae018c1038143049e07bc0cc414384420a2c6e48547037d018e15482a100be055c0df81430af2294c0fa891300c5055e12b81e30516066412b828b0df607d40ab81050cd2314a0f9c2531b6a07ca154c009013906160078256801300241968009030a078a133c4c702c100260b280091b2a00d2004c00f0012096414582a904ce3992154c0090552086c0b28aa7063a0982154c009001e09641b5828b05c62b1206ac2670d6600d2004c2a90012003c12b807d051d002606a8009154e0b7c18ec3730336017a004c31d0012064218ec36b03320b8e0fa81fb1b82017a0cccac5030b002414840d581aa0c740c28199159206420c2c00f05c6061407280098662002218ec80705a2010a06ac0d505530cb40f140d5801e038419680d50d660a420c2c1090309091e56280d505dd02b621d8de311b21684123850905520ff2014c0ad00510c5e36182b683871534322418b879e062c6de41b1838606c2113c1b50809076618b8b9b0cea2c1430f861d03b206d469483bb1a1e11ec1ab8e0d0166089a18bcb050c3e18740ec800705e20c5c5c98b95036a0ee45c88357044e383218bc007160a187c30e81d907820f1c6848d1306ae075c0da8227862e102c027822708e90c5e259868107050bc617883b514490bc61788b9a80530adc6e38028862b2a440a6816486270c4c2428cd0845f10fc11740f3929200fa056c0f30d8602b425443118b3200fa0e8c1b103c62a1414840d5836204240f140218622035426181d1062a0c5c0108446862f03540e8831506220cb4223848700690c5626182be86231314106832d04c1074626580d480ff01fc15b4147918a00fa04ec1470409026604e81d101310c3e0ad82c886170a5419b829082c7058c31b430786e2364a182c4f50a1e25242a682d48607314401f4301816203e20b8c1710d76044a17fc15b056d0ba609282e885f706dc2a189d485f304a4058831285ef06fc2a1805e85e30ebc69442d1899a1234548416d82c605b20b9c49d02e500a6182802885930c0401442b785fe00a215ac3df005105ae0b5802881ab12fc01440b1897600a2050c611005101e621080a0807302ec01c404d80f20132018c1eb006100e60588038813703541c1404d809a026a070c25b034e1924171825880a3014407042b1865a096213fc25b034d05b612b833704aa0b6401f827f04ae00fc196825905b20ad407e816c84ff058c70081be84bb099416d82b7124d096e01f852d051d094651e828e80a301442a6805e83e30cb40d8419984b6070c10d416d9bc6017a092c2d305a207c2075c27b03f609fa05ac2c904e202562468a8a812703ac0cd832704ba025405a80930df5028e0b680288127024c2618327065a0a442468a3d056e17ec6ba80290c22114c29f81990146049432c8a4102da092c15840b5812a09641458ac5016a3992075c0950df6066c01f805f012a03ac193804504a20b8e196825684a300fc0cd805f012a0c9c075804504a20b7e196820c84a300fc0cd805f012a0c9c075804509860cb416d8a3d0eaa0adc01484530bd237aa022c4f5054e098412c828b0be2133451e8e6505a62b142c18581020a00f42df81f906760114228844f087a0632075c0eb04230cb4148403f842200fc196825085bb))) (q (q (ReplayFast.packedGroup 6 0x9c1a38031138226b42668b1f13890106018843f00ae001c21f8040804f001c1a3803f0696121402980271b262042013c031087e009c02bc22d036d009e013800680a7001c010834b090a297a028c0230042204408489ac808b17bc2f881b6807f073c01f401984c6006201fc007064218ec1a44021800e00840078909068e01dc01f81b7045a226a01fc007001e0084011834b090a00fc0228d931105011621b8043800e01061a58485183d00fe003800f00420d2c242803f03d601dc60f403f8042003c011807502f100c648480068043001c4848020805f0e4c1244029800e1cb42e58bd0804300840148007001e26240178a3d10e60cdc064402f801e06a2014c007001e07ac2b188970c0e16a2010c413000e0d2c242800f004600a421f8021183e222a014c00f004622441b880070046003c448889b004f09f41a540259a2234ac1d18d1a80472ef4003400b85e2002c68c401b83ce001a00ac0070bee22dc2bb8822802713340db400b878e344a003c00b000e0a8c19681ca800f003c00a80230336002c012800703d2009c00982f90996084c6ad83e500860c0c1084013804e00940118007023a0444014837908e2004c0f4800b0c7e005401185690996084c0b98b5b1ab631dc02b83e50596057400d82908053001c090802302220864082801501c215a453682ae804f009401180150ad2001c0138089005211bc13682c2805312140f4802906d600bc00380ad07f20f2c02084c709d100a60118007002a01942978479058200a2013c0150412008a012c0150046001c5a1815f053608240f240158046002c00a8025004e0982012c00b002a09a401a4015804a00fc0188045015a001c6b58053002a03941b581031535011601f8031001610dc05a4031804a01140038023016204a4028805f0146038c35a802500be05ac01f80070062047400380b100ca06746c6806080630094003800b004600c402f816b008a061c17c806502a6073403080bf06f9018601180071af2137c020405f804a00fc00380b1025203dc15b88431481011600380250252008c0228379148101160038025016204a401f804500be028c0b082b7085204dc0c984b51355017e0038023004a02c40948051076501160038025016204a4022805180f601fa022c007022a0ecc01140438532051c12f403f804e008a012c00b00460cb414885f109aa18dc37d825d0441008e011802504d20842011c02500460b7a012c00b0516003c12c803f0366008c0128260807f002c00380350046010c193805f001e011401f404380be002c10d828b001e20c412c40238086002c011805105b60a2c14881b11ae10146005802300be0cb419d8339054e00d40d9803f0be20b4c27a8d6b158a39942df8441086a07e40fe8107089e0632011c04300160184172800700be00fc011809300a20272011c05f05ca008c003832d0522081c0f7848d0e1a04a45a78a4080c3002c145805f00c220c410d4061800e002c1f2803505ca008c38680a10186024c31f4043801e095c00582b0804b0b4c0058007006a0bac2f38105016204a41894023871a002c01181bf17721bea011c3930522002c1968034803708140d881e08017008c012800b066e0a52005c023004a002c00d84cb1ace10fc19b8274804b002c265801b040a1b8c148400b8046006c04c800f000e002c0218025007e05b4092806106d60dec182805e80c3001c01f812900ca0414176811103ea018420483cb00be376c0fd817a804b010c007800b000e008c00d809903d202ec031807d024a014c1b58065004a0b9c60b4043800e04a4520836b001e002c00d807106f6010c02f40718046001c00d81e9025229041b580bb07fa0204063400b8132002c011801b00e202ec0f4836f00c615340794071863e02840038415001e038400d8023024a001c09480b1007e13d45a681f50576145c1218de30abe08841e582ff0c31014e6b5801507f9010e182803e804b003c02f80230086009413d8365050d0096007805f0046010c012811306ca01c2021cd6b0321009602f836f07cd008e0298023008600fc2b580990036009402f854d03d225241b780ac80a7008c00d862b0c3a0a6424682008087026400d802500be003c02181a705aa2b1410240438036003c04c802500be096c2a6827901f60642011c01b004607a404c85fb000e00bc05080b10252010c020800901ba10c401f811b0d1d010e0038099004600bc02185fb045614cc09d80531b3a03da029c12901620c640b7826f024e031a021c01b004a0262017c4cb0426349a011c0990036001c260882b01fa026400d822b005e003c15d80e1063e017c01181f51236032a017c05f003600bc0c8822f1ad500be00d800f04fe07ec011c053158a00ba00dc099001e001c32480430dae130405385fb004608ac1e6801b013e0872053c0430132158c2d480070dae017c2b780a7001e09440fd82e881770a1c19b820c8087010c330800f0c92125c02f80a701760ee421b827b01d61a6a05dc0ad06de0c440fd8170815b35ac1384043807e003c324849700be03cc0218828814f19240c88a3d0ade2c5204cc1bf007e026432480a71b9a0642053c0a7092e0262053c1bf007e017c2f7857d0c6e029c16d40998b0e0b0404c865f004f009c00340998582161c0ba407d84aa0cdc12b40639ad6) (ReplayFast.packedGroup 6 0x860088019046200740028087006e00fa00cc375000a0044104808700560724013823e8023018c002807300322d7c3018151065e0bcc02485cb007a187c04380650ba200cc05280110096056c10c836b00f6008425380a28043018c2428d930017088c0054019800a01cc03d808700c6121430e86290c5615a42b3803d0b96000415c836b006600643018151026a364c0118092800b001400d8021005200b44ea843f000100b60db8371126900a6010801b000a01140148063090a13340178a87066223fa014c063090a088c183804c8043006c031809d090a008401a805b1b2601442b18ae08043006c002800f05120dc40108d95036e150c4a482c48043018c00d828906e2027400284851b2606dc2a181230512018c00d8371000a12146c981b70a86252408f80750b92016c42a80c314be203a00dc09d03aa015a00bc08307460262002c085000a000421b843f00a60cc446f400580c600cc00d8001087e0014007808500be00f430f861d105618843098063090a005c08c8021011208540148039008209040a8806d032e056c0218405008e03040b4803b0059011e1e582b5095609ac4d6404380be03640a040418c3e187403e80270102010c37c810d0356023201cc085047208f406f8042805308a42cb8538804311d4113401780be00f430e808500c6003c0a981cd038e005c01380711e0a00e411e85010121005e02f803d0c3a003c11f8241044a0242002c05f007a188430f80850d1a11cc037801706b20f2c1258605013617f40478047038200140ad82b5095600a200dc041000202140318485087e006c04f83311201006e01a804f099a006c010409f887e027c19887e8813f018c242809f0066008a04fc37114bd0106042800f000210fc0678331008102760198062813333ac1a08c8480c7018c000403f807e10fc1988906807f10fc01f409780121aa2031c063012e383404c83c30756346204cc063012e3834339409780c6025c68583a31a2a0724251842f1cd1025e03183b7075634140e483ab1a0a10bc2168c94812b06d425180f880ab040407f8054812710dc21f88028033080c00c408980be3712028c05706e20db4028400783b2001a010c0210629021e0f5800680e701cc00340858e9a001a040c02102a901fe45b800680fb0084054407b8042036a03acda7000d01c60108d7c80d32c1400340658c66001a031c34d000d01862fc800680bf17dc003405b8c72001a01ac0210069015e010816480a700844ad405180422562027c0210ff90136010897e808700841664041804221fa01fc021130900f60ef8006806712640034027804216c2005c0231011000e0a580b8800300f400e80270016052c0a88153188e30ac645804f004e002c0a58c4702a6322c0d18d29000233c401f8033007a007402081c91a3a344c20d85250005002e000803d047d0006003803d0002009c24c8235172a34a400583c11a1238341ab8015164d00ce2088cf1007e00f400e828300b6009c021813f025619440068c47029605140a48b95185600cc6454043804e06b40d28c470292322a01fc027019a03440a98c8a800700f400e8283004e062405580030792063c0a58b94807b00041188b951a52002c1e080f11a1234ac24f86351a4d0006003802700021d34307803f029605440a98c471856322c0d180e7008600f41198cf08087001c013803f0296311c0a88c2b193600043a6801d008234740288007003a0004694874d0b86128c6958d270a46004a01fc03f047900060008217047a010c68e8c9b0002009c0a58151188e30ac02680519a260d5406b404d804e052c62381511856054c6458001009a013e28f8068809b001c01384990b8612947068d2b057200c46844043836a000410b80430083001c01381b51a26126469482f1008214941d3814b02a2054c0358bf9036e34246238c2b19161a4c1c8838f07de04c2021c239012e14e2000c01d000e00fc02185f7045634a4591800f009a34241d38d1302b20002026c0070bee08ac013806b09322c8c00780d90e21010e003803f046633c40138153191603440a58c470346054461580e71a52326c01e82fd160a06f43388dfd1c661a240438bf9008234740218e0d1a260a1413b40438082187c30e8cf1004e054c64580d10296311c0d18d09080a0e9c2ab8d1302ee128c0e2839f1a4d0106003802709321a5c0da8d09074e344a01ec00701a2326c01e8d29004e12640ca802b19ae344c0ed8281074e07746848d1d0d2e087c5fc403f800e2e54013849903b234a400583c1005634242fb8073070611d40ef804f0c3a187c0854027800e0d340138d251c1a34241de8d28806304b41b880ae804f349468983b11a51008e011802105a20592011c02102ca0cb44964021804600841a3802703820104014c095135900860038043000e00c40bf802703a600fc026834b029e07041a38095000e05fc282803f00420d2c242881100a2215c5db808514ea00a2018c3470062010402989d505f60dc44a489da80a7001c01381c116a60d2a021c02703820d2c2428a62804f0d1c013836b00860db41b88041005300fc010802910322a144ea4029800e00fc010834b090a00a4401814d1331010e020800700460d1c013836b0c761a9c0188021135a27044278043086e0ee44c9811f005226ea013c0410046)) (q (ReplayFast.packedGroup 4 0x128c0a5801102a600140308075012e00042148411017a084c2a2830d061202e4119806500d2187c15b811702ee003467c80ef191900060028061096a000459c8009018204dc0cf813d03761514186830900220b84005806b04660684034861f01ba0d64012800f002e03b2005c00505fa2e745c08b7716f610640698293021d000e001800500c201d42c34003800a018c0058003000e0012005c0050016001c0028063029608cc184400b800a018403a8063001600345ce8cf91a6a052c0a88153189a30c464680e701a201a469b861f0026075c1b084cb0129004e0028c4d1a6a0bf468d829700f200d415282fa8023016402e8c42801f33dc1dc8cea801b002c031800500c201d40198485025a00c4057801f0c8a118c22282fa801700140308063000e01940a5830c800b006c0028063025e121403d85f1088a13342414005800a01ec005807f0c3a13e417a800d093e187c0da805f0c260044031847b01660e5c1d9805505920e34242870c801b00140058011002a08c41ba400b800a0044104807b003200340318033010e1214007823703ae0d8400086290c56159c04a80b700ee024c2268a7d0015003600c80630022054c118823500f600740008021082e004c1c98c43018a00340c14021800a004400c8231010e008404b808b007d) (ReplayFast.packedGroup 1 0x5000e018c000814b000a08ac1844001800a000403380068003001400380630006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25120 : (runProg 6 (evenMask 217) (s25120,get4 s25120 0) p25120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h36 h46 h48 h54 h58 h61 h63 h64 h76 h84 h92 h93 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u100 := (R u36 Z1818 36)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25120 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5008 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z892 84),Z5954,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1960,(R Z7011 u104 104),Z1960,Z1960⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z247,Z5350,Z247,Z247⟩,⟨(R u7 Z1132 7),(R (R Z6196 u28 28) u92 92),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2210 u171 171),(R (R Z7434 u28 28) u92 92),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3447⟩,⟨⟨(R u65 Z431 65),Z5496,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u31 Z1353 31),(R Z6486 u116 116),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u121 Z2548 121),(R Z7728 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4256⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5641,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1758,(R (R Z6783 u28 28) u92 92),Z1758,Z1758⟩,(R u63 Z2839 63),Z4459⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5206,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,Z6004,Z943,Z943⟩,⟨(R u7 Z1995 7),(R (R Z7072 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z309 7),Z5394,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1177 u95 95),(R Z6276 u104 104),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2310,(R Z7557 u104 104),Z2310,Z2310⟩,Z3545⟩,⟨⟨(R u76 Z481 76),(R (R Z5533 u93 93) u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 Z1542 126),(R (R (R Z6550 u28 28) u92 92) u104 104),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2619,(R (R Z7756 u28 28) u92 92),Z2619,Z2619⟩,Z4308⟩,⟨⟨(R u7 Z707 7),Z5741,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1817 u107 107),Z6859,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),Z4580⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5258,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z6060,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u48 (R u36 Z2048 36) 48),Z7232,(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,Z3318⟩,⟨⟨(R u71 Z333 71),(R Z5428 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1223,Z6348,Z1223,Z1223⟩,⟨(R u126 Z2391 126),(R Z7613 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3868⟩,⟨⟨(R u76 Z573 76),(R (R Z5562 u93 93) u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u31 Z1614 31),(R Z6634 u104 104),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2667,(R (R Z7810 u104 104) u116 116),Z2667,Z2667⟩,(R Z4372 u93 93)⟩,⟨⟨Z758,Z5780,Z758,Z758⟩,⟨(R u36 Z1834 36),(R (R Z6907 u28 28) u92 92),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u121 Z2949 121),Z4684⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5301,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,Z6120,Z1082,Z1082⟩,⟨Z2151,Z7331,Z2151,Z2151⟩,Z3382⟩,⟨⟨(R u71 Z368 71),Z5462,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),Z6424,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7668 u104 104),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4116⟩,⟨⟨Z620,Z5611,Z620,Z620⟩,⟨(R u65 Z1700 65),(R Z6686 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2809 126),(R Z7847 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4414 u93 93)⟩,⟨⟨(R u1 Z830 1),Z5825,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1902,Z6965,Z1902,Z1902⟩,(R u126 (R u121 Z2996 121) 126),Z4955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5018,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z903 84),Z5968,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1973 u104 104),Z7024,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z3118 u116 116)⟩,⟨⟨Z269,Z5371,Z269,Z269⟩,⟨(R u7 Z1141 7),Z6224,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2244 36),(R (R Z7447 u28 28) u92 92),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3471⟩,⟨⟨Z459,(R Z5503 u117 117),Z459,Z459⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z6496 u28 28) u92 92),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2576,(R (R (R Z7743 u28 28) u92 92) u104 104),Z2576,Z2576⟩,Z4264⟩,⟨⟨Z680,(R Z5647 u117 117),Z680,Z680⟩,⟨(R Z1762 u100 100),Z6817,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2873 u117 117) u127 127),Z4524⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5222 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z950 84),(R Z6012 u104 104),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2018 71),(R (R Z7131 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z320 71),Z5410,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1203 u20 20),Z6292,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7577,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3610⟩,⟨⟨Z485,(R (R Z5538 u93 93) u117 117),Z485,Z485⟩,⟨(R u31 Z1554 31),(R (R (R Z6562 u28 28) u92 92) u116 116),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2631,(R (R (R (R Z7761 u28 28) u92 92) u104 104) u116 116),Z2631,Z2631⟩,Z4320⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5753 u107 107),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u36 Z1822 36),(R Z6867 u116 116),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R Z2926 u116 116),(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5265,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,Z6076,Z1044,Z1044⟩,⟨(R u57 Z2091 57),(R (R Z7253 u28 28) u92 92),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3323⟩,⟨⟨(R u7 Z338 7),(R Z5434 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1227 84),(R (R Z6364 u28 28) u92 92),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u48 Z2402 48),Z7631,(R u48 Z2402 48),(R u48 Z2402 48)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u76 Z579 76),(R (R Z5577 u93 93) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1655 u92 92) u95 95),(R Z6648 u116 116),(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨(R u36 Z2674 36),(R Z7823 u104 104),(R u36 Z2674 36),(R u36 Z2674 36)⟩,(R Z4391 u93 93)⟩,⟨⟨Z787,Z5786,Z787,Z787⟩,⟨(R u36 Z1838 36),Z6919,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u121 Z2954 121),(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5318 u107 107),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6144,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z7354 u28 28) u92 92),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3388⟩,⟨⟨(R u1 Z392 1),Z5470,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6444 u116 116),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R Z7685 u116 116),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,Z4203⟩,⟨⟨Z626,Z5615,Z626,Z626⟩,⟨Z1706,(R Z6694 u116 116),Z1706,Z1706⟩,(R u126 Z2816 126),Z4432⟩,⟨⟨(R u65 Z847 65),(R Z5832 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1921 u117 117),(R (R Z6972 u28 28) u92 92),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u63 (R u57 Z3019 57) 63),Z4963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5026 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z908,Z5980,Z908,Z908⟩,⟨Z1977,Z7035,Z1977,Z1977⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z291,Z5379,Z291,Z291⟩,⟨(R u7 Z1148 7),Z6240,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u48 (R u36 Z2253 36) 48),(R (R Z7502 u28 28) u92 92),(R u48 (R u36 Z2253 36) 48),(R u48 (R u36 Z2253 36) 48)⟩,Z3500⟩,⟨⟨(R u76 Z470 76),(R (R Z5512 u93 93) u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1392 u92 92) u95 95),Z6518,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z7747 u28 28) u92 92),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4295⟩,⟨⟨Z689,(R Z5713 u117 117),Z689,Z689⟩,⟨(R u36 Z1770 36),(R (R Z6840 u28 28) u92 92),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R (R Z2877 u117 117) u127 127),Z4543⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5231 u93 93) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z999 84),Z6028,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2023 71),(R (R Z7136 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u63 (R u31 Z3229 31) 63)⟩,⟨⟨(R u71 Z325 71),(R Z5418 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1209 84),Z6308,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2342,(R (R Z7590 u28 28) u92 92),Z2342,Z2342⟩,Z3663⟩,⟨⟨(R Z514 u12 12),(R Z5548 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z6602,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2658,(R (R Z7765 u28 28) u92 92),Z2658,Z2658⟩,(R Z4336 u107 107)⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z5762,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u36 Z1826 36),(R Z6879 u116 116),(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R (R Z2930 u104 104) u116 116),Z4631⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5275,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1070 u93 93),Z6086,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2099 57),Z7294,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3351⟩,⟨⟨(R u7 Z342 7),(R Z5439 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),Z6392,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z7639,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z4084⟩,⟨⟨(R u76 Z587 76),(R (R Z5582 u93 93) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1659,Z6658,Z1659,Z1659⟩,⟨(R u36 Z2683 36),Z7831,(R u36 Z2683 36),(R u36 Z2683 36)⟩,(R Z4404 u93 93)⟩,⟨⟨Z798,(R Z5794 u107 107),Z798,Z798⟩,⟨Z1885,Z6929,Z1885,Z1885⟩,(R u121 Z2958 121),Z4704⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5325,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1112,Z6160,Z1112,Z1112⟩,⟨Z2180,Z7380,Z2180,Z2180⟩,Z3424⟩,⟨⟨(R u65 Z415 65),(R Z5476 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,(R (R Z6456 u28 28) u92 92),Z1331,Z1331⟩,⟨Z2507,(R (R (R Z7692 u28 28) u92 92) u104 104),Z2507,Z2507⟩,Z4216⟩,⟨⟨(R Z649 u93 93),(R (R Z5621 u107 107) u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u36 Z1726 36),(R Z6712 u116 116),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2826,Z4440⟩,⟨⟨(R u65 Z856 65),Z5854,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,Z6979,Z1925,Z1925⟩,(R u63 (R u57 Z3030 57) 63),(R Z4971 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5044,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,(R (R Z5990 u28 28) u92 92),Z928,Z928⟩,⟨(R u7 Z1987 7),(R (R Z7058 u28 28) u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3199 126)⟩,⟨⟨Z296,(R (R Z5386 u107 107) u117 117),Z296,Z296⟩,⟨(R u71 Z1165 71),(R (R Z6256 u28 28) u92 92),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2284 76),Z7518,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3517⟩,⟨⟨(R u76 Z477 76),(R (R Z5517 u93 93) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u31 Z1461 31),(R (R Z6538 u28 28) u92 92),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R Z2610 u116 116),(R (R (R Z7752 u28 28) u92 92) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4303⟩,⟨⟨Z702,(R Z5722 u107 107),Z702,Z702⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z6845 u28 28) u92 92),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z2888,Z4560⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5238 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z6044,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u36 Z2042 36),(R (R Z7192 u28 28) u92 92),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z329 71),(R Z5423 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1217,(R Z6332 u104 104),Z1217,Z1217⟩,⟨Z2347,(R (R Z7594 u28 28) u92 92),Z2347,Z2347⟩,Z3756⟩,⟨⟨(R u76 Z520 76),(R (R Z5554 u93 93) u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z6620,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R Z2662 u116 116),(R Z7798 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4356 u117 117)⟩,⟨⟨(R u71 Z742 71),Z5766,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1830 36),Z6895,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u57 Z2945 57),Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5283 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z6100,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2126 121),Z7304,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3373⟩,⟨⟨(R u71 Z362 71),Z5456,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1265 121),Z6408,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R Z7648 u28 28) u92 92),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z4103⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5602,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u65 Z1692 65),(R Z6674 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7841,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z5809 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1895,Z6940,Z1895,Z1895⟩,(R u121 Z2962 121),Z4935⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5342,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,Z6180,Z1125,Z1125⟩,⟨Z2187,(R Z7393 u116 116),Z2187,Z2187⟩,Z3441⟩,⟨⟨(R u65 Z424 65),(R Z5484 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1339,Z6472,Z1339,Z1339⟩,⟨(R u121 Z2535 121),(R (R Z7696 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4236⟩,⟨⟨Z653,(R Z5628 u117 117),Z653,Z653⟩,⟨Z1746,Z6758,Z1746,Z1746⟩,(R u63 Z2830 63),Z4452⟩,⟨⟨Z873,Z5860,Z873,Z873⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z6996 u28 28) u92 92) u104 104),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u121 Z3048 121),Z4983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5009,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z894 84),Z5956,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1969,Z7016,Z1969,Z1969⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z263,Z5363,Z263,Z263⟩,⟨(R u7 Z1135 7),Z6208,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2212 u171 171),Z7437,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3449⟩,⟨⟨Z436,Z5497,Z436,Z436⟩,⟨(R u31 Z1358 31),(R Z6488 u116 116),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R Z2556 u117 117),Z7731,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4259 u93 93)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5643 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1759 u100 100),Z6806,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u63 Z2840 63),Z4460⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5211,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z945 84),Z6006,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1996 7),Z7076,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z317 7),Z5395,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,Z6278,Z1182,Z1182⟩,⟨Z2313,(R (R Z7568 u28 28) u92 92),Z2313,Z2313⟩,Z3546⟩,⟨⟨(R u76 Z482 76),(R Z5534 u93 93),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u126 Z1544 126),(R (R (R Z6552 u28 28) u92 92) u104 104),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2620,(R (R (R Z7757 u28 28) u92 92) u116 116),Z2620,Z2620⟩,(R Z4315 u93 93)⟩,⟨⟨(R u7 Z710 7),Z5745,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1819 36),(R Z6861 u116 116),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),Z4584⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5259 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z6064 u28 28) u92 92),Z1023,Z1023⟩,⟨Z2083,(R (R Z7250 u28 28) u92 92),Z2083,Z2083⟩,Z3319⟩,⟨⟨(R u7 Z335 7),(R Z5429 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1224,Z6352,Z1224,Z1224⟩,⟨(R u126 Z2393 126),Z7617,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z4056⟩,⟨⟨(R u76 Z574 76),(R Z5563 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6636 u104 104),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u36 Z2669 36),(R Z7813 u116 116),(R u36 Z2669 36),(R u36 Z2669 36)⟩,(R Z4380 u93 93)⟩,⟨⟨(R u48 Z774 48),Z5781,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u36 Z1835 36),Z6911,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u121 Z2950 121),Z4686⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5305,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,Z6124,Z1088,Z1088⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7332,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3384⟩,⟨⟨(R Z386 u104 104),Z5465,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1282 u93 93),Z6428,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u48 Z2459 48),Z7672,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z4192⟩,⟨⟨Z621,Z5612,Z621,Z621⟩,⟨(R u65 Z1701 65),(R Z6688 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2812 126),(R Z7849 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4415 u93 93)⟩,⟨⟨(R u65 Z840 65),Z5826,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1908,Z6968,Z1908,Z1908⟩,(R u126 (R u121 Z2997 121) 126),(R Z4957 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5019,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z904 84),Z5972,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1974 u104 104),Z7026,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z270,(R Z5373 u107 107),Z270,Z270⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z6228 u116 116),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2245,(R (R (R Z7448 u28 28) u92 92) u104 104),Z2245,Z2245⟩,Z3472⟩,⟨⟨(R Z462 u12 12),(R Z5504 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1389 u92 92) u95 95),Z6508,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z7744 u28 28) u92 92),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4276⟩,⟨⟨Z681,(R Z5648 u117 117),Z681,Z681⟩,⟨(R Z1764 u100 100),(R (R Z6819 u28 28) u92 92),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R Z2874 u117 117),Z4532⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5224 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z952 84),Z6020,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2019 71),(R (R (R Z7132 u28 28) u92 92) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z321 71),(R Z5412 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1205 u20 20),Z6296,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7581,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3613⟩,⟨⟨Z486,(R Z5540 u93 93),Z486,Z486⟩,⟨(R u31 Z1555 31),(R (R (R Z6564 u28 28) u92 92) u116 116),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2632,(R (R (R Z7762 u28 28) u92 92) u104 104),Z2632,Z2632⟩,Z4328⟩,⟨⟨(R u7 Z720 7),(R (R Z5757 u107 107) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1823 36),Z6871,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R (R Z2927 u104 104) u116 116),(R Z4612 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5266,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,Z6080,Z1046,Z1046⟩,⟨(R u57 Z2093 57),(R (R Z7254 u28 28) u92 92),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3324⟩,⟨⟨(R u7 Z339 7),Z5435,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1228,Z6370,Z1228,Z1228⟩,⟨(R u63 (R u48 Z2404 48) 63),(R (R Z7633 u28 28) u92 92),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,(R Z4068 u93 93)⟩,⟨⟨(R u76 Z581 76),(R Z5578 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1656 u95 95),Z6650,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2677,(R (R Z7825 u104 104) u116 116),Z2677,Z2677⟩,(R Z4392 u93 93)⟩,⟨⟨(R u76 Z790 76),(R Z5790 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1871,Z6920,Z1871,Z1871⟩,(R u121 Z2955 121),Z4699⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z5319,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1103,Z6148,Z1103,Z1103⟩,⟨Z2164,(R (R Z7356 u28 28) u92 92),Z2164,Z2164⟩,Z3412⟩,⟨⟨(R u1 Z398 1),Z5471,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6446,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R Z7689 u28 28) u92 92),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,Z4204⟩,⟨⟨Z629,(R Z5617 u107 107),Z629,Z629⟩,⟨Z1712,Z6700,Z1712,Z1712⟩,(R u126 Z2818 126),(R Z4435 u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z5833 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1922 u117 117),Z6975,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u57 Z3021 57),Z4964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5027 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,Z5982,Z909,Z909⟩,⟨(R u7 Z1981 7),Z7037,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3195 126)⟩,⟨⟨Z293,Z5380,Z293,Z293⟩,⟨(R u31 (R u7 Z1149 7) 31),Z6244,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u48 Z2254 48),Z7505,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3501⟩,⟨⟨Z472,(R Z5513 u93 93),Z472,Z472⟩,⟨(R Z1393 u95 95),Z6524,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2596,(R (R (R Z7749 u28 28) u92 92) u104 104),Z2596,Z2596⟩,Z4296⟩,⟨⟨Z699,Z5714,Z699,Z699⟩,⟨(R u36 Z1773 36),(R (R Z6841 u28 28) u92 92),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2878,Z4544⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5233 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1002 84),Z6032,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z2024 u104 104),(R Z7168 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 (R u31 Z3230 31) 63)⟩,⟨⟨(R u71 Z326 71),(R Z5420 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1212,(R (R Z6312 u28 28) u92 92),Z1212,Z1212⟩,⟨Z2344,(R (R Z7591 u28 28) u92 92),Z2344,Z2344⟩,Z3666⟩,⟨⟨(R Z515 u12 12),(R Z5549 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z6604,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨Z2659,(R (R (R Z7766 u28 28) u92 92) u116 116),Z2659,Z2659⟩,Z4340⟩,⟨⟨(R u71 Z733 71),Z5763,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1827 36),Z6882,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u57 Z2939 57),Z4632⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5277 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1072 u117 117),Z6092,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2115 121),Z7295,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3353⟩,⟨⟨(R u7 Z343 7),Z5441,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1242 57),(R Z6394 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R (R Z7645 u28 28) u92 92),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,(R Z4088 u107 107)⟩,⟨⟨(R u76 Z590 76),(R Z5584 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u1 Z1666 1),Z6664,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2731,(R Z7834 u104 104),Z2731,Z2731⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u76 Z801 76),(R (R Z5803 u107 107) u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1888,Z6931,Z1888,Z1888⟩,(R u121 Z2959 121),(R Z4712 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5331 u93 93) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,Z6168,Z1118,Z1118⟩,⟨Z2183,Z7382,Z2183,Z2183⟩,Z3425⟩,⟨⟨(R u65 Z418 65),(R Z5479 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1336 u92 92),Z6462,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u57 Z2509 57),(R (R Z7693 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4224⟩,⟨⟨(R Z650 u93 93),(R Z5622 u107 107),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1729,Z6724,Z1729,Z1729⟩,(R u63 Z2827 63),Z4447⟩,⟨⟨Z859,Z5855,Z859,Z859⟩,⟨Z1928,Z6981,Z1928,Z1928⟩,(R u63 (R u57 Z3031 57) 63),(R Z4973 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5045,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R (R Z5992 u28 28) u92 92),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1990 7),Z7062,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3200 126)⟩,⟨⟨Z297,(R Z5387 u107 107),Z297,Z297⟩,⟨(R u71 Z1167 71),Z6264,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z7526 u28 28) u92 92) u104 104),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z3519⟩,⟨⟨(R u76 Z478 76),(R Z5518 u93 93),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z6542 u28 28) u92 92),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2611,(R (R Z7753 u28 28) u92 92),Z2611,Z2611⟩,Z4304⟩,⟨⟨Z703,(R Z5723 u107 107),Z703,Z703⟩,⟨(R Z1814 u100 100),(R (R (R Z6846 u28 28) u92 92) u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2897,Z4568⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5239,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6048,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u48 Z2044 48),Z7199,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z330 71),(R Z5425 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1219 84),Z6334,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u126 Z2380 126),(R (R (R Z7595 u28 28) u92 92) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3823⟩,⟨⟨(R u76 Z522 76),(R (R Z5557 u93 93) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z6622 u116 116),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R Z2663 u116 116),Z7799,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4360⟩,⟨⟨(R u71 Z746 71),Z5776,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1831 36),Z6900,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u57 Z2946 57),Z4675⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5289,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,Z6104,Z1076,Z1076⟩,⟨(R u121 Z2128 121),(R (R Z7322 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3375⟩,⟨⟨(R u71 Z363 71),Z5459,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1270 121),(R (R Z6410 u28 28) u92 92),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R Z7649 u28 28) u92 92),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z4104⟩,⟨⟨Z599,Z5605,Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z6680 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7843 u104 104),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4411 u93 93)⟩,⟨⟨(R u1 Z817 1),(R (R Z5811 u107 107) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,Z6955,Z1897,Z1897⟩,(R u121 Z2963 121),Z4950⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5343 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,Z6184,Z1126,Z1126⟩,⟨Z2188,Z7396,Z2188,Z2188⟩,Z3443⟩,⟨⟨(R u65 Z427 65),Z5485,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1340 u92 92),(R Z6476 u104 104),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u121 Z2541 121),Z7717,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4240 u117 117)⟩,⟨⟨Z654,Z5629,Z654,Z654⟩,⟨Z1755,(R (R Z6769 u28 28) u92 92),Z1755,Z1755⟩,(R u63 Z2833 63),(R Z4453 u117 117)⟩,⟨⟨Z882,(R Z5864 u117 117),Z882,Z882⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z6997 u28 28) u92 92),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u121 Z3059 121),(R Z4987 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5010,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,Z5960,Z897,Z897⟩,⟨(R Z1971 u104 104),Z7019,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z267,Z5367,Z267,Z267⟩,⟨(R u31 (R u7 Z1137 7) 31),Z6212,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2242,(R (R Z7445 u28 28) u92 92),Z2242,Z2242⟩,Z3469⟩,⟨⟨Z440,(R Z5499 u117 117),Z440,Z440⟩,⟨(R u31 Z1360 31),Z6492,(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨Z2560,(R (R Z7741 u28 28) u92 92),Z2560,Z2560⟩,(R Z4260 u93 93)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5644,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1760 u100 100),(R (R Z6808 u28 28) u92 92),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2857,Z4461⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5213 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z947 84),Z6008,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1997 7),Z7081,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z318 71),Z5406,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1191,Z6284,Z1191,Z1191⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7571,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3550⟩,⟨⟨Z483,(R Z5536 u93 93),Z483,Z483⟩,⟨(R u126 Z1545 126),(R (R Z6554 u28 28) u92 92),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2623,(R (R (R Z7759 u28 28) u92 92) u104 104),Z2623,Z2623⟩,(R Z4316 u93 93)⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5748 u117 117),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u36 Z1820 36),(R Z6864 u104 104),(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2913,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5262,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,Z6070,Z1032,Z1032⟩,⟨(R u57 Z2086 57),(R (R Z7251 u28 28) u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3320⟩,⟨⟨(R u7 Z336 7),Z5432,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1225 84),Z6356,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u126 Z2394 126),Z7622,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z4060⟩,⟨⟨(R u76 Z576 76),(R Z5564 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1653 u92 92) u95 95),Z6644,(R (R Z1653 u92 92) u95 95),(R (R Z1653 u92 92) u95 95)⟩,⟨Z2671,(R Z7817 u116 116),Z2671,Z2671⟩,(R (R Z4387 u93 93) u107 107)⟩,⟨⟨(R Z779 u12 12),(R Z5783 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1836 36),Z6916,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u121 Z2951 121),Z4688⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5308 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6128,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z7333 u28 28) u92 92),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3385⟩,⟨⟨Z387,Z5467,Z387,Z387⟩,⟨Z1288,(R Z6432 u104 104),Z1288,Z1288⟩,⟨(R u48 Z2463 48),(R Z7679 u104 104),(R u48 Z2463 48),(R u48 Z2463 48)⟩,(R Z4199 u93 93)⟩,⟨⟨Z623,(R Z5613 u117 117),Z623,Z623⟩,⟨(R u65 Z1703 65),Z6690,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2813 126),(R Z7851 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4416 u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5828 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1919,Z6970,Z1919,Z1919⟩,(R u126 (R u121 Z2998 121) 126),Z4958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5021 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z905 84),Z5974,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1975,(R Z7027 u104 104),Z1975,Z1975⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z288,Z5374,Z288,Z288⟩,⟨(R u7 Z1145 7),Z6232,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 (R u36 Z2247 36) 48),(R (R Z7452 u28 28) u92 92),(R u48 (R u36 Z2247 36) 48),(R u48 (R u36 Z2247 36) 48)⟩,Z3488⟩,⟨⟨(R u76 Z467 76),Z5506,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1390 u92 92) u95 95),Z6512,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7745 u28 28) u92 92),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4280 u107 107)⟩,⟨⟨Z683,Z5650,Z683,Z683⟩,⟨Z1765,Z6822,Z1765,Z1765⟩,(R (R Z2875 u117 117) u127 127),Z4536⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5227 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R Z6022 u116 116),Z969,Z969⟩,⟨(R u71 Z2021 71),(R (R Z7133 u28 28) u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z322 71),(R Z5413 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1206,Z6300,Z1206,Z1206⟩,⟨Z2336,Z7587,Z2336,Z2336⟩,Z3645⟩,⟨⟨Z491,(R (R Z5542 u93 93) u107 107),Z491,Z491⟩,⟨(R u63 (R u31 Z1557 31) 63),(R (R Z6566 u28 28) u92 92),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2655,(R (R Z7763 u28 28) u92 92),Z2655,Z2655⟩,Z4332⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5758 u107 107),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u36 Z1824 36),(R Z6874 u104 104),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R Z2928 u104 104),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5269,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1047,(R Z6082 u104 104),Z1047,Z1047⟩,⟨(R u57 Z2095 57),(R (R Z7256 u28 28) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3325⟩,⟨⟨(R u7 Z340 7),Z5437,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1232,Z6374,Z1232,Z1232⟩,⟨(R u63 (R u48 Z2407 48) 63),Z7636,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z4071⟩,⟨⟨(R u76 Z583 76),(R Z5579 u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1657 u92 92) u95 95),Z6652,(R (R Z1657 u92 92) u95 95),(R (R Z1657 u92 92) u95 95)⟩,⟨(R u36 Z2678 36),(R Z7826 u104 104),(R u36 Z2678 36),(R u36 Z2678 36)⟩,(R Z4400 u93 93)⟩,⟨⟨(R u76 Z795 76),(R Z5791 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1874,(R (R Z6922 u28 28) u92 92),Z1874,Z1874⟩,(R u121 Z2956 121),Z4700⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z5323 u117 117),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1105,(R Z6152 u104 104),Z1105,Z1105⟩,⟨Z2171,(R (R Z7358 u28 28) u92 92),Z2171,Z2171⟩,Z3415⟩,⟨⟨(R u1 Z404 1),(R Z5473 u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6448,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R Z7690 u28 28) u92 92),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,Z4210⟩,⟨⟨Z632,(R Z5619 u107 107),Z632,Z632⟩,⟨(R u36 Z1723 36),(R Z6704 u116 116),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R Z2821 u117 117),(R Z4436 u107 107)⟩,⟨⟨(R u65 Z851 65),Z5835,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1923 u117 117),Z6976,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u57 Z3022 57),(R Z4966 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5030,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z915,Z5984,Z915,Z915⟩,⟨(R u7 Z1984 7),Z7055,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3197 126)⟩,⟨⟨Z294,(R Z5382 u107 107),Z294,Z294⟩,⟨(R u71 Z1158 71),Z6248,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2256 36),Z7508,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3503⟩,⟨⟨Z473,(R Z5515 u93 93),Z473,Z473⟩,⟨(R u31 Z1458 31),(R Z6528 u116 116),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R Z2607 u116 116),(R (R Z7750 u28 28) u92 92),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4299 u117 117)⟩,⟨⟨Z700,Z5715,Z700,Z700⟩,⟨Z1791,(R (R (R Z6843 u28 28) u92 92) u104 104),Z1791,Z1791⟩,Z2884,Z4548⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5236,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1008 84),Z6036,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u48 (R u36 Z2035 36) 48),Z7173,(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨(R u71 Z327 71),(R Z5421 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1213 84),Z6324,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2345,(R (R (R Z7592 u28 28) u92 92) u104 104),Z2345,Z2345⟩,Z3668⟩,⟨⟨(R Z518 u12 12),(R (R Z5551 u93 93) u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z6610 u104 104),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R Z2660 u116 116),(R (R Z7767 u28 28) u92 92),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4348⟩,⟨⟨(R u71 Z736 71),(R Z5764 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1828 36),Z6889,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u57 Z2940 57),(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5281 u107 107) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z6094 u116 116),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2117 121),(R (R Z7297 u28 28) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3357⟩,⟨⟨(R u7 Z344 7),Z5454,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1244 57),Z6400,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u63 Z2413 63),(R (R Z7646 u28 28) u92 92),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z4092⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5598,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u1 Z1672 1),(R Z6668 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,(R Z7838 u116 116),Z2735,Z2735⟩,(R (R Z4406 u93 93) u117 117)⟩,⟨⟨(R Z808 u112 112),(R Z5804 u107 107),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1893,Z6934,Z1893,Z1893⟩,(R u121 Z2960 121),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5336 u93 93) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,Z6172,Z1123,Z1123⟩,⟨Z2185,(R Z7388 u104 104),Z2185,Z2185⟩,Z3427⟩,⟨⟨(R u65 Z421 65),Z5482,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1337 u92 92),Z6466,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u57 Z2512 57),(R (R Z7694 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4231⟩,⟨⟨(R Z651 u93 93),(R Z5623 u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1743,Z6741,Z1743,Z1743⟩,Z2828,Z4448⟩,⟨⟨Z864,(R Z5857 u117 117),Z864,Z864⟩,⟨Z1931,Z6988,Z1931,Z1931⟩,(R u57 Z3032 57),(R Z4977 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5052 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z5998,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1992 7),Z7067,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3201 126)⟩,⟨⟨Z298,(R Z5388 u107 107),Z298,Z298⟩,⟨(R u71 Z1171 71),Z6268,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2295,(R (R Z7527 u28 28) u92 92),Z2295,Z2295⟩,Z3521⟩,⟨⟨(R u76 Z479 76),(R Z5519 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 Z1539 126),(R (R Z6544 u28 28) u92 92),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2612 u116 116),(R (R (R Z7754 u28 28) u92 92) u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4305⟩,⟨⟨Z704,Z5729,Z704,Z704⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z6847 u28 28) u92 92),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),Z4571⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5243 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z6052,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u48 Z2045 48),(R (R Z7217 u28 28) u92 92),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z331 71),(R Z5426 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1220 84),Z6340,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u126 Z2382 126),(R (R Z7596 u28 28) u92 92),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3854⟩,⟨⟨(R u76 Z525 76),(R Z5560 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u31 Z1574 31),Z6628,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R Z2664 u116 116),(R Z7801 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4364⟩,⟨⟨(R u71 Z749 71),Z5777,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1832 36),Z6901,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u57 Z2947 57),(R Z4680 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5290,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,Z6108,Z1077,Z1077⟩,⟨Z2136,Z7325,Z2136,Z2136⟩,Z3376⟩,⟨⟨(R u71 Z365 71),(R Z5460 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1271 121),(R (R Z6412 u28 28) u92 92),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2451 u112 112) u127 127),(R (R Z7651 u28 28) u92 92),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,(R Z4108 u117 117)⟩,⟨⟨Z609,Z5606,Z609,Z609⟩,⟨(R u65 Z1695 65),(R (R Z6682 u104 104) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7844 u104 104) u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4412 u93 93)⟩,⟨⟨(R u1 Z823 1),(R (R Z5812 u107 107) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1898,(R (R Z6961 u28 28) u92 92),Z1898,Z1898⟩,(R u121 Z2964 121),(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5344,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,Z6188,Z1127,Z1127⟩,⟨Z2198,(R (R Z7413 u28 28) u92 92),Z2198,Z2198⟩,Z3445⟩,⟨⟨(R u65 Z428 65),Z5486,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,Z6478,Z1341,Z1341⟩,⟨(R u121 Z2542 121),(R Z7723 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4244⟩,⟨⟨Z657,Z5630,Z657,Z657⟩,⟨Z1756,Z6772,Z1756,Z1756⟩,(R u63 Z2836 63),(R Z4455 u117 117)⟩,⟨⟨Z884,Z5866,Z884,Z884⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z6998 u28 28) u92 92),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R (R Z3069 u107 107) u127 127),Z4988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5012 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z901 84),Z5964,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1972 u104 104),Z7021,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z268,Z5370,Z268,Z268⟩,⟨(R u7 Z1139 7),(R Z6216 u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u48 Z2243 48),(R (R Z7446 u28 28) u92 92),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3470⟩,⟨⟨Z446,Z5500,Z446,Z446⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z6494 u28 28) u92 92),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2563,(R (R Z7742 u28 28) u92 92),Z2563,Z2563⟩,Z4263⟩,⟨⟨Z679,Z5645,Z679,Z679⟩,⟨(R Z1761 u100 100),Z6812,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2872 u117 117) u127 127),Z4464⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5220,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z948 84),(R Z6010 u104 104),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2016 71),(R (R Z7097 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z319 71),Z5409,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1197,(R Z6288 u116 116),Z1197,Z1197⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7572,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3609⟩,⟨⟨Z484,(R Z5537 u93 93),Z484,Z484⟩,⟨(R u126 Z1546 126),(R (R Z6560 u28 28) u92 92),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2626,(R (R (R Z7760 u28 28) u92 92) u104 104),Z2626,Z2626⟩,Z4319⟩,⟨⟨(R u7 Z716 7),Z5750,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1821 36),Z6865,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R (R Z2925 u104 104) u116 116),(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5263,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,Z6074,Z1038,Z1038⟩,⟨(R u57 Z2089 57),(R (R (R Z7252 u28 28) u92 92) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3321⟩,⟨⟨(R u7 Z337 7),Z5433,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1226 84),Z6360,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2401,(R Z7626 u104 104),Z2401,Z2401⟩,Z4064⟩,⟨⟨(R u76 Z577 76),(R Z5575 u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1654 u92 92) u95 95),(R Z6646 u116 116),(R (R Z1654 u92 92) u95 95),(R (R Z1654 u92 92) u95 95)⟩,⟨(R u36 Z2672 36),Z7822,(R u36 Z2672 36),(R u36 Z2672 36)⟩,(R (R Z4388 u93 93) u107 107)⟩,⟨⟨(R u76 Z785 76),(R Z5784 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u36 Z1837 36),Z6917,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u121 Z2953 121),(R Z4695 u117 117)⟩⟩,⟨⟨⟨Z141,Z5310,Z141,Z141⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z6132 u28 28) u92 92),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z7343 u28 28) u92 92),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3386⟩,⟨⟨(R u1 Z389 1),(R Z5469 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z6440,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R u48 Z2472 48),(R Z7681 u104 104),(R u48 Z2472 48),(R u48 Z2472 48)⟩,(R Z4200 u93 93)⟩,⟨⟨Z625,Z5614,Z625,Z625⟩,⟨(R u65 Z1704 65),Z6692,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2815 126),Z4428⟩,⟨⟨(R u65 Z845 65),Z5829,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1920 u117 117),Z6971,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3018,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5025 u107 107) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z906 84),Z5976,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1976 u104 104),(R Z7032 u116 116),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z289,Z5376,Z289,Z289⟩,⟨(R u31 (R u7 Z1146 7) 31),Z6236,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u48 Z2248 48),Z7483,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3498⟩,⟨⟨(R u76 Z469 76),(R Z5511 u93 93),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1391 u92 92),(R Z6516 u104 104),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z7746 u28 28) u92 92) u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4284⟩,⟨⟨Z686,Z5709,Z686,Z686⟩,⟨(R u36 Z1767 36),Z6828,(R u36 Z1767 36),(R u36 Z1767 36)⟩,(R Z2876 u127 127),(R Z4539 u117 117)⟩⟩,⟨⟨⟨Z35,(R Z5229 u93 93),Z35,Z35⟩,⟨(R u84 Z997 84),Z6026,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2022 71),(R (R Z7134 u28 28) u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3210 126)⟩,⟨⟨(R u71 Z324 71),Z5415,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1207 u20 20),Z6304,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2339,(R (R Z7589 u28 28) u92 92),Z2339,Z2339⟩,Z3661⟩,⟨⟨Z493,(R Z5545 u93 93),Z493,Z493⟩,⟨(R u31 Z1558 31),(R (R Z6568 u28 28) u92 92),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2657,(R (R (R Z7764 u28 28) u92 92) u116 116),Z2657,Z2657⟩,(R Z4334 u107 107)⟩,⟨⟨(R u7 Z723 7),(R Z5759 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1825 36),(R (R Z6876 u104 104) u116 116),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R (R Z2929 u104 104) u116 116),Z4628⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5274,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,(R Z6084 u104 104),Z1049,Z1049⟩,⟨(R u57 Z2097 57),(R Z7283 u104 104),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3326⟩,⟨⟨(R u7 Z341 7),Z5438,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,(R Z6382 u104 104),Z1235,Z1235⟩,⟨(R u48 Z2408 48),Z7637,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z4072⟩,⟨⟨(R u76 Z585 76),(R (R Z5581 u93 93) u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1658 u92 92),(R Z6656 u104 104),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u36 Z2680 36),(R Z7828 u116 116),(R u36 Z2680 36),(R u36 Z2680 36)⟩,(R Z4403 u93 93)⟩,⟨⟨(R u76 Z796 76),(R Z5793 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1879,Z6926,Z1879,Z1879⟩,(R u121 Z2957 121),Z4703⟩⟩,⟨⟨⟨Z194,Z5324,Z194,Z194⟩,⟨Z1108,Z6154,Z1108,Z1108⟩,⟨Z2177,(R (R Z7359 u28 28) u92 92),Z2177,Z2177⟩,Z3422⟩,⟨⟨(R u1 Z405 1),(R Z5475 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6452,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R Z7691 u28 28) u92 92),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,Z4212⟩,⟨⟨(R Z646 u93 93),(R Z5620 u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u36 Z1724 36),Z6708,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2825,Z4439⟩,⟨⟨(R u65 Z854 65),(R Z5853 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z6978,Z1924,Z1924⟩,(R u63 (R u57 Z3029 57) 63),(R Z4968 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5033,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,Z5988,Z917,Z917⟩,⟨(R u7 Z1986 7),Z7056,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3198 126)⟩,⟨⟨Z295,(R Z5384 u107 107),Z295,Z295⟩,⟨(R u71 Z1161 71),Z6252,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u48 (R u36 Z2259 36) 48),Z7511,(R u48 (R u36 Z2259 36) 48),(R u48 (R u36 Z2259 36) 48)⟩,Z3505⟩,⟨⟨Z476,(R Z5516 u93 93),Z476,Z476⟩,⟨(R u31 Z1459 31),Z6532,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R Z2608 u116 116),(R (R Z7751 u28 28) u92 92),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4300 u117 117)⟩,⟨⟨Z701,(R Z5719 u107 107),Z701,Z701⟩,⟨Z1803,(R (R Z6844 u28 28) u92 92),Z1803,Z1803⟩,Z2885,(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5237,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1017 84) u92 92),Z6040,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u48 (R u36 Z2041 36) 48),(R (R Z7178 u28 28) u92 92),(R u48 (R u36 Z2041 36) 48),(R u48 (R u36 Z2041 36) 48)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z328 71),(R (R Z5422 u93 93) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1215 84),Z6328,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2346,(R (R Z7593 u28 28) u92 92),Z2346,Z2346⟩,Z3670⟩,⟨⟨Z519,(R (R Z5553 u93 93) u107 107),Z519,Z519⟩,⟨(R u63 (R u31 Z1566 31) 63),Z6614,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R Z2661 u116 116),(R (R (R Z7768 u28 28) u92 92) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4352⟩,⟨⟨(R u71 Z740 71),Z5765,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1829 36),(R (R Z6891 u28 28) u92 92),(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u57 Z2941 57),Z4640⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5282 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z6096 u116 116),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),Z7301,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3372⟩,⟨⟨(R u71 Z361 71),(R Z5455 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1245 57),Z6404,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z7647 u28 28) u92 92) u104 104),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z4100⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5599 u107 107),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u65 Z1689 65),Z6672,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2738,(R Z7840 u116 116),Z2738,Z2738⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z811,(R Z5805 u107 107),Z811,Z811⟩,⟨Z1894,(R (R Z6936 u28 28) u92 92),Z1894,Z1894⟩,(R u121 Z2961 121),Z4724⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5338 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,Z6176,Z1124,Z1124⟩,⟨Z2186,(R Z7389 u104 104),Z2186,Z2186⟩,Z3428⟩,⟨⟨(R u65 Z422 65),Z5483,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1338 u92 92),Z6468,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u57 Z2518 57),(R (R (R Z7695 u28 28) u92 92) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4232⟩,⟨⟨Z652,Z5627,Z652,Z652⟩,⟨Z1744,(R (R Z6754 u28 28) u92 92),Z1744,Z1744⟩,Z2829,Z4451⟩,⟨⟨Z871,(R Z5858 u117 117),Z871,Z871⟩,⟨Z1937,(R (R Z6995 u28 28) u92 92),Z1937,Z1937⟩,(R u121 Z3046 121),(R Z4982 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5054,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z942 u20 20),Z6002,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1993 7),Z7070,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z308 7),Z5391,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),Z6272,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2306,(R (R (R Z7529 u28 28) u92 92) u116 116),Z2306,Z2306⟩,Z3524⟩,⟨⟨(R u76 Z480 76),(R Z5532 u93 93),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u126 Z1541 126),(R (R Z6548 u28 28) u92 92),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2613,(R (R Z7755 u28 28) u92 92),Z2613,Z2613⟩,Z4307⟩,⟨⟨Z705,Z5730,Z705,Z705⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6858 u104 104),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5245,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z6056,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u48 (R u36 Z2047 36) 48),Z7227,(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨(R u71 Z332 71),(R (R Z5427 u93 93) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1221 84),(R Z6344 u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u126 Z2384 126),Z7612,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3866⟩,⟨⟨(R Z545 u107 107),(R Z5561 u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1606,Z6632,Z1606,Z1606⟩,⟨Z2665,(R Z7808 u104 104),Z2665,Z2665⟩,(R Z4371 u93 93)⟩,⟨⟨(R Z754 u95 95),(R Z5779 u117 117),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u36 Z1833 36),Z6905,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z4683⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5298,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,Z6112,Z1079,Z1079⟩,⟨Z2145,Z7329,Z2145,Z2145⟩,Z3378⟩,⟨⟨(R u71 Z366 71),Z5461,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),Z6422,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7667,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z4112⟩,⟨⟨Z615,(R Z5608 u107 107),Z615,Z615⟩,⟨(R u65 Z1698 65),(R (R Z6684 u104 104) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7845 u104 104),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4413 u93 93)⟩,⟨⟨(R u1 Z828 1),(R Z5814 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1899,Z6964,Z1899,Z1899⟩,(R u126 (R u121 Z2992 121) 126),Z4953⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5349,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,Z6192,Z1128,Z1128⟩,⟨Z2207,Z7428,Z2207,Z2207⟩,Z3446⟩,⟨⟨(R u65 Z430 65),Z5494,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u31 Z1352 31),Z6484,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u121 Z2547 121),Z7727,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4248⟩,⟨⟨Z663,Z5640,Z663,Z663⟩,⟨Z1757,Z6776,Z1757,Z1757⟩,Z2837,(R Z4456 u117 117)⟩,⟨⟨(R Z887 u20 20),(R Z5869 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1957,(R (R (R Z6999 u28 28) u92 92) u116 116),Z1957,Z1957⟩,Z3071,Z4989⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25120 ok25120)
