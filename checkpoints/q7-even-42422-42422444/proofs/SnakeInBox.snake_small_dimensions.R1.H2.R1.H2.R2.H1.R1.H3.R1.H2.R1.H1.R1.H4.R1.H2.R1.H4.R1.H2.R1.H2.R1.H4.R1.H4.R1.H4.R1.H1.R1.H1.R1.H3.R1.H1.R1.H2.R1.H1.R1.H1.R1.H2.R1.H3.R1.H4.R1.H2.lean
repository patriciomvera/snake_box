import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s30558 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918833285130780683) (lf 57349) (lf 57349)) (node (lf 14966579355) (lf 837769591081353270) (lf 14966579355) (lf 14966579355)) (node (lf 864796144299262110) (lf 891813890416492552) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16040911047) (lf 855785096081817648) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268778629) (lf 6862963498122637312024) (lf 10268778629) (lf 10268778629)) (node (lf 15503646887) (lf 8855355995265201438784) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453701) (lf 7674638245168773726220) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194321) (lf 7969930297422576746566) (lf 16175194321) (lf 16175194321))) (node (node (lf 1450129) (lf 8486529178191163850776) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 134702523547656) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 7453376399873705295892) (lf 16040730831) (lf 16040730831)) (lf 3293449)) (node (node (lf 48380189523988) (lf 1116998272247398444) (lf 48380189523988) (lf 48380189523988)) (node (lf 105015777091751) (lf 1103500669920936016) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711884953) (lf 7969849208440028119066) (lf 16711884953) (lf 16711884953)) (lf 3318163))) (node (node (node (lf 1204359) (lf 136351924568075) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 954863182198407222) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 8191237149027105013768) (lf 5033730115) (lf 5033730115)) (node (lf 16712081637) (lf 8781623053369664536624) (lf 16712081637) (lf 16712081637))) (node (node (lf 95117487743109) (lf 8486313005409049673752) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450121) (lf 1026932871938015304) (lf 1450121) (lf 1450121)) (node (lf 12175256455500754599946) (lf 7969885229540465754124) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2007219)) (node (node (lf 7748434236364146507923) (lf 8855247889082935050268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124835161333678096) (lf 1103496267310956556) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132505178595533) (lf 7674584207470803320854) (lf 132505178595533) (lf 132505178595533)) (lf 3227925)) (node (node (lf 12416393353) (lf 8486484153190006341676) (lf 12416393353) (lf 12416393353)) (node (lf 106115288719513) (lf 6493920521460625080328) (lf 106115288719513) (lf 106115288719513)) (node (lf 999919527894007962) (lf 891813892295540772) (lf 999919527894007962) (lf 999919527894007962)) (lf 810731504870522904))) (node (node (node (lf 2483134469) (lf 16644137032) (lf 2483134469) (lf 2483134469)) (node (lf 55528357404677) (lf 8855419040162426601526) (lf 55528357404677) (lf 55528357404677)) (node (lf 55530505183301) (lf 6272559594774731063308) (lf 55530505183301) (lf 55530505183301)) (node (lf 130857723052202) (lf 972886383511928902) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 385055) (lf 7822257240352062128152) (lf 385055) (lf 385055)) (node (lf 6862972516324592599178) (lf 136355548889160) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 43985633099844) (lf 6272631656766815633428) (lf 43985633099844) (lf 43985633099844)) (lf 17249018103)) (node (node (lf 117108525703317) (lf 8043735265026314502172) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691421747) (lf 1103490771363348516) (lf 3691421747) (lf 3691421747)) (node (lf 981901281160872082) (lf 909828289865531414) (lf 981901281160872082) (lf 981901281160872082)) (lf 3162407)) (node (node (lf 120409073885339) (lf 864790089333997620) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576050203) (lf 7674521149379438624776) (lf 34638576050203) (lf 34638576050203)) (node (lf 2105561) (lf 828755801064947750) (lf 2105561) (lf 2105561)) (lf 774704907143184412))) (node (node (node (lf 73735) (lf 1080990361923141643) (lf 73735) (lf 73735)) (node (lf 15369281669) (lf 7822338323837052616762) (lf 15369281669) (lf 15369281669)) (node (lf 1026937276495052932) (lf 7305586270103599759372) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13503521126143398363182) (lf 7674737351848366751806) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695919) (lf 1026904284635660312) (lf 1695919) (lf 1695919)) (node (lf 1062946280693907620) (lf 1117018066141347924) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062962225558880396) (lf 7305703368091958116372) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17249018097)) (node (node (lf 30238650343447) (lf 8855247897879028072492) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557179428) (lf 1103500667773452336) (lf 3557179428) (lf 3557179428)) (node (lf 6376071239) (lf 7969930271034297679894) (lf 6376071239) (lf 6376071239)) (lf 3195205)) (node (node (lf 86322065875085) (lf 1117004869854134324) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592311) (lf 7010510420318724866056) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 7453376409769309945894) (lf 1876069) (lf 1876069)) (lf 136349911965724)))) (node (node (node (node (lf 548869) (lf 954862086377865268) (lf 548869) (lf 548869)) (node (lf 12953313437) (lf 8486340043499488362550) (lf 12953313437) (lf 12953313437)) (node (lf 4362584112) (lf 999900281473581064) (lf 4362584112) (lf 4362584112)) (node (lf 131407143526599) (lf 999900284157935664) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 221195) (lf 8043555118842196099096) (lf 221195) (lf 221195)) (node (lf 1368229) (lf 8855392024062220468288) (lf 1368229) (lf 1368229)) (node (lf 44535120453641) (lf 891813890684928012) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177937) (lf 8781623065464292442182) (lf 16175177937) (lf 16175177937))) (node (node (lf 1543675923) (lf 1117024659184680984) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 1103492968507588616) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 7674755343157132083220) (lf 14966972615) (lf 14966972615)) (lf 3244301)) (node (node (lf 10268893321) (lf 1035922479140896812) (lf 10268893321) (lf 10268893321)) (node (lf 135802505322647) (lf 5534653800828964536328) (lf 135802505322647) (lf 135802505322647)) (node (lf 51683154083914) (lf 8781623041275036631066) (lf 51683154083914) (lf 51683154083914)) (lf 3252619))) (node (node (node (lf 1335435) (lf 1026926274868150283) (lf 1335435) (lf 1335435)) (node (lf 3422871587) (lf 136351656247350) (lf 3422871587) (lf 3422871587)) (node (lf 14161584323) (lf 8191246156226359771144) (lf 14161584323) (lf 14161584323)) (node (lf 136355549855972) (lf 936853188446388286) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 112711552868493) (lf 7084369463003828371480) (lf 112711552868493) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 981901273039798344) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980291) (lf 8191327223218675843084) (lf 13758980291) (lf 13758980291)) (lf 1859795)) (node (node (lf 46731190542357) (lf 8412535038512355262492) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607919) (lf 134702523645972) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178579089) (lf 7674593214670058078230) (lf 132505178579089) (lf 132505178579089)) (lf 3211543)) (node (node (lf 1269787) (lf 1117019162968637484) (lf 1269787) (lf 1269787)) (node (lf 136901614297241) (lf 7305577260705321746440) (lf 136901614297241) (lf 136901614297241)) (node (lf 778319) (lf 7231979450987862016036) (lf 778319) (lf 778319)) (lf 83571943997464))) (node (node (node (lf 9463472261) (lf 1035940071326973963) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 1117018064128081974) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681079912863791333380) (lf 7231790286609372577804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941733) (lf 972888582535184458) (lf 1941733) (lf 1941733))) (node (node (lf 1187975) (lf 1116994972370288664) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 1117012568046256204) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 7231862348601457147924) (lf 114912724082885) (lf 114912724082885)) (lf 17249018041)) (node (node (lf 99516339626117) (lf 1117009266290098204) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959873587) (lf 1103512761596231716) (lf 3959873587) (lf 3959873587)) (node (lf 48384216547348) (lf 7231979443291280621590) (lf 48384216547348) (lf 48384216547348)) (lf 3326247)) (node (node (lf 8043492070650799079562) (lf 8855301945472603127860) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276699) (lf 6493947543058389352456) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913040483) (lf 882806693175001126) (lf 6913040483) (lf 6913040483)) (lf 819740903416971292))) (node (node (node (lf 1122439) (lf 136355548889099) (lf 1122439) (lf 1122439)) (node (lf 125906229436549) (lf 1117009268303364154) (lf 125906229436549) (lf 125906229436549)) (node (lf 4899528771) (lf 6272586616372495335436) (lf 4899528771) (lf 4899528771)) (node (lf 16040911055) (lf 7969930293024530235454) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 7822338305145354944536) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 8486529214475047567450) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 891813891221798932) (lf 5436465223) (lf 5436465223)) (lf 17248952513)) (node (node (lf 100615582834835) (lf 819749695013699628) (lf 100615582834835) (lf 100615582834835)) (node (lf 99517816152213) (lf 134704134553680) (lf 99517816152213) (lf 99517816152213)) (node (lf 51682952757318) (lf 7305649328194964455450) (lf 51682952757318) (lf 51682952757318)) (lf 3162439)) (node (node (lf 2080595991) (lf 8855392017465150701620) (lf 2080595991) (lf 2080595991)) (node (lf 4228341815) (lf 7674593206973476683784) (lf 4228341815) (lf 4228341815)) (node (lf 6778552356) (lf 7969930279830390702118) (lf 6778552356) (lf 6778552356)) (lf 918828887084204043)))) (node (node (node (node (lf 548899) (lf 136351522578484) (lf 548899) (lf 548899)) (node (lf 12953297049) (lf 7527136373262611120182) (lf 12953297049) (lf 12953297049)) (node (lf 12953575609) (lf 7453340364479616499720) (lf 12953575609) (lf 12953575609)) (node (lf 135805726941351) (lf 7305793455477668479024) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1269899) (lf 1116987275788779544) (lf 1269899) (lf 1269899)) (node (lf 1515687) (lf 8855419045659984740416) (lf 1515687) (lf 1515687)) (node (lf 48933166948361) (lf 999900281742016524) (lf 48933166948361) (lf 48933166948361)) (node (lf 9445818464107209818288) (lf 8781623070961850581072) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10403094675) (lf 8486276978811053899804) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 1103512759717183496) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 8191327227616722354196) (lf 1712209) (lf 1712209)) (lf 3162383)) (node (node (lf 119307280507017) (lf 8043699245025388494892) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076626847213796245654) (lf 6493884492663606050824) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 7231889378995314442276) (lf 122610245066955) (lf 122610245066955)) (lf 100064618266635))) (node (node (node (lf 1597603) (lf 116557292929096) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 1117004869988352054) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 8191291192222633558024) (lf 15235342531) (lf 15235342531)) (node (lf 15906660555) (lf 891820490707484740) (lf 15906660555) (lf 15906660555))) (node (node (lf 112711552966797) (lf 8043600154838469885976) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082665643) (lf 136353669611592) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698537163) (lf 7010438369321756573716) (lf 14698537163) (lf 14698537163)) (lf 2040053)) (node (node (lf 83418980732527781374738436) (lf 1116994972638724124) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751766673) (lf 134702523662358) (lf 106114751766673) (lf 106114751766673)) (node (lf 696403) (lf 828759098526138390) (lf 696403) (lf 696403)) (lf 3162395)) (node (node (lf 85232590831888008332066826) (lf 8043600170231632674868) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622745) (lf 8781316786604770230280) (lf 12416622745) (lf 12416622745)) (node (lf 14967054545) (lf 7969876235535350530084) (lf 14967054545) (lf 14967054545)) (lf 954846693215076376))) (node (node (node (lf 10000375941) (lf 136353669611531) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499043) (lf 7527136375461634375738) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182403) (lf 7969660049559096819724) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175177933) (lf 1071971072872398928) (lf 16175177933) (lf 16175177933))) (node (node (lf 1302667) (lf 8043645190834743672856) (lf 1302667) (lf 1302667)) (node (lf 24741830492172) (lf 8855473095452583051340) (lf 24741830492172) (lf 24741830492172)) (node (lf 130305886871693) (lf 7674593213570546450452) (lf 130305886871693) (lf 130305886871693)) (lf 2105589)) (node (node (lf 6641530511650192507012) (lf 1117018062383251484) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170899) (lf 1103490771497566246) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 7305793441184017317910) (lf 119311307530437) (lf 119311307530437)) (lf 3260715)) (node (node (lf 1286173) (lf 981883680853655604) (lf 1286173) (lf 1286173)) (node (lf 104466155454618) (lf 6125057697579801018376) (lf 104466155454618) (lf 104466155454618)) (node (lf 1876195) (lf 972878685722574886) (lf 1876195) (lf 1876195)) (lf 85771235688476))) (node (node (node (lf 1122313) (lf 7084252369413516525592) (lf 1122313) (lf 1122313)) (node (lf 10846928735012479320070) (lf 1117024661466382394) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6912794691) (lf 7969687071156861091852) (lf 6912794691) (lf 6912794691)) (node (lf 62129856716849) (lf 7969885260326791331908) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436219409) (lf 1117004867975086104) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 1117024664284954724) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 999900282278887444) (lf 6375989323) (lf 6375989323)) (lf 3195139)) (node (node (lf 819738705199775878) (lf 8486322023603420708908) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9002839869819446395028) (lf 1103500668712976446) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 7305703371390492999706) (lf 1777753) (lf 1777753)) (lf 3162443)) (node (node (lf 6375596055) (lf 8855419039062914973748) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405471) (lf 7010555456314998652936) (lf 106115691405471) (lf 106115691405471)) (node (lf 9003074083391570215076) (lf 7231916403891613597738) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 981879286095626284)))) (node (node (node (node (lf 1204357) (lf 981884783653765174) (lf 1204357) (lf 1204357)) (node (lf 1253521) (lf 8486367065097252634678) (lf 1253521) (lf 1253521)) (node (lf 17248559289) (lf 8781505937789120135176) (lf 17248559289) (lf 17248559289)) (node (lf 1892581) (lf 8191246178216592326704) (lf 1892581) (lf 1892581))) (node (node (lf 42334217805837) (lf 7527082313574408159256) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416491657) (lf 1117019164310814784) (lf 12416491657) (lf 12416491657)) (node (lf 1663051) (lf 7969876222341210996748) (lf 1663051) (lf 1663051)) (lf 6577340466)) (node (node (lf 12013723795) (lf 810733699665920028) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446957) (lf 1103478675124649996) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901283135817486237712) (lf 6272631657866327261206) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3293455)) (node (node (lf 14563877013) (lf 8412670155297269645356) (lf 14563877013) (lf 14563877013)) (node (lf 12416639157) (lf 7674476113383164837896) (lf 12416639157) (lf 12416639157)) (node (lf 122060489244874) (lf 7231916400593078714404) (lf 122060489244874) (lf 122060489244874)) (lf 702645106632753163))) (node (node (node (lf 1409359877) (lf 126450682888203) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 8855392018564662329398) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 5534689831825006821388) (lf 1613893) (lf 1613893)) (node (lf 16040878251) (lf 999906881764573252) (lf 16040878251) (lf 16040878251))) (node (node (lf 7527046286980976582794) (lf 1116992773347000344) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550774955) (lf 1035953265466703944) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921925) (lf 7969669061156398088212) (lf 44535388921925) (lf 44535388921925)) (lf 16712130791)) (node (node (lf 99516339626131) (lf 1026906483658915868) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174817457) (lf 1103473179177041956) (lf 16174817457) (lf 16174817457)) (node (lf 14295916739) (lf 8191147084731138834454) (lf 14295916739) (lf 14295916739)) (lf 3326235)) (node (node (lf 102815008792731) (lf 1116992775226048564) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 7010438362724686807048) (lf 16711688377) (lf 16711688377)) (node (lf 1827025) (lf 8191246171619522560036) (lf 1827025) (lf 1827025)) (lf 136349642588167))) (node (node (node (lf 13221666949) (lf 1080989262411497483) (lf 13221666949) (lf 13221666949)) (node (lf 11611185285) (lf 1116998273186922554) (lf 11611185285) (lf 11611185285)) (node (lf 125908377182341) (lf 6272568601973985820684) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906480301) (lf 7305793463174249873470) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433735) (lf 1116998270905221144) (lf 1433735) (lf 1433735)) (node (lf 130303739125901) (lf 8486484175180238897236) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 7674611227969055965204) (lf 130305886822541) (lf 130305886822541)) (lf 7449862207)) (node (node (lf 7822230220957683957892) (lf 7527082324569524437036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824099) (lf 134702523875376) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070630109380) (lf 7674737329858134196246) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3244337)) (node (node (lf 15944663597068) (lf 7822338320538517733428) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738356244535) (lf 7674584199774221926408) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 7969849215037097885734) (lf 15504007363) (lf 15504007363)) (lf 1026906483658555403))) (node (node (node (lf 79791760533807327459983364) (lf 8486204919017992585240) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282290339) (lf 1080969471201968192) (lf 12282290339) (lf 12282290339)) (node (lf 1035941177349128326) (lf 7969741114352389636108) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7583957040) (lf 8191327254005001420868) (lf 7583957040) (lf 7583957040))) (node (node (lf 14026940557) (lf 8855392002071987912728) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 1103464381204840456) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 7969849205141493235732) (lf 7449862223) (lf 7449862223)) (lf 3350935)) (node (node (lf 13745439023113) (lf 7822257251347178405932) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 1103496271203270726) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972287513) (lf 891813891624452122) (lf 48933972287513) (lf 48933972287513)) (lf 3178833)) (node (node (lf 1564831) (lf 1117018063993864244) (lf 1564831) (lf 1564831)) (node (lf 105015911309471) (lf 7969786148149640167432) (lf 105015911309471) (lf 105015911309471)) (node (lf 60480052543526) (lf 972878685991010346) (lf 60480052543526) (lf 60480052543526)) (lf 136350984929291))))) (node (node (node (node (node (lf 90117) (lf 918833289358835764) (lf 90117) (lf 90117)) (node (lf 12819095703) (lf 7527109351664846848054) (lf 12819095703) (lf 12819095703)) (node (lf 864796144030826654) (lf 909828288926007304) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16040911015) (lf 891813893100847152) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268844169) (lf 774702703623634968) (lf 10268844169) (lf 10268844169)) (node (lf 8486322024707295297670) (lf 1117004870659440704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 7969786150348663422988) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194289) (lf 8191291226307494019142) (lf 16175194289) (lf 16175194289))) (node (node (lf 1712273) (lf 8855464059666025971736) (lf 1712273) (lf 1712273)) (node (lf 12819243183) (lf 1103486371437723656) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 7674737328758622568468) (lf 13893198023) (lf 13893198023)) (lf 3326217)) (node (node (lf 10268893333) (lf 918828887084433452) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091735) (lf 1103503968992739416) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354006204568) (lf 8191210137324945391642) (lf 136354006204568) (lf 136354006204568)) (lf 3285391))) (node (node (node (lf 1335431) (lf 136351925231674) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 1026920777310076982) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 7453376393276635529224) (lf 5033746499) (lf 5033746499)) (node (lf 1974501) (lf 882809992917844030) (lf 1974501) (lf 1974501))) (node (node (lf 112709673787525) (lf 8855247886883911794712) (lf 112709673787525) (lf 112709673787525)) (node (lf 1515657) (lf 1035940071326974024) (lf 1515657) (lf 1515657)) (node (lf 120410416455883) (lf 8191246158425383026700) (lf 120410416455883) (lf 120410416455883)) (lf 2023651)) (node (node (lf 1220629) (lf 1116991674103791644) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 1103500665357533196) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 8191093041535610290198) (lf 16174948559) (lf 16174948559)) (lf 3277077)) (node (node (lf 14563877001) (lf 8855419034664868462636) (lf 14563877001) (lf 14563877001)) (node (lf 136902151184567) (lf 828743704423596040) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 936849888569327652) (lf 1826911) (lf 1826911)) (lf 810731505138958360))) (node (node (node (lf 4630618117) (lf 981896878281670732) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275589) (lf 1117012566569861174) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042054213) (lf 6493920523659648335884) (lf 55531042054213) (lf 55531042054213)) (node (lf 129757540335786) (lf 999907981276201030) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 647215) (lf 8412553050711841521688) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 8486457149184428113996) (lf 1417261) (lf 1417261)) (node (lf 43985633099788) (lf 6493992585651732906004) (lf 43985633099788) (lf 43985633099788)) (lf 16712130777)) (node (node (lf 99516071190661) (lf 8412670146501176623132) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959857203) (lf 1103496268921569316) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 936849887629803542) (lf 1744981) (lf 1744981)) (lf 3211559)) (node (node (lf 120409073901723) (lf 8043645206227906461748) (lf 120409073901723) (lf 120409073901723)) (node (lf 34088820293674) (lf 7969669054559328321544) (lf 34088820293674) (lf 34088820293674)) (node (lf 2105553) (lf 828759099599880230) (lf 2105553) (lf 2105553)) (lf 810733703893778460))) (node (node (node (lf 188423) (lf 136354877718539) (lf 188423) (lf 188423)) (node (lf 99517413499013) (lf 1117004870256787514) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 7674521151578461880332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175194343) (lf 7969885257028256448574) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842271574581133446) (lf 1035911484024619032) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1062946280693907596) (lf 8855473099850629562452) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1062963875027648652) (lf 7674638249566820237332) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2105593)) (node (node (lf 2080579607) (lf 1116991675177533484) (lf 2080579607) (lf 2080579607)) (node (lf 3557179412) (lf 1103512762401538096) (lf 3557179412) (lf 3557179412)) (node (lf 6376071191) (lf 8191327228716233981974) (lf 6376071191) (lf 6376071191)) (lf 3227973)) (node (node (lf 10537312397) (lf 8043735278220454035508) (lf 10537312397) (lf 10537312397)) (node (lf 4362592303) (lf 7231871349203642138632) (lf 4362592303) (lf 4362592303)) (node (lf 6778798148) (lf 7674737338654227218470) (lf 6778798148) (lf 6778798148)) (lf 819749699509993516)))) (node (node (node (node (lf 286731) (lf 1080962874132037643) (lf 286731) (lf 286731)) (node (lf 1302685) (lf 8855274924974350483510) (lf 1302685) (lf 1302685)) (node (lf 532542) (lf 1071957875511640072) (lf 532542) (lf 532542)) (node (lf 131407143526567) (lf 7231979457584931782704) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 352267) (lf 8412490000317058220056) (lf 352267) (lf 352267)) (node (lf 12416589991) (lf 1117009268706017344) (lf 12416589991) (lf 12416589991)) (node (lf 48933166964745) (lf 909828289194442764) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057660081) (lf 8191291228506517274698) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812111379) (lf 6641602571436743295004) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 1103496267042521096) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 7969903248337021779988) (lf 16040714439) (lf 16040714439)) (lf 3260685)) (node (node (lf 12416393367) (lf 1080958476085690412) (lf 12416393367) (lf 12416393367)) (node (lf 7010591510958326464662) (lf 5682227753418909384712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51683154083866) (lf 828753601907441700) (lf 51683154083866) (lf 51683154083866)) (lf 3187075))) (node (node (node (lf 1597579) (lf 136352327852096) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 7822338321638029361206) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 8781541966586139164680) (lf 15235326147) (lf 15235326147)) (node (lf 16040960227) (lf 972881985465417790) (lf 16040960227) (lf 16040960227))) (node (node (lf 95118293049477) (lf 819738699897421848) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994466657705893576714) (lf 1026937269984591944) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698520779) (lf 8781623033578455236620) (lf 14698520779) (lf 14698520779)) (lf 1859763)) (node (node (lf 46732801155093) (lf 8486322014807327686684) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460909) (lf 1103490770289606676) (lf 12953460909) (lf 12953460909)) (node (lf 16174948497) (lf 6494019608349008805910) (lf 16174948497) (lf 16174948497)) (lf 3227927)) (node (node (lf 50031738724379) (lf 1117024660526858284) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526453) (lf 7674512142180183867400) (lf 12953526453) (lf 12953526453)) (node (lf 14967070927) (lf 7305766427282834440228) (lf 14967070927) (lf 14967070927)) (lf 918817895927611416))) (node (node (node (lf 10000343173) (lf 136353133191244) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 1117019163639726134) (lf 11611185315) (lf 11611185315)) (node (lf 97926681115943860034904068) (lf 7305577262904345001996) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1941709) (lf 1071967774337515594) (lf 1941709) (lf 1941709))) (node (node (lf 1302673) (lf 864774696171208728) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 8486529206778466173004) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 7305649324896429572116) (lf 114912724082829) (lf 114912724082829)) (lf 141303956054201)) (node (node (lf 117108525670533) (lf 8486484144393913319452) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282405043) (lf 1103478676869480486) (lf 12282405043) (lf 12282405043)) (node (lf 396363501956268052) (lf 7305766419586253045782) (lf 396363501956268052) (lf 396363501956268052)) (lf 3162411)) (node (node (lf 8043618172539944263818) (lf 1116998272784269364) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911211163) (lf 828747002958528520) (lf 105015911211163) (lf 105015911211163)) (node (lf 6778806339) (lf 891813892429758502) (lf 6778806339) (lf 6778806339)) (lf 837755301926486044))) (node (node (node (lf 1237127) (lf 136355549110384) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 1117012566838296634) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302198343) (lf 828747003226963980) (lf 5302198343) (lf 5302198343)) (node (lf 16040911023) (lf 8191291221909447508030) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 8412634115505134338072) (lf 5435957261) (lf 5435957261)) (node (lf 3288719403) (lf 1117018066544001114) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 909828289731313684) (lf 6376005711) (lf 6376005711)) (lf 2105537)) (node (node (lf 100615985504407) (lf 7527091331768779194412) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973625493) (lf 134704671424600) (lf 101716973625493) (lf 101716973625493)) (node (lf 51682952757270) (lf 7969732114849716273178) (lf 51682952757270) (lf 51682952757270)) (lf 3227975)) (node (node (lf 4228112411) (lf 1117009267900710964) (lf 4228112411) (lf 4228112411)) (node (lf 4228309039) (lf 7969741112153366380552) (lf 4228309039) (lf 4228309039)) (node (lf 15369789637) (lf 8191291208715307974694) (lf 15369789637) (lf 15369789637)) (lf 954857684640038923)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837769595577647158) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1286297) (lf 7822284278442500816950) (lf 1286297) (lf 1286297)) (node (lf 12953575601) (lf 7674701293364533772296) (lf 12953575601) (lf 12953575601)) (node (lf 135805189808295) (lf 7969876242132420296752) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1400971) (lf 6715425574329711493144) (lf 1400971) (lf 1400971)) (node (lf 1368201) (lf 1117012567240949824) (lf 1368201) (lf 1368201)) (node (lf 48933703852041) (lf 7231979437793722482700) (lf 48933703852041) (lf 48933703852041)) (lf 811091)) (node (node (lf 12013707411) (lf 1116987276057215004) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 1103463281961631756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434569) (lf 7010456384819777716246) (lf 62127843434569) (lf 62127843434569)) (lf 3211535)) (node (node (lf 119309428007063) (lf 8412634126500250615852) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653869361651826838) (lf 828739306377019400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 7305676355290286866468) (lf 122610245066907) (lf 122610245066907)) (lf 9060286475))) (node (node (node (lf 7158066364012550996100) (lf 125353386082376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 8043735279319965663286) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 8781587002582412951560) (lf 14161633475) (lf 14161633475)) (node (lf 15906660523) (lf 909834889216999492) (lf 15906660523) (lf 15906660523))) (node (node (lf 6346382602072256233604) (lf 8412535036313332006936) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745468587) (lf 1026940568519524424) (lf 11745468587) (lf 11745468587)) (node (lf 14698504387) (lf 7305586274501646270484) (lf 14698504387) (lf 14698504387)) (lf 2007269)) (node (node (lf 83418980840614172431630340) (lf 7822284264148849655836) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 132504104607917) (lf 1103490770423824406) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107603027) (lf 7305703369191469744150) (lf 6107603027) (lf 6107603027)) (lf 3195163)) (node (node (lf 85232590957989897477251082) (lf 8412535051706494795828) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622837) (lf 6051207670890045292552) (lf 16711622837) (lf 16711622837)) (node (lf 17248805081) (lf 7453376408669798318116) (lf 17248805081) (lf 17248805081)) (lf 981868290979348504))) (node (node (node (lf 11074117765) (lf 136353670062164) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 7822284280641524072506) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377247941) (lf 8191020978444014092300) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177901) (lf 999917876880851032) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433739) (lf 8412580072309605793816) (lf 1433739) (lf 1433739)) (node (lf 26391299260428) (lf 1117019165116121164) (lf 26391299260428) (lf 26391299260428)) (node (lf 130306155323589) (lf 6494019607249497178132) (lf 130306155323589) (lf 130306155323589)) (lf 2105581)) (node (node (lf 7822122132367603810436) (lf 1117019161894895644) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550856883) (lf 1103496269055787046) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530389) (lf 7674728322658879438870) (lf 119311307530389) (lf 119311307530389)) (lf 3309867)) (node (node (lf 15944730714125) (lf 1026919677798449204) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155389082) (lf 828752500516749320) (lf 104466155389082) (lf 104466155389082)) (node (lf 15369789635) (lf 999900283486847014) (lf 15369789635) (lf 15369789635)) (lf 954848891969896476))) (node (node (node (lf 40133852209157) (lf 702645109585575960) (lf 40133852209157) (lf 40133852209157)) (node (lf 10847144907794593103878) (lf 918839882200711232) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6912860231) (lf 828752500785184780) (lf 6912860231) (lf 6912860231)) (node (lf 7584202832) (lf 8191246189211708604484) (lf 7584202832) (lf 7584202832))) (node (node (lf 9731940489) (lf 8043735262827291246616) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 1117024664419172454) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 1071957876316946452) (lf 7449731147) (lf 7449731147)) (lf 3227907)) (node (node (lf 819742003801809030) (lf 8855256905078282829868) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1098977826827436180) (lf 1103490773510832196) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973385289) (lf 7969786158045244817434) (lf 5973385289) (lf 5973385289)) (lf 3195211)) (node (node (lf 6375858207) (lf 1117012566435643444) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372719) (lf 7305703361494888349704) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892455) (lf 7305703380186586021930) (lf 1892455) (lf 1892455)) (lf 1026915279751708683)))) (node (node (node (node (lf 1335429) (lf 136351656796214) (lf 1335429) (lf 1335429)) (node (lf 1581209) (lf 8855301946572114755638) (lf 1581209) (lf 1581209)) (node (lf 1153027620231119024) (lf 7305793433487435923464) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16712081639) (lf 7969930285327948841008) (lf 16712081639) (lf 16712081639))) (node (node (lf 80999653353768227677749252) (lf 7822230218754297856024) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515685) (lf 1117024661869035584) (lf 1515685) (lf 1515685)) (node (lf 99739700883462732043010058) (lf 8191237151226128269324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023669)) (node (node (lf 14161207443) (lf 8043591149838238384156) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446929) (lf 134702523580428) (lf 62126769446929) (lf 62126769446929)) (node (lf 12396716465226540220432) (lf 6493992586751244533782) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3326223)) (node (node (lf 101715094446217) (lf 8486457131592242069548) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 7969624018563054534664) (lf 101717107974297) (lf 101717107974297)) (node (lf 122060489244826) (lf 7305703376888051138596) (lf 122060489244826) (lf 122060489244826)) (lf 702645114081869848))) (node (node (node (lf 2483101701) (lf 131950455947336) (lf 2483101701) (lf 2483101701)) (node (lf 55528357404707) (lf 1117009268034928694) (lf 55528357404707) (lf 55528357404707)) (node (lf 55530236715075) (lf 5682263784414951669772) (lf 55530236715075) (lf 55530236715075)) (node (lf 16040681643) (lf 1071964475802632260) (lf 16040681643) (lf 16040681643))) (node (node (lf 7527046286980775231620) (lf 7084387477402337886232) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 102816082649251) (lf 1080989262411497544) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921869) (lf 6051225691885624573972) (lf 44535388921869) (lf 44535388921869)) (lf 16712130743)) (node (node (lf 117108525670547) (lf 1080949679992668188) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607889) (lf 1103478676735262756) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 855785094336987158) (lf 14295916691) (lf 14295916691)) (lf 3178789)) (node (node (lf 120407194837147) (lf 837768491569725492) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622809) (lf 7231799291609604079624) (lf 16711622809) (lf 16711622809)) (node (lf 2105567) (lf 7969930278730879074340) (lf 2105567) (lf 2105567)) (lf 136349643497496))) (node (node (node (lf 13221798021) (lf 136354743484427) (lf 13221798021) (lf 13221798021)) (node (lf 15369347237) (lf 918836583665827898) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276964839618) (lf 6493929530858903093260) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1957999) (lf 7674728344649111994430) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 918817891968155672) (lf 1695879) (lf 1695879)) (node (lf 130304007577741) (lf 1117012568583127124) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027697860) (lf 8781415872393642328084) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 901214)) (node (node (lf 7822230220957885309060) (lf 7822230229749414133804) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550824083) (lf 1103489672657010736) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070630109332) (lf 7969885235038023893014) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3309873)) (node (node (lf 1946320908) (lf 8412634130898297126964) (lf 1946320908) (lf 1946320908)) (node (lf 35738356244527) (lf 7969732104954111623176) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007331) (lf 7305793449980110340134) (lf 15504007331) (lf 15504007331)) (lf 1026906486276390940))) (node (node (node (lf 9740205138888510980100) (lf 8855139800492854706200) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503515811) (lf 136352327336000) (lf 15503515811) (lf 15503515811)) (node (lf 126457193447558) (lf 828755799320117260) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175194349) (lf 7674755370644922777670) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187977) (lf 1117009266021662744) (lf 1187977) (lf 1187977)) (node (lf 7449468967) (lf 1103472077786349576) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 7305793440084505690132) (lf 14027448523) (lf 14027448523)) (lf 3178761)) (node (node (lf 48929945346069) (lf 1116994973712465964) (lf 48929945346069) (lf 48929945346069)) (node (lf 34088551858214) (lf 1103500669249847366) (lf 34088551858214) (lf 34088551858214)) (node (lf 16711885013) (lf 936849887898239002) (lf 16711885013) (lf 16711885013)) (lf 3211601)) (node (node (lf 1826975) (lf 8855473082258443518004) (lf 1826975) (lf 1826975)) (node (lf 7084410014100092207262) (lf 8781442887394336833544) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16040911075) (lf 999900283755282474) (lf 16040911075) (lf 16040911075)) (lf 136350985707564))))) (node (node (node (node (node (lf 155653) (lf 954862086109429812) (lf 155653) (lf 155653)) (node (lf 14966579351) (lf 7822257256844736544822) (lf 14966579351) (lf 14966579351)) (node (lf 860289795624386718) (lf 936849886690279432) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16577781959) (lf 936849889374634032) (lf 16577781959) (lf 16577781959))) (node (node (lf 684626317392527492) (lf 7527046284777389129752) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879637157) (lf 8412670166292385923136) (lf 11879637157) (lf 11879637157)) (node (lf 40136939708425) (lf 855785093665898508) (lf 40136939708425) (lf 40136939708425)) (node (lf 141303419363505) (lf 8781587036667273412678) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14027202705) (lf 1117018062114816024) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 1103489669972656136) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 7969885233938512265236) (lf 14966972619) (lf 14966972619)) (lf 3178765)) (node (node (lf 84122774184073) (lf 954857684640268332) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107859607) (lf 1103512765085892696) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 7674737332057157451802) (lf 1794139) (lf 1794139)) (lf 3309935))) (node (node (node (lf 1597575) (lf 105562176553024) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 1035927976699035702) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 7674737322161552801800) (lf 13356277955) (lf 13356277955)) (node (lf 2040037) (lf 891817192172601406) (lf 2040037) (lf 2040037))) (node (node (lf 95118293082253) (lf 1116991673835356184) (lf 95118293082253) (lf 95118293082253)) (node (lf 828759099600830600) (lf 1080976068271767624) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13893214411) (lf 7969930265536739541004) (lf 13893214411) (lf 13893214411)) (lf 2023635)) (node (node (lf 29139004465171) (lf 7822239228152575868956) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030849709) (lf 1103472078591655956) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948557) (lf 828753600967917590) (lf 16174948557) (lf 16174948557)) (lf 3326229)) (node (node (lf 14564139161) (lf 1117012565898772524) (lf 14564139161) (lf 14564139161)) (node (lf 12416639129) (lf 7010429355525432049672) (lf 12416639129) (lf 12416639129)) (node (lf 778331) (lf 972878685588357156) (lf 778331) (lf 778331)) (lf 837753102903230488))) (node (node (node (lf 2483200005) (lf 1026932871938015243) (lf 2483200005) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 8486529194683838267446) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042086981) (lf 828743704692031500) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857051963562) (lf 1071965575314260038) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 81605370723245044590002182) (lf 8486340027006813945880) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 8855392030659290234956) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336164282380) (lf 828752501322055700) (lf 42336164282380) (lf 42336164282380)) (lf 16712130745)) (node (node (lf 117108257235077) (lf 8486457122796149047324) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557187619) (lf 1103500666968145956) (lf 3557187619) (lf 3557187619)) (node (lf 48933972254741) (lf 972878684648833046) (lf 48933972254741) (lf 48933972254741)) (lf 3227943)) (node (node (lf 120409073868947) (lf 8412580087702768582708) (lf 120409073868947) (lf 120409073868947)) (node (lf 34088820293658) (lf 8191029983444245594120) (lf 34088820293658) (lf 34088820293658)) (node (lf 140752388292816) (lf 7305703377987562766374) (lf 140752388292816) (lf 140752388292816)) (lf 810733698323546123))) (node (node (node (lf 319495) (lf 136354878021734) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 8043735281518988918842) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276964839556) (lf 8191029985643268849676) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175194319) (lf 8191246185913173721150) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 1080947480969412632) (lf 1187857) (lf 1187857)) (node (lf 1062944631225090188) (lf 1117019165652992084) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695823) (lf 855785094202769428) (lf 1695823) (lf 1695823)) (lf 17249018049)) (node (node (lf 3691192343) (lf 6863008545114027376684) (lf 3691192343) (lf 3691192343)) (node (lf 3557064724) (lf 134703329247300) (lf 3557064724) (lf 3557064724)) (node (lf 5973270551) (lf 6272631660065350516762) (lf 5973270551) (lf 5973270551)) (lf 3260741)) (node (node (lf 86321998758028) (lf 8412670159695316156468) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362592287) (lf 7305658325498614562824) (lf 4362592287) (lf 4362592287)) (node (lf 6778798116) (lf 7969885243834116915238) (lf 6778798116) (lf 6778798116)) (lf 864785690750451723)))) (node (node (node (node (lf 286739) (lf 136351521865735) (lf 286739) (lf 286739)) (node (lf 1302681) (lf 1116994974383554614) (lf 1302681) (lf 1302681)) (node (lf 532528) (lf 7231979435594699227144) (lf 532528) (lf 532528)) (node (lf 127008828350631) (lf 7305766433879904206896) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 614411) (lf 8486276976612030644248) (lf 614411) (lf 614411)) (node (lf 1450151) (lf 8412697187890150195264) (lf 1450151) (lf 1450151)) (node (lf 48933703852101) (lf 936849886958714892) (lf 48933703852101) (lf 48933703852101)) (node (lf 17248952529) (lf 8191327257303536304202) (lf 17248952529) (lf 17248952529))) (node (node (lf 1812127763) (lf 774704902646890524) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 1103500665089097736) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 7969930269934786052116) (lf 16040845519) (lf 16040845519)) (lf 3293453)) (node (node (lf 14563877015) (lf 136350985158700) (lf 14563877015) (lf 14563877015)) (node (lf 9076653869361651925158) (lf 6051162634893771505672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51683154018330) (lf 7305658340891777351716) (lf 51683154018330) (lf 51683154018330)) (lf 3219847))) (node (node (node (lf 1335443) (lf 136352327270411) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 8043699250522946633782) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 7969903241739952013320) (lf 13624729795) (lf 13624729795)) (node (lf 16040960203) (lf 999903583229689918) (lf 16040960203) (lf 16040960203))) (node (node (lf 112710479093893) (lf 7527091320773662916632) (lf 112710479093893) (lf 112710479093893)) (node (lf 10994520702001000833034) (lf 1035944469373550664) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 120410416439491) (lf 5682272796012252938260) (lf 120410416439491) (lf 120410416439491)) (lf 1728691)) (node (node (lf 46732801187861) (lf 8855256896282189807644) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686289) (lf 1103496267847827476) (lf 11879686289) (lf 11879686289)) (node (lf 1080978823360118928) (lf 828755799991205910) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3277079)) (node (node (lf 50031738740763) (lf 819754093060210740) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288703129) (lf 7969660047360073564168) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967070879) (lf 7969849213937586257956) (lf 14967070879) (lf 14967070879)) (lf 954846692946640920))) (node (node (node (lf 11074084997) (lf 981901276328181844) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 1117024661197946934) (lf 12148056227) (lf 12148056227)) (node (lf 117111747289283) (lf 7453151215494289850380) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941677) (lf 972891881070067792) (lf 1941677) (lf 1941677))) (node (node (lf 1433745) (lf 7527136356769936703512) (lf 1433745) (lf 1433745)) (node (lf 26391299309604) (lf 8855464088253328293964) (lf 26391299309604) (lf 26391299309604)) (node (lf 130305886871749) (lf 828753600833699860) (lf 130305886871749) (lf 130305886871749)) (lf 16711884985)) (node (node (lf 117110136348821) (lf 1117012564825030684) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550840499) (lf 134702523793446) (lf 12550840499) (lf 12550840499)) (node (lf 46734747664404) (lf 7969849206241004863510) (lf 46734747664404) (lf 46734747664404)) (lf 3195179)) (node (node (lf 8043618171440365453450) (lf 918833285130944564) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 7305604282303086018568) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778806307) (lf 909828290939273254) (lf 6778806307) (lf 6778806307)) (lf 864776894657298443))) (node (node (node (lf 1368199) (lf 6346382606463792283672) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 1117018064396517434) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 7305604284502109274124) (lf 56630151028807) (lf 56630151028807)) (node (lf 1080995317645164718) (lf 8191327250706466537534) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288473609) (lf 8486421091800106762264) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 1117024663613866074) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 936849887495585812) (lf 7449747535) (lf 7449747535)) (lf 3162371)) (node (node (lf 6715326495144419672198) (lf 8043600165833586163756) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098979476296319140) (lf 134705074077790) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48384015122454) (lf 828753601236353050) (lf 48384015122454) (lf 48384015122454)) (lf 3293511)) (node (node (lf 6375596059) (lf 8412697181293080428596) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405495) (lf 7305676339897124077576) (lf 106115691405495) (lf 106115691405495)) (node (lf 15906676933) (lf 8191327237512327004198) (lf 15906676933) (lf 15906676933)) (lf 954857688331354156)))) (node (node (node (node (lf 1106053) (lf 100064618414134) (lf 1106053) (lf 1106053)) (node (lf 1286289) (lf 8043645207327418089526) (lf 1286289) (lf 1286289)) (node (lf 17248559295) (lf 7969849198544423469064) (lf 17248559295) (lf 17248559295)) (node (lf 9076870067985174806694) (lf 7674737344151785357360) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1663115) (lf 7084360455804573614104) (lf 1663115) (lf 1663115)) (node (lf 12416589989) (lf 8855464081656258527296) (lf 12416589989) (lf 12416589989)) (node (lf 396360752573235268) (lf 7969849200743446724620) (lf 396360752573235268) (lf 396360752573235268)) (lf 811059)) (node (node (lf 14161191059) (lf 6715425576528734748700) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 1103472078054785036) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 7305604289999667413014) (lf 62127843418185) (lf 62127843418185)) (lf 3244303)) (node (node (lf 10268876937) (lf 8486421102795223040044) (lf 10268876937) (lf 10268876937)) (node (lf 9076653868811560468630) (lf 7305541231908302716936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 7674611236765148987428) (lf 122610245001371) (lf 122610245001371)) (lf 16644104203))) (node (node (node (lf 1089541) (lf 125351037042699) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 8412670160794827784246) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 8191327221019652587528) (lf 15235375299) (lf 15235375299)) (node (lf 15906463915) (lf 936856486981271620) (lf 15906463915) (lf 15906463915))) (node (node (lf 7526974222789667537028) (lf 8486322012608304431128) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102815948431523) (lf 1035947767908483144) (lf 102815948431523) (lf 102815948431523)) (node (lf 8043708269824413548682) (lf 7453160227091591118868) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007253)) (node (node (lf 99516071190675) (lf 1116998271173656604) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030833297) (lf 1103496267982045206) (lf 132503030833297) (lf 132503030833297)) (node (lf 745555) (lf 7674638250666331865110) (lf 745555) (lf 745555)) (lf 3277083)) (node (node (lf 85232590957989897410068490) (lf 8486322028001467220020) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136901614280857) (lf 6493929528659879837704) (lf 136901614280857) (lf 136901614280857)) (node (lf 1827033) (lf 7674737337554715590692) (lf 1827033) (lf 1827033)) (lf 1035911486239457304))) (node (node (node (lf 13221601413) (lf 136354072313867) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436579) (lf 8412580091001303466042) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289221) (lf 8781316788803793485836) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676941) (lf 1071975470918910040) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695883) (lf 8486367048604578218008) (lf 1695883) (lf 1695883)) (node (lf 97318390292621) (lf 1117024662674341964) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 828755799856988180) (lf 114912724033677) (lf 114912724033677)) (lf 2007277)) (node (node (lf 7822230220957885309074) (lf 1117024659453116444) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282388643) (lf 1103500667102363686) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 7969876227838769135638) (lf 117112149942421) (lf 117112149942421)) (lf 3178801)) (node (node (lf 1946370068) (lf 1080962874132201524) (lf 1946370068) (lf 1946370068)) (node (lf 102816283967642) (lf 7305649318299359805448) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789603) (lf 1071957877524906022) (lf 15369789603) (lf 15369789603)) (lf 954848888546885643))) (node (node (node (lf 40133852274697) (lf 8043483061248158040088) (lf 40133852274697) (lf 40133852274697)) (node (lf 10847144912193109417990) (lf 954868679756546112) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 828753600296828940) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584202800) (lf 7969930296323065118788) (lf 7584202800) (lf 7584202800))) (node (node (lf 1187981) (lf 8412670144302153367576) (lf 1187981) (lf 1187981)) (node (lf 4228243499) (lf 1103458883646619656) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 7305766418486741418004) (lf 6375989319) (lf 6375989319)) (lf 3293443)) (node (node (lf 819742003734659206) (lf 1116992774689177644) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1098979476296204436) (lf 1103496271069052996) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5973385241) (lf 855785094605422618) (lf 5973385241) (lf 5973385241)) (lf 3244363)) (node (node (lf 1302683) (lf 8486529193584326639668) (lf 1302683) (lf 1302683)) (node (lf 106115691372703) (lf 7453277314084833198088) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029808136231) (lf 7674638261661448142890) (lf 61029808136231) (lf 61029808136231)) (lf 1080958476085461003)))) (node (node (node (node (lf 1597573) (lf 954865384912748602) (lf 1597573) (lf 1597573)) (node (lf 1581201) (lf 1116998272918487094) (lf 1581201) (lf 1581201)) (node (lf 1597507) (lf 7674728314962298044424) (lf 1597507) (lf 1597507)) (node (lf 1974503) (lf 8191291214212866113584) (lf 1974503) (lf 1974503))) (node (node (lf 81000833945388945089052676) (lf 8043591147639215128600) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351817) (lf 954875276826345544) (lf 1351817) (lf 1351817)) (node (lf 12175202411205714526218) (lf 7453376395475658784780) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2007267)) (node (node (lf 12013756563) (lf 8412526031313100505116) (lf 12013756563) (lf 12013756563)) (node (lf 11215908654132681342992) (lf 1103489670241091596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396716465226540187664) (lf 828752501456273430) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3178773)) (node (node (lf 119307280490633) (lf 8855392013067104190508) (lf 119307280490633) (lf 119307280490633)) (node (lf 136901614297269) (lf 8190984947447971807240) (lf 136901614297269) (lf 136901614297269)) (node (lf 122060489179290) (lf 7674638258362913259556) (lf 122060489179290) (lf 122060489179290)) (lf 774702707851493400))) (node (node (node (lf 4630585349) (lf 16644104264) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275619) (lf 8412697182392592056374) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530505150531) (lf 6051198665889813790732) (lf 55530505150531) (lf 55530505150531)) (node (lf 130857723248842) (lf 909835988728627270) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 253969) (lf 837753098406936600) (lf 253969) (lf 253969)) (node (lf 12550791339) (lf 136354743484488) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 828747003763834900) (lf 42336231399437) (lf 42336231399437)) (lf 16577781943)) (node (node (lf 117110136283283) (lf 136349911416860) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855301943827497320592) (lf 134702523777060) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569923) (lf 882806692101259286) (lf 14698569923) (lf 14698569923)) (lf 3195173)) (node (node (lf 102814874558611) (lf 8043618184630142189620) (lf 102814874558611) (lf 102814874558611)) (node (lf 9150449853405433594008) (lf 7305586267904576503816) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 17248755921) (lf 8191291207615796346916) (lf 17248755921) (lf 17248755921)) (lf 136349643530264))) (node (node (node (lf 7231862348606289805445) (lf 136354743804004) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148056197) (lf 1026922976333332538) (lf 12148056197) (lf 12148056197)) (node (lf 954875284410613892) (lf 828744804203675660) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584211047) (lf 7969876249829001691198) (lf 7584211047) (lf 7584211047))) (node (node (lf 1433759) (lf 954846689523990552) (lf 1433759) (lf 1433759)) (node (lf 130303739076749) (lf 8486529211176512684116) (lf 130303739076749) (lf 130303739076749)) (node (lf 936861435992506508) (lf 828759098391920660) (lf 936861435992506508) (lf 936861435992506508)) (lf 901182)) (node (node (lf 1237015) (lf 8043591158634331406380) (lf 1237015) (lf 1237015)) (node (lf 6863008549520194945170) (lf 1103490772168654896) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098995421161226388) (lf 8191246163922941165590) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326257)) (node (node (lf 10537361557) (lf 8486421107193269551156) (lf 10537361557) (lf 10537361557)) (node (lf 4362592315) (lf 8191093033839028895752) (lf 4362592315) (lf 4362592315)) (node (lf 1859779) (lf 7674728331454972461094) (lf 1859779) (lf 1859779)) (lf 1080949679992307723))) (node (node (node (lf 9740205143286557491204) (lf 1116978479695626264) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12282355879) (lf 7822338327135587500096) (lf 12282355879) (lf 12282355879)) (node (lf 126457663250566) (lf 828759097855049740) (lf 126457663250566) (lf 126457663250566)) (node (lf 132507192107185) (lf 7969903275824812474438) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11879456905) (lf 8412697165899917639704) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 1103473177297993736) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 7674728321559367811092) (lf 14027448519) (lf 14027448519)) (lf 3211529)) (node (node (lf 48929945346057) (lf 864785691287486508) (lf 48929945346057) (lf 48929945346057)) (node (lf 34088551858198) (lf 1103503967784779846) (lf 34088551858198) (lf 34088551858198)) (node (lf 14564368537) (lf 972878684917268506) (lf 14564368537) (lf 14564368537)) (lf 3244369)) (node (node (lf 10671579287) (lf 1117019163505508404) (lf 10671579287) (lf 10671579287)) (node (lf 864796144299327662) (lf 855785093397463048) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15504007367) (lf 8781505956480817807402) (lf 15504007367) (lf 15504007367)) (lf 98965106786356))))) (node (node (node (node (node (lf 286725) (lf 954862082686615563) (lf 286725) (lf 286725)) (node (lf 14966841503) (lf 8412553067204515938358) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 972878683709308936) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 972878686393663536) (lf 15503777959) (lf 15503777959))) (node (node (lf 106507) (lf 7822194189957278826520) (lf 106507) (lf 106507)) (node (lf 12416508069) (lf 8486457142587358347328) (lf 12416508069) (lf 12416508069)) (node (lf 48933703852103) (lf 882806691430170636) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507191877809) (lf 8191327255104513048646) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 1117019161626460184) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 1103490769484300296) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 8191246162823429537812) (lf 16040714443) (lf 16040714443)) (lf 3195149)) (node (node (lf 119307280507029) (lf 1026915279751938092) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642742935) (lf 5460866824533992112136) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 7969885237237047148570) (lf 52232909840411) (lf 52232909840411)) (lf 3342703))) (node (node (node (lf 1204363) (lf 981890277923356679) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 1080963973643829302) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 7969885227341442498568) (lf 13624713411) (lf 13624713411)) (node (lf 2040049) (lf 909831590682116158) (lf 2040049) (lf 2040049))) (node (node (lf 112710479126669) (lf 6863008534118911098904) (lf 112710479126669) (lf 112710479126669)) (node (lf 1400875) (lf 136353132675144) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 8191291194421656813580) (lf 120410282221763) (lf 120410282221763)) (lf 2023603)) (node (node (lf 29139004497941) (lf 8043600157037493141532) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460911) (lf 1103478675661520916) (lf 12953460911) (lf 12953460911)) (node (lf 14027432081) (lf 7305658333195195957270) (lf 14027432081) (lf 14027432081)) (lf 3162391)) (node (node (lf 7969822186296669536392) (lf 1117018063456993324) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16711622839) (lf 7231790284410349322248) (lf 16711622839) (lf 16711622839)) (node (lf 6376087583) (lf 999900283352629284) (lf 6376087583) (lf 6376087583)) (lf 864774700399067160))) (node (node (node (lf 4630683653) (lf 1035940073541779532) (lf 4630683653) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 8855464076158700388406) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926090784102505085681668) (lf 7010429357724455305228) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1974509) (lf 936859785516154954) (lf 1974509) (lf 1974509))) (node (node (lf 1187979) (lf 8855274908481676066840) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 1117009269511323724) (lf 26941055131661) (lf 26941055131661)) (node (lf 43985633050636) (lf 7010501419716539875348) (lf 43985633050636) (lf 43985633050636)) (lf 17249018073)) (node (node (lf 117110136316053) (lf 8855392004271011168284) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187603) (lf 1103503965503078436) (lf 3557187603) (lf 3557187603)) (node (lf 48384216547396) (lf 1071957876451164182) (lf 48384216547396) (lf 48384216547396)) (lf 3309863)) (node (node (lf 6862900449933387776138) (lf 8486367063997741006900) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 32438948806682) (lf 8781325793804024987656) (lf 32438948806682) (lf 32438948806682)) (node (lf 1859683) (lf 855785095410728998) (lf 1859683) (lf 1859683)) (lf 810733704162213916))) (node (node (node (lf 581639) (lf 136355549077616) (lf 581639) (lf 581639)) (node (lf 125905692565637) (lf 8412670162993851039802) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 6051225687487578062860) (lf 1630279) (lf 1630279)) (node (lf 16175194287) (lf 7969903271426765963326) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140957193) (lf 136349642981400) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693858444) (lf 1117024663211212884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465227) (lf 882806691967041556) (lf 5436465227) (lf 5436465227)) (lf 2105585)) (node (node (lf 84022336846697872777953286) (lf 7084369473998944649260) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973740181) (lf 134703463465030) (lf 101716973740181) (lf 101716973740181)) (node (lf 6375923735) (lf 6493992588950267789338) (lf 6375923735) (lf 6375923735)) (lf 3342661)) (node (node (lf 1302559) (lf 8486457135990288580660) (lf 1302559) (lf 1302559)) (node (lf 34638576148527) (lf 7453232278088559411208) (lf 34638576148527) (lf 34638576148527)) (node (lf 55531914428452) (lf 8191246172719034187814) (lf 55531914428452) (lf 55531914428452)) (lf 94567060275244)))) (node (node (node (node (lf 548883) (lf 136351521865739) (lf 548883) (lf 548883)) (node (lf 1581215) (lf 864791188845625398) (lf 1581215) (lf 1581215)) (node (lf 106115691389105) (lf 7305766411889671651336) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941383) (lf 7969849220534656024624) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155211) (lf 8855211858086892765208) (lf 1155211) (lf 1155211)) (node (lf 12416508041) (lf 8486484164185122619456) (lf 12416508041) (lf 12416508041)) (node (lf 44535120437257) (lf 972878683977744396) (lf 44535120437257) (lf 44535120437257)) (node (lf 16174948529) (lf 8191327260602071187536) (lf 16174948529) (lf 16174948529))) (node (node (lf 10134659219) (lf 7822194192156302082076) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 1103503963624030216) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092566125297862) (lf 8191291198819703324692) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3326221)) (node (node (lf 101715094462601) (lf 7822338316140471222316) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 6124949611188743929864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033282596890) (lf 828755800930730020) (lf 50033282596890) (lf 50033282596890)) (lf 83571943604235))) (node (node (node (lf 1597587) (lf 136352327884864) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 8855355989767643299894) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 7969930263337716285448) (lf 14161600707) (lf 14161600707)) (node (lf 16040960171) (lf 1071961177267748926) (lf 16040960171) (lf 16040960171))) (node (node (lf 112711552835717) (lf 7822239225953552613400) (lf 112711552835717) (lf 112711552835717)) (node (lf 10994520702000933650442) (lf 1080980466318344264) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893198019) (lf 828744804740546580) (lf 13893198019) (lf 13893198019)) (lf 1108019663920054450)) (node (node (lf 83417800140907063963435012) (lf 1116992773615435804) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686381) (lf 1103472078725873686) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 7305676347593705472022) (lf 1728595) (lf 1728595)) (lf 3293463)) (node (node (lf 85231410240267290920763402) (lf 7822239241346715402292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184565) (lf 8191020976244990836744) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610177917086) (lf 7305793448880598712356) (lf 122610177917086) (lf 122610177917086)) (lf 954846689523597323))) (node (node (node (lf 13221568645) (lf 1026937269984591883) (lf 13221568645) (lf 13221568645)) (node (lf 15369281699) (lf 864793387868880954) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311491) (lf 7674512144379207122956) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177957) (lf 999913478834339920) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695889) (lf 7822284261949826400280) (lf 1695889) (lf 1695889)) (node (lf 26391299309580) (lf 1117018065604477004) (lf 26391299309580) (lf 26391299309580)) (node (lf 112713566560397) (lf 7305658332095684329492) (lf 112713566560397) (lf 112713566560397)) (lf 9445854497302812229816)) (node (node (lf 117110136283269) (lf 8486529180390187106332) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170915) (lf 1103489671985922086) (lf 12148170915) (lf 12148170915)) (node (lf 48384216432660) (lf 8191210135125922136086) (lf 48384216432660) (lf 48384216432660)) (lf 3244331)) (node (node (lf 8043618172539877081226) (lf 954862082686779444) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155454634) (lf 7674539163777948139528) (lf 104466155454634) (lf 104466155454634)) (node (lf 15504023779) (lf 936849888703545382) (lf 15504023779) (lf 15504023779)) (lf 85770967253020))) (node (node (node (lf 1630343) (lf 6715317487938654404632) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 1117019163908161594) (lf 56628540203047) (lf 56628540203047)) (node (lf 6912811079) (lf 7453178237092054122508) (lf 6912811079) (lf 6912811079)) (node (lf 1974385) (lf 7674737355146901635140) (lf 1974385) (lf 1974385))) (node (node (lf 5435957257) (lf 8855355973274968883224) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 1117019166726733924) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 972878684514615316) (lf 5302214727) (lf 5302214727)) (lf 3187075)) (node (node (lf 711652314142883974) (lf 8412535047308448284716) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1098979476296319124) (lf 134706147819630) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51682952658966) (lf 7969741122048971030554) (lf 51682952658966) (lf 51682952658966)) (lf 3342663)) (node (node (lf 4228112407) (lf 8486484157588052852788) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405487) (lf 828759097586614280) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369543845) (lf 828759099868315690) (lf 15369543845) (lf 15369543845)) (lf 981879282806915083)))) (node (node (node (node (lf 1138821) (lf 918834388870463542) (lf 1138821) (lf 1138821)) (node (lf 1581213) (lf 8412580088802280210486) (lf 1581213) (lf 1581213)) (node (lf 12953526449) (lf 8191210127429340741640) (lf 12953526449) (lf 12953526449)) (node (lf 16711999717) (lf 7969885249331675054128) (lf 16711999717) (lf 16711999717))) (node (node (lf 1155085) (lf 810731500642664472) (lf 1155085) (lf 1155085)) (node (lf 1450149) (lf 1117018064799170624) (lf 1450149) (lf 1450149)) (node (lf 396360752573218824) (lf 7305793435686459179020) (lf 396360752573218824) (lf 396360752573218824)) (lf 679987)) (node (node (lf 10403111059) (lf 7084360458003596869660) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 1103473177566429196) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396576851988690042896) (lf 8191048005539336503318) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3260687)) (node (node (lf 12416393365) (lf 1117004869317263404) (lf 12416393365) (lf 12416393365)) (node (lf 106115288719541) (lf 7453115184498247565320) (lf 106115288719541) (lf 106115288719541)) (node (lf 120410684874907) (lf 828759099465662500) (lf 120410684874907) (lf 120410684874907)) (lf 702645113813434392))) (node (node (node (lf 872488965) (lf 126452897726536) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 8486457137089800208438) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 8781623031379431981064) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040878283) (lf 972885284000301124) (lf 16040878283) (lf 16040878283))) (node (node (lf 7527046280383705464964) (lf 8855256894083166552088) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11611234467) (lf 136354072313928) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 7674521155976508391444) (lf 1679437) (lf 1679437)) (lf 2007221)) (node (node (lf 117108257235091) (lf 954848888547246108) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460881) (lf 1103500666028621846) (lf 12953460881) (lf 12953460881)) (node (lf 14698586323) (lf 7969786155846221561878) (lf 14698586323) (lf 14698586323)) (lf 3293467)) (node (node (lf 87421711769747) (lf 8855256909476329340980) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526425) (lf 828744803935240200) (lf 12953526425) (lf 12953526425)) (node (lf 17248805073) (lf 7969885242734605287460) (lf 17248805073) (lf 17248805073)) (lf 1080947482513244184))) (node (node (node (lf 11074183301) (lf 136354072715354) (lf 11074183301) (lf 11074183301)) (node (lf 12148121765) (lf 8486367067296275890234) (lf 12148121765) (lf 12148121765)) (node (lf 125907840311429) (lf 6051207673089068548108) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676909) (lf 1071978769453793374) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302663) (lf 8855301930079440338968) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 8412697198885266473044) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 7231889370199221420052) (lf 130306155323533) (lf 130306155323533)) (lf 17181868268)) (node (node (lf 7822230218758660702340) (lf 810742495758942252) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388627) (lf 1103512761730449446) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 7453376400973216923670) (lf 119311307415701) (lf 119311307415701)) (lf 3211569)) (node (node (lf 1946370060) (lf 136351522029620) (lf 1946370060) (lf 1946370060)) (node (lf 1564735) (lf 7453223270889304653832) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 7231979452087373643814) (lf 1892579) (lf 1892579)) (lf 954848892238331932))) (node (node (node (lf 9739988966106397196292) (lf 8412417942723020161048) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745419427) (lf 1026926274868215872) (lf 11745419427) (lf 11745419427)) (node (lf 113263053914246) (lf 7305658327697637818380) (lf 113263053914246) (lf 113263053914246)) (node (lf 62129789599792) (lf 8191291225207982391364) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 11879456909) (lf 8486457120597125791768) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 1103463281693196296) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 7674701299961603538964) (lf 7449731143) (lf 7449731143)) (lf 3318163)) (node (node (lf 1253401) (lf 7084387488397454164012) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 1103500669115629636) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 882806692369694746) (lf 5973286937) (lf 5973286937)) (lf 3342667)) (node (node (lf 1302679) (lf 8855464075059188760628) (lf 1302679) (lf 1302679)) (node (lf 105015911309487) (lf 7674638242969750470664) (lf 105015911309487) (lf 105015911309487)) (node (lf 60480052543558) (lf 891813892698193962) (lf 60480052543558) (lf 60480052543558)) (lf 136350985674796)))) (node (node (node (node (lf 1138823) (lf 981886982677020730) (lf 1138823) (lf 1138823)) (node (lf 864778000343957648) (lf 918834384642572342) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 4765294659) (lf 7969876220142187741192) (lf 4765294659) (lf 4765294659)) (node (lf 2040039) (lf 8191327243009885143088) (lf 2040039) (lf 2040039))) (node (node (lf 81000834017446539126980612) (lf 8412526029114077249560) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515697) (lf 981896874993221704) (lf 1515697) (lf 1515697)) (node (lf 12175256455500821782538) (lf 7674737324360576057356) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 2007251)) (node (node (lf 14161240211) (lf 8486313007608072929308) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914795126800) (lf 1103490769752735756) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027448525) (lf 7305649325995941199894) (lf 14027448525) (lf 14027448525)) (lf 3195157)) (node (node (lf 119309428007061) (lf 1117009267363840044) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953526455) (lf 5534689829625983565832) (lf 12953526455) (lf 12953526455)) (node (lf 120410617757850) (lf 855785095276511268) (lf 120410617757850) (lf 120410617757850)) (lf 774702708119928856))) (node (node (node (lf 1409392645) (lf 16643588107) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 8486484158687564480566) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 6124985642184786214924) (lf 46734412161093) (lf 46734412161093)) (node (lf 130857723248810) (lf 936857586492899398) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 253963) (lf 7527109335172172431384) (lf 253963) (lf 253963)) (node (lf 12550758563) (lf 136354877718600) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 7305604288900155785236) (lf 44535388872717) (lf 44535388872717)) (lf 136356019617974)) (node (node (lf 99516339658901) (lf 1117004868243521564) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466419) (lf 1103489671851704356) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 891813891356016662) (lf 14698569875) (lf 14698569875)) (lf 3227941)) (node (node (lf 120407060603027) (lf 1116994974249336884) (lf 120407060603027) (lf 120407060603027)) (node (lf 1531963) (lf 7453160220494521352200) (lf 1531963) (lf 1531963)) (node (lf 1777873) (lf 8191327236412815376420) (lf 1777873) (lf 1777873)) (lf 774704900767711243))) (node (node (node (lf 1105927) (lf 1080990363466727526) (lf 1105927) (lf 1105927)) (node (lf 15369412773) (lf 136351924682810) (lf 15369412773) (lf 15369412773)) (node (lf 1026932878448541828) (lf 7010438364923710062604) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856897071) (lf 7453376422963449479230) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695903) (lf 981868287690866712) (lf 1695903) (lf 1695903)) (node (lf 792728653582860428) (lf 8855464092651374805076) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1062963875027697804) (lf 7231916391796985692180) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 770110)) (node (node (lf 1677910035) (lf 8486313016404165951532) (lf 1677910035) (lf 1677910035)) (node (lf 1482805) (lf 1103496269726875696) (lf 1482805) (lf 1482805)) (node (lf 1098997070629994644) (lf 7969903249436533407766) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3350935)) (node (node (lf 10537361549) (lf 8855355988668131672116) (lf 10537361549) (lf 10537361549)) (node (lf 35738356211743) (lf 828753600028393480) (lf 35738356211743) (lf 35738356211743)) (node (lf 1859747) (lf 7969876236634862157862) (lf 1859747) (lf 1859747)) (lf 136349911056395))) (node (node (node (lf 9740205143287027277830) (lf 6641602569237720039448) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15503581351) (lf 8412634137495366893632) (lf 15503581351) (lf 15503581351)) (node (lf 1035941177349128326) (lf 7305703363693911605260) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17248952559) (lf 8191264204709729747014) (lf 17248952559) (lf 17248952559))) (node (node (lf 14026940553) (lf 1117012564556595224) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 1103478674856214536) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 7969876226739257507860) (lf 14966989007) (lf 14966989007)) (lf 3227913)) (node (node (lf 48929945329673) (lf 8855301941074556616748) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015777091763) (lf 1103500669518282826) (lf 105015777091763) (lf 105015777091763)) (node (lf 136903762026649) (lf 999900282681540634) (lf 136903762026649) (lf 136903762026649)) (lf 3342673)) (node (node (lf 12819095707) (lf 1117024661063729204) (lf 12819095707) (lf 12819095707)) (node (lf 864796144299327646) (lf 882806691161735176) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16577847527) (lf 7305793452179133595690) (lf 16577847527) (lf 16577847527)) (lf 98960878764043))))))
set_option maxRecDepth 524288 in
private def p30558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c15541b1811206c20dac089036911d603384748137021c04d449d811a12720d9c089036509d6032827482cf018c0b3449b811a126a24fc08d093d0276043809c855f022c15744a1811a1282156c08b0559004e3c480128e7f1e2439f47218f121c823c0c78b1ec91bb63c586ec8ee31e2c3b8475f8ebe1e1a3bfc75f0efd1d9e3af87668ec31e043c246f18f1a1bc239ec78d0ec11bce3c6873c80271bcc00946f18de2004a376c6ed00253bc60328ef09e1f04340318f0e9e7b07e479e4ed581263b52750c06f1d4112d604a84b48177023c05d40b7811e02da1b8c6b706e10dce35b8372850701b414142c181260b02118c0930461156e35a855a82db01ac0b6417580d605d205ac08f016902ce04780b28173023c05c416f80d605ba2f8c6b30be1157e35a855e8ab31ad42ac455d8d6a15721b7c6b706dd0dd635b837486db1adc1b646cf8d621b3a74ec0911d39072604881c8838f02440e341cd8122073223dc06f08f511f6037847c9d871adc7614fab885a3b027d4c04f1d713a560368e948e971d2c1554fa780d607dc0c5816c9e0301ac0c18f009f4b17740194fa3821e05c603581709e6703b47994fa189ae3ab27cfc1f702e701ac0b94f9d81ea023c05a80b31e3b3e6c10f4735811607ac1e08735035d1d3678e874c9f371bac74f4f998cb2136a23cc021005e11e27cbc5c10dad11fe037847e9f2b07ec2d74f938596091239ac735055d1d4632682e28e6b1d4439a4f91820614b26a0cdcd06f235027c7c1ef1dfd1dde3af87768e631e2c3984747810e03a4165804101351bd600986f50e8d3e3601784629f1707dc0714f398062118a775cf39055d031606286711dd509ce03282729f1303ec042c06901091c5e38b80c49e2b3c5404f4783864e038a391c7830e453e1e33885189f0b1da437d4f83874a0e327c0c42309413c5e78b80c49de30bcc77847738f1a1dca7bfc09305fe038a388c061018a1c443c586fb00f6001c7794335866a038a7bec5a30dbd3dee24785169ef30de477f4f778a1a16ba7bac037013d3dc6273806108463dc27b9c0611ee3122423a4f6f8ef214627b6cf1501353dae07a80e28e371c6c0624f69818a1c443c586fb00f53d9e37f877c9ecb1c440624eeb9dd60c82779cef304e53d467a887469ec301847b04f638dfe1d6203fc06100fd3d8601d80769e4701847744eff80c23c8c3c0874704e200340038efe9e470184380872f1e453c5e78b82749e0f004c0628f070de11d4e3c087529ebf043c7aec06b040a05ba3b1c7890ec51dbe3af876e9e2b3c5406247138e2603127adc3c11e13031478481ae9eb30184073809b00f23d5e37f87088553022c1544f5587ba10223a8c7830ea13d4e3bf875f0e1d3d463c0870c8def1bdc3bf46f58f021bd238cc71901893b2e1a183628e971d2c765831c878f0d0c1e34f4f873e106a7a6c28507193d2e29286909e9307fc2024f4786920fa41e24f1381ea3c4a38fc71f0f1a1bf27a2c34307893d0e29986989e8316944d24f3f8a02038a3a0c0f30e810ffe06580d107fd3cf60d0841101f6087a79dc34306c13ce60628f070e993cde3c5874a8e8b1e243a246ff8f121bfa799c0651e653cd606f84049d93012c7644f33807201da383c78d0e0d3bb6776831e9e4b022c03282271e4a0aac3a18f318f1a1d3278bcf170e893cbe0328f249e5b11042f44f2b818a027478ac7110f161c123b6c0e905960c7a3a0c08f009202ca37cc0490096079237bc0c50df21c6a377c7410e8e1bbc37b86fb0eda3c5238ac71501893c5678a807a9e53031423a87150ed71e243b54f278e8e1e043b64f25844e09ca791c077000a059a790c09b063a3c7e3838f1d8f1a1d5a78dc0951e3313ec071472d8e5a0312395c7890e553c5e3c487148e5b1c5c39681668eb71bdc3ad4f15801211d2789c08f03c60ffa393c78b0e4d3ba603b80c51dd21bea788c7830e693bee77d87409e1f07a40b34f0d8f161d02399c78d0e653c2e28285ae8ed31e2c3b44f098e663c1e3c687129e0b0c0c781c4130801072e04881ca9e03043c0b64eff82ce01dc77ec7271df71e2c37d4ef98f1a1c7a77bc3d70db93bd637b87469de71d1c06286f70e313bc611382709ddf0c74776c0c51dd71d54774c78b0e210ffe02880b2839f02440e743fd87fe03741fe4ee7814e138a770c6b71dc13b9618a84089dc714c42a4456988de15a2770c34b06dd3b7e35d86b10dca0e8c3674edd8a6a162a76dc6b5069a051c1b74ed98cba11bc7424ed782ca0df219dc6e50d620ee4367432986760ca4071467b8cf61b5a76ac30905810c6e18d840c9da7192c25584da9da315cc767c5310a8d326664c82cb1c253abe2168eae9d9b0c7c3a08ecb8f161d5223bc06f08ed3b2603480fb032a0212396c7830e593b1e23c8ec58bfa18143574ec3869a0db2117c0d501b600ca116c22d045e1aba760c06f0a0611da75fc0fb03ee062410f4ebd8a1a038a75dc4e70a353ae607d8eb780d2068c0424eb5821e054a759c10106793ac6182866c9d5f025428184b49d5b170c36b4eab8b6e1b5a754c21f1d4f1bac36b4ea3812a109c7514ea580de109423c4ea3899213ec25a4ea189fa11da118c23105813a7e32c86d69d3b047c0e44e9b8a7214ec0194e99863219e274bc34907b20f0a74ac231060e0a0a749c3190599) (ReplayFast.packedGroup 6 0x442e09683629acf05942ba856a9acb206c1a4808f01220eac40881e502460d8a633c3ab1022443c88587fb082e02540498c67047e3fec42e4c67811e024c0488c671aca0b1c6b3510f8756204411c8f3aa21b14dc2cf510b811e024c20b82de8bf717ec35751098a2219ca883c65305c544061a49100a20b095c17251038d6e1b5a880c1ab078943fe01b80791eae1e1a87ec3d9081543ee01380d102e943e629985489afb33bc6be81d3191d3bf677e8166a1ef015405b4233846608d435750f581160bac38c50f380ca088c37650f1811a13c43c050ef85f207cc38a50ed84460912875c14306e943a607b82d5016d439e0ff83cb038d439608090e383f2038a870c4cd0dad437e08081fb01c54376676848f19cd436e285847ca1b31a3c27e852ca1af08ac16050d5882e104470650d3809a0212868c65d1581433e299858aa19b0c6420450cb98a205f461c50c982f205fc69b50c7820603d462750c5806e12ec04e50c38926123c6aa50c180ae055a85fc1e9021a06ba856c041215942f67dd8708a1773d5c04d4fdd808e3f7285cc0930612038a85bc64b0c7d1c7e248854500f21c7c09850b58de21bf2859c05b006542c62ec86bd0d5d0cc6198865901520b8a3a6c2eb063a1d3415450af85d6089416282aaa15b12ec165809f1e3e0c7a855c1fd022e05d2847c503211d42a60ff83cb06120fea853c3cb1da9429635d839d0d9d428e04c84c6a1430f5c84fc2a7079d427616d80f7016d426e1f486dea13317242f25097827e0dba84ac25706d9424e0a383ad06dd424637286d682b704440e3415582b600640aa4863876a0dba430c309080520e629b85588dc3218c35888390dc2218241cc8630d6220e484886d6909315ec83d4839811a021c32588490986145441c50918dc6218a370c6e120a9423e216847ea11b110c768508b8a621532843c659210d422635890878dc61b5a842c0870116119611f82d088b7116c00e8464a107133c232508181f202da83fc055099e109c22e507d8d5617c283dc5370ab541e634a85e2a0ef0d341ea50758a6e1572839c08701164142838c26506e541be1a68372a0db07040f2506b88a61572834c25f06e9419e37386d6a0cb114c2f8506385720f52830c5d10c79417e2558598a0bb07042cd505b867e0d8a82cc73d0ef50cd62ea85d300650c961928334a0af085410580e2a0ab191c36b5053829a0dca828c319059d413e09681d8a09b097c1b6504b857218fa824c6b50dad411e15c83cea08b0cac20d4f858112021c0eb4f6b8a66163a7a4c30907963d226c1c08f1ed5345e02a80b49a27344c0f48f849a27345c68981f11b05345e0f781eb03e6345a7c2c1ed03d6353a5fdc50917f6038a640c0ef01ce03b46404c1988ea3e1403d4bfb83ea08542c94bf198322fc417e8bfaa087175c31e4c1985e20bbc60c5041809202d281fc65909c1164e2c98e9ca07b04741a681c6a07707bc1bc8166a07317bc22f5037822207d40ee81c69ff719247fd5035838e072c08f8598a06703842964fa5840605ba745c03b00f539fe2ef8fa49cf739fc27584f51cf539fe74584e91cfd183e0178113022a11fc304c6090c1e1aba818c5850b5d40be33e833c9a17342c0bc817f1abd342e65a817d1a1540b60fc821e9eb710c421786ae9df7022c17a8f5a9dd7022c17a83c11dd5389e77d82729a833504713502b803205ba814c2231ec23bec138502786960db2725c4ed09d2392c71e860108fd4096035820301c5408e01b848f097e01e4810cf570139407e0c5821ea03b192c3214f8b80d63e2a80dc5c90bcd4066073803700ed405e17b87148d170404296868b1d59405632886d6a0270f040f581aea0231004201835307a90fc61f880e29d7b081c75e4f9d844a0aac7ce8246a01f054c0ad811306d94036336900b8bae190a804c66501c5401e0b79005805e11da801cfb708c140062868fda9fff142423f4ebd86223af27fec50908f93fee2e886429ff3191c3214ff7884a3fd628484769fe71cc40d84ff189fa3fa27f7c4bf01393fb60c581729eb31a3407a8f588d1b1a3434486d69fd70d0c1e142dd85ba1b5a7f4c42508ed3f9e018845e9fcb0d241e24fe38d9a160a7b7c7811edd3f86016826a9fbf04e412680329fbb15140984fdb862219b27ecc6430ba2177c1354fd7844e3c3479b8271055e0ddc1df83fa9fab079410f422d845a09aa7e9c6ff00f53f462858ea49f6303b42498fb09f9f03d40bb804901093f3620f84749f9713f423f4fc98c9a0b827e3c203021e05b27e2c64b0dad3f0e016811906de09aa7e0c3d708153efe1df840707f53ef637f807e9f771bfc03b4fb9884a11823a5c08b058a08943a54fb7885610a43574fb580a60b7426c80b69f6707b43c04fb18ce213b428c4faf8622100a7d6c5bb0dad3e861a083609f3b1cfc3a74f8185da3dee074804105963c827bac4411ee714542604f65821e05ba7accfa10a590e4e02881e31f390e2e1c586a707253c9e13a8f2708e91d2e175874a9e43021c7904f15810e3c52779c0651de53c5e0328f169d8f01bc76346ef80ce1bba39ac2f50e693c960778f7a8f1b02347c0478b810e3d623c4c4e91ee51e1e0438f748f0b0bcc792407b80c201ea03bc06100ed01f6030807c80f3018403c41af811206ba138c06504e1027e043809e8557)) (q (ReplayFast.packedGroup 6 0x38fa898d17705da4604076806f22620a6c6db513182fa124c89881ef1ef144c637186eb01b2035c037913108060e943dd517785da460407686eb01b2035c037917702fa124c814837706f2100c898518180de01ac6ad8d5d092616dc6ac51778b763a1a898ce610b6e3992236cd0f174e01bc034913122ee45e42368c271a0e30942468c1b0b7601a4037829b17aa01ac5de8b07184a017c0128015032e1b5c2f6829f08be2fcc25b90e109b2196407882ed18462e54273804122fb0b2c8bf8f1488db45e4034913100da01ac02f8025002a45f45868bc317d630bc2408c1f05362f6c11185bb032e1b5c2f6829f08be2fe425b84d90cb203c41768b9b00820b2c236917f82c61e728bec06900d6121c8bdc565178145e603780691802301c2438c04a2ef343c2dc9130a2eb0b2c77651738ca61b5a8b8c2ed04460b2c236cf15013e11b4384916f8e8a09ca8b6c025002a1ad43598460a2d7036c06491638d1a1b5c269852c9a1f16fc68751358aae458a687cd0f174e01a489a85b518623024240819f0d9a30842ab8582a2c7458c2ab9138a2d3440c01080152092055a8b3c1c1225144d60348d0f00de16d46144d0f9a1e121424785bf00de16d47414d0f974e16d40128015226a12242e08e770332155c2308d0f08b939de2df8e76a26b01bc01280151ce6390c2ab846108ba067c2e08d0f8caa458a683c06f00da379489a8de2975f36dc2498db4974f2ebc03780691752343c681849300de341c2da8d048f5701bc0348ba9092634145d38025002a117422f857d0f56145431187b69a1f01bc5d785b91a0d2ebe5d7848b0912343c2dc85b51a19459683d85ae9a2318642304d0f9a2216fc6874baf80d22ebc03485b50b722eb65d684871755458e01080152206055a8b0c2f91ef1457e14f8e1a9d2309cc1bb8e90a2bb00dc774515b9c7e45662428e34a2af42f404e515582f21eea8a9c62308bd45462f686d6a29f12ac31e514d8cb202c4271512d844644b28a5c29f0d21211e2378846a29308fc2f45147804a005432891458bda117a8a1d13b18013066008800718314506298854aa27f123c6a84ba780de2e9c244848f19f52e9e0378069175212045d3513d87ae1b7a89dc489091e38c289cc025002a17b4230513780de01a461a84891d0d09be7b086fb04de1e0289ac06f00da01a4243849317c93a4606b806f00d6358474083790bea39a47d78e90a2670f5c1ca4ba1976a05ec5d0513180de01ac0348c35178a1594614512f8cba1b6a72bce430bea395a3e1c3e10dbd1e5e3e187968f6b1ed423787a8a0fb195c132907d06d944b61768ef28ddf1bbc139512b8d521ab411b512986a60f42893c1fd032205ba892c22322470bec1394fd38a2e3f4c3be5121809203cc042511f8a1611fa87dc4cf20f3109c25a491d8216074c0d841b58b0e06d243bc06303e21c6221ac4350d5d201606480c7084e01640194183830605ba3e9c11b02e91e863d087d310ee04ac4a147d3824e04b447a47a1913e247409489e48f2f1e5c3d6812d0f411f0e40287c302561f4a402c129024e2012805c1ab0b153e3604c81da9c4f1aec6bfc3a70d9d32d61cd8ee0995b11042f14c9383f242e2635c4ab09c121362e485e2903f41e41b1481d8da6129426f48138da6138c2de85588fe30d4409e83728fdb196405882e28fc300647c647db87c2102a3ebc57d20f51f4602a80ba8f970254049900a8f93106c3e0c3150ce91e963d283ac8f67023c049865704ca0b923d2c08f01260cac12b82de8f37095c1ba43ad8f360eb4411479f9c4e01ea1d6c79b102643ec04a8027002e024410b87cb075a15ec2c0881d02a61e94298812902ca359c6568cb50b46161c2ce881e875b0eb437287b28f370eb487d87c90dd6085c3f0879b0f3e1ece42186ce8f3f1f0404a8027002e02442bd858102a61fb43cf8531025205946b38cad196a168c2c3859d0fe11e6e1d686eb042e43ec3d980950056005c0498ffb10861f6c367857b0b021f5c3cd87d108c205942218d3c8f670eb406a80d101221ecc2c281ab0b5e16946bf47b3875a1bac10b88430d9e15ec88a87b290870354069809501261a8c35c911a8f6743ec0478027002e16040a98c6b109a210c3d980990252059461c4c6b812a02442da859c90a70d241e1484b8252319a3f0c2170f920eb43fd87e11096202404a80931ff6192c32185d70c51212e04a808f0126024442580991ff6214c635885690a7217442580d301a2023c01580170f62214c2318405088a0fa46494c6b835631aa63dc2cb18f5206e28a867290330254048859c902f0fa471647e388463c1a3e4c81b075a206437282170f9206ac35888170fc5206637283ad012a024440c859d0b3e1a942da86ce902f023c0488c6b01323f1440b5115812a024c7fd808f0056005c3259114a23b11142f1464f8c9e1b5a88dc6430c8a191c33651198cb61b721d6c3b90759445e095836290131944404511588c21382883c08f01260ccc883511386824432888c34106c5443e047809103c9443609383629acb08fc79d4809812a023c3e3c52509bd1ec604a809122191e8e3e388090f4604b43d848098252049c40447c78f361f1c09587d698cf14c42ba8548875b208c6338d650fc206ac42b881b06920254048859d0b3e168c297853710a6359c3de83ad1022) (ReplayFast.packedGroup 6 0x17c01187170e2a3c443a28ef117da0b041df86350c5e308c61581b50db22f341e58c0e8def01bc034808b011a2fb431a8c228d970364064806f00d2005407580f1172a2fcc05b8651082e0cf2346c68d00d201bc6008fe30af61eea346c06900de069460045b78ca2419a236c06900de01ac5de85b90b7e30a42b18c2687271aa42ae41998b6e0664346846d01ae01bc035806900be1b2c5958795192e306c5de8ba9034a16fc7cb81f1184a0e4c2758b95010e010c07584bf053e2fcc17686f71e2a19c41638c2b0c5e2fb264bc5bf0ace2bda595c5b703321a34037806918022ffc24085bf18092bde035806917761eae2408bc08f2b01a401080150d6e1ad457b819f02ad1b2e2db81990d1a01bc036806917ca2f8c24085bf17d116de346806f00da1eac365848f0b6e16fc6f145b78f561a3403787950b6e16f45958b670dad2cae2de806f192e2cac36b4c97833e45a22dbc7950f560664346806f0b6e3e5a3cac6cb091e1eac0378c970f2a088c659829b1b6932ce06d80c90f6f1a243db4c978d96123c0cc868d00de16fc8ad4b338df601da3cac68d0d9a0a7c365848f0f561a3403785bf1c2a1b2c247806b0f5601bc34685bf1ab211b42d180ed05da191c59985f304e63bd43ca887709e213e473d862d1d092e7e165809e9667192431446cb88da1a340cc87ab00de38c467d8b331cde2dcc2e086d709d603bc0358d5103e201b46ed86cb02ca0a7c70882ed173e09c4111829b1b5d2e7e037806d1bb60bb402f87451dea1c5487a80871bfe325c16c8f128d9706643d5806f0d1a38c43658cfa96671eac34685110ae212523d5c489090a11b40cc806b1666159c6a946cb8d9a067c3dd424986ee3c5a0ccc1990d1a09242ab819f1fc50926346846d04921b2c2b3806b0b7e32da37bc6f70a351b2e124848900d211b40358b9e84930664346846d00de2ccc3658d0300de01a45d48ce10d9a01ac65981f109d603bc0368ccf00be009400a87ab226a1c5438d86ff0e7e1d143bf824908be12dc28d866f0c5217cc14d82730446332a124c5e10bde332c01d82231ec20924138817706be0ddc1bc83bd082233d23d5c06f00d22ea467086cd00d632cc0f884eb01de45b42d1805f034a32fc38a87450b0615442e0859921c201bc0358cb300da333c01280150f5640e40b28ccb1a03088c1384cbf819201bc00a8087011a02246258d01197e077c26780b499c301b40378ccf05da0a7c670513581b601bc043808d189643ec68046cb83321a342ab819f226a1b2c2c151718cba17da7bcc65d1edb0f8436e4bad8b7a1b5a0ccc199166716fc3464867974633a42448cec83331a34433819919d9219e43380690d1a12240cc8ba290cf1a340378ce9033306642e091348f4f1e9c60084911c611e9e245848317fd1a36236806b00d245c43468bad0f4e219c8be856110cf01bc034806b22ee309a3d3d16300de01ac3d388670926158c6ac486780de341c2d1806b1d02385c6ad80ef09d60bb40f8829b175e00ec06b80c900de017c2e286eb032e087c0e881e31942021c1658f6c8f4f01ac24584890ace3582346c06b22f21a34242848b1e5e1e9c8b58d548f4f11b42b3868d88da01bc036806b0d1a37942b18d268d1b45e4037806b0d1a2ccc6ad849122d63542346c46d22e201bc34685631c2d1a368bc80db019201bc3d3817d16f63ab434687b78c9614b23d3c2ed22f203b423681f123023bfc7bc83770ac601bc6828b7b1cc6461436b819708221e9c34480db019214b432c88670f6d461606c80d70dd6100a8c0d17908da01bc03591810916460e2b18d3ea30301bc0358e4122ff159c6a2517988da01bc035806922f2309c8bec567178545e6236806f00d601a42b091778ac62ef25cfc567173d2eb60378bad22ee34142498d02a2ef122c2448d0c975b01bc0348bad175145c60378069053e458c8b88c01180e2c04241916b17fd45c68b1806f22e239045b3849122d638c28b8d163090a122c7978e3722d731dc756516380de45e45d3cba70916343e2448e4c974f39043cec4931c7d170e5bd849116e516de5bc848f16e511b6687846d0b861224245879d0b6e0a7c72645b7890a122c79785b722d60a7c71b479d88da170c5d38d0f0f39454e1138ef29d0708fc1b2479d890a122c79785b71d061e72797d16d16ed3a0e24584850dae31dc2dc8e788f3b122c242848900da01ac02f8025002a37a45c08e751c9a358470d86d7053603b40cb85ed1b76117c01d84b70cb2136465282cb22fe45c22e1cba71a1e11b42db806f00d6009400a85c31d0612442498e6f1c7e35645bc829b02fa36d40cb86d7053e17b470a845f0cb213643ce82cb193d3a0e683806f00d6017c01280151c82356c7408b7b091e03bc738829b1b6e065c01d86d70bda0a7c22f8e17096e438432c84d905da39f465084e722f939ce1798f2e8b87343c23685b90b8536368a9852c98ef036c06484d3228e14b2433c3190f3920ae433831910552df6076806f00da363463b803b059642f43c345c38b6e036c064806f1d0e2df424884931ce6458c74145b780de170c8c09177230616dc14f8e18a30701bc14f8e150926385a8c0c489091644c42db915f1c9944c6729829f1c3d170e8988489091616ec2e18e8ea26301bc03691772262379c2db8d06a2ef390472184930b6e))) (q (q (ReplayFast.packedGroup 6 0x1bec799829f1c39059e02f8163087215c424b416382ce01d4244805f013e17042da816309d245b403680690d9a0a6c36b914709b213342f6829f0c522e3c5ce8b8d17222e5c2f981f1044603c4176808d1de5058e02f85c102c5059e03a8167004a005420b845f0c461864423851508de217a20bc0970a220e8632584de82cf017c8b685c121c2058e012916d0b85036e2ca81c881b30ddc85440d780be069404f405f80ea017c244848b01ae066404f915f00da37a40bc810901da3ccc17686fb0e4e3c3414d903b1b7639a4814822308223a4206bc07500be122c2428f2f033205e408481230b72035c2dc805f00ea121424585671cf1035e3db85130ace01d40cc80390916027c0368ded19523a34898808708463ccc37d90f3053636fa02fc05f0aca01d202fc163013e01d40cc8069083230bc24084e9183e105c06c86f701ae0424034805f02ce1cb43948087011a000c77c8b9b185a133c3ca40d780d201d420c8c2f0902307c0cc812301b6035c0f891370d961cfa06cc06900ea1064617809f033204240b184e9074201b45f580d901ae0ddc1bc84031829105e036806917d60bb420b46f780d203c420bc29f17f10e86036806917d6017c20b841117f2305417680f106f207bc396878f07421e4220cc41900e91a362b38074883301a420c416380d201d40b18c1f090230bc20cc5b90e6d058e0cc8123013e01a43468b0d01b6035c0b184190dee17120b1c07500d2066404f81770d1a30bc274806d17d6035c064805f004a005410f81d10e7e0a7c2f68bf908be0bb407884b709b22e6c0b18087007e3caa39fc07500d22c3436b85bb0e6f159c61a468d80d22c348b545c3802a454422f409f80ea01ac034809f176e159c04f80690b86458c2da8c088b87027c03a80690b7e16e460385611811144e63b80db01921354236d0670a59027e03a848900d6027c8b18d430b6a159c7274415882a1b5a04fc075091601ac04f85bf1a89027e03a848b0b7e01d42dc85671ca501d6037846d00ea027c289913b0b7e38fa289c09f033201ac03780751a7e11b40bc80390b7e38fc0778b3300ea11b40cc806b00de34fc0bc8109013e16fc71f80ef0b6a390c0f884eb0a2617045b385c31c06104c5f686d68b8701bc0368dcb00d2017c011831505da1e040458087011237dc6448d79054a0b5c853451380d601bc69f806d1b96017c1c58e2505f20de43c8872c813f11b4035806f00ea34fc5d38e410b72158c721407588da066406d80c900de01ac0128015053e170c03a87372192385c2498e151b1a01bc2898c7f01ce00e425b809f0dfa01da04fc0e700de01ac699806d1b8a00e40108707013a027c14d81d103a6366c6b882c90d1a37cc81490e706f2383239bc0750b8645b40cc846d007201bc012801501da1cdc0bc81090e7e144c68382ed1e661bec37e87011e1a3be4379875b05362ebc11182730be61e5426c87bb08c2178412386d708321b24311882a8f771e5406b80c9002a150c229813103a202cc161831d063e101c337821f077618a23cac0c9004a005405a845d03a21e523dbc025002a1324751907b08b91cfe39b817901da00e4037873f1a0e3ccc37d86fd0e4e1c1c379829b175e1edc64f849319411ede1118025002a1edc16584b7048e178422f473f81b6032401280151b1a132425b817901da00e403b86fb0dfa1c9c383829b16fa0bb43db85b90e7d1ede0378023013a027c0e98b9f05860b1c5d48d69214e364a39fc06f00be328c64e81f121e11cde076803900de01ac6ad849302fe356403b86fd0e021c1c3ad851318c21cdc25b809f05960a6c68f473780d601bc0368d2705da036c0648025002a14b422f866f0bde0c7c1658d1e8a2745b406d8f5880eb170c8b6819908da0a7c01c806f024601ac0d285bf0d9a0a6c3dd817900ea35646998d1f0f6e352c39b8c611996144c0ef810b1a291cde035806f00da05e469381a50072017c04382cb0e6e049c2da90ed1aba1cfc27590ee8e6f0b2c11182ed1ef632cc20387090e7e1d14876827106be0ddc1de451380d601bc0368d2705da45b42df8d59034a032402f80151996077c65f8d150e6e3c4404481eb0eb61c5c28984e7063e355c16184cf016d332e06b80c9002a087c05a84d91d4d32fe035806f01b2008c0e881df1a2a07ac80981af1a5e0efc16082d91f2d1ede035806f00da349c14d8d1f04460bb436681a522da035c0648025002a10443db821f06ee074413887430e0e32cc6308f970bda136422f4cb38596026a3ddc6cd034a1eea64bc1f102cd2ea6037806b1a3e36ac084903a8f6f036406b841107f641bc1de45c388da01bc0cc85c317521b340d291550f6d30ae18c840c8f6f01bc035913f1ab1170e06d80c90f6e170a614c4430ae639c22e1c06f0b7e170c7564bed81b203240128015228e0cf432c865708bd2ea65d48493092239ba5d4ce71091e3a02595c1ef22c11e562a181308d1b01bc01082ed05f20bcc70690e71be511b60cc806900de01ac5de846d184a1a346138563091a30a460d85bb00de01a4583812301b6035c37bc6d70d97459489c468d80d201bc2368c25033201ac5de810918022c1c346816502c617042da8c290dae1934275806d00de01a45f280d901921b2c37b82ed05f20bec5f990d5205e30aa37bc6f700da01bc0348be501b2) (ReplayFast.packedGroup 6 0x46a60918dfe9acf14cc1b985f10246359a8d3c11b02e146961d89096a34701540f251a1867e3f8a8cfc3d103f221861ea886107a1467632e8674a337145474c51998256239a8cbc1e501ea02da8cac44f0be1007e048801f2311464e8c283cea3231694743518f82063b9a8c6cd451ba2301c7038cef1c563e3e17c837902f203b47c7518b82de0e2a8c4c3d107a6024c8c251878122024c1e9518586b20d6c01950918d7a42428c0d12306c145f632e8672a13f0d4c84f51798b4a1b6a76cc5151db145de1eb91288cef0c6433b5173863219d28b6c23f213145ae1658364a2d311bc8b84deb8a6a37aa8b2c5a5225d458e02880b2a2bf1af42ed86aea2b702b422a84e2a2ab1aac1e75151824e076283dc5370ab241ec8a3c427227f016422f51398246444289bc3a520b544d61a983f7079d1e3e35e878ea2631ac41a986bb0d5d332e3298ccaa24f100c1e7505b8502416a891c33f079d43d619787eca1e743e457550ef81ea02ca876c4451859439e35d83a3071943968888a48a1b31af41c850d58b2e1aba864c0dd043d21ce0958872a17708fc65a472986721ca284dc3d7079d42461408f82a10b08fc1b0501b847e406a834c23f1f4110d62198434a0c30d4c1f683d0a0b71af459942d181320b4282cc0990989205602f8814a083014c05a503b89f6171281cc12d185940be1eb8ee4a04703e405a50138a2217127f7c3d708113f8e11c83609fbf13ec28386909fa708e42f44c2d985a15327e1c12d088a422a2a3c531088a151a659c42719653e5e1a983f9079d3dee1ea8f6f879e07fc0e44f59815e0b8a7a8c6150c513cce35c86149e5f169436f4f2b81be100a790c1f5038d3bee1cf838a9dd704440a84e9180be20f2412c05f10493a160ff84009cf706a41e34e79805e00740ab43c387ba0f0a73bc5110cf1387618a840c9c23149437385c49c1b169484d4dff8ae215226fbc12d1d9537ce82d83d09bd716942c4409f8b92027a6e2ccf30ce233b26ded0dd174536be4e083e1135936ae197869090e304b409588709b37016c2304d9381e23dba6c6c1f5039135e635890909acf10e42a64d3586560b9a697c4770c2934a602d84e29a4f04b48884d21825a152268fc4571a0f099c2f84cfb8ae23b3a67ac955025a2b9a670c21b0b05333e32e86dc99970ccc3944cbf84720d9265ac12d06c932ce12d85f098ff06a40ea47fd80be1ff2631c05f106131861ee8f44986b07d40714c318a9230b634b8362984303bc7e94bfb80de2fea5f6c25d1fbd2ed60f58efa975f07ac7754ba9821e3f0a5d3c0e91e4104ce0238132973f11044264b9180ca43ba307c50b0c1d125e3268496971f01045cf41b583da06d25c6c03b21d92df60758fee966f041486c4af78606439242cc5311acd213e07590228f1700dc3c546f789ce1bda06dc20101b5060e0fb8182908b045c893483f840e3eba41ac3ab20d11e1e07387868feb1924830413f827e32d22c9c2010b2508c618382308b1b191c2c6864910b21ffc32687f5047e20d241cc05304d520d6043808b05a21fd2414c5f50ddd1fce0e0859c8fdf07043f5c59b0d5a0f523f4c08901160f1a3f2c50d0b870c2c071458d8ffe20d42c682170ffe1fa441a858d0c92021c04684c50b86086c32684b702aa087405c88450f4211143ea81270f5d170e04680870fd2131421c864d0112022c41f855f0ab207ec78985370b8631bc31a8c688b1b19343f285a30fd20224046808720e61fcc262858d087211143f787eb107e20e23f2c64d0c92021c04587e508ca20a241ac7ff0fd21b4c0468087106a171428884c2908b0234043808b188218d462648358fd220fc422884f0c9202340438af710691fce32686490fe5213e3f4808d010e11142624845810e022c32686490fd61194427483f8fd20234043857b15ee20fa3f4c6490fd2192c42247e9a10a193432587e896670d4c1c648018256319a3ffc7ff1001202e2bd86ce8fff023404387ff0c8e202c57bc51509852006325880082671514099485f8d5a0e42423c34d07a11bbe60c86ee9057111485147f795ca1114569468d806e1a323ddc22305f209c23dbc0f320811e5629b859a8f2308040ad478f8d5e3edc39fc5db00651ca637486908def108425c849a8d970f5420246998c02447a346c0e7217601da2e1c1dd1d39144e32585dd095218f2266c6e722e5125e15c82e088331bcc3a1441780aa02ca0ccc4e9083e123425f804301d615d422390590a2d058e027808481af007423b409f86821a6203ac5f52245017e04f805f00ea035c245806b091235842428d5518ee2cdc75640d780d601a45e1848709062f045dd8c7701ae15845e240d780d601a457c8eaa813f16fc035806900be027c03a8025002a035c0b186cd053e2ed40cc85ed08be136432c829b17122ecc16587f68333017c03a80d722da3e5a0b1c07500be035c04f819900721224366806b00da34a48b68025002a0a6c2e08d2104460a7c69a80ed05da1b5c8a385ed08be18a425b84d90be6318c1398f51173d035e0358af7090a12246a9405f80ea017c06b8163090a12242da868d1ced058e06b805f00ea01a42df85b502c612042b38c2082cf077c05a41638b6a01a42b38c3081af027c02f816301ae01d40cc85bf0536059c0bc878f0072042403685b508d2159c6f58dbd21e6)) (q (ReplayFast.packedGroup 6 0x214a86ad0d507a937be2eb8dee887b0b2c00880090e861c1c3798b8f048e172c21e85e2a5fb044408a859aa5f70e6481352f98a4a136a93dc093061649ea90ec9070aea2b9252bc6a52439286652b83e914314bde76a92470fea09aa414c4f710511a5e073807a8adb13f423e437d86fa1a5c2b652f582061712979c85d0ff608fc40852f18056117a04dc03701354bbe0bb816e846708cc16052ed83fe0f2c81a52eb8a0a41e2974c58503914b9e16382eb06394b962f792c0a5c708cc76a4f639ec60c72970c6d709a61a2a96fc2f90f014b7601b8078a5b7032c06f852ca5b3006496c5145805e00643259144838f08040e34c69840a05ca3a6c08b011231a2062c2f10189089611282c50e994b66017845ea5af00c4017835d1f6d3bbe04582eb058a3bba96ac5f3044609ca969cdcb06f23892968c7670e1d4b3e32690889c03045c70052cd8096055a951c64925454b2e36982e0a593194c17052c78956167a81dc5ab20761662962c14706e93ce602d8f3904d54b0e2738518a583016c13552bfa45e00cc09a836ea57b053477052bb8a0a12d292bc6b724ad4ae63258d788e2f3a6c2ac45a98b521c5a95bc2a71fd54ad61958496a56712cc2cc43eb83e60fac78447c987ae1f22958c3971dc14abe1cb90269e1303c42758eee800b016c9214001811200040028f089e3307d404881031e313e1e0788f869e0707e47814f6980c23da2956c6071d491d76078831f0a321dfc3ae52aba48e3b52932c1b124ca01e2954c093060e038a11ac2c1046a18f2953c11701b51c7e01c871ea54b107c2418545088d4a8e2e8863ea54337441bc8e2a86930d241be529f81da01ea1edc3db08114a762eb904aa53706a47a25299893218f294bcdcb252b159c6e952938d561a8c1c8529197be17d460050b5a16a01ea1bdc34907b20dea947c6b50d5e154c1b9528da0960ae48aa504b8c9a412a37ac2230dea1eea6f7c6471bdd40fe058903e9a3f196468f50658caa41925c7c0e9171d31ae3258c6a8307043c0c1528b8d761b8c1d4928084df0194137472d80c61cb2725c4e71c953f5e1798fd6a513123c01e8078a2d745ac20652878d6a4a162c18b6aa507012c04252818b021b3a93fc05908b949f61a8836ea4f7040c79f52798afa156a886c343221949de0948548a4eb0c1486f527399de301c0bc8d44a4e318fc1188614a4df381c6d28c8f1f023742936c08f012a1382935c1690721007e048809301a2034c808801e81e703cc05b5259a4b22a2a2eac5d5049e09e41aa8236a4d31aac351838ea4cf09e411b52658e661bf2308c6110d5d229e1ee88a6a4c7081c200522588b24892930c5370a76073a92fc1f5039d497602c8156a4b700cc0de9188a4b315cc53d5257869642c292ac6670c7d494e22885390ab937be331863e9b1f024404983d498f737bc63d8d8ea4a337e470382c7191d493e7118e390db238ea921c0952485493610383d0a41306f409c81e492cb0f841ee8964878b0f741e241bf837e4822925c2ff060a18fa924c2ff058138060fe816e9b3f380464282cb1b3d2df60218b7ca48f0d341b7524583fa045c0b65243884e00ca920c0e1058110ce21984b49f4b0e447d2838c8d07174434141b7836e07dc090523f87ba102a91ece2b1ca61b6472a523b8376166a90cd21919f148a635e922d0d5d485690a922894030f745005239807201e291bc425245d48d61c8923382361aba918c139006548be1a78351006548962289224a45b0d5491646838d0618fa916c357006548ae53783dd153148960a69224a45329641f48a1ca44f0f7436f52258fe20dcc1a78032a44705341ba45698a6a16942b452219d3600cc09d855aa43f02c426f521d8d5a0e3290dc5a5113948666a681791829485e35f86ae94a7294c1f48a12a42b0f841ee8a0c94cb169453252138d7632ca908c113022a1aba659c35707191a0e2e8864d0c86141c12d82e10d0632ca907c227175d48361ee8ccea417145433c52098a7e166a659c2e10c323ac23f5c5d10c9a0ae431f9207196607043f583d30622081c8084cb39966193415c80b104b60b92903c6b3240932ce15c85d10c9a190c31f8507196612d21f8c3ef07e148163268ea6a40748142b99202a40b29d42bb88cea40715d4465520195ce15d448451ff847210e42f44d53a3fe15d46a951ff91f615dc5584d538ae6239a6a8c99f0aea22425ddcd53177612246a851fd847e25ca8fdc1c10b3d47e6165868ca3ef1a942ac51f58416077443051f38b3e16ba8f8c6e31c4d47be06680cb080547b618682a4a3d726a411f89fca3d3265c11f89e0a3cf109423d51e58606100a8f1d1cf06d9426e84d8408a3b311148ec51e1935608fc4ff4c99993236c2809c5a32025477e4ec8441139d47763b9877aa3b70f8486651d988862a9a899c44508862a7a39fc5d90e7d15ae8af803282bb14d42d2856b0dbe057489951d783820f428eac44d0ab9474e11f91d186ca0d840918695236a15728e2d1c507a1473e126825d0065473632884e2a3973d4c28b51c984ba0dca8e3c0f10ce20bc47764aa5888a110c55251c587ae3cba8e1c535238316942c551bf80ae3f828dec289072146ee89e83cea37304ac61851b787ae43328dac4390bcd46ce1d486cea363162c34b8360a35f08fc8d6c3610d2a17928d5c12b2221) (ReplayFast.packedGroup 6 0xba43088c55005a030c145860305050a2e061828b18860bbc1c04611a77e030a305c60b0c214eb662993ad0a7e16ba061cc3f05f2311c1768c43004e030c0108af6818730fc1768c4305f2311c1748f0305f631542838c4d0a16312c211850d18a60bcc62082f9188e030c08383bf079630ec2c381b50e721ddc25053c783e207b461c8c3b022e4e960f38f3fa74a05ba17ec4ed05fa1c52397c3051e7d079e9e481e70e5e313c9e38c4b01be123c9de41e78e5e313c0f384eb03f6314a9e9c01d01091c463bf851683cf1cbc62793d527a6337c61f81e7143207d40fc8b871876311c04482f90e214f5607793c8a7a717cc9e38c4b01be11f29e8c079001211d29e3d3c703f6159c62953cb86f21eea397d3c90e5e07e4623472f8e5e4f1e0fb8c388e5f1cbc2df93c68e5f337c61f837927961cbc77a8cdf187e0de40f391610f7603b461e829718854f3e07693c8a79b3fa462553cb83ee07d461c8f0f18750e061c08c46a79328645c353c783ee432a9e2c6d918a54f0e27b84f318963eac62653c1851e2e1a9d9c0ed27654efe17893b285170a2c62253bd9fd231229ddc03b27514ee60808f8aa76f139c9dac42109394ece1468c42851f0a3c62253b198864ebe14f8c449b2719c46c95233823248ca981cc4d211e312a7dfc16d18710aa617582c526063efc154539d8ace4e729d6c20723e718ec8f953ab8ce20c7a9d4cc45050e30f29d3c4890916313c2d88c50a7474e8c62853a5831631129d1c19318894dfe86384e909ce13b46258c4d18aa4c5e300908ea16706347ae4fb79f6e42ca878c11702dd315e0c88c50870f4e540338c4301e200ec03d86fb1e1a0e1c61f82ed04464e0c1388c5506ee14342838c53189a43c40f881ed18ae30e21c3d395188603c401d807b0e061dfc37d876909ca4e8c2f98e7518aa14342838c53189a02342b38561187231440c693171c020e1c61d8c4703d64dfa9d1c4e501e23dc4626850718aa4e86338851ca73f03ec8638b87272a00ec9cb539d82ea30e29ccd39b187207dc9cc539b8aca159c62885b518a54e660c4816f00323e229cbc0ef00f54e56244848709022e1c6288fa918914e4e162831e870b0e146224381870231129c8cfab18954e3e032871b1de61ddc00884a0a2a7022c8a9538da15230ea9c5c5b118a54e269c18298a70f17d427b876b0e8a11d49c2c01100e94e0e07882fb091220a29c0c2ed00ca1c643b0866085332e1c14c8c448007000c005879ea68b316c6224fed850e311273acc4305e203c424488291a3730fc66fc2911889335e0b98c451993063c0c98b870916314262dc1e71fd9315e8558c3a94ab01d46254a19854631122fdc5ff0bf5285e50b8c1f091239d250bc481090a30ba504c36d1dc2015c0a94a078ca60cbc9a249779992335c1628cde92cf259c50b83e914a9259e1f083dd140d259650c83e107ba28224adc96512ce0fa44bb490b92160b241628c5a9217315c1638d1a90ff2a2c49a812d139521b6436887f121e04ac485487f824e04a44ad486d910e21b4096887e9a134e0468484bd189d4e0625f84b918994dfe1778f6893b704ac4ed537d83ee05ba3fbc7f715dd4d76045935ca6734ce45c0537b83c64de287fc0e721fd4de60288158a107015435986b521054b0e25c92c30ef61dcc24e537780b20562961c4b925854d869b082e49ea73d4c28c531d80aa4c724a2c42708c1247e1ea81ff079d22a643c89450256247a453c8a711514dd635586390d954dce19793718472125a799c5d71e654dbe07f928294030f84500536d80364dae0188460a6d305348875367812a024c7fc5105811e024c8825361802e00a49b0536599da331466e8cd501e208929b1c08f01261d429b0c32f04d54d7e04780930da60b929aec2f50e59330e16482c719854d6e32687ca8f4b41dc3d25359a01a19029abc17919c91f8e27787e2a237035406980950126446a5c5cb8b0b0e2e729aac55708c141de049809120ed4d4e8478fcb09bd0e4e229839320c94d46017853d038f167c0e3859885ab0b5418183d503fe038a9a7c033038a46229a6c5d1005e0ae41ad904b1ff60f5428381c509694d2e04980951ff5341e32b84591a0d4d2615c8497268f0b9407b80b4a68b095c1704125868e04941b153438d661a7434d86b10c520a3430a53418a0e3f6a7abcf570f0d4cfe07d90d2a67b12245a0533b8b46417a437c893115e04b4437533989122dea99bc0ef01da2d7a114c22304520d8299ac69506c14cce26580f909f614b2998c28d08354cbe248849316e92d8e17d82ed16c54cb6111932b85da09ca994c29b16014c9e26a845aa64b135468b532385060a92944c0ef25114c8625d8c20a4ab1a7436a9254a63f4c7c5b98b6509160a8c582531f890612445b382a3160d4c7635986b51f714c6e452823f12094c664a4812b12454c5e0b6802d05054a9602392a4818b03c406243958d7a0e5298ac3e90db94c4e32693118bae18fa822c3b920894c3e7008394a61b0e341c88203246a05ba3c8c59f0f221662985c2b507a93f9e00d8fe6a613114c2ac52758a1a49d23f9c4ab0fe549362868505208548b6100924c8f1f48b43c7530580c24c12983c34506c54c1603180671779008e01880290046006c8c953039ec63d82980c57d0abd03ce02480f2a5ff01642ac485387d2)))) (q (q (q (ReplayFast.packedGroup 6 0x3134629808d272a0c8438c87811dea1bec9ce837704920a62190c1f1064230e21c3c31501c2079c9cc8387170d10c617693cf0186079c37f874500fe0a3c0bb90cb06ee05b2207c5d10be10a2e9d78c43051631121c2c6011d4a1a6431484310c9217c21c0c16f18710a2e2df8c5102064f3c28083850516310437d8f37081e0e0461f428b94322e1c28080c303ce15c423a828b00fd11d6248848b1892312c3008ea4881f030c0f38f0d1de20ddc7d38c3906f2311c18884111fad0e16081850103ce024c185927b1f1601bc61c8c4b0b7e1594628438183ce01b49548289188242bc61e4329884a1a62190c0c303ce15849d1816e860f19341734301839e30ea145c17702de432a0c7c1050e5d030e0c78c3901864e6c62540c3860e030c3038c3e8187063c61c802f018607c47fa8c528187063c61c830106f2311c06183070be60ca41c0837703ce31141458c43081e100a145c02f0d32030c9e78329060e17cc8a98c41031e30e41808379188e0ddc62a828b27020c84044840727190a2e62a802f0ce20a2a190d3cf27020c84005916f0eb10e061818309188631049e79152865300bc2728476861f311c85c8c40860f00bc23d4301805e11ec802850918a6063c61c84e503e213f462793d50186140c626808d00c61c6477a85f30c0e09d461f4249849201ea147d29f0493001c138422586f209c20c7cc450316063c1128c55061e30fc124830b18823bc41bb81e702e509260c7822518aa0c3c61f811718760c44623830b18820f0411380c30c1908960c7822518860bfc1808c41187e09243a1828f0be639ca147c2490e86063c1128c43060230fc17f8c41044e29540c780e108f1092608b8c3b031e08946218303188e0bfc62083c1060230fc11380c30c1508961128c4b049230fc0c780e1005e09fc23f4225849230fc50c8b8700c2045c61d818f061a311c1838c4107824f3c066810703ce13dc5da81d1044a101c80f8c44844b4f3c11293a8849300bc14793cf0492019408b8c3b0112030c38a818f01c200bc0f38477189617d49c38f1706ee335a124c18f01c2033408b8c3b02360464061802f0042009c05e81ed03d6314c6238ebd14320c3462a8b87187e092462593a7105109265898ec6831f046c08c802f162609240c78ec718950a2e7508c4e836b31342f9908e831f063c62a80270042079c12480e3051630fc06180e51432431c9ca8829170d063e013802103ce092407180e5031e311c1458c3f00ca045c61d808902360464061802f1626184c6268609036a0e04357863926ea31041bb82271de21d0c3a28f310ee61c5415781ad070906d612486090cda19bc58981e7022e046408d818f188e184c62680270042038c0728c3b0186041c1c48475080a100c1df84070652310c19087570e6606d49d646099626079c08b81190236063c6238613189a17cc30486111895184e31b863b08ea1aba308c0270042079c12480e301ca0a2c61f80c309de286486393950dde2e1a295c3bf03690e162eb838488eb0e243654249849228645c380ed276109260c78c47049231141c18c5a849313941458c3f00ca045c61d80890186006438c87150e363bd43b5877704923154295850309f6312c62785f5270a139406784750f12121c5c38c57010914ae08b8c3b0112030c272828b187e019438d87770492313462a84e50112030c032871b0eee1c543b587190ec21fd4295858718a6142427f8c4b189e17d4211866108ea145424e452b89ca00bc00c84a1093e108425b845f18910926272850b0a1a141c6258c530c2231320c7c28b187e019408b8c3b0112030c0f5818f049214ac272850b0a1a141c38d8c4b18a631343bb86118b0e1e32295c18f0492045c61d81eb051630fc044811b0232030c0f38b130a5617cc3048c4b0c2231048f9863b18a6313427a8587271d18460618227078239cc306c7430c173cc4157452b804e00840f380e3031e092408b8c3b051630fc01783810c1614ac626460b805e063c305911f1896092408b8c3b0112030c0f5828b187e0194013802103ce038c1c0871b0eee108c0f390310941182e0c78249022e30ec04480c303d60a2c61f8065005e009c01081e701c60e0438d877718a6182c6268587070b128421183848c1730ec295c0650c76483c6204385a23e312a1c0d11f189613a4627852b0cd90926010802703ce03949ea80e30a02313a0c7c021004e079c62a818f01ca4f540718c4f09fe4f120c7cc5507024f141c2802f1ffe312c622828b187e17d403281171876022406181eb0e2a1bfc3b5824918d205dc0c78cc927a22e1a124c28b187e17d408b8c3b0112030c0f58248870b13dc27993028703045c0f383810d461af40b98c5507ae00bc00c8021005a1b6462983850a0a4934322864d23120b021c2c021004e079c10c80e28703046c08c8b130bae1aba147c4ed09ee313c7508c4a85170e1408d8119005a2c4c141828b1896183430986ae85172c4c08d8119005a0a0c3058c55022e30ec0618381051e2e1c9d9828b03da314c27f8c4f051a39d2145cb130c160a3c5c38c5509ee019c044828b0c210e069e080270042079c07180e51626046c08c802d0506182c62a84f700ce045c61d808901860a2c1c08611a7763ba21c0c0270042079c07181ed18a6431c86f8e748517079c0bb81728187) (ReplayFast.packedGroup 6 0x31a602c8e7908c1316e04b890b1a320b2c6954c57812e0b1c63d4c559eb611da629c01b005a054a628c0cd2191313e4e68445139d313602c900298970dac86048a99152312c094812d1141312e47b812713cd312607a80b8988f01548014c4581f6324a38fc10b0e3d310e02b805303c91f8e04687e298830ae49a687eb1ef530fe3268d788ad70d2c92b856a987b194c8244c3b866a09941874c39822207225c3c05120452c4e0888d8c94ab03d450cc051016906060938180928f0e7477049219eb611ea45dc6e720a9229e32182e50a0e43ea3ddc6470c9a0cf22d6c5ad24751e7e325914e8f271a6c7cd478d80620b0418585128eef193415c82e48e33052438c475f8cc64a723abc66720111d5691783728e7311542ae437186960e6c0a183708e67095c97d472f8cb20b9a38dc34b255e0e5c7a6841a8e33098c837470b805e00740a846ef8dde04a409589208ddf251c09389e88d971b2c4a0812713c51b2e094812b12351a1e34382c70592366425f8d9c8d0f1a1c1658df1097e37d2343cd91097e365233fc955024e27fa33dc6d3083518de6a18ced02f23012309d2730c2632bc0bf8bb68c2705f40bd8ba28c230ccc20d460b942e123c61344318bae174431444118dca4cc487343878ca61964296431f8e0a1bec3aa87870d2e145418f432186a204e4838430f8cae17c2180c65b25450aa601d879e851f1c84098428b8c9a0ae4321428789564072138c263029e0dca064c0c9231e040c00284de84df1b4c26d84e1049303e405941e78cb2487a0dac31121c506b645383e107d222ea0b0c10906f21bd206cc4eb01d612ec2c381b10e723c443bb870b0936002404e40c3860a1a1c19e40bf8cda141c321403d811e02b492d400b894a001e32590428007346c622800305da0a7c621400380064dfc68d8007188a104450c8b8703ce02fc61e822300060394066800701861bec786827106ee002c79b93af18860aa46208273086230e401e90a904de07a461d400b817e30f411180c30df63c341388c45000e000c0728a19170e01840b087810822002a061c0bf187a28645c3803b0006033c863822708ea4f3462440bf85363112005c08b0112002c6208c3b01b209c201ec4311872000c0728a19170e022c04480bf188230ec06c8efe800f000c003800301ca28645c38061086230e462381ef01861c543a287810df6033c1248c49007a30fc1bc91611e2e0a3c0d685f300e611d47528c4a807b10c461c8c4703de28645c380610006039406187810df609246248c45050e00f461e40c3988e10c461c80030192030c045808d0016310462681b5187a08ac0028c4904921bec78682251fda30fa124c00314322e1c11390c6836b023462684311872311c0018cdf187e0de43dd8f0d0df64e7c9c8403d8006033c01e41ada18e000a01ed39f255a312a003c1011885000e1248c4b0006001c28493c718a5001e1248c4b2762337c61f8003000e30e40f78c4703ce07a461d809100de07c46298ebd18aa06b462786712172310417693cf007a1c043ad9393188a0a6c61e4007835a313c305824918964ec466f8c3f05da28645c380c303ce05d41bb803d0df63c341388275000e17cc8478ea5189a0e1c624403d835a313c1248c4b14322e1c11393bc800706b4627860b0492312c9d88cdf187e0bb450c8b87279e0a2c624803d091e3da4001808d03690a2e1248c4b084a09246258477035a313c305824918964ec466f8c3f279e142c2818c55189a19c4046847b0be64e02113c03d091e4e5a0d6c28b0492312c31b8611189a31541248c4b09fa079c037830f0c2642e46208cdf187e089c30593b105da030c73987430e923cc43b9875f055e19841df866f0a5a12dc24f8585035a0c02187c611189a02341248c4b09fa182c03793b119be30fc17693cf03ce19ec8a98321061d19ee1248c4b0c6f17cc2b643218c164ec466f8c3f05da28645c393cf00c2030c0f38ef31e2e001c1bb83791dd20c8461c4613988e07cc2dc8c528c2309249c8460ba78631541248c4b0943180486d443181864e92124c0c303ce3cfc124416186ee030c0f3817702c23efa1c0c18d02dd09261248c4f07020a2c62a438194322e1c9d88cdf187e30e41248c4f05da4f3c414848b0ace4e2c628424988ce4ec466f8c3f05da28645c393cf03ce4e0c124848909d2315437785f307023104049830b01c601ac61c84310f2601843c087151ed21bec3a2800700fe0594138443183de1844623438199be30fc50c8b8727620bb427493cf09121bbc2f9938318aa119c12480c3044e182c62383110702184461c90250122025461d8c4d03da108c62990b308621d3c3ba82af035a1282308cb1303e2314c800860d8cfe19ea1c0ccdf187e089c04584e914322e1c24493b105da4f3c03080c303ce1e0438a86fb0e8a01fc138817702ca0e02305ccdf187e089c04584e914322e1c24493b105da4f3c03080c303ce182c3c087150df61d1403f827102ee0de41c0460b94322e1c24493b119be30fc17693cf0186079c0f78c390c1609c478686fb25de01fa305c1ef18720ddc9a2460985860c7a23cc4c90a5911d62449396870f14442478d0908424e5c37d877109390c860bb816c853313a42408fcc8493312c61f8249070e30f2124c2ed00ce4f5427280c303ce4e2462a85070a1a)) (q (ReplayFast.packedGroup 6 0x41dc2004bed82122fb270cce810ce2385a27bc41f09ed334e2b285631c31311662285670ac6398a622ce650aca39b227bc06709ee3ca229fc53f0a7a00ca60ec4ed27412fb60f7935c95a30404209833c958707ec2e24961a1c63ba24afc28b0a0e412a496c5d122bd243e538923f1535067e0cf855702a924369ab8bfc921701ec34b803900051d4615c875091df05e421e47e581261f9243dc0891f6521b65518ac308862b2a414c0e710511a1e0d4913d0b461e545f68ec91e7a03ec0fc83d700d247cc2ce859b188a025425984ab0a5e1a9435486ad0a7e2bdc07181b50f6e18fc174830d25461b4c326864706de0f54907821f02de101c1f98f170ae216fc7d48583183a11fc14e886d121621ec477890d0d0e243c3d08127025227645cf89ce921f330c66946878dde000c4bb86870d0a2b32486c8a90006330c3438cd315a123be4778ccf1152152447b48ef91f223bc66c8f8c90f7243443c8ccf10f524360b2892b199e24b2436c86d000624344af89611cea20044874961911e223476c888492bf257c4b08ed912b139d60c08ced19ba13ac864490d910625a44ab8e751219483e0c4821b07220ff2808cccf1351336e7d5861499b31bbc43d812d1145334e6698cdb0ce233627d6c6a90c62167a5f6c0fb03f201a40d4920f1a12487c80880950966038c0da830d1f5a1e542cd81bf0d521ab431f864d0df2465c0198195259a2fb411b4fad8352483c80892370d3a18c47d64d9389da364a661ccc3000548de0d4920f00d203ec90f9011012a06d431f864d0df234247649196a46b0ff48c28860a02307e42cf86a90c8a0c4410b9010a43f0354258859d0b3e3af43548644a41f31148f9c4b10b5616728e3c1f702e946ce02990eea353022c1758714801339546d28e4d1c8200246e8517587323b828b7c6ad0a7214ec8e79052a2c315842b18d4a882f137c20b84daa2bf096c187515d8a0e41e28a9c2b70bbe499a8a7c4ab000d450e62a8614a23f0adc2ef8236924f0e9c4934f1f8402072a3b6cb8f1e3e1db288bc01725e142ce07590b2a1cf141c25a4cb183563d1a5d2cba502fa32c20acc02f003a0562871c66b2085432e02d85ef1f71432604380e9063a1d6c43b50c78496096401946cb8d9623cc096889ca16712ec2738f14a15b4bd410f50a9a1524c64094812713d542a647d887d025a229233fc67f121140561ec8fe48f1f0d0c88b42f585f20bd46e042258446091411241458d6a405209bc137028a00ca0b4c1690f1d089617c8224a04b129c9a8502381d24b9a7c3c4ed1f0d1dbe048876ea03f12e49db4fd78d3a3f5a804c6e9187931160348c449ee31964881419d833a4a0a061c10501850e060fb83809e07194497c4ef181ce4b7234bc0370d2d39be1818f02803f00ac00f4a5583c62952589c1dd16251d36043874c9c9703e49924e4986ae48d2697c4ed238d307635c8d2e97f703a48564ba989ca392a3b7c20117f51d2600c8ba8803f005c00f46f186aa457a370cfab1fe2137a2e1c63d0c86142c2e1460981ea345a0b3c0f502cd066e0cd936e81370b1c04d40098c1200246474609844601d478686fb008211d460382450542381a004c22300ea1d243b785f5053238dc3a2875905f608e413686e11c92133c0048e07054a03c4338860901e51b8611180750e921dbc2fa86e10e86019c2118f71180e1bc489046e1844601d43a4876f0bea021c04686e1191e392430c861d2666393414c8e370f13015421384cf08bd1bc6764818919de351402281090de100262fa91251e1a1bec3c4800908ea30723c4c5f5224a1d243b78789183b0a84603447989f611e260dc0e922e9285e17d8ef090bf1a9442f460b8c16285c245848709063072305c60b183612442468c24983739bc2498c1a8c17182c7385005a28638fa7fcc57b1fdb1b8c2e24fd78d461aac4904d9d8dca367273bc3151ced3f361ec83488aff15fc8d94f598cb20f347ac91848c9f1acc3274fbf8af6156a7d3c16f251605d27cdc57b0fa64a2c0b7810f0236156a3e9c7d31e02156a7bdcfab1f313bee1408efa9e9b0f748664e978a6249da1a4c16506911e1632c904886f70dec3c28e969e7f1ad48334f278872428a2fbc5c90bed182e3058e808c231ba43084f17a5ea14b42e24eff9b323a541e74ef5a6d609aa21ec08700c2039c8ae4245844601941658041010e1d0c21e87070de61bc43a3812504893bc627b85f51e4d0e6e1cd92bf02863b82169c09905a53ba6321863d1d8f0c2c3364dff8dd6440a62dc55718d1316602c93549217316c4858c58876b37fc4b483b52272255a73ac165030139ce15f82369bff0ed49458d7f130a255c40088829aff1aec371857b1afd0ed631383b49beb0ff47154df1854a36661868282876b366409183b5130a15d42988df0873b0e748134df18a9226121dac98b1be225f46cc898511060ed46fa86e325161b3c4b486b91ef226226fac531235137c66cc89850a62048c3728dff1b3936662bd90890da636626cec3af1b2936661d98d9586da1a9c3674d918b924472207c649081d36367bc89749a5710e4426451989d2146268dc043088e4b4404e4d198b8e446431f4d09850e1aa49634aa59cfe3fe2342caa5155e1104562467d8d0a19f436b4933824e04ac4994cdf8dd61b8c1de4cd780de48da664c4f32769) (ReplayFast.packedGroup 6 0xfdc1fc80e2821f0d2c1c1816f021e0dba98cc14f26314d3e9a7855b0ab2113409b534f8a723a6c09b84550abd4d1635485d925fe117c2ac438f86a60e3c1e84c4789b6311c26f52ffa5fe156a998c4fd18a94c960aa8cee839b04440e65319827a00ca805c5350b4a402a2b5c6bd05020e9493586b706e215aa935c35724d54c4e09d8032a6070fb41cf905a86e309741b849458a4a1cbc0f3914d00b6251297cc11102a5349e259828a9a130fc48c942a9855228a46848d2725e31ad445d4d27927a2ac48b78d2713ad45be35b88ba9fcb3f9452f5101a2162ac27f2ca7b21fa28a27a3ca7b0fb628a2684ca5f04263422706d36922dd0aa61548a2914be383455b83e90dbe168c7a38fe49c1b383452f4f4783521e52684c8e714520d261f48348949f0eac3cd42a985522ac455e8ac11452297c7a3885303520a9c527893d262a196c32e8abf0bae3424322931323b22a9c24c90591319293e5588a4f0426354a527c3e91e8e214c0d482a70dbe168c2cd86a90a8e0a1c55342a9855228a452f83e9149d0aa610b82a91402293e49e8a2914be440455b4a0f8cd219ac07142a9842628041fe8d530b060aa2500ca01149e283a154ce2b0c520a7c14882a3053617cc7078dd9182a36b4176822301da0aa2527ca0107d2293a66dccdb20854bbe29b91d2a5db41a44c452e79e76297a96ed06913ad40ce0669032a5a30c8c19680e29a5b033c06f821e9a3b317468e82c91a594b363e7864499174b3464584bb0972321a645ce33097e322a966cc8d1c8e12f471a525fa4be079295fc14d248d39de73b914ca5673b2c4eb51438d521ab48a14873a4e221ca899d1331565493662983728f070cdc3c14015802a49323f2c0150fc930d600a8c348a7f005429f516f802a45ba863c015218d04de00a813682d300540b45235802a48d22e1c0150b850e6e00a839a9eb300547ac4755802a1d5261dc01518751cfe00a873e8ad700542b54757802a1d5a01ec01500793c6e00a8f1a9f6f00547db4005802a00120c7c015031d06d600a81b485ab005416a5229802a48a2956c015269d0cd600a83348f0700543c14717802a1c5a8c9c01523254aa600a92bea4eb005493a525b802a496a921c01524850fc600a83f0a4430054910522f802a48ba912c0152449473e00a91cea30b00548c25189802a4622649c01519253dfe00a8f7ea1bf005486f50b9802a42e257bc01515ed0c9600a83249b0700546c15057802a415a75ec0151d79038e00a80e2806700540194e9b802a3a6a94fc2970d2149de11f90990c3e238a938c12d0252225a46dc44511b50e3e700838ea4670d341d89094a4632b0453d90cd131940d681a859c9e330054058914d207e3c640f251e38cb235e28aac6b70b6d40a62eb9270a0030a9c31f42e58cb202c41724aa58c5e1b5a1e5c0f90a59071635886288147005496381c520be12ac32383cb154a190475e85290146137a77ec2b922aa0a2a748c3b11d8539fe73f83cb258d39fe32584ab050e19042eb900098ef417c3f986a918ed1ff600a81c10ffa41740a4924c98ef12ac14392ed0b39318e55891d9157920c600a853f256600ca3fed06f069a07043f98c4320c6465a3e7c0151cfd1ed609a87ad802a478a3d4c0a50ea10c0615383008f2f193436b406f83ea077410f406d81ce40a47b080c11df901ae00a808f26f200cc74d8069889a156202fc3cb0395009600a814924610086919816e802b017c0368e91002a0ebc01283751b3a15ec2b881231dc620c200ace9100da0ee474887cf0d4a00540108c6300da1ea410b81511f7e01ac03486130f5a1e5c35c806f0ffa1ed42b98d048f9f3a4403686e50d9e1ea602f8e910af6318c3fe402580da3a441dc806d1d221b943d487cf0d9e1a942ac85ef004a005495c845e8f9f1ea42bd8e908f53318c63b805f106214c441887a900da085c93b87ce8ffb1ff43d44ddd890a377263bc06d1d220ee4036929f1d221b942b88c630042085c00a86cf0d4e0dbc0a991030d4a156414b8c7708363fe4950c3d71ef94a7e0368571042e3a4437286cf0d4a318c0358069004200540a88fbf0c261eb42b987a890530bec414527b84ca0b9a907c64b1bfd414e907836e906720cc1b94837829a20da799c64d0c7d33c6907837298c7086c03647fd82ee318c037806b00d2008400a81570ffa184c09585b519e13b960a6855c907b161425a4837a0a620ce356855c8fcf195c824406d80be01b441b861f107901b6772806d00be3a4441983b30ffa426411f92cf0fcd3b963128e909a9f196c8b94c45988a353a397c0b10e5d34de2b38d3699e332bc674856719e120ee9508d44904b053440ac55d0d5a0dba036ce91104a2054035806d00be0e2c1eb80690c4a187c4198837213208e477282a4902b189c40a882500be20ec7b6806f00da196c32e8f33106d49ce35c86cea4cf4b4c6a55257988a3532926c6ad0a7e48ee15f83d4a34701648d152378572418c1e986ab06a6081c7d7904aa43f14dc74e43cd8d5e0f3411950938afa051c849920f8d5a156a8afc2891ea1432631e8643061608ca2bfc6bb0afd3ece3db8f3d9f321d0261ac0911869031627680c49e533ca464680f118f93ca607480eb1c090b161628c729db3109406784769d0315cc5454c6f810e023463745918b2214142194e7581a2))) (q (q (ReplayFast.packedGroup 6 0x1a9481d88df0a1e2f7c6008c0b18121d362fa8ab48a1f1014287817d1a7e31744148d468a1f323c72088291ca910166e8817d1a490ed622d8461084e192c289802f0bba190c18583b4864f0eac10d82f304fe097412b84f7064e101430544f79f5611ec86d8fd7005e18f43228153114e19ea202c2f304360eac35b85830dca0ebc20d86c3080a2fac23d834d1eb510161d58f34872f1adc2028631072d101635b80e30a1e18ac1cbd379248e1012193c3ab0b7e09fc2b687a718b109fe179821b0756175c30f8619072e160c1938a1306da3b0c1ba82a50d4e0aa4807860704fe180c028860b09ee40a4325867b25b6101227bc64d1a690c9e10d861f1aa618641d5825d049a095c27b83271d2d13de2eb845b08c2109c325901d005e438c1dac2c102a6491a193c32704ae093412e821b0c3e160c17983ab0c163eac2eb86b70c021814821864526f24aac33d432784ae086c30c861f1aa6160c1d58511241e087422d852d09fa316455e893d156226344158aa685e70eac10d8f8306720cac1938297255e4934509836d1d860dd420786ad0d4e1aac1a89249201e00740288a5b1bba0a0c3148d9d241e16fc9e685b51e4202fc2cd8d130e9a3cd41da8817191618b468e913b1bb60bcc27b8379144636445124ddd8f4a0ce430f85830552182c1468ddd241e4b6a52dcfab0d32191240bca1f14b62a7c40b4aa391ca238c32e93bc95432a8c84c8aa0953f169454f4ab58b4a2ad29e6c20f08094f0613f93c101c63b9433d53c98dca187c6f853c79f56180432253c59f563cd29e1c45b248640729e0ca0f04fe410c25780e2a59b14b42808f1b01aa4b329dfd0db0c891cde613873717854ef645e93151155343e7208d0f180d4eee6e584891b9d4ed6326863b09524d1a05fc0bf0c7d4ece18582c0a7634ebc75880bf0bba08ba9d7c63f0c8202543e753ad80b24de29d4cbdb1b7612246db4e2f80b211826fec2d707a9376e6c58c75059237025f5cee508f92f8e5f58de5091237a227bce2f190a38945fe8e2301ce17d427b42f385e60bec17c8dfc9413376c5f14397872e28229d3c02f003a054a9aacd451ca6159c7204f83a4fa0d2c75a4de38d7a3e0a6eec18f1d42185262ac34b0d7a0e341fa834b0d7a4d525f2c6051eb608bc62a4a098d6e28225f1cbe917c612045f248df9e5e237a6edcddd091e12246ed4ddd9bba378a9ccc039006e000a6acc48f090a35626f8cdf108354e462d28aeaa44b16945765159a1a602140a78374a00b3b241ba4f35a00a3cd48ac8c048f5b48943d6479d8f3a30142438c008f3b122c3ce536184460914995535d8caa4122938d31906dd28269588a090d7a484262ccc591c6d44ee46e816514413a5e49e8ab11d2e239a79ad13b09022ffa772c0e11e693ad61b6836f00ae3ad262ccc07090a390238dc05918b200bc0a943af8d760d2c95786e5075e1c6c1fa828926a9284e9d38374878b284c4928a05146606ac1e24265a32a1ecc132907d06da050c772519584ca19641b992710d564652938c2650f660dcc3aa86ab1a3d40f681e9390a0e3194c049808f26c20b8a748c25f1d2109c63d9826504e241c49298459245d3c2e1ea891f18713b96227922e926716541008f0a919f1144917487190e224cc46743938726419473bc14b02760cd266cce770e5d1bbe66c86ef11f121ce9388873123138366288d8298770294071430f9c1a3b9212ac25f04a906de0b88173023206da138c7f118760c3c3558270a5ef11ec2178558a44b1ab49cc47b5869a1ed23fec8190ff930760788c1c8137039c04d4255a44a4da412a41ff8aaa4d7202fc1ff00bd2b461818ad0a08b1b948224c6f811231ba8eac53923a9229e11592f68823229c31f43a38746104218fc0eb063d05860328160a587139c96140c9814e032237ac0650de942d603090b48fc7019c3f143858a160e12504c34b1411364e1788d9285ab023c16a4c57862a315a38fc17f0e3d03660f680d8a55b461c95653498c9a4d22341c64d0d0530ee3d98c3aa327461c8c953a780b2403a93ecfa324fa05c2912d36924493cfe3298f3ea74b3eac26d53a3853e1cba9d0c443088228ac0b288e8a24f247c89351c982f206b2231c05908c5106620c8272a007110c22088e89ceb14042964a61888611045304c4d8d6e31348e490029837021c60d420381a639d2087c281071a0e44101810e8adf1b642b7539f84ba01641ba5399869e4c6439c922e84d30ec49178268a5530eac356853b106f14e43d6427b84f64e62134d2a9005a1eb212ac14d106e15741348254a73b0704430539b82e23e8c29d855a8f6b0ec43da9246a7330ad411b539786320b4a469d111148922ce45983e111a54e5669d817d17f93ebe0ff8faea727070c9c9859d0d5a48b29c9c1c30b3d13e69168860887b07c427c843ca723056c1b7538fa71a0974126938aa71b0db41ba8149245d4e2e012922f06dd49361a7924ca6af4d5c170538981ea0b8a12ac2551d354e1e2288032a70b11441a79318a39f473c837538188a248829bfc0cf06794de69088152a6eb02a426f532584be4bea130c2172649093e130824f00654dae74d8136a6bb045492e527b8cae49ea09bc13724f14d5e82082e28a4314a429080e2846b08d432047918a6e1e429aac10f07214d46025855c87f31ad474d92288707) (ReplayFast.packedGroup 6 0x18a42ff90430da62b0c201879d086220ec4ba8a1d06322932215c583018a10ac8f7902c88570cdc1a68ec304ba09341e89247027a41dc2da883116250ed653d83e114510cde0628337018e034410f4337876a0cdc1b786a708561c6e37186ce8d173f941fe81711aa6184c6ee4337866e1a2c12f8a13081d1a2e19b93a7018a0ed4717842b0c3e11ec3458df50816480a345c1ad140215dc62c442b818a0cdc1da83fd07df354c6ce43b5866e031435b83b504ae1e6c807805118a2170418386d7065a1eea1dac337018a34b42df85b50b8210ac1ba836f049a097c12e86ad06a23c842cd90ef24fa160c30f847d076a187c35b837504be08e40628fc507fa3cd4500881707de243431b8c5f097e3522215c3370856189438d85c10d6e3f142e0861f0d6e16fc36b85b50c4e0314696847d1e6a314c628828307fa3c4c35b8eb3054a0974361815326f24bf43188c8b102d0f664b389650b92178c5cf844314c228ac1ec8a7c8857160c19bc0c50d6e0cdc84a82570f361ab41a7814f263210ac2ac806919ae11347f28d2d0c120c1c34583fd242a3882226c6e31b2910ae19b85c10c9a440a19bc33720a60cdc06286b7027a053c3d68559089a205422f87911fce10ac2138d2d18a20b047ca8ee59176190c3698f169c431e7441bce69182a12247314815a70a41323d6c6ad106d113622687ac866f03142bd8e2106ea0dbc40a823904be0d4421c817107fa48545e283369c4315ec09e814f0aa6155c2df85c10d6e03141fe86d718a21f3c82a86491d663f94710824d06d21abc35f8be51d2f48540cc4e219fca0a9431486071e6937fe96d852d01c20b049664ddd835a20aa3c8d07b0f21367690a8e2a9a1f03849bf482b9056305207ec263224203f4183478d869a48bc3c68d0e9b33280471547498e9205c26acc5e911c1351e06e80cb067907260e488609a6b49147e383d09a6330542428e629a3b11f49208aa09a1f1aac61c922e99030b0405f4c6f8966071a62ec54f12922b6c8058a6898ab17749d7822f0cd930e6254901c97d717743224263a1a60214025837484a34e34128826327152f164868d3a977b12a47fd4bbb92a22bac5368cb114912a8e30382a4949f350c71483791b9d242e5dd8ca4866b1adc09c814906ce0cd435748359206110c47c482b9cd2123c72e48298ba219242e1419990520664242848f1cc120a672d8c0d091239623d3c99f0af222423d2c02f08c11d3699f90048c5f35848618bc289ef10ac214802f00621adc28993c30bf60d343c6443197f2386c2448e16875f097c20743ab8da612a428984e1014e283a062c217075603120a2c14508bd0eb6892827305da388213fc6ad0a724c641b94199981e120460940c58332424c06280fb22b1031635b827f01890cde2f4890485e74e7c04a842709ed03160cc86b7075a4e7c062843105e60ebc3f892af06da3b0c1ba87a50d5a1a9c1a78cd7270a13dc92186290c5e4324369833715460a9219bc62908620a3419b86150cd2283c9708ac28c5f193419590430c07180c15243af875a4e7c0cc80c505e6424c12f88290f4a093427b842524fa08e421c882b12150bce2188557241e1bac6ff821d06ea4ac45279247106a445c8a2824d052e001420d8ee505e503161d68199018a0dd42ab8d9c818b0eb49cf862503324ae496c91170f9e4aa47f392430c3e479c3729093080e08e412b8289052e0ebc05d841b24fa4c142bd86cf0d4e0dbc6bc821d05e640ec7728b1318de0f54317882b0f4e0fbc287874d09fe30145f78bcb181603145db474d97be05945e28bbd0e9a2f1a415c82b11bd03160f480c49777124c2448ca0905716e4415935509162e4e8c18e4291bf1e7468743ad83320eb421888df081e18a41b6834f06ea053c95787a509ee1a9c3568ec31bfe193455182a524924f1c21b862d0c292a8e10e828d041e4f0246fc3ad08620664849825f105218a43d292a90ab20664126825d0f4a13dc01792a904be1adc2df8dff102a16d41078369106230e45f284370c6a0f5446f43ad83320eb42bd8d9c95433eac9df43ad8332095c12e824d075e0eb474d857b0ab1296e7d590db0fe90ebe84983ae943f4eec5ef47ab977635643d5490b8bd22af21d6d0770759237e79a82a8914f169447f48298c520a2462a47ab8f562ef23d3ca252132288a27bd22f24e10e5e372927283330eac0cc9005053a0662193c095095209a2179c3f11daa06d432241998d6e066413fc6e920a90666179821b075609fc0cc92af249a284c9e4840f0c51066613f82f30756086c7c1823904be0974126825709ee0ed419387a7072e483c05d83ef10521b941d7841b1b322a8464593410a1e229c6028c0117fe06645c948a7983e2e6c25f8c2e905309fc380c25f0c510fbe471909911c10e5e3d3825f0756086c12e824d04ae0ed419382f304fe13dc7c184070d6e160c37283af241e087420d87a51b3207e42da86c3017610541cb830906220fbc55188290c624de431b8701105730046048567176d1c06640890b0e021d6c41588a702f234fc69893831a8d229e6748cdd270633ca415cdc31b82408c63a4829a06a322c54f8a1f10b22a723d3c5bf04be097412b827f241e02ec10e852d0b72140431482f307561bac20d83d704be086c12e824d04ae0ed4193827f09ee3e0c1d7833b1b32)) (q (ReplayFast.packedGroup 6 0xfbc38080fd82860fbc355911b271e00741a780c506ea488c09180fd259e1894226878d1a3a0e143a6845b0ae2048c1fe85bf039903f60a1922306a20fbc355911b271e00741a786a70d5a03141fe86b70c72103c32488151aa6160c52d84270c7a3ba407e81c70a02086231cc3ef0c5114fe32e89068a1f0da412b835124be1e348cb80b70196073a1f7c143018a0fbc1a691f5248d0ed61da923087df050c1f7836f029a42541b68619212e1d2406283fd0c3e0a741448d530b0620ec1fe92150a1e22e21f7c143018a186430f8fe504260fbc9c78017018e03549b4826308ee160c230860b222a14b21f7c01d0c3e0d441a786ab0d4e03140a183ef0a7e10943038601104a160c66d851317d618e432690d706d20a740668dff0d1518e61a786ab0d4e336c5f5864d05824924066826315450fbe30f86190d561a9c0a183ef06ea457c01586690cd6415a1f7c1430c3e03140a683fd0b060fba315c1c10a7a12cc2cf45ff81c23caa2eccaa5079d0ffe50281ad0aea0ffa1c2ca0518ce06b20e6c199070a07322a4c6010c5114fe04a842d271d0ffe8a08a0487b30334067866c864f1f3c31c862b01a63152179c6ad0d560bca182c5e90d090bce21b911b271d0996182833c8433485441b41c787fa36620a1c265038e050c83b82f30f6a00bc1a680c5064e072429e85990432144c41f87e5079d0c9e1798143069a41dc3da8265038e455492392330d6e037c1ff864b0a2617742708ee9085217ea134c50d0a2509960e382f30bfe0c9a0e3c1c702860d3435b907705e61ed47ad842f005e031430282650d7e1b8c23e820d20760722132c5810d7d071e8b782f302863a4476d845b1d8608e483b87b5018a0a740e386e30b02187c36786a50d4610dc132860b09f63e42132c1cd04ca2ae455d8a231ef229da0e3c1431d860a741798e911db6116c91985ff047241dc3da802f0062491c1a680c50d6e18a42ec826907b2071c96d81c90a7a08642dc8f910b32038478d43d9931a24f45538a7b272e2b02134c45b024600bc018857107b210dc13492db09660722134c45b04d10f6622d853f03924b6c13443858bba15242a790f90a5e10dc259913284d309a479a8abd23b2153a134c45b1e6a2ac2132c5e92132111443641cd955a2abc53a8f791441071e14e8be50c15050e17985ff0286425412b879b0d5a1aac9628123038e188c30c86570f6641f4312826507b209a421c8427084a3a543fa8ee9070a140406780df0a1a073450c82e71e020a84062921507fa205c8b08e2c902f031490a83fd102e153c5584817902e153c4188d7524ce35042c3846f15b120c62d28a32870b0e143fa4817982e39942448e6a838f0bcc0a18257038e160422645a1a42a44620e3c0c505e6050c12b81c71ee217fc9af8269242a446428941c7828642541a78257038e0cbc3298a0705ce0acc30e87b72645071e06282f30286095c962879b1fca485422d909507fa17fc326910504d218a42d0864d1fca485422d86ab0d5a0ff419681c7208610b425782a10a5a06622d0c2e70f6e2e1c5518198838f116c9da81c687b34d1c17043c59062243457043859dd2037c286903d0b41071e1c28436828745bc17981c714a617fc1939115028609a412685dd1425071e17985ff0d6e071c12f837506da04d435686a70d560d3c40a41c785e6294c2ff83c507b2071c3718581089a1b3c126845b018a259c36f85a30d461a942c086e3108634741348437095e3c5a342ca6d15e22a5c9068aee87b3187c0e3c0c51fca0bcc2ff83c507b209345dd885d038d0f661798a530bfe0f141ba836d0246205c1ec8a6712862b5c6588a3487b315cc87941c7838e09a21e2c3c514ca0bcc2ff8a53018a116c53086e3089a1b3c11c824d0d4a1a9c351884310c634741348135086e31bc24c83d90bd2179436f86850b922ad47ba886c94cb0bcc2c08a61878a18a2529c57d158d281652983dd07c228121e2c2f314c22b1c30f80c51fca29f41e248178d5a0d4440b43c5818a298430f8fe505e62b1c2ff837506da048c09a86ad067e205c58983c523b2422a1e2c0c5242a0f1406286df1d02299480a8adb03562522589c45b1fca0ff490a88311cb92b1e0a3905294c3031417985811fca15f45308a7d847220c42f44a61818a0bcc2c08fe50afa15c42ff837506da048c09a86ad102e20c462e45ff84ba43aa1ecc3d91401050e1ba836d02861ab435386ab0bfd285e259853d086d071e01784b30a7e071a509c64b203a4ecc31e490d887e110c56748318882110c5634817838e02542598268902b103c3249243219117fe35b83270c964322287d3951c5510ae354911b1d350bce3a682f2866f059452642f3818a0cdc1a68ec3248e4254126825f04ba0bcc30f85ff0c4e0a5c21586e30d9e1a941a68eff248e34d4761823920ee4c642ac841d00d210e421287d10a1e35646968c511f2219b440a450f9a5a31447c8866d1586100c40a850f17be2ff46058c01176e0de450b48158f3a2f8c2188e55180e39349c18e408bff0cdc1a680c5248e3b0c12e82f30af610aa179c337069a491c761825d018a0bcc215c1530222467a179c6b711760cdc761825d20ee093474d842b248e4c64034825f069a4254062813d0d6e15647db842505e634d46968f910bfe3d1a3d6c40b14f517fe6288eb30512) (ReplayFast.packedGroup 6 0x71e3ed8a4c833303f41d9805d0c32071c0cc81c922e603f41d9805d0c32071c0cc82199b1a26a20e4c65d0431066606280fd07660ec402e8619075e097c2e8834d03324d2c3248a990cba08bc0e482551526359c545422fa0de01641a686dd07ae0f44088938725f1086652591db135107261a681c109f21ff20e3c34d018a095c15c84970646449a0ccce73057e09dc893415b81320b3a02ec0fd07660174314414da11e3f4431e41499fae2a8205dc0e10505017607e82a30292095c05d83730d4e1ab406280fd076641bc02e86b70522056a05dc14904ae017405d80fd029a4e8c22d414980ba02ec07e83b3018a0a6c148814920de0dcc35386ad0d6e056e2d081c6829305340a48e2f09ee116a02ec0c501fa0ecc02e825702b641bc7f283fd01760b0c18785f306be0a7c148872f0331056e05d80c501fa017412b82c3061e17cc1d9835f053e0a44397815b07fa3f940ccd215078a30346d48dd71c162e3411182ed0831056e07e80bb018a0d9c8fa405d82b6175c05d830f01fa0ec41d980c505360a441b986a70332017433484fd0c2901761b9910f00ba1e347c8405d80ba02b41e54199a0de0ed42c1860b0c023eac00383fd242a0f144158e5b092630320adc15b017603f41b3836b018a0ecc18783b507621adc14f829103320ff42c181c9242a0bca0e4c605266106660a483b50bae1adc83b8d351ce600942c18d530332144c1e2868b21021c5c11741998cb61b741eb83d10bb206e40f083ab078a1c5a0adc0bb027203f41b38123061e03141d983b10d6e47d41fe8fe50b06354c0b8860b0c5e20ac3008ec51f56259c502852f000e4e842a540bb818a03f414d815b20de0ecc0cc80bb052220cc2d0855120de1adc0e386a706e5071e2eb86150bae18047d58fe919b619140708232833303f41d983b10b0602ea0adc0bb01fa0a6c06283b307620d9c2c181c91fca0ff47d185570d6e175c9478605066e48540cc8511175a16c496d864d02b61e5410c8237242a0ff418986790dbe071c7a08441098e0b2c6d4433787fa155c35b864b175a3a5a0e4c0fd076202ec1d9829f05360a442c185530aae04f40a783670d6e41dc2fd873f251e18140e44313866e242211bcd49177212146a541c981fa0ec409e83670766031424b8e73095e144c21b84990966072496d8f471f46048c50487ab046e0de4497827f92ea3e34518423784321b7c9128f411eea433454140bb81fa0a4414d829f018a0ecc1d880bb19e208da131cc151bb2383c6d68cf91a9a399c6c08e6301da00ec176810903d21f8a11bc23720de48541314237a0de0dcc35586a70d5a3f9490a83fd0be61adc3259115046e0b9c057922f04fe144c30082f284ff392c66b8312846f192c8648fe5242a0ff431c8dd91c1e36b4176822304e6091464a84cb0f1220aa05dc0c5017603f41d983b105360a441b3829f07de08dc9a287911fca0ff435b836d04fe00c47f385590d4a485417986011d4211dc66d80cf0da60dd21b6c093012a034406a85af1dc909fe35b827f26320db42fd842717d618f43268c51058108de7f2814f0be61adc1af85d71f8a192c3e5844d046e0adc28785550bf61abc3cf80070c0a133c26484310aee232446c88a7244d143e2ac826f0d4a3eac31d86148177031407e83b307620a7c14d829107de053c3f8836720ee1cfc2878e73029e1fc483b873f0be61adc1af827f26320db45f285fb084e125c31e80bb0da61c0496d85b921591c062e285a30e021d2453d87c314511d262bb84308e0322e43ed88d88a1f031407e83b307620a7c14d829106ce0fbc0a787f120ee1cfc739844d84fe01a498c43ef8a1e0ff47f2921507de0bcc9d38ea11fca0fbc6a9844c8c731e9c3808909219a2362287c3ef06ce1adc7a3850f078a34d49d384970c722e1c3458ea105e6354c38bcddf193235541bc89748a1f0fbc7a3850f0c963ab2380c57914761f6c545450f8c96143a345d1ef0bfe14b231cc5d70c16180430286af1f56191431e82bd0da62b0c2e2876f10c1143e9d2860a8467193411944afa0ee4c648e7444d87fa48544154431a75210c45f18223075a1d0c379844d00823e4a226c90b17350ffe46e88db11c10fbe9d38e2e870b07dc3e943759586087a0a1c5df02850db60a7871686a334b423e42f386a20bcc69843698aee39021a8ce59181a122c72e434f88b2233a193c555242d0c4e6a9883685e712442418c0e84c7116c7f283fd078a08be2c18d531cb908665678af1134e466c54b41cd839a0fa41f08a50839b280c1ee8a10838f298c4788a831f9a28c20a1c7cf064e024c9d740fd8d6e22ec07e834d248e050c06291f481fb03141fe83ef028603f41b6909706de093412f825d024604e40a681c721121b8c325845b039a08649c7822f08fe024404a80c72236210c1318fad05e508660a180fd06de05340e3836d04be4224325845b049a42541f785dd1a3a285c06283fd028603f41b7814d038e0db412f908907de093484a85dd1a3a425c09181cd0bba192c22d86e3052e0a741448219086e1a94179c6cf03c616d42df8e2d0332322c54f4219805612bc31686350626415a0e6ca0512ce280422183fe838f03f41b6825f0c7103f60a1821302860fbc355911b271e00741a786ad01fa095c12f83690a1e1e3425981c71f7e347422d82f2838f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d723d5c99d130a10444cd479f8bc2116c11c823f23be25da2f2d19913ad10662f485e50b9210623cdc28d0cf50e8e1a983ed07451e4638591d48f1b191c07187571fbe08d238bc3550e2d1dbe0a591a30ab91d76909918a8eab15ec76f43218c4e1aa419086bb0d621d3635486ad26191d2622189d888ab01a491084550296157a39fc353208d092602982488dc33eac37084e084cb0f6413244198bc221b422284188e6744ac2ac47178496454a0e7c64b20be12ac0e7470180ae09aa365ca0f216d1afe3778ccf11511a2e326935b141e04fa342c01700561184936467d805a0d5413c8fa48cf33d9c03f4667809e1182332c0ad1a51198e15b82e48c734f1426d462b84d608ac7ec40a78c96137c31e901d014e1f920e7c1cf0c79185625480328c2306f49d745fb8ea20a5c3bb42518c9649b481f84a904a1176e11582a48bb3192c252850109b50eae6738cdd19da33ac67985d90ce20eaa2ecc0f101da30122d6c513216e0afc01945a1895647ea1ccc39916f513de27b925a8ad71ad42a9c64b1d4d153615c84970eee0ebc04780af230a464c2ff82d48a970cfc11c843087370ae41d7928d208e0f4c33e839a8a7f02bc230450f8a4a1b9c32586631b5513e615c9126895f202437384ae89ef0afc8c944af8cb212ac7e2869f0d3a16642cf879f0402199c3ab852126e911d61079034814712ac1458efd0d52028a198c2b9208e257c19883f0889b14dc99d443785724a743359126836b441c66586110cca08740da443580ae3f840a843b586b20ed2218d047205e125a215c5d7245110a69768a248833110455644118b9245a2200c8eb11ea10fc47043ffa0060ffa1f7c6710eb90f2e2ad92ff0ab24b640a843b58bbe39ca1d9d34b105109ee2ed827a87631ad47e243af8bba30e2034c53900d108b602e822c80d70144035431f806e0c7a0b0c04502c10eae21092c284f70d6413d40a3814639fc63b439d83a21b2a1cdc0911eb10b5607b82d4873312145bb427185724d2412a82710032007483a83990d563dbc83143998516257c25a43918d6a481209cc02f02721d521c6c64d0572412c48f8a0f017d0dce32e881a86e31ec429b922886db0d4c98783d086cf206c7b9865b25310d3e3548e770ab90d2e2ad92ff1dd50cde0fb838a864f1924189c6b31d4d0c166839380802b3a9c0e0862b2346462400a85ad24690b3e6be926e84df0ae4208425f9eae406212bca0108de259212ad34900aa1dda126d1c7034d08ce255879f1dd20f64280841684072b8c2378aae80eb088c1228074833311bc4c1416b8cb61fd20a3d2a30fea0b040709078827f175c66d413d9886465a09ac4991ff5043e2b98ee281fb3a6c93c405d81fa043c1a6805d07320a0486c81831dc1043e0cc80fd018a1adc087805d06961af414090d91bc605ac10184010ad603841889142821f066407e805d06961af408740fd826a0ecc07e805d06961aec09f9175073a04e412a40fd80ba08cc09e8147062604d435d837106961ccc1d9862501fa031435b902707220e34126818704060e6c62690a5086a09ba0a3c05d046604f412b8134827b04d435d834b076604f40a38fa505120e7212bc6bb07660c4c12b4233826a251c02e4135826a01749928628829f0ae47854135a2aa03f60cc8135029e0d347619247234a04e4119832701f908ce0cc8135029e4afc761825f069a4254923812304724694062823322de0b3c1828d512402487418c82cd054e0f3c84c83d71e5e2baa131c31104c50cd60638084860b3b8c572909915c1053e18281350332031435b88bb01fa0d2c992813f22ea4bec09181390472053c193c6bb04a90c4e14492fa860b04d40cc92bd00b9097629f8908826b04d40cc9247062603f4761824d04ba0c9c9458304864f41dc09e8e9b0f9e44c402e431383321adc09a8ec304be22ec314430f88de17da12bc0fd06963ad41c84237878a318a0a7c30f0d0904d6189814f033203f439980c5046e093412e8257060a0a2409a86bb06961adc1c8838d030e080c76a8e2707361f3c36984350c850c1635d834b1d6a46f212bc2370472053c0cc80fd264a031412b86e70d6e066407e80c5264a053c11b823920aa095e18287f721321a120a7d2f10626053c062819901fa051c09e82570f9e4c941a586b7066a093421583270d5d0cd697d80fc864f1aec314432184f209f4640431383323b8407e430f861e179c34985c90a9a2b92187d0990fed0bce35485dd08be1572167ca9715322a0c6c88a8a84ef18fc32085dd096909c69a480510eed09b66558c8317363294650938318f100ee01d847484c73a14931859a84af0344101911b02de49a212ac2891f4908de97d805c846741dc315938e845f09b410cc5c90bf1073e2868ee8839319748b94199873201720b6c525229501768b780c501fa0ecc0cc805d121d053615383c280bb031407e83b30332485402e8619075e174412f82a305220a7c9a583b1045e05341a781c904e208620a6c22f242a0ff42e88649029a4d2c119823724f60c84397907f015611743fa8ee90852037c286816d0b32073c12a85831aa6098c6ec82231b59095635f8334846f43348084233845e48542e886b7043249ec83f87f507b2345c8ca86bf275908668668218845f48546678a9883931adc1934199818a03f41d981991536) (ReplayFast.packedGroup 6 0x37020c3c1871ec927f67b28ccc839f073c34f8fc493b307941538e7a90a7070415c885293ab1b3470b4937805e4b6483a84b490e721cc46e8937024e273a090cd2d18a230d47c58120935b33d44ff4809a6961acc7e280b10cae3ab4341881d0566415a198c7eb06611c6e404871a9353492c9ab47f78a76431a3cdcc2d0fee32d238dc71b153226a44d6831915e61e6c02e89fd23d646b24d6c71b081a2a624a9d16b03b5241e153912290cb0a9c1eb918090a748dc3f741398e320d340de92091bfa04e2424cf3b047210247f58315054e4b22404c71b153220241eb884907c21cfc525484990121c6c91548098e36102c54c47a38d6a438238dc05d13fa085c4a9871b1496444c3d148058cb64004429471b900a084438d880913163b2c537480982464ac44328148900b262c537805d13fa0d0c4a98363024e1e8e10d8906826b0a9c09a858e8f37188c577471b80ba27f2317c4c91d4611e47f3845b25b2201442446038e36495a1fbc59525750fce2ab925c86430ddc0bb81650d9a05c47cf832082e30fd48f3847b0ada00bc0b8862e86431b346ad42f38aa2118211ac08b202d034602e821b0292086c068805d1316005c013802b042e4d2c0a88e6f26c608d4313880926ce117c354855d10461e8c3cd42359316034410b934b002e017410d8e6f00520fcc1cf826b046a192c1fb80950126191400b802702a24d2c06a80c700560cd422f852d05e61e8c19043f781aa0e7c33683350c0508d606a80950126403411a40d184360e7c02e81490126009c04a80d102de0fda4c5c3531b1e017410d814892ef2b4c8978ad48f531ea44b14947842205220a5c14b1d35250e2f28ab092771b8c94048e591ca2b0222bc457081d0cc62e88d1f0d66028c15c904b05162ef48c991852682418c198891f086e3a7421548e5928e29e410d89771276251c53c80c513aa250c513911311c9251e4a3840a92ef251c10b840b14f1251e3128abb1286289c1f08a79018a27544a390691315251e4a18a2707c2251a12ac6570ba21fac15c840f04de0a1c12a494787ae411453c4943928635fc557494380ba2754945880111c924368688abe92170e9c82d436da1220db2475d0a10599210e244884291b726b411f8968866b005c19a437f86fe0ef2467ca7b07ba297a453c26704a600ca431c109192d210e9cc8078907f1d2c70b483980ce023427787148eaf0bb468044e38da6138a115cc031812161c5e5413d827a19442928665107104f6311883700ae04f4049821504161d5c41f413d8456429c09e483f907e16e432386e7253d20fe109883700ae016c37386270c8e0a6c94f85bf0abe354c91e48398c4620de115805d04d5079e255910903cd1fce83186ab0515053634a814d1a3116860d48c60814f192c25585a10fe64e4c34f86a91d56029a419c1c10dae20ae35083d48cf70c5433d47a5847e01744dc478d8792477437b475981d246a21e4c4e709723c921aec3c906b9146624085188e9b387c3a5ccd31a72158469945afa73a16ba38dd16118891a2e90c8ba502fe05ec5dc452380321e9220cc1791ab50fd623e847b019e4f4a1f6c6bb0e350eae37186b1259e3f1405b43399b8a337218ece071b4a09d61768274859f14043364149864e052213ac2451a01087698d8890836b1a943a64149836a0a0418e83ed07ea05241cf8407042e0874209827522424cfc764808502c600640b78f2110be15742c18d53059d09d61cf831d082606d435e867d05020fd410e81490be60a94345839f042e0fb41fa91b304d64b9400c805702de3c8442f855d0b06354c6be8274836b0c741fa83f3043a038c0a4839f0c52148c0da831d07da0fd41f986eb082608740a4878d0c510c761cf820f063a1af41408efb196605ba18ec149063a0cde19c8628863b1bac7a74275873e37441f683f3080e0ddc2098e0705da09d43a28759063a448499f926e863b374470382ed180e0a94076831d0586435c41c9250864336f41d5427d99da339c2408ce882930e7c10b86bb0cfa187c1d1827d07ae0fcc1fa8c3f1daa05241cf87fd1dbe30fc95c845b02aa15c41d185bf08320cdc3d08ced19ce33a42408320866f0e7c3fe86270c3e0cda23ac6ef0cba22a220cc21d0b6a038c2588474866f1afc20c432195561e8487c8ab284fb0e7c3fe8217043a411495c845b01720cdc1499045073e1ff40aa86270c3e0e8c76f840704fa0a2414682310cf605242da85bf017e0c8479a8f2924d21d2c700859b105621cc2d28aa8906302140b193508e9738246fd874b1b4d20ae6728cd5197a0f049b248298d52341c74d4825a7124d5a40bc57d26d63a6c2288558902b050422993009017423c2b691e709b51ff635d875c8fef10e43f8c239081d1f4e2e880be8f97148426f434f8bd60d3a3dac52123991ece92184de8f63492c9d845dd8bba349c0a747ab8932190a3d4c99f025a244a3aec6e310150cde19b875c8f37023c00b80930052024497987fb04d6330465d8cc30782104c66343f7a4d20e2c3cd8642865b0d4c823906307ee1eac1c6832d0f511eae2ee81bd0f9e431c05587768f3f244c09388908aa706ac7a244199dbe15c47718edf0af6187c358805d0f3e0c542a984190f5608fc4f4919d13cd1e7e76f857b074601740aa86bb0cfa187c10792b908321eac3cf8ed50462)) (q (ReplayFast.packedGroup 6 0xde06c803702ee017c5a681b305e62f7c1c4817700be03640d9821f01ee02f406086eb080e2d3401b82f3009a372c1618ea905ba0b6c6e18f63007506ce02681b31b9503de06c803702ee017c5a6820f05e62f7c07b83899e2643bc666801902f205bc69240f7969a017c0bb803701b2083c1798bdf01de1bac203804d1b9613a403382dd1d52362c16c82db01ed0bce3db8f1d0e8106ce0fb8d2503f64a5207bcdc31dde370206cc03703c6333406c8bdf02fe374407781df1ada01346e584e900ce017c5a685b50b82374c36b81ed01ee372402a8fb509b2427405b803b1b860b6437f91a91b8103de01b81df1ada078c66680d917be05fc6e885b51ba607b40bc8d2503ee00e40268511143e042c0448dcb083e03bc274807b1ed2308485a870305d212e460c877f1b06373428e85070cbe375206ccfcf006d013601b8177224200dc2888bdf009a03646668fab1e263e6452a40d997be01346e4817702f234940fb8e011ada3eac8038dcd0a12374c2c3878c809b00dc0bb805f169a0134666817902fe34946e881f701ca05cc0da8ec523cd01360bb8a5503c6136475480df1fd100de0268dc9006e037c7f480f71a4a00dc0fd9296806f03dc0268dc902ee017c179804d1b9200dc07b81b31a4a018c63a80eb02ee017c5a6816317be05e466682f51b8e0e2410f806f03a216d42e08d6d0dae374c08680d88713017c0bb804d1b9203dc692816317be05e46668557042e088206cc4eb01b22ed46e686351b810bd6181841308050bce202816317bd06ce1c58d2503663744202817b17be3b2466641b380be104c5a683030b821eec36b40f7806e01346e48c7501d605dc02f8b4d03ee060c0b9816f1c0233340838d6d03a606cc6e5806705e62f7c0bf8dd105ea160c2da85c11ba603640f68dcd07820e246e380f70c6a41221e0ccb308263f5217ac1f702de00bc00c81730d8639242f58f9b08c10bce0bb805f02c506ce0c18ccd18ea05dc7008d6d03a607dc0b78107009a37247fb8fab1ba603646e64037809a37240bb805f02c600da0abc0eb1ea6027201bcbdf006e031e6e8840502fe060c6664037809a372415285ef00b62f7c0ab805d18ea05dc5a68c5b199a05e469281b31b9613a401b84b70976031c22f4037806e30820d9c42501ca0bcc17541578a2205dc02f8b4d02c62f7c50f82a5092610948658dd10aa2155c66681791a4a0394175404d98ea03ac0bb805f097e0134240848f1b962f7c14e80850542362c00e8dc305962e3c34c870d1baa1d6c17893aa809b31d425f80430872144402682f503660f0404a8dcd09ba1084223805d0a86009c00b81771006055c0958ccc87832f7c25f8043055630820d9c04d17be31d43b381b285eb01345ef8dc318ea1dec25f87090eea1df43c38f87058e37546e0863b276e3732175cec508f5013663a82eb003a013417a8d8a863f0e0469242f5897e03ac1508dc3171e1c3c3bf8f871baa1a646e584e90a2d0bae0bb805f01090aae27684eb1baa49d46e94263897e346a110c05d02a903de6e082f501ed06ce381869681ef16941e0808903663c442d440e582320e02063c4271b99017e52580fb17be08846e880cb04c603dc6e480e5018e033c02f80cd21be370c07d8bdf0442374450881031b9e3bc487f86fb0e060b1c3b8877f1b823ec46ea863b203e373207bc0e5018e033c02f80cd21be370c07d8bdf14220aac07b90fe855b139c6e6426382ee10140bf89fc81cb031c067805f019a437c6e180fb17be021c03085a31422040c6e780e5096e12ec25f8dcd1b92109c1fb8d6d04c6375427682f105563bc437d878103d61b7a155c0fb17be08846e88177080a05fc1558ccc84c712dc02f81031b9e12ec6e684bf1b92109c1fb8d6d25d6164406380cf019a437c6e180fb17be18ec3168dc105d60b1c13182ad1e6e0c7a155c0cb1ec9098e5a683bf0782371c20a8262844316d402f40f785860b2c1638d8b1b82016c07b405f9ba6017c6e580f518ea03ec1108a171b99088607d8bdf006e1bdc0818dcf09d6284461081011b8603ec5ef808700ce040c6e784eb1422039406584bf0c7637246e082eb04421d3c79887530dfe1c4c43b8ef103da34940bb90f11ad9088616382eb00ce0aac85782211b1600143bd875903da07c46b681171a491bde6ea86f7010e019c0818dcf09d6284407282f1183a1df43bc86ff0f0221ec07d81f11ada2f7c6928ef102ee380207bc5ef106d00ee5ef803b1b15017e6e98a2100be37345098c7501ee370c17882eb14063752509cdd31442284c02f8dcd0dee2844513877d0ef71bfc34b405f8206373c2758a250ef61dcc383805f0def04046e1405f8206373c17782eb1b8e370407a8c7500be3b646e4405f8dee2df42c2858703a2017c6b64a259422040c6e780e50a2e12ec25c8c751b9203dc6e182f1144928865108a4b81ea31d2513ca110206373c60e93171ba928860818dcf1ba613ac50880e5019e021c5138d2500c607c43c087790a2e12fc5104a278206373c6e984eb1422039406780cd018e03ec9dc8bdf1b8600dc03d8c210e0612fc3bf8dc9183a28961948dd4942f2f7c01b81031b9e13ac9908a119422033c50b8a219fd2372250bc1031b9e123c509c0fb17bd284608180fb143d21166b688451a49282641b8dc0940f43fc1638a038c76) (ReplayFast.packedGroup 6 0x333401f80371b96027425b822102621c7439882eb084e010c66683f725d635b42c2891d03d61a1c6e34221813a12dc007804f028e109c2a1845c813b373c6e584e900d637440a381b301d6010c666803f239602720d9c487035f3eac6e5414780d637440078dcf01d6010c666803f006e373425d809d0e1e1dfc0a38bdf035e121c6e58ebb05420ca46e186711ba906be0218ccd007e373c6e684bb01d60274387877f09ce145a0a3c4930c7501ae6e780eb0086333401f803700d62f7c0a38dcd217a43120a3c06b17be003c6e780eb0086333401f8097006e3eac6e58a1f108618ec3c586fb0dfa12dc16187311df204c42a185b51ba6159c692818d0702380401687e1023635b40f681af0b360efc0a3406b9f52003e6e78043199a00fc01b8dc9109e2df45ef87090e42003c240848d1b96374411081310a8601aa007cdcf1b922df43848721006e213c5ef8043199a00fc0d98dd1001e150c110812f04c601ac6e5426396fa1c243b1876b0e0a12fc0438067083e0a6422486ed047a4262110c043199a04240858844801f2df4384872101d600fc131800f026106ce5be87090e4203ac2a28fdd001e098a0abcdcf01d6010c666803f006e08846e881571b9212342a28b7d04c61c24007828e82af19bc6e780eb0086333401f81b302ae18748474157844237443378dcf01d6010c666803f012e00dc6e5848709d2055c25b84bb1b9a025421382ab07ee16449758d6d0ab616141568bdf0136210a156c427009e1172155cdcb05d63742110c66f1b9e03ac0218ccd007e08846e58fab0367373425d84e703660272110c66f1b9e010c666803f09d208846e484bf0902055a110cfa90cde373c0758043199a00fc01b8bdf04423bc431d870309761dfc6e68fab1b9613a428e42219b9e00dc5ef884f1b9219bc0758a1f1f5610946e68ba9218a12ec0d9c70f0efe146a0d8cbdf1b1600dc8fc8dc2828f45740a3409b808633340e9810b0df61bf43988707013606c20a9c5bf1ba1026e0218ccd03a6017c0f681eb1ba6371c2828c9315ee026a08ac61d0ad9044e2c28ea280d701ac2128113009e118430c91e68227373c03584251f5637340898bdf01de010c6668039006e045475d8fbb0ef904560358dcf084a3eac01086991baa479c23b80df01c2017c33786711b8604540a983b308b5054e3708659067a187c6704115884a01546884113896e12ec22e805518e9008621284770a12374c27280df1f5637348f38dcf17be03bc0218ccd007200dc02f8b4d1ba2124c03c87030ac61dfc69286050bfa145c01084b70976084c68b8c7481ef007475c406b80d637246e782f317be068c2c1861f07e9031e9448f67079101ae6e48dcf00d603dc1098dc91b9e37442468043199a15147d58dcd0972031c54e40f79b92373c6e8848d008633342a2803711b903066e48dcf00d70bcc5ef4043836603046e880431b9e01662b186f6808701ac5ef804301ee372c02c8dc9169a0f9c276860f1ba901ae02180c100b204542ac8220808701646e480c10086017c5a681531ba616ec0fd85b91b9e10141558bdf02260f9c63a84ed22c628646ea8f7105ba1f949bd873300d50aae025819500ba05420a9c0c10e81015e0aa815300ae3b0a0c2c5651a49016602c81848443010c0ca8220830b372c07bc0c105b5016602c80c11ba2017c21280f717be02140c2819d8712349207bc0f71fe2373a07bc0f718ea109408984bb1d823732089c037018237442498ef10e061dfc073851709da139c6ea8dcd012a281c1558dc281ef03046e88043006e392c6e78ec917be03bc24986790086392c6e7805f143203046e880ef09260ab2060c415022603046e480590aae10947dc927f0caa1b82060c0f7082a017c0ce8bdf07ce139c060411380be010c5a69163143219640898bad1b9d044e02f80431432458c20a85110226155c7bd41138a22017c0218a1922c610547bd8043082a044c1e0441580be06745ef8dcb0b7e373c50f84e901de0f9c6e485570c5a12dc28b84150ef918b61f38dc901de010c01b805f1a2e49fc63a84271de2373438184bb0e210f9e0218037080a4a247b38f248087010c31642ad896e133c15685168137370404d8dc28087010c0e881dd0416085c6b681b307ce16e42df8dd30e83158c6e843e797be039c03080871b9e1d041f384e909ce03046e547419b9e2f7c07380370e0a1bec8628ef11b9a3eac50f43e783d200dc39387310f023c3c85f82e907ce0ddc1df83fb1b8d010e0218dc900be084c0b140438086039c5ef804b0e1b084c7c4404380be010c6e8819d03a200dc5ef884f01ed010e0d985650ac6372c6e981dd0a12010c0e88d6d03d2043438684b7013a1c1439881b10e5716147ca470d9ada085c02181d1006e1c3404e87090e0a1cac3988f0f217e084c87e88cc8e1b12f406046f78b72374a31dcef101ce4082316c1e318e916a628680e2882b2f7c01b8fbc880b017c25b84bf143231d2175c5611ba5044e08a8113084a2d3417543c180ba4dda1c4c5631fea374a179c03725121c0c3bf83c901810b6e6e885650367060c69240c79e7a1372060cfab1b9900de0608bdf018e00dc07bc5bf1b9d036602e814902e5030601b8dcf0b7e374401b8dcf02ee017c9b78085199a00640bd937d1a4901368158084807705540a881150ab1))) (q (q (ReplayFast.packedGroup 6 0x4d342598032809306a48bb404780a204440f08150804b40fc254825106d6198c01240438162276417240178052024c00b809504d619343214037806200741354021828a366a007d291181500360278dcf001e003437b400f809e373c0108dc9001e2f7c2488152801b010c666800f17be00e401b807d001a373427880470042372421086fb0ee2169424d4047809e373c026804708ee00740108dc9001a373402f8b4d096e12f40248c74809f00346e680211b92003c04e8bde808f00846e4800f17be01340068dcd006e13f40638dce8043003c0268ff10042013421284770d32479c5a680b9008e03940c68f9f036a3b12023c04d0a12374c0078bdf1fe2373c0778dd509ca17cc0218ccd007200346e6808d006e34940f8804f008e370c1788f22809f07c40078bdf01de3754030800d1b9a02340218ccd006e370411a82f70dfe21dc38992390ec21dcc33085a50a2a127a023c04d0a12374c69281f1001e2f7c0778dd501be0384030800d1b9a02340218ccd006e011c37d86ff0e4e1cc417e88631b8e0ddc2098f4907f614ac6b64047801e2f7c0778043199a00e401b8076801f003c6e8804d008e109402f804f010a06240ce4047808633346e48047001a373421080591b9e12e40078dd10a8a123422387650e4600dc03c88dd153a062426e8d25021201ac7ee4079801e010c2af400f80b200340218ccd006e017c0d18fa9224231d464584dd00ba003c44c81d103a604b46b688e903ea487c41840598b7e013427e80591a4a07dc0c4900680b301646e8404d9b96026c6e885611ba6013405b81f7001a37342778b4d0b72373c243807917be06240b981b5017901e60068dcd0086333401b803901de031c03c8dc90e061dfc28b84b70976182463a40bd8086156c0fb8ccd00be087c0b98edf256242a204dc04d016e07dc021805f07020634013811b02320364090404d816e00346e68043199a00dc0e8804d17be00e405e80b9013635b42da85bf1ba6373c50f81ed0b0e03bc93240bd9ba202dc0fb8043169a084c0b981b507da156c6a9404d809a02de6928dcb0ace15946e985b51ba1027601b80c680d707447d9404989fa11b426b83872101004630e8ffc801b00442df8dcf035e00dc0068dc900922f7c94487030efe1bec3b486ff01de01840358c7500220a6405b8d250702026c0fb80191ada022405e81ed013902f6274800d1b92025402f871505d2038c2838dd5046a197c1788dc10a32370c25b90e8816f02dc00840b9808633340838109063d01260358c750022017c0248eb680d7010c008806b199900360088043199a003463a806b9f56372c035800f03a635b404d8d25016f159c04ec5b51ba5026e08b838080d716fc008400d80aa017c26790f7084e004422e87890fce00342de8dce801b017c26790f700aa02d4213845d0f1217842a18043199a01ac5ef803903a23eac6e582c3012a00dc24480ef00f21bf477c86f30262041c00688a7048e362a035cfa90023039c0218ccd013631d46e8803700d612dc26584cf1b9e37240088bdf25121bf439e92a50182372a008c06b013631d404e80b11ba202540088dcb0aca3494102818901b23afa008c06b013631d404e80b1099e132c26880111ada10b46e48dd11b9e123425b808900be2d340fd8ea90312349403181e905421a646e18d931ba90276021809b18ea01ac267855f1b92017c66680111ada042c25b84cb1b9e027405981d1006e37447ee87250ece4a940d7409d808633346e88545008e123401b804900a62f7c6c592890dfa1cf477c844b026608fc4c2406b8a0a010c66680111ada042c04d8c751ba200dc02f809d1b9201ac05c80b701e6074400e8bdf1fba1c7c25a871d017a16147f9406b969a01aa04ec09b18ea017c5a690f700d716ec3cb4011813631d46e8809500be02746e7806b1ba614142ca820101c643ec1748dc9091a00440e880db0396006408e80b50166411c25b82c31d7a0c0c6ea8dc309da0fba008c09d1b9e374404d8c7500d6374c282859521f637242468043199a1514023820100be02540718037025e34940848fdd0e3a1c9479b87670aca372c75784b7088e00440a381df1e3d051e17483bf057a0abc6e0412f813631d40358dd303be4a9a04ecb4d00be026c63a809d01cf01ac6e9409d89960fdc00e80b70c9a3aaa04dcdd1012a010c6668037025e2f7c0738fab1b96122c778809d1ada074c38f809b001e044c6e4409d893202746e985b9093202746e98dd11f56372c00781d1254e0612097cfab1b9637440c2804d80be07dc0c4804c813b3734035cdd10ac206ba01fc0e722ad003e0978dc3013a2f7c007803f00b6010c666806b021635b40848d25006e17bc0a3878b05860b1c504414797be016c0488dcf169a287c24984252196374423d8e01215615440b4412f852e00fe01f809d8086333403581091a4a003c02f818902c500fe01f8bdf006e1a3201fc1b117be010c666806b021234940858d6d03fa041c6e780eb007e025c01b805f1bb63dfc03b86fd0e0e43146e685030a0a372c6e9856107023742035c00f02ae373c0218ccd007e025c01b805f00d637440a381b3013a2f7c31d8ef10f1612dc37e82c31df204c4097854306be08840d88ddb05fe0cf422d86250436239a110c5ef1e7102760a38fab001e01ac6e881470086) (ReplayFast.packedGroup 6 0xee40c0426180ca4b7a02fc86f00be249409589148303189c0c041e99d0e15b47474181855606020b8c17702ca11bc2bb81711ab63e8c682418183d2098402e81e92572277c0c08b9f11c9098602e862513ed07a610d81e90dca1b3c35285590556189c31281e906be0a3c130821702aa339c4728577106909861af828f04c107a631381e9055606041cb862523ce05a423783690436240a0f4c2ab051e3b7c0f48627055a3a0c4b942ad830217242f08439055a08e42f342ada3c60cac37286cf0d4a0e5c76f845b1fce37c4764855a85570aac0c0865d0f810aae0c0865d1dee1b9420d4027804e4b62137c3d91ce907a61479110817711ec23e803101750606155835f0dca1b3c3528217055a086c0c08785240e0f2a0c0c6e50d9e1a941568559042e0aac1af828f072e3b7c31291e7079609bc15781e9148a253c480818102d107a67418971122207a44c4818182ca1e740c042af855a1b9436786a5042e0aac1af86250796156431386a3072e147c31784d31dd10ab631282ab051e0e5c76f82ad222228da156c2ab051e1b9436783971dbe0abc10b82ad125646ac10d8878855b3f0c7418801055a1e4c10d888c855f0aac14783971dbe234a156c21b11d90aae02e83970c4a0aac4f386e50d9e1a9410b821b07620f2a155c05d1dbe1b941cb86cf0d4a0a3c10b821b136a150c083815502ca21642ba8cb90b461694855859b13dd0a3e10d828f05561b9436786a702460dbc1cb821711510aae09186e50d9e1a942ad82170c4a189c353836f072e086c23a8873061e1e8214cc21b020d0a3e37286cf0d4a048c2ad427b936604b4494426f9d9203ec39c808484cf1af409f426380ba27fa02bc111206e077402b422d80b608b212dc12b1859094e2e88f330fa60f644d4425180ba279a013c02d004e4d3c29141318262077c696423584a208d4461425184a2017408381e11192094c11f8e830bd2048c21c8443118215ec2af425384022322128c8bf03c20944461844100ba041c46491491102189c3268157118d09460f088bf1192188c463851522fa185c46242478c9a055a11ac625119108ce02e83bc844339f42b38d5e807700ec2af420183d21ac484341e983c2189c447861f082222320f0c1e903c223920fec62711c907a647386250d6207a4372879711060314083927702d107a646581e90c3e3de447141e983d2220c02e810724ee06720f4c8ab119601740f488bd07ba193408381ed88123cec18a8239256e0b820f4cfc10e7d078631388e6809b4d2c026413183ea04c204dcd8f013504e60138138823b04741ae416d8ca205b20e7c24b04f5002e334800a8397088c1d641b7901225120dac6b506e105b6373816c8287175c0a1407980f234ea0d8c2a71d2505361ee814c833b06740d88168836729ec18c898c836318940d886230366188c9a58331036e19242e8861922f22adc0538232836706dc4c58a7b11ca06cc0e581b51319072e324934b0ba2096c026826e836f186448641b5931645cc53d41b391ca24b44c68619121a45ca0d8c6250c46297c0d8893d11ca186438d920d042e29ea0d8c34322023b2c091812711ce1f5c0d7d00b156d06760b486251451061626682b90d42495427c4169957a189c0b48a77018a274c0c28a23157a0e8c52e834306c605a453b80c513a606145118abd033a2aac095928b11c1067655e8185144605a43aa8a76830b06140b48a77018a274c49c9113043623820c2c169042e29da0b4c185144623940b48f79157106160c2923f14b906160c283d711ca333c0b48ab8830b2af41d18a7711ca1cfc4c391730cba242c55c41698c3e2af20abccad0882171c1b341539d260c048b9404d809a09520a8cced0d9a34320a3c3eb0ce905161ee8a9a826722444b1812b133d04c60ef8e0c825f21c448b412191920594506411993e625348898a4280fb01f44ba4107914a041c2bd8119113e187c45081210d4a34ac2ac4121914a0484083857b0dc6187c71388931142228c19d8f791129046608388a5024204644514107912e04bc44c8121114614548be8106825f229444b812f113e423444d412f9136225c2b986e30c2e22840978569113904be09085d1039d048631388a482331b8c2bd81190c2e228208cc119261214dc90d912e823319bc89785a324363c5c29b903a820f228430f88a481cf31ac29b9075008e4b1a072c963133e1ea461640db90e611bc45440d991363e8445740c791fe2b6c2bc8ab6818301744eb40bd9eee16e434840b98ba617c205bcb9d02fa319204ec97b07ba2602010c6e70041026e1f883ce80fb1e9452440218956194436b86510f8e149434f91fb0042194407a84168043194404d802127261b9c3278f7120e20cbc03e82e705c202a415887e50a421a4203ec0210ca21b9c36b864f1ee241c49c9809b00fa0ac416b87ca80fb1a842d191ba8043026c32885950946008403e809d0dad01f6350832f245a0f441ea90b9015214a403e409d865e008425380950ca2431c17392cb015e0ad401940218136129c2518595012a1944016801906b64ab491683d521720c9415880a905ce1ed437380190c9e008204dc819014501f632882e305ce473415a800480f33e8c8d381b680d701744db4061941e4a7202fc129024e26ba02cc5971d39013e12d8254809b1744145825304ce)) (q (ReplayFast.packedGroup 6 0x1d7c38d4185830a1ba461e804e830b013c0c2804c809f28a43118169131a017496e404d80ba275c026898d0ca6297c01081af127a013c76586e9042241244a141af835e297a027c8cf14f6297c02e89d7009a21244c6404d80ba0b744eb4021818201344c682a90c4605a411f82fd03820084978823708b622ec027882a85fb01344c682dd8c4605a411f92e68553188c49e804d131a05a485d92ef15610136060804d0c460aa2026c04d127a297c1a1910b156248fc8048a7a855301341548a5f06860d7c4208f3b04720cbc7e482a70786251c53d404d895e194c15c804d14f61ba441982dc809b12bc0268169080e214c49e80e705fa2ac21b7c23f1b410b2607882c886d7024c04a901c84d7310c135436986b248ea162c21b0029051e63d8147058a31f21b3c5011f2107e60fc91e486bb0ea4935434b95160d2c30f8a8686972a2c1a58a7506ba1044544435d8c4e2a2a1a5c625150902e622880b884c31a743598f50810f021c1304161810e058219ec0871e450cee04386f48667021c7834325810e3c2218fc0871a5d0c4e043912c8607021c3964301810e2e4217bc0870f01004e043801285d7021c77942c9810e3bb20d5c3d9059e140423c8960826b06ac09a83c6855f4c4438d425d989e11043a442358c4a23f210ec57b0301073e30f89ee8293423c3fa414798f6315c1648d96811b312c1b591be802b02344828649002a0c4c46c413da66a179a046c05d020e023432685e105ed023600a88d900ba1ef4046814911710236043808d1212005402e81070f7204f42eb871b04ba44bc667917d22da051a09ec13d046a201498a413d80ba178400a88d9027a08e495a821c827b01747d08106811b005446c808d0a4a188c48286470c3a1ca40f0871b0cb60c3a046c6230c3a1c6c15788f0809f04f459f401585d6073c314801511e2073c484808d1192013c448919b03c10bae1808015039e242402e81070bc223c48d681e1048e08720e7c61d0e360234464801511e2073c02782af920a2e7c47341cf8c46224402e810722da2412046c05d020e023479d821d02db1934053c3dd03d9023600a88f10ba219240468239081e10e4311890906ce239a046c05d055d005600a923f0469005600a88ff00ba023405389090c46073c15c813d043a16dc59e816d0cb645e20e7c05d011a029c48490f5120a08746f78153a1321c6a053c08d0c96005447f80a711f6054c0e788911c3a1fb20e7d0cd07ae0f4c1e781a90d561eac7b54153811a01743de82a70572224418c82cd219a08e410e83d7081e115c22784f6814f19bc3de80a702a62412053c0a711220c6402e85e1043a1ad4046864b020e1ef47d088b9039e0afc8e98455175a456c74d41cf86a6426a053c08d05720b941d7823900ba041c3de87f723a1023602e81070f7a029c47d82eb1212073c38d8303120a30ac84c889104720234218430385d6242405388fb0f7a054e2e8833120ca224411c81528603186448241cf8bae0bac484805d014e23ec3c88015020e101c3de8c2b11220ae4145808d039e0f5448f8f0b086e016439c83f885d7029c47d86b500ba041c20382eb0c460bde482821d23590bae1cd83d705d5029e43e805d020e029c48290bb1122039e885854b1969029e02e8107025a1e6a021c1230085005602e8107002a241417b8909014e21f46158891247e23243de80a311e23f0c47d853723a208e413840a7802a241491f88c900ba101c42980a7043a23c479688e6802b48fc46482f71212005418c804f11210056073923f11921acc02e81070f7a192418088b9002a1fc47d0430181ce48fc4648fef22cd0bfe1eb838e81cf0bdc48480e711e2186438d837303c1039e02e810710fa039c47d90a90f35039e02e845301cd0bde311923f11920084478805d020e101c48282f71122214c43e8fc311f60bf629b937323a10bde482923f1192017408387bd047e0d841b28fa1067e048c45c82f70382475c83680f523e60e0a17bc05d020e08fc854853723a10bce30c871a85d7102c46c42e993c2248c04c896285c7337c36b42538c9612942ec863c811b1ab419f83630246475439c918481170134620408985720cc412940879f0a02341748089011a1f3417187bf05d60b8c04687bf010e022c31184650fb10bae83987dc85c74b3c17142e980ba1f12171c08d1f0a1f7a046c2eb011a1fe4044882d010e022c82888690c46216c23282e2811b0ba4044885305d6023442a42e985d6208417582e8858f050c14540a5814a02ac0588853037206f415c849700c20b1c0a187b085d7017417b4089842e0bac062808905e61ffc6bc408985d606042c0857b018a022404388070f5e45443ea42f38302160406282f31002085c3cc42f78b1a4222179c089010e413c0ec81298252041a175c2e306be163475386d50d6a214410b87df0dd60224043904f2206203a174c7e905c5023629a8089011a163a171c05d101d0b8615c864d1dfa1fcc7d78640855b055485482ac81ab19447a540d38126025406980d526b106760ce89d685bb194c1998824858f00c432685df056e0b1a16dc033230a4c2a16bc0950c290b1e31f90e70c85005e9a58016856b03b41768ecd0ead0abe79d8106855b2ca436b42ab8f3e258a0fdc1fb0b51012e6328565194500ee2af804b00750a3e2c9834a8303) (ReplayFast.packedGroup 6 0x23ba046c5f30912124c24780b3266e1ac435a932d1e1a1bec7b08177011a160c5bb408d82ee1ac435a807f0b062dea03fc6b50d66116c36a81b280f703e402080b30d661ac435a8b5f15fe2d2c99b807b0df63c34010848f09122d6c5ae90cb065218a459d8b6325a901ee05986b30d6a1adc1138b5b038a3a2c34b807b00fe2cec58c803902ee2c9c5ac808d1cf205540588462838b02cc1138b5b0d661ad436a848908b62d740d9d31d0dc106760f1815481f306740d980410c0e0a4407c418fa67a2d0a07cc0c100410106020818f01661acc35880210b7e18a42f981c515fe2c3457d81cb160a120c58384fd0c02181c5888afd265a4d843a18af50ee603e4999852d04322c220e5cafb161a02cc57f80210d661ac435a86d508b6135425b868505ce2bd41658b8f0a3e149c3d38709041a1d14071932d061a2bf20e2c6b30d62063c2df86290be600840fe84fd038a1acc358818f0b7e18a42f981fd09fa3fa401085bf0d661ac40c786290be607f430086070396124434e86d504220784999863c839713f40598b61170a2d540e593610e862c8c3b980f926664c742968b7f16ee086625b8cc883fb008405986b30d6a07f410c8236808316fc02041b385222c020c9c6b10d6a064c2c14041836606742f9818f01661acc35a802103fa0104586823796c22dec2428b7708b613545918b6b26c20a445aa40418042063c05986b30d6a086457f8b03160e0bbc0338483160a116c26484d5096e2c2457a84ef008203a41658f1503e616e45874219804202cc35986b10d6a1b54248848b16e62d7422d84d5096e0b9c58f82cb04be05dc3d341fd95f62d042458b448367063c27e802103662bec0e2cb4509223fa459f41b3833a1acc01086070c0213f42f986b503660714296845b01f207f4108c0b315fe12445ad41c58daa071437041fd83c2124457e936115e907865a793611639071699986d50d3a18f20d9c0b3033a180430385f3161a2d845b88b8516aa03b489293610e8a2c8c9998b7f09e60c042dc8b82835f45f438d419d8d6607120c7c29b033a2d9458086b5219600845b3848b031d067658080210922063e2df8b6a81df121401040c38d661ac42a440b383660a7c010818f0922030c36a80ef0dc24c747d580b303c2136c27e92d1041a0412059c0c30daa3eac07786e1263a02cc26d418f81861b5407786e1263a0a7c5b240ef8d661ad422d829f16ca00840618b37053e123c5b440c3853e2d9c14f802109122da40108485053e030c0f0868f2686063c96d84b701de097c0c2cb6509aa2c6a082c6b1250d03be0bb819c81870a5c16180ef0167030c750801d020a1ac435a86d5053e2cdc37080b3030a05dc6a99284830b1ac402640c383c21a3c9a1818f041e030a077c0ef053e2da2077c2a1035e05dc01086b30d620a7c14680ef030a18a20d7c6b10d6a354c2c181ae83c31b54049869d012a190a0dbcb6d0ace2cc20d9c29f05422c020d7c29f16d5067610586d10d621ad436a86b7055903be2f98b01001a2cf407784891ec22d9c37d86011e1a44945b74185853e1acc35a86d516021a3c5b48021091e12245b28b6708b6423c98e84de81832da42448b668043008406090888113034c3f5808882d3197436e86730db607cc10c867505f20c92060c02103fa01740c280c102d2270432c8c2b12ad06160b480c11382061418c864d12ad0616326816912ae03044e081af236e05a44ab89cd030a06741a980210d761ac41e783d1054e0af431981a9079a14bc0ad891922ce162c4e841af818205a44e081af0db245ca0d7c169018243344e0419d818205a44e0864d12ae36bc86641858c9a03040b4805d138226ec4ab83dd030a43344724169833a03040b481af0c9629ca0d7c02103fa05a43268c2b0c96260a0b4c02103fa03041af864d02d21f6c0d7896911b64334749836107ae241c50041af80420e9c30f91af1312364401087fd130905a632680c1235e25f2073c3e11dad0306326802101ce4ae43248169004206042bd80c081cf0344010861f01ce05a421480e702d2008495c818122da260c42684450af626120cec0e702d10616313802081cf189401040c1804206042b880c5139a151c4e7404f9f56170c2eb8fd680430304010804f14f62104073893d030a19343ed8a29065a06ba0c2c021009e23940ce8169131a06cc11f8184835f297c46781ec830b0084472804f14f63cec86682cd10ca297a073c0e7009e48fc53d40e794be06740b481af131a06145148353009e29ec42080e70e2e10c4558823904b23a6c8e8419d830a0d7c2f0819c835f00840278a7b185623920c2c04f14f60f843d6804f818a275c10b893d009e061451491130589061606283770339013e06289d7009e46bc4c6404f809e0e44558404f842e013c52f80c513ae24f465a82392569013e06289d7042e24f410d81e1024e4aca010c05d13ae188c0b48021131a08fc027893d21760d945588123024e0d8400a8695236a4c02027c04f25e22ac2027c62302d201744eb8021131a08fc1b282130bc90086311805d13ae3cfc5588021065e06dc11b825b009b084c00a402180422adc79f8ab10a66188c02e89d7127a01342d18d21207215c47088236809b013c026913d0e7d013e060804f1452008455b8341030a3d0c558404f809e188c0b4804d0b92)))) (q (q (q (ReplayFast.packedGroup 6 0x19cc8b985111526138c77384db015a129468440f98cb6197415740c9811a1b4c03480f90036006433280ad1886016c28880c9037213843398f1b0cb6197415e82ae81f3023436980690bc2215c07c8837075e13dc8c283d707aa06f488c93ae81f30234369885700d202c415c8751075e0c548c2867520c6196c30840f780863b2a046c0111f8901a60b4813f02d2253407b80691592023456d9039017b10fc01040b38a2a0082046c169016602f491f8a6b15da215c0468c2b134a0d4c2188717029e096407e4069817a05a457688570166023407c857d00d24d3c016835504f230ac4d290c7223d03e60108169129a03e407b4169830a02cc046928b017a05a452086e318560084905817112d90616059808d251602f40b48a410dc60c644b68625147a187c0108a3f173e05c608c8a2c82d31f6c05940f780ba02344f9928b1362061405ec169011a189c30e871b01ee0e943118aeb0dce00845cf8ac90ca21494708880b1586237c15080bc82d30234313862315d615f456d908d004104562b9802081ef189c09f40b3816601744e1808d1526160408a408d811a005411a80b3011a234407b87db116103de04680151afe0234479887500ba041c81c80d788860082063ca3d0c422902046c08d00410126205804903a90236008808d01ae05a409381710316031c56484cd15da3b2c9058a6b062a125a063c08d018e063c07b800b0c5103de04680b3031605c406b885702d203dc24b82b90a9a3e5c968418f802213340c5c08d018e2bac06b8169024e3a0c4d2417181ae05a40938cbe818f035c0b48127197e023406b8169024e031c0b88ac91d9629ac0ed809904aa26920b8c453081d05a602e808d13e5031e046805d13e605dc06b805d073a02340638c3115b5035e4a6808d81ae02342bb80b302ee187c1a8894b08de39041908926811b035c046861f23e2049c313862502d2444c51f8411148105a651e817115d1045630f80b3151e209c37186270c4a389c5488a8d142a41a40b440d7811a15ec08a817700ba055405986cd1a5a16fc0c58ba31f523ae406b827c831701c486e8fe910cd023602e891b031615ec046418ba3e2189c02e89b1030b02cc4e189f10c3e3de44f7413f81662a4c3ed8a428233004474f4115824e04ac4a0410f934a01746b289f281670344059410580ba27cc07fd1af134903e656d812d021d02ce059805d02320b1207bd10d14d5030e38d80c1973e0082059c1810b0215ec05980c1128228cc88988f2818314c40c085710b0215ec05988011a4221d2059c05d1236041c046c84b13c501fe2ef802d057e0d641b482871edd0046060802101ee023400880b30d661ad45b78b5905e201fc5b480f916ce120c5b280c3053a116c3378b3d096e1db40c240f9802201fc5b4808d0d361b54149813f0ad901fe01080f7090e12345b3807f16c9030e04680c281ef0044151810500220a8c0d18b6a8187004434d86b105260982046c08d01830a8c008408d8042030c5b4808d00221acc35886290c022d9c243848101822daa061c501002203fc04680b316b21acc35880210a5a0a740618629167a2d9c14985f3001a4d8458d81852242120c5b585b1032206da046c6810022023407c8b6701ee1a6207cc011011a00845b4848101833ea45b2408d96d22dac046804116cd02361948b6500f712340104041890e0082008c01100f60084060848b0922124c020808d0a4a2de2060c07b0042010435986b10d6a03045828483160e3eac78183c48183030402086b30d6a0692060c07b0042010405986d10daa1a445858487091a2c1c1948b0480f7063c06080f902290046020801100f5045602080b30da21b54250869081f30454060c0210d661ac435a80c1078a023601086b30d6a116c0c9807b0b620232060c0c116f616d403d40c1804201ec24485b5008214945c0407b80821acc35a807b0182008407c818b03260696292845a83274c7c1cc418b80f6045608a804081832c3c0608af901f2158c58640f98b7e01ea060c6b10d6a030407c8583161903e635886b51aa503060c58b0080f701ec02080b30da21b5434886b10d6a00842508193018203e499c419380f6063e35886b5161a2c0407cc1a50b0502365b98b7509122c1203dc6d10ae21712020c02100f603e402086b30d621ad40468b0b15fa063c582845b096e064c57d8629044617cc99593610e862bd43b9931d21062c1c58484e9084612720c9c08d2651063e0469329008202345858481160e1acc35886290c022c4427685f3091a2c3403d80f101f22bf405982a515f6064c1898af903e216d4587408d80f603e402080b30d661ac435a86b7266e02345a9818f265e2e0431485f316d20a6c0c98b43166a4cb49b08f0d16421bec7b0817702f20674596418f808202340c78b7909162e040d9829b16d106ce35986b1008218a42f980f916a602cc99b807b0d6a2d0c9968f0d0df63d840bb8582831f1acc35a845b008203e45a9807b0daa109498e8d9b26a62c845a185f326c1023603d80f90d661ad42478489011a2d3c5a8845b263a432c19484b7162e2ce45ab82f10ce21db2046c489091e023414d8b650d6a432c5b3408d80f60bb4249848f01f2010405986b30d621ad41528629011a063c59f8b45084a4c741948ff7032638bc58a8b49168e2cbc59284ed03e2) (ReplayFast.packedGroup 6 0xc862c28540804b166c01243178b3a0092189c59f00490c3e255802485fb12c401241bb837600920e1c1c300490b0e259802484c312b401241f98b5600920e0c1c10049031e29e8024805700ac0634061a6b60182015c01d005507ce20981f883cf1aec1ae40d58dce03520dac6390041055e1b585ac814717841ff4089a6960cc202ac055037227fa02ac089061e0124408864d03ce07cc2eb802102ae278417e80a30956409433989bf0a224c5476984df04c226e402a81b483e7022402482c3101a1c6c2e4865d22fa17e489786dd03e619d20f3c30f06260bf40f343138c9a022402489e102ae0082187c313004a1934187865d0e36410c24c8dea8627196c187d17900490bf632d865d229e1c6a0f9c2f903e60bf419240898c4627fc30c830f0cae19bc044430f937e188c903830f13fd0c4691f89ca861f272c90682f2861b173c35e827c860b0c142ac4301a25226e217ec3d707ba3db44df873f1371099e140826685e3072438d42e7a4f200520d8c23f22e6196c0d8931085c715f49a742e1a0861c6a053c0a712610b760108257140a30a44b342cd86860d0450642c58afa0052138d04104e107661eb835307aa10240d4893510fe076215eccad00410abe18c920b00410ab630c80488553188c153d1af009106fe0df802485171e1432580f901a6170422a415d82ba0a1e29b802484fb0d4c07f4277857e17520f0c44d004906de07f895f051610cc14582b9036d03362eb836b019a037415986ca830b06140f042618cb2137c29f84da84a71264123c599004908de3ca802482b70c5c1ed404984c208dc0ad804904f9056e00a825302b614d4123415b82b6091e123802482b709844a885a504ee269c0248a97131629242c486db0dbe126432d83d71dba06a41e983d1108e0a9c35589f90c7a444c3258905159e0edc33d815a84c30124130427780922a5c4c58a49048e4e441c88ae110b2086c482425f824e254a024c04927221b7c0248277004a0f5c1f080f914922bc406491650e35094e4a8812704a5091e0248a97018a27e4123825f12a231fc0248a97018a27e4123906121c909f610d8a96809308dc13b825f12a2091c88880491491091e12f824684ef48fc536425f84ee2a5c12f8a6d04fa0f5c1f09167149109f60e0885d0dbe168c3f7905d0d5a0f4418491f320ad097e12f8277880e098610b8a9684bf48fc54b42539d9629b2123c9510246049c09689050fae2b8211bc05d13f108d671c8e330b0e35da117c61f08f508b664f8e15059636d2113c60b0041086622d805b0a4619643d94211a22209d2100c2011115010e79d8ecb0472010a008c01105c50826008822c83fb004430641e1802210aa0e7c0110f2d072e0088c46838b004449041b9802213320dbc01121a906ce00892d6834b004497141a38022419a0c9c0112421064600886f0831f00445d6418b80223a9a0c2c011216105c600890e082d30044755410f80223ab2082c0110dad03fe00886ae81ef3d940b7853b0ab900ae018802b102d031e385925280d300449024025804a189403480c701fe03dc54840ff80d2031c546802501fa187c54740fd88220082073cf35004101a610b8068818f031c02e80e701fa27b2073c05d018e009431389f101ce19740e740e7818e00940e7822f018e039c4d880250c4e27c41d38ccf004a1aec06383d707ba2ccc4de40e780ba031c07b89f101ce476c4ae40e780ba031c07389bd01ee27c41618f7906f5039e1bb840701ce03fc355904b0cb63db207fc2b90c9a0f3c89385ff062209da073c0ff06b20d6c1bb840701ce0b5c17040ff80d202c41bb840709f20c8c3a840e784b21532063c0c7042601a2063c0ff004a061408280e7021e185c06340e782d20d0407340c7804a05c40634185a35e03fa0b8c1c9147d043e0828a3c81ff043c01286e301fe268407b89a30042004432e881b1f8a26420b4c025046a05a48d7888882d30b0c0878888829f0f74424413f90360082087d2cf004904160128625004a4a2c47e8d7f10022b5a07fc61f004903f6312802481ef189c01240c985021af41a9836c804b008407c80c915d62bb40128ac9048e03da07cc011117503de02e89f3019203fc57540e388820082064c62315da009456480ad8042145430c81ae804b004401285b715d9026e1878020804b009457585d100d2195442b80c90be2094c11c809b14d6463c0718a431f4202b2071c35307060f3c1e882bd0372038a04dc02515d619542e880c90be208e404d40c9804a2bac2298adb087200f67688020804b215c034803d020a196466c914d0472144433980f905663c64091802506ca27ca01ec03d14d6043c01e8a6b00d247fc02e80f713e5026e02e8f3b13e500f603480c9007a026c05889a508724524056c05d13e5026e01e80ad011a01a442b881d01360af482b409b811a1b4c034803d015a207407e8777134a1784337885701f245cc54982090136038c35586290cd618fa07ec21500d102b62888ea30ce645f432d80070e3500f604686d300d233644d280fd057e0af4056865b0cba144c38d800b000e00f42888e99152608248c78f1a807b0234369885700d2138c773803d0706290c02e906913e502b604686d310ae01a433991730a222a4c2718ee709b602b425484a507e213da07ec08d0da6215c03483af01f2)) (q (ReplayFast.packedGroup 6 0x1d42030c0a50bf60ae41e7835906b64a3477e850707a61934069808b00c2070c05a80af05ad02d605a801d1079018615c83cf06b64a3477e850707a6193403092e91d620c3c9ab408b85720f3c1ad83d31dfa032c05092e905864612044c18106be188c02a808901161a9c0c54305861e136a179c1f525d10b6e02e89b90f86272a135cd431c9a05f47648c0484ab07f44e54217842e2e541948c9e842f01041b58b98827704ec6c28329179904ee020813a83cb38d460280ef1c7d071e02e8216826b048c1af886b03a226b433f802b24f24c0429786a90a760a1c22c8649026a09ac538413d93562b5404c81d106be21ac65a83651f422b9c091867f149a49e498083a50a7614e421c87d118e604f41278048837f359402440b793fe258c05b8f4d139506d603e86490171068e498812d14d1062e2e881b72342095209dc36b179d02e60c5813b0172068c0da8a1d00ba272c8d5804c836b06d409d81c700fa04cc0dec61905e106d6311807c827706fc1a991c5035206fc05c81a3219e16940df40b980fa06d411c80b9014a07942e885f108b20e4c0df81bd232e04ec13541bd80fa06d411c80b903ca17442f88459072606fc0de826a836b01740c582db00fa07942298815069e463c2f890d3021e0a6c0da42db80fa188c09982db02460d944e589ff219a3a4c1eb909f05990b6e82481bf00fa02940f2925305b6465c0de85d104d50b6e22c85c10abd085e8e989fe818f0254189407d80fa085c06381a92385085e02e821700fa04cc024833f06a63cbc84282cd93720f844e542bfa2e606c432e871a8017002c82b42b181c604f2135c033057e4ebc3218507107904e617889fe818f471403ec1c1037e031c6c783d107aa0c2431a807d03f2415a063c1c106d2031c0df80f9014a1ab41a6835b004a0c4c13581f9012a18d401983d30df2085c109905715a204e2147c1f90b8909fe02e89ca8267029410b898101f226ac0998f2f22f20f5c1f0865d12ea032438d4133814a01744b187fb037e192c4cb864904fe01244cf8445185a084c099427f83820a1c3b781c1018e0da4989919684c301744b141a3814a267c02e89eb03462b9c0c5834b06320984024823f1f4228ec1a988eb014a43344cf426185e602944cf81a315ce19740c591730695086e32d865d09320b820dfc1c1037e07960c5801e837f04140df81e50d5a0f441ea830920ad07962dd8024837f07e417e807c818f031c16183128157023c61d40a5814a0f5c0558f2f03810296823834d00aa0cfc055821703723f8c326801f014a1dda055c0ab05720f4a055c3d71e5e02aa09cc37f23d902ae10b801f027202ac0f28213043606fc11b90c10eed02ae10b801f0156086c0df8025018e0b6a10dc217246d04e61a6871902720f5416d82b1018e0c4c13090568303017402a40d190520c12061c3971c8d01f60e0831680d3044497440118436004201dc1151dc50046375808d042e00440c0805d007603440c08069042e01f4061911104fd01f60c0805d1246030c03e893113160e6203ec0c31d9501a6068818100fa017402a80c306ca4dc4166401180d20042107c61d070d004619392a1041e01740c080490022030c10b85b5066e37cc0d4828f03aa2524876893e841f0604107839f00ba030c7be82cd13720fa44df40118c96083c1cf805d0021083e03e86eb2542106a03ec05d0302030c195820f00fa085c19bc92305d2076a03ec18106560cdc061911101863b2c1b28619009201f4741930312f5083e1078413066e01740c0839b00161e0a166c2cd06c50e6e0618811230e3b2c4114399a22224ba19bc327066d0e3e6058e3b01de391219bc181066d028e05184008303085c0c0421d974603bc6744181830215c410e861f077201740618155071e339c1c885bf02a10e461b8835d19d20fd45d1438f843a01740aa83b90186187c0c0857123ce33a41c7815106da3ea45d1438f8b7e0602061c0c3042e017410d90a90c4e085c02e80c3043642a430f83b90dd611d437787c9042e0174061821b2152187c35f40c593fe02cc4f040c38436085c1c7861d043a0e3c3118049002a15ac06280c313c2049c49f438f818a085c10d821d0cfe1bac1c880551246258c05b810513c21924059838f00910e4610e821b042e1bac1c882ab020a192415343979c9e161c6bd4381870213048f44381827a27844b190a312450af6143855a853301744e3425380ba0af40cfc9e1235e265a07bc9e10c46038c02440b78c96062a01dc05513c20ba414c8c49007602dc07180490c4627fc0598ca70b4a03dc26140b783fa272c37585c50436005402a82e913c2258c49180b70b4a416407bc28704a502de4f08ca71922326c059819f1f5227fc0018b9d0c4605e496c838118c900ee0fe89cb0532086c00a805518920ba44f08963124614442df820f1e4e156401d80f7050e169405b8ca8853327ac0fe89cb1246212c14c438f81c6428a180c287048d07f602a81fd05d2248c0eb840b03520f5c1ee83e1060226fa0fec38913fe103418a81fd01a90e2602a8c2b12c50e1e426871a80431254010437b88d200821b9c46b00410dc6240802086db1224010436b891600821aec48f004101ce039802086ab1244010433188760082197c57900410cb624180208653124c01043258aee0082191c46f0041) (ReplayFast.packedGroup 6 0x174003807d137e004418840678152002a003c0af002201fc0288007016a017402a80cd247e29c43ed8a0d00ce1b74667865b0e36034e326826680cf012418d812500160f5c1f183e500ce0a040698015024e0d8c1b2930703aa0cfc12187e303520e546f58237050e07e47ae8f5f126e0c4a069c2810be60e94006822906e60baa066c01100a205b449840b580220144005893514b2402c1438181014b002c1a183630246049c173407f800e012400880b500fe029405f80c980ba46bc4e540bf80ba012405f91af124502fe02480b9002a02fc11f8c2b027902fe1ee801107ae0b344df9137027102e6615825f13fd0296008807f016a0f5c0248981013a26ac48983e307ca0f844ba805d12c60324033c0670e3611cc23880a480ff02d40038011009201fc4c083e307ca01740088997130219bc4b182b101c610344cb80670172131c1c084ef183502e603384e9059101fe05a80070092002c05c893f00ba248c11f807f06c245246f585a5068e0d1425e91b10e6a119205cc0b9000e012402e819e8173012407180b500920264033801121464164274842303ae076c0f5810b0172090411d823f002602fc206827e817f0bbc07888388173428c16882d30bce03c42e68bae816b001c05a80110092002c205893515063cbc04c86df0b46038c1808499098902d6008840b1301028600580b51e5e028205ac01100164334797828723a609fa050c287038d001e003800b00673cbc0f086de800f02bc050837109d2001c033864b009200442f185cb006626044d5891307c60f9405a40338092213438d85e9002246bc019805d059a272c6a78266814302bc05040a7802201744e583dd137d02860038049014226ac8d7826281430124003801101420cc403380a71302244c1f183e506e602d60528260814f0044024917d0ce646bc38d865b0db2192c13382da814301242f185e900661a4c32586730db200ec24c8589061d001e05380a1014e196402e8055015e18a405a8553000d02d600881ed126902be30e80ad86461c6a053c0a70016004402e805507ba24d4054cecb2016048c093828705cd029e008805100ba0154033804914b224c41f1832306e60dec1f2871b014a143c53840a5a35a08f4121831b024a0cca050c01100a200442058a588117301c71b80ef1c8101fe14391d0809b0c3c180404393562b5404c8954807b10e41c3400b8022002a01dc65b0cba0b82019c05d23c1002e01e800b00662b9c1318cf5007500ce0218033130202940058935069640e485d8cb508721fc40244033814a0d7c005804310fe00f4765803314b1010e00580a5009a010c028807e8087002c02680a5008632d4050404d8086002c052835f047201340458049047e1ea401d408b8016029411c804d06be103c21c81bd01c90136052800b00a2193405380a5008604b46168439081e022a021c043007a0132052c27f00ba0e22050cc2b122501360198c2b133d010e534923f0695002e0058043026602840268a69014a1c6c05980bd022a016a052c2ad022a151a026d23f0099002e02680430266002c91f8a62809b010c099834b14b201744e5878f0099010e0da804300162a0c050827f012f296479d823f015a0122021c1b50142002c18c840907ba0abc531400b8142002c02e8043012e272c7a68962812f002c04b80a51e7608e420784391d9601142f08343008602840548f4d24b23b3a054c98102b63e741e140a58016010c3258049014a08fc4cf8981029a035c2f140a59e76002a04bc043001602841a58f4d133d010e02e800b00860152005c05d0142002c052897b014a29644df82f10c96025a005c0a110120124005871b0cba426411c87c10e5d002e0528823019a002a052c64b0171028601e8a9b036a29c40a2840a812f06c41564007861e4464003403d8142017401e89eb012e267c028814f14d1025e01e805d13d6188c0248097229100f604b803c814301744e5834b012e096c00a80a114b201744e5834b1bee084c49a40a180ba272c04b80510c4626048a48048812f028404b834a8143025c050805d133e0aa44f540a180a2025c91f8a68812f188c045c0d70091022618787f50ba2190c18585f1060a138486b80b9049101fe79d81a306c901861b6835d1a0a3fdc67f405b8646008200bc23506ba08aa002c5ef002e187c002401780b6017436986590afe3bd2002c28903ce016c0a183a90bde0a240f3800500b6017435d8837041218ac9d7934114ad001602e80170512079c12590c7000a144c0d584de80b301645ff836d1c6101661b8835d1801014e10e8ce680a306e4019c0330ea21ddc14a80330ea20ae402991350eee0d4c32680d300a204041c6828525250146019877700a60d4c83180a5022e0964028403380a60ae439f864d014a025c03080331dc2016405780a104e24d5c18a81d880b30294029803306a6418c15c91350e7e1934069808900a2047c0c280bf0d46059c0548383094a1904280813124f2072a028c35320c60ae489a8f970c9a034c3e782c7017e01640c2403386a6418c15c91350c9a034c08885dd00a200cc3e7807f017e1af40db406180a60d4c83183a50261014e045806123de029404482b90c9a034c02480b5092e4d5c11c8053075e461421b8152816b022c03085ff07ae0ae416a86ab22323cca045c06103e6))) (q (q (ReplayFast.packedGroup 6 0x2a608c80a280c715ec0034057800e01740538e3500ae0094312861f211e15ec051864b09b5015e091805d004a041c05380e722420a741508c8d0526368c70282110019009602e817700c6009431b826b00ae3eac0f280a787e6316c00386c30bd6064a02bc007004a018c31b826b02ee15ec2da8057014b030c18b4025800e07dc0318c0502ee38040c1816f1f3e33b408d817f1c9a15ec00386bb06ae03fc03185b5004a030c7d581e50bd6148a050cf6501964a0a031c06306ee05dc99f912105260a846d18c8d001a09d47024063800e03ec0bb8f9f267e4a0c890808502c6350c6d18ced003a00d471a806302f6042472685b51c9e07c4050822f1c7d028620f84f505260a840068e051e52088c1768332813b0db46db404981be033c07084ff009102668f392f6812f186c0034095802234b439540918eba001a044c00701121894313861f012228e451b80fd1469024600887db06950226003805d0c4e1b8c312861f011227a456f8ae322da03044ce81191589022600383a700ba4a2c0aa86270c3e0fb431280910112279407e89e6812323d407e88f6811300440938c511a5a16fc336847d19da0ce4150805080fb00441a587db146e03045154079874e001a033d1e70ada339c1ae8cec80ab035c426405197460db4674404d8c4a001a024cf1b0601011e974822a808711ec073403d83820f4201dd1e70ada388c1ae8e28806700cc01d8c0f06aa398a01dc32d01de3052019ce5d181a0dac72c402b97fe38e469e8c87087a38ea010cbfd1c560dac1aa8e2523ce388a00ac61f000d002e967800780ba002c00a8021039e00ac00385d10d060adc2e080d08043001c30c8011000e188c00a8051121e1c6c32e803300421b72019c0150cba011c0088051027e298a010c01500aa00441ee802080574d2c003401580ba004400a802b150600cc54d80070016114c32a803b011100ae0038623002a00444c0802b126a2a6c4e58011036a025a015c0111536272c41781d1000e002c01580b3214610e401e853b049e103a01ec0070016157409187f106c90056003800b007a0a1c0238049009a188c0158043018a019c05989ab12aa04d405c923f222200545388a4d04ee04da033c04d008e001c311800b007a0a1c02180c5132e2b5449f80a50fb6298c518830d05e1010e02380070c46002c01e828700fa010c4cb89e115aa02943ed8a630cee4334518830d0db225da021c07d008e001c311800b007a0a1c02680670086026403c82e880fb001c311804d12263a644aa4067800e188c005803d050e019c4b189ab00f302943ed897b12ea0c340d74067800e188c005803d050e131c21c855901720b12026c007008e06d43118067009a01e2033c97b14c60abc538404d807a318400581a9046e168c91340498122031a023c03d000e002c229828720d64c249ae857d102616cc0238236807b169429a858922f212640b580068067188c003c00b007a3cfc033807d014e0124008809d0066001c1ee804c80fb00f430e803d00ba01f401980f7070e012203ec00b00fa001c2d080ae80fb00f4005806700ba01244df81b91e5e25ec14391d280cf017403e800703fa0a9c0088051006600f4024899701c6083a01ec00b002200f4028807d00ba02842be809512c61e7c03340a18066012400580951356265c4b1891300ce02cc071812304a6131c15e869303a6470204ac033000e012405f80a080cf00cc024899701c6207a01ec05d007a001c04a923f00cd0256003803300f3258c0628e9913fd019e019804912f6013653180e3229100f60038033009248fc5318a7101c602cc33984c10c9a086a003c011007a014452c805d1396001c010c0671269001e008803d0426005402480331506001c071832503722a6c0598020807b012400880c9130100ce0268011007a00cc0288659012a00ee29a85a50b12126401d9178809b002c03c804c812b0044487407f840e40c203cc033001616ec3c2403d80663cfc005403380ba01e40088255054e002c019857d0ff60b8c016801b001600444c087db12ea48fc4bd803d0d520a1c8bc865b02ad00f600580490ab2064401e4033812a00444c0801500fe01e448982ab247e25ec88989750016001c024832501521c6c2e484b700660d941f181db22e21db420640a986a6002c2eb86bd04fa0a040ae4095854e01fe008825500f301f403c807f00ba26fc07c80b680f301e404a8f55062a0f74054911901a902a603c809500fe06fc1ee89ab0dba192c01d8f2f061d025603f807d12f6025403e8079009229c432582be812b1b9c3289049001501fe024807f0872002c14582b71fa60b9203fc213002a0c9432c80b10dc2001c8a6903f061e05a40c7919080f301f4005801114b201e41098015069202d450e407980fa004452c8343009242144c0400780f2001c03e809500fe02b204ac011242a1b7a03fc07901521b6c32d80d280f302a4003800b0b4601e403f85a5060208dc04a81bb1e7608e417e92d1060e3f2415980aa80f301e406680ac80f3001c03e8011242a0ff403c8213000d01e60088233024201e2066c00700fa02a40668a630c9a18741338a710cb604fa066c0070152002c05ac717051502a6024807f235e02a2057c6df0b46169411b40a98022001c03e807f001602744bd86df0b46169494d823680ff) (ReplayFast.packedGroup 6 0x4c0228329002a0264002837702ba0e1469f8c0105264b4a014ce4300523912022c005004a01242dc80150132169472140298db23892009c01501323902004c1e90b0e361a002c005009a005407c805d001216e47c88213041a11f40098031007a0dac02281a70052009c0c79377008e0c02022c03d009a004c01881850d4603e42dc8015053a0a84149800d008a134c26a81ab0ac232447048e5726c2369a022c32d1a7a158c71c403d809a004c01885b9172500c61068213023e050c013802918020d547184029865a0dac5ff4013841a084c2dc804d1ca639048bf811f0286009c0454009800a05dc00a8025006206240ca82a1053a0a4c0098e0719de03c423e8d45004a005407c80091c823f6c76384e91c5620ec5f68df880270054012803105260034032829d000a06540c48081007a013403d8041022208340c2847d0d4a38c469f8ce91b4205140138109008a088c014866708b6490c20e84b71c7a004c2e284e70eea40c424d403d82620012018c031180e0d741b68e371d4a3902018c07b065201045ff8ea5180100a6018847f005100160028115002a11f4026805d022205ac0588f9f0d4e03ec06382150b8a40c401c803d010a31a40b180f30c2604da07dc1111585031e00a847d000a04540b58029027e0a0c026805d018e360c08080fb054a089c10c92e4800b045400a804d00ba056409f8111029a05ac561815b2062001408080fb057a002c14184350549056608a804d022205340488ac3042a40c435282bd0ab201bc1898171228d045607c81c31f21040e08a808881eb3eac7fe824681cb0884746402f82d601740b6847b005e0564126402980520392079c0f501e60ca40208c0e81eb304c730836b1cd103ce60a836d1cc50396113829d009a0a4c1da80d10109037608882f3051d02160d480851cc639a41b88e5c810b0214730832d1cb5021603d80411cb100b608892f4805301349b64005820603ec01880cf08ee089c00d8015009a117c07c810101ea0f6401486d3022e03cc01682790cfa0014152402d81f604040168e950bb500b6016801b275d00a60188029019e11dc07d8103044e006c02683b108bd00a608180fb019e00c4026936d08ee089a011c04d26da00c400d81bf01ca03bc0da802301a206a43868032804700c40df80e5036a01349b680290036008c10a9057042602140de8226804706fc07786a70222037407082bb004600e407c81c31e2d06fe08880b105360a441da8031002a06fc0dac1111f9606d20dfc111016201e406882a3002a01349b681be8387044404641bf835200ca0dec4fd002a037c06780e1006200a400d936d0222084c0908085019200cc27b81a88377023c02e81ff022200540c58ac307b21434818806f062506e66dd836b1b6906de70d836b1c2906d67ff85c4836330bc3468ca4835f04cc06b813c825f1424003c47f1d4a14e42ac4005800a001a008c011025d06b610080068353004416e41a380220a620cfc01104ad064e008902c83232754003418f8c5e001a0c5cfed000d061649d800683030eac003417f8ffa001a0b7c011116505b6008835082d70fb40034169802209920b3c0111a8d057600885fe82b700441ba4157802207320a9c01110e105460088d2c829f0044759406f802201ba0a6cff9000d05167df800682873e9c003413f8022314209ec01112cd04e60088964826f00440d641358022256a099c011140904c69458006803f004400f412d802247ba093c01110c1049684480068243389c003411f80223afa08dc581000d045e364800682231b8c003410b8d8a001a07bc6c3000d03ce360800681df1aec00340e58d72001a071c011069503560088a8081a7004453f40d180220ff2066c011152903260088402818f004410f40c580222332061c01111ad030600889c6817f00444e440b98022271205bc01111a902d60088a1a81671b3400340b18d9e001a057c01112fd029601282a3000e00943668007002202bc6718bab01da00941d383bb1a1a3e7c65b817d0522187c66880a5165617fc67b40af853e0092056c0111a1d0296003815106aa0dac67e8ea51a05023e1dd800681130224492404f800e004401286cd02a2013c73491c91ac1020e7348e1b1bd234346178f8f1ac1015e0bf8bc0809f001c01286cd185d00fe70d8dbb1bd230bc6b093cb02f2091468681e3194900e600883fd0bfe16ba012c007007216040124039800e187c726803f009e00e4602404f802200fc149800d053a368c027837708fa11ec06f85ff005e05d4527404f800e00fc31380570106394417d8d0108fa037c1508e05009e091464640838a1619b2027c08f004a020c847847b1fae144c027864505b203ca02bc0e108f900fe71f8e4d06d6301401281890aca350a012c007004a393400a803f1c7e0dac1968c051c6a44840b182a1191a189c149829d07b238140068da300ea394201fc015007e0fd4602403f802a0094726803986aa479c71a40258022017402b8ced00c60094696801508fa036c71f4025800e1894003802500c600e471a80a30c3e0294073829d007d02968478ffd014a137201fcda303a2448414982a1191a003470282ed048a3e043ed8d008073018c02b8ced1f52301401c80071f5230140e880250d8e189422d84b7015600fc64640ab89b20412052c1df0149)) (q (ReplayFast.packedGroup 6 0x7bc18f4037842e09b2018c03100822f541658bf280632fe41658bda805f00bc116803117ee2fa45ec8c3300ea2e62018c22d036e06e41b582cb194900be0e8802b005e00fc0d8402f842e0c94346402b985e45ec612402782fa1a32012c003228e06ea00ecbc906d635c200dc83f0e9a1d2c69b4017811e000a008c0790005003e08c896e801b2f542b0856517ba009c5d94005800602cc113400381f200440bf80050236017400a804d0006002c0e1845b001e003473c847b0036007406b8e31002e06644ca4017800a0044026817f08b600542b8805d002e3a0c02c805b13b9007600d8011002a00140bf805d0236003c0068e7908f601340e1845b00162b2c0698acd132619741918319002e0e3c0b48e028037001400780030ae202f42a7400f80060044002804d02fe070c02e811b001e33ec002400f8146035c05e89da801b0014008804d02fe070c22d8003002a046c67380d7017a21b41c88acd0cba00941378cf280070044026801502fe017400189e513d203f41284003801600440bf80e3002a001408d800311ee23e40e48886800700440bf804d002a00ac001899b133203f44ce40038022013400a817f002e003c001800d00ce0144029932700490036008817f000a046c02e819c8007005c007801b0022013400a817f000a000c14680ad02ce05a4006847d005e00740c38f05071500be6628cf319d208fc2fa8adc80370044002811b01de19f4026801500ba1c04960806700a5000e00b8015054a051c118801d0036000a00ec011000a03bc1a981c50236017405385bf01cd005e002811b22420a8414e8293028e003400b80a1003900ae008817f009a0054002811b005e00c414e83f50056080c56f836f133900c60158030801f00c4008817f01c6013400a831917de0a5c14680ad02d22f4c23e800f047e2b72018c011009a00540bf805d04062b7c4ce8c01047e11ec01b8bd2805f004400a817f01c60134002857102f200ac1018ae315be17dc2b7840a80570054008817f01c6001408d80ef185648fc4cd897905fe333a00ec01106ee337400182751989006e66282cb19b9005e00880ef2526217c1c5827d034900460028011031a3e7c008c0150022001408d801707ea11f40ae803b17f9005e002811b00c6017400b801d0022036c00b80050236006c712401d8022017400280630236005c0aa8ce5003704b40c9401180ba00140318017023605540088caf00362e8c033805d000a046c031801700220554657801b00a216fc012401ba242000c14e82a10526331466e82250019004602f83e102a6004409480e2802f0444002804d002e018c00cc08d08b5005e00c8015000a018c08d805d0b7e005c73c8042802f005c00285bf002a0064031811b009a006c00e8fab08fa13740ae8bc50146388a00ec0050b7e0064073401b800a08542df80150032039c23d801d0301005e00285bf004a16d400c801b03be039c7d58017062d006e00285bf004a16d400c801501ce128423d80bb085e003407a82f900620d740338d3d02f200aa00cc005023600541fa9121066a018c088805d005e011c01e81250b7e3ae499f8215004a006c00c801d0df201140e0815d15ee324c08e832105be051c07b80ff011a18c4645895912d6263c8d58884808f3ea4002402f800a3ea4002811b002a0fd489081d10b7e16d410a8025005e0dc469f8c891c8607bc0758b7d09d60a4c3828087001900be038802e807b0a8400285bf007900be002811b1a7a38e42b3802e807b3b24088808d0079011671183711c4900f6002811b008a4cfc01e404581a20014031811b026e388c02680a2807b001475c85b50036002c01280d1000a046c890806300ba00f47118c8519ca367c25f89590256263a01ec0d1000a046c8908063026604d40ab8147017a0b04185924e8063169460440298b9245f44268511087245c42338226804f08140a1402380aa28e2010c0e32272156a009c15d00fd00160b5800502ba004c06f80cf01c2013400a80f900ba0444010815102e6008c1418027005238dc634845b02c604640a7918c805300140888013019e013401480250b8a01041948509005f38c40b18c00805316e4280851f08b6493a013c00502ba009c196807b004a16e428084fd0051009e00280e1002a004c010815100460a0c00680df02e6044405886a702ba01342728e2b1a8a20ec0d782f903de0f4403281df19de323c4778c0705420a7418e4021800a0574009804d00ba084c0108027034e011414e8293001a00bc7158cef1a8a369441d816101120cc413d402f800a0cb403d802509fa00f2013c2130026001406f804d002a06240ba802f004e00c404540458042084c002815d0026069c149800d008a38dc69e8e2306f2040a022c111000a004c026845b0cce147c13485c480430174026801300423b2408880b10d4e1a94002815d01be0054109802f044e00cc2dc84fb0352091c034806e8043148c634821326ed004e0b58013000a00540ae80470042067c04891f7000a01140ae80df009a02443538065004e050403780dd25d20122037c00501be049a032c0cf00de0f42023cec9008b156c35280908027011c0098045065201ec00a8099000a13940678e311802058c76482a1052605dc0c48ce90ab6380c006885f1a7e042407882ed02ba0c0c0f78e24808f) (q (ReplayFast.packedGroup 6 0x4440268003000e00240669069023202ba003c0010006001c00280f9009a002c4008ade8017000400280f90b920024071911d01a900260108f6c800f001407c8006800b0024002800a801300040028111009a004400b800301b223d411f884d0152221a002c00d00120004071804d002217cc03e8004801300248dc8002801b00740228029000600840268111001a45cc0088f6d001d0036000880101c5002607c800300120cbc0038009065e002e0268011002e01540b78cce800f004400b8007116d002600080f902220134008800915be28e483481cf1339002600080e3008a00740268011005200167bc8a348007005400280010006005c02680f9020e0cbc4f289e9109a01ec8be40058002000c1288017065e041a001c0f9002a01340088009000626cc02c8f7913e9000e00a8011001a002c0018004801b0004088808d04b9002e0008043004a00bc022804d0012044400e80191c26307c6ef8db106320bb41118b8d0e763c3442682728013044400480bf003a0054060917d202644ba004c04d0172002404b81a28013008404d40078fb6030a002c9fb00421b72001c06b07c202fa000c001003e000a000c007003a010c01280030002156400283b50295001600e80010ab20a1c02280150132001400380090246005c00880f9009a01740058f130326054404a8f910066003408381ad1d0605ba006c01d0ab20a1c00b801d00224e6c0218025005e008a000c01d002a026400080068013007406580cf005a40c414380010ab1001e00e82bd000e032c06790310059001e001800d022241240e8801d0ab614e429d86ad0abe0af400a8099002e00449cd8043004a00bc07c804d008a00e4009814d0416134c2968367024e117c272815d03be00d4003801b00120bbc0768077067a1bf42d381ef0e0e009c02587471a4500265f887370012012c2b18b8880134c1400d8009059603a45d387470e0a0f9417b401380ba005c083800303a200742ad85390d5a0af42af8015013200449cd8043004a00bc07c804d008a044400983d1079e077c49980510b7200dc029816f011a117c01a803b006200aa01dc065047e1a32018d305007e00c45f884bb216603141ef88ac8073000c0068111209200742ad86ad057a005c008939b008a005404c930500860094017820b024e077c01e85c5007224cc818850d0d1600dc023804f00ae0124018803b17e22e84020867117f62f5202bc32906da0182027c01d1a1600fa023c0a5010605ec02b403d803a157c15e801700224e6c0218025005e03e426985b90a5a0574011c01d064a1694013400d803a156c3568017000600340c983d0801b00742ad853b05e60af2004c00d17b5000e0088023002a011c0318099033e04e41c28009000600f40008137004a010c026832500ce01cc09e8d5b1ce236dc6f2837902be0cc419d4009808e008c2dc8511002a018c04c819f057a157c2ad811300b600241928017026d008e00a804700c602640cf8139070a04442e28ac300be0af42af9031019e008c00b80d1026e0c94033804f00c31064030405f802a026402280010009016e0fa92608067005404c80010065011e02380d1000d00ce0018032800f018c00a85b9070a180c27e8006808f034403180150222171409780528047011c0b140218046016c00880210cba017a032c1b90652027202fc01d002e03e4021804d005e009403588b7148e0c8c1928db71c2e379411f82b48047004400e80210cba17cc32d81490045016e32d85f30cba0084008805b02920074011c09901f2008c523405b809a017c00880210cba196c03280f9047201ac523805b23f9019632e80210022011406880f9004a02d450583dd00c9017e0218045004a017a033c323064a309a032cc0f0bea2f8202fcbd10bea2f52010c05d00be008432e80f9017d017e010805d002e041c1f08165064a0c8c1be4059809a03e44fb40218fb6016404f801d0a5e008402c865d01ae0194197805e80cb153c095805f802e03e4061405b892e4a3482582b905ea1aac48f40598cba016402680f9019901661a0865d01f2013400b83e11dae240a029c04501e50146049801507b20c2c0fd82cf031501265d88bc702f630da001c19b0005011e0d08002808b0a8c00140438536000a01ec1970005007605980028003000400181170bda0412000c003022e00043d18003003a045c00080ab07410076001800109a6045c082400180063b2402e85550306065c00a92d914aa451c1e581d103ba0c4c00085110b72043c105802f05361a248198f9106ce1394012800300f2032401e801d007e2e2c5f88d13260a006c07482f70e0a1d1c006403f97ea2f5c6088be7172e08945df403d8012009c01e858701c900f66b78d891ae635ac03a8c70804f36fc6b18e1f1cda32a41128dec8013002473e401d86d6007401f8de1193a355c72f803d1b6500761b5801d18da35a468a82cb004d00fe2c38d5d1b72379c6518e65007b04340be837900d900be14f80028003000c012829f000100961488002800303e40018ec9022e15540cb805d0796451c52a829b0216077418981d1227e060c09081b3077e00940a68ac3002640c407984e5005e00dc000836d065206447448db71cfa0bbc70c8bfa800303ac079930517e200c401d813b008207ac00090b3184500ee5e18bf9186e) (ReplayFast.packedGroup 2 0x5d009a00540018005000e00443ed80008007004400b8003000a002448091ab1489002600b8003000a035c004825b116900263ed80068003000451b40078002038c0028003002a005c40080b6800b000402680110006044407c8005000e291c51c85c901ae447480d8a2f023225ca003c00501f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30558 : (runProg 6 (evenMask 217) (s30558,get4 s30558 0) p30558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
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
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h80 h84 h94 h100 h107 h110 h112 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s30558 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4271,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z746 71),(R Z5419 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1603 u127 127),(R Z6841 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u116 Z2645 116),(R Z7688 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u84 Z181 84),Z4770,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z952 84),Z5605,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1819,Z6987,Z1819,Z1819⟩,⟨(R u116 Z2910 116),Z7823,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4889,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1161 71),(R Z5990 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),Z7152,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3357⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),(R Z5245 u60 60),(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨Z1372,Z6674,Z1372,Z1372⟩,⟨(R u112 Z2287 112),Z7366,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4415 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,(R Z5444 u100 100),Z811,Z811⟩,⟨(R u1 Z1666 1),Z6860,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2703 116),Z7729,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z285,Z4794,Z285,Z285⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5657 u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1897 u53 53),Z7018,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z2953 121)⟩,⟨⟨Z436,Z4949,Z436,Z436⟩,⟨(R Z1207 u20 20),Z6082,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2059,Z7210,Z2059,Z2059⟩,Z3415⟩,⟨⟨(R u80 Z589 80),Z5287,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1426,Z6737,Z1426,Z1426⟩,⟨(R Z2347 u125 125),(R Z7524 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3986⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4508 u60 60) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,Z5485,Z883,Z883⟩,⟨Z1724,Z6889,Z1724,Z1724⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7750 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z4816,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1070,(R (R Z5705 u60 60) u100 100),Z1070,Z1070⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7083,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u116 Z3102 116)⟩,⟨⟨Z479,Z5013,Z479,Z479⟩,⟨(R u57 Z1239 57),Z6374,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2131 u107 107),(R Z7251 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3498⟩,⟨⟨Z635,(R Z5340 u100 100),Z635,Z635⟩,⟨Z1461,Z6759,Z1461,Z1461⟩,⟨(R u112 (R u80 Z2499 80) 112),(R Z7568 u28 28),(R u112 (R u80 Z2499 80) 112),(R u112 (R u80 Z2499 80) 112)⟩,Z4056⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4699,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z906 84),Z5532,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1762 u100 100),Z6910,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2848 u53 53),Z7777,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4843 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1124 u94 94),(R Z5777 u60 60),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1975 u110 110),Z7121,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 Z3301 126)⟩,⟨⟨Z499,Z5205,Z499,Z499⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6518,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2194 43),Z7283,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3633⟩,⟨⟨Z683,(R Z5371 u60 60),Z683,Z683⟩,⟨(R u63 Z1560 63),Z6809,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2560,Z7612,Z2560,Z2560⟩,(R Z4116 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4276,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z787 80),Z5426,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6845 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2651,(R Z7694 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4776,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5614,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1825,(R Z6994 u28 28),Z1825,Z1825⟩,⟨(R u116 Z2916 116),Z7829,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4901 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z6006,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),Z7158,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3375⟩,⟨⟨(R u80 Z577 80),(R Z5253 u100 100),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1386,Z6714,Z1386,Z1386⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7394,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4447,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z825 1),(R (R Z5452 u60 60) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1694 65),Z6866,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7736 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨Z289,Z4800,Z289,Z289⟩,⟨Z1044,(R Z5664 u100 100),Z1044,Z1044⟩,⟨(R u117 Z1903 117),Z7031,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2961 121)⟩,⟨⟨Z453,Z4960,Z453,Z453⟩,⟨Z1217,(R Z6130 u28 28),Z1217,Z1217⟩,⟨Z2072,Z7222,Z2072,Z2072⟩,Z3424⟩,⟨⟨Z599,(R Z5305 u60 60),Z599,Z599⟩,⟨Z1430,Z6741,Z1430,Z1430⟩,⟨(R u63 (R u43 Z2418 43) 63),Z7531,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4535,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z888 u20 20),(R Z5497 u60 60),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1735,Z6893,Z1735,Z1735⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7755 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4824 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,(R Z5730 u60 60),Z1082,Z1082⟩,⟨Z1951,Z7087,Z1951,Z1951⟩,(R u116 Z3115 116)⟩,⟨⟨Z483,(R Z5019 u60 60),Z483,Z483⟩,⟨(R u57 Z1248 57),Z6398,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7257,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3506⟩,⟨⟨Z647,Z5349,Z647,Z647⟩,⟨Z1485,Z6768,Z1485,Z1485⟩,⟨(R u57 Z2509 57),(R Z7589 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4064⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4723 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z910,(R Z5549 u60 60),Z910,Z910⟩,⟨(R u43 Z1767 43),Z6920,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u117 Z2863 117),Z7787,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z337 7),Z4849,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1129,Z5823,Z1129,Z1129⟩,⟨(R u7 Z1984 7),(R Z7130 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3305 126)⟩,⟨⟨Z522,(R Z5210 u100 100),Z522,Z522⟩,⟨Z1322,(R Z6550 u28 28),Z1322,Z1322⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),Z7313,(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,Z3642⟩,⟨⟨(R u7 Z716 7),Z5379,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1566 63),Z6813,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7623,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4308 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u80 Z796 80),Z5432,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u80 Z1638 80),Z6850,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2657,Z7705,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4782 u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5629,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1833,(R Z6998 u28 28),Z1833,Z1833⟩,⟨Z2928,Z7845,Z2928,Z2928⟩⟩,⟨⟨(R u65 Z418 65),Z4932,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),Z6026,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,Z7167,Z2030,Z2030⟩,Z3382⟩,⟨⟨Z581,Z5260,Z581,Z581⟩,⟨Z1391,Z6720,Z1391,Z1391⟩,⟨Z2332,Z7504,Z2332,Z2332⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4474 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R Z5462 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),Z6875,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u117 Z2751 117),(R Z7741 u28 28),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z293,Z4805,Z293,Z293⟩,⟨Z1051,(R (R Z5670 u60 60) u100 100),Z1051,Z1051⟩,⟨(R u117 Z1911 117),Z7044,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z462,(R Z4977 u60 60),Z462,Z462⟩,⟨Z1222,(R Z6194 u28 28),Z1222,Z1222⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7238 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3441⟩,⟨⟨Z621,Z5319,Z621,Z621⟩,⟨(R u84 Z1434 84),Z6747,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u112 Z2485 112),Z7542,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4583 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z895,Z5510,Z895,Z895⟩,⟨Z1746,Z6897,Z1746,Z1746⟩,⟨(R u126 Z2812 126),(R Z7762 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4830,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5744,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1960,Z7102,Z1960,Z1960⟩,(R u126 Z3200 126)⟩,⟨⟨Z487,(R Z5045 u60 60),Z487,Z487⟩,⟨(R u121 Z1271 121),Z6422,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,Z7265,Z2164,Z2164⟩,Z3522⟩,⟨⟨Z652,(R Z5355 u100 100),Z652,Z652⟩,⟨(R (R Z1496 u94 94) u125 125),Z6793,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7593 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨Z141,Z4738,Z141,Z141⟩,⟨(R Z938 u20 20),(R Z5584 u60 60),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u43 Z1779 43),Z6928,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2888,Z7799,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z344 7),(R Z4857 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R Z5860 u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R Z7134 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3319⟩,⟨⟨(R Z543 u107 107),Z5217,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1338,Z6586,Z1338,Z1338⟩,⟨Z2242,Z7346,Z2242,Z2242⟩,Z3661⟩,⟨⟨(R u7 Z723 7),Z5394,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1582,Z6830,Z1582,Z1582⟩,⟨Z2611,Z7635,Z2611,Z2611⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4340,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u112 (R u80 Z802 80) 112),Z5438,(R u112 (R u80 Z802 80) 112),(R u112 (R u80 Z802 80) 112)⟩,⟨(R u80 Z1651 80),Z6855,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7715,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z267,Z4788,Z267,Z267⟩,⟨(R u84 Z1010 84),(R Z5645 u60 60),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1871,Z7012,Z1871,Z1871⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨(R u65 Z427 65),(R Z4940 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1197,Z6058,Z1197,Z1197⟩,⟨Z2053,Z7203,Z2053,Z2053⟩,Z3388⟩,⟨⟨(R u80 Z585 80),Z5271,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u84 Z1422 84),Z6726,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7514,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3975⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4495 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,Z5470,Z864,Z864⟩,⟨Z1712,Z6884,Z1712,Z1712⟩,⟨(R u117 Z2758 117),(R Z7745 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z297,(R Z4811 u60 60),Z297,Z297⟩,⟨(R u117 Z1058 117),(R Z5693 u100 100),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1925,Z7049,Z1925,Z1925⟩,(R u121 Z3046 121)⟩,⟨⟨Z472,(R Z4996 u100 100),Z472,Z472⟩,⟨(R u84 Z1226 84),Z6350,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2117 121),Z7245,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3449⟩,⟨⟨Z628,(R Z5325 u60 60),Z628,Z628⟩,⟨(R u84 Z1438 84),Z6755,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u112 (R u80 Z2489 80) 112),Z7549,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,(R Z4041 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4683,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z902 84),(R Z5519 u60 60),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1758,Z6905,Z1758,Z1758⟩,⟨(R u126 Z2818 126),Z7769,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4836 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1112,Z5763,Z1112,Z1112⟩,⟨Z1969,Z7113,Z1969,Z1969⟩,(R u63 Z3231 63)⟩,⟨⟨Z491,Z5197,Z491,Z491⟩,⟨(R u121 Z1279 121),(R Z6494 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2183 u110 110),Z7273,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3547⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5363,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1554,Z6801,Z1554,Z1554⟩,⟨(R u121 Z2547 121),Z7601,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4099⟩⟩,⟨⟨⟨Z163,Z4746,Z163,Z163⟩,⟨(R u84 Z945 84),(R Z5595 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1814 u100 100),Z6967,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7812,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z364 71),Z4865,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),Z5962,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z7141,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3328⟩,⟨⟨Z548,Z5225,Z548,Z548⟩,⟨Z1358,Z6634,Z1358,Z1358⟩,⟨Z2257,(R Z7355 u28 28),Z2257,Z2257⟩,Z3689⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5406 u60 60),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1591,Z6835,Z1591,Z1591⟩,⟨(R (R (R Z2635 u52 52) u59 59) u179 179),(R Z7648 u28 28),(R (R (R Z2635 u52 52) u59 59) u179 179),(R (R (R Z2635 u52 52) u59 59) u179 179)⟩,(R Z4247 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4272,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),Z5420,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1604 u127 127),(R Z6842 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2646 116),(R Z7690 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4772 u100 100),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z969,(R Z5606 u60 60),Z969,Z969⟩,⟨Z1820,Z6988,Z1820,Z1820⟩,⟨(R u116 Z2911 116),Z7824,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4891,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1163 71),Z5994,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z7153,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3359⟩,⟨⟨(R u80 Z573 80),(R Z5247 u100 100),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1373,Z6690,Z1373,Z1373⟩,⟨(R (R Z2292 u100 100) u107 107),Z7367,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4416 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R Z5448 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),Z6863,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7733 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z286,Z4796,Z286,Z286⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5658 u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1899,Z7019,Z1899,Z1899⟩,(R u121 Z2955 121)⟩,⟨⟨Z440,(R Z4950 u60 60),Z440,Z440⟩,⟨(R u84 Z1209 84),Z6086,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u112 Z2064 112),Z7212,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3417⟩,⟨⟨(R u80 Z590 80),Z5289,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1427,(R Z6738 u28 28),Z1427,Z1427⟩,⟨Z2401,(R Z7526 u28 28),Z2401,Z2401⟩,Z3988⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4524,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z884,(R Z5486 u60 60),Z884,Z884⟩,⟨Z1726,Z6890,Z1726,Z1726⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7751 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4820,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,Z5712,Z1076,Z1076⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7084,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u116 Z3105 116)⟩,⟨⟨Z480,Z5015,Z480,Z480⟩,⟨(R u57 Z1242 57),Z6382,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R Z7252 u28 28),Z2136,Z2136⟩,Z3500⟩,⟨⟨Z641,Z5344,Z641,Z641⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6760,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u112 (R u80 Z2500 80) 112),(R Z7578 u28 28),(R u112 (R u80 Z2500 80) 112),(R u112 (R u80 Z2500 80) 112)⟩,Z4058⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4703 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,(R Z5540 u60 60),Z907,Z907⟩,⟨Z1763,Z6912,Z1763,Z1763⟩,⟨(R u117 Z2852 117),Z7778,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4844 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1126 u94 94),Z5780,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1976 u110 110),Z7123,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u126 (R u112 Z3302 112) 126)⟩,⟨⟨(R u43 Z500 43),(R Z5206 u60 60),(R u43 Z500 43),(R u43 Z500 43)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6530,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2196 43),Z7287,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3635⟩,⟨⟨(R u80 Z689 80),Z5374,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u63 Z1562 63),Z6810,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7613,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4303,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u112 (R u80 Z788 80) 112),Z5428,(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z6847 u28 28),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2652,Z7697,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4778,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5615 u60 60),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1827,(R Z6995 u28 28),Z1827,Z1827⟩,⟨Z2920,Z7834,Z2920,Z2920⟩⟩,⟨⟨(R u1 Z392 1),Z4921,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),Z6010,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),Z7159,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3376⟩,⟨⟨(R u80 Z578 80),(R Z5255 u100 100),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1388,Z6715,Z1388,Z1388⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7491 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4462 u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z5454,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),Z6868,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u117 Z2746 117),(R Z7737 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z290,(R Z4801 u100 100),Z290,Z290⟩,⟨(R Z1046 u53 53),(R Z5666 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1905 117),Z7033,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2962 121)⟩,⟨⟨Z456,Z4961,Z456,Z456⟩,⟨(R u84 Z1219 84),Z6142,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u112 Z2076 112),Z7227,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3425⟩,⟨⟨Z609,(R Z5310 u60 60),Z609,Z609⟩,⟨(R u84 Z1431 84),Z6743,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u112 Z2429 112),Z7532,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4548 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),(R Z5501 u60 60),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1738,Z6894,Z1738,Z1738⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7758 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4826 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,Z5738,Z1088,Z1088⟩,⟨Z1954,Z7088,Z1954,Z1954⟩,Z3116⟩,⟨⟨Z484,Z5031,Z484,Z484⟩,⟨(R u121 Z1265 121),Z6406,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2160 u58 58) u170 170),Z7258,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3517⟩,⟨⟨Z649,(R Z5350 u60 60),Z649,Z649⟩,⟨Z1487,(R Z6769 u28 28),Z1487,Z1487⟩,⟨(R u57 Z2515 57),(R Z7590 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4068⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4724 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,(R Z5564 u60 60),Z915,Z915⟩,⟨(R u43 Z1770 43),(R Z6922 u28 28),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u117 Z2864 117),Z7788,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z338 7),Z4853,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1132 7),(R Z5826 u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),(R Z7131 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨Z525,Z5211,Z525,Z525⟩,⟨Z1328,(R Z6554 u28 28),Z1328,Z1328⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),Z7316,(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,Z3645⟩,⟨⟨(R u7 Z719 7),(R Z5380 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1571 63),Z6814,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u116 Z2589 116),Z7624,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4316,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u112 (R u80 Z797 80) 112),Z5433,(R u112 (R u80 Z797 80) 112),(R u112 (R u80 Z797 80) 112)⟩,⟨(R u80 Z1640 80),Z6851,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2659,Z7708,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4784,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5630 u60 60),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1836,Z7001,Z1836,Z1836⟩,(R u57 Z2945 57)⟩,⟨⟨(R u65 Z421 65),(R Z4935 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1177,Z6030,Z1177,Z1177⟩,⟨Z2036,Z7179,Z2036,Z2036⟩,Z3384⟩,⟨⟨Z582,Z5262,Z582,Z582⟩,⟨Z1392,(R Z6721 u28 28),Z1392,Z1392⟩,⟨Z2334,Z7505,Z2334,Z2334⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4490 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),Z5465,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),Z6877,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2752 117),(R Z7742 u28 28),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z294,Z4807,Z294,Z294⟩,⟨(R u117 Z1053 117),(R Z5681 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1914 117),Z7046,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z464,Z4981,Z464,Z464⟩,⟨Z1223,Z6206,Z1223,Z1223⟩,⟨(R u57 Z2089 57),Z7241,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3443⟩,⟨⟨Z623,Z5321,Z623,Z623⟩,⟨(R u84 Z1435 84),Z6750,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u112 Z2486 112),Z7546,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4584 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,Z5511,Z897,Z897⟩,⟨Z1755,Z6898,Z1755,Z1755⟩,⟨(R u126 Z2813 126),(R Z7763 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4832,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5745 u60 60),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1962,Z7107,Z1962,Z1962⟩,(R u126 Z3201 126)⟩,⟨⟨Z488,(R Z5049 u60 60),Z488,Z488⟩,⟨(R u121 Z1274 121),Z6430,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2166,Z7267,Z2166,Z2166⟩,Z3524⟩,⟨⟨Z657,(R Z5357 u100 100),Z657,Z657⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6796 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),(R Z7594 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4082⟩⟩,⟨⟨⟨Z156,(R Z4739 u100 100),Z156,Z156⟩,⟨(R Z940 u20 20),(R Z5587 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u43 Z1782 43),(R Z6949 u28 28),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7800,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z361 71),Z4860,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R Z5866 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R Z7136 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3321⟩,⟨⟨(R Z544 u107 107),Z5219,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1339 u94 94),Z6602,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u43 Z2244 43),Z7349,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3663⟩,⟨⟨(R u7 Z725 7),(R Z5395 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1584,Z6832,Z1584,Z1584⟩,⟨Z2613,Z7636,Z2613,Z2613⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4364 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u112 (R u80 Z803 80) 112),Z5440,(R u112 (R u80 Z803 80) 112),(R u112 (R u80 Z803 80) 112)⟩,⟨(R Z1654 u94 94),Z6856,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2697 116),Z7723,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z268,Z4789,Z268,Z268⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5650 u60 60),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1893,Z7013,Z1893,Z1893⟩,(R u121 Z2949 121)⟩,⟨⟨(R u65 Z428 65),Z4944,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1202,(R Z6062 u28 28),Z1202,Z1202⟩,⟨(R Z2054 u48 48),Z7204,(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3390⟩,⟨⟨Z586,Z5272,Z586,Z586⟩,⟨Z1423,Z6727,Z1423,Z1423⟩,⟨(R (R Z2344 u110 110) u125 125),Z7515,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4502 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z871,(R Z5471 u60 60),Z871,Z871⟩,⟨Z1715,Z6885,Z1715,Z1715⟩,⟨(R u117 Z2761 117),(R Z7747 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z298,Z4813,Z298,Z298⟩,⟨Z1060,(R Z5695 u100 100),Z1060,Z1060⟩,⟨Z1928,Z7054,Z1928,Z1928⟩,(R u121 Z3048 121)⟩,⟨⟨Z473,(R Z4999 u100 100),Z473,Z473⟩,⟨Z1228,Z6358,Z1228,Z1228⟩,⟨(R u121 Z2119 121),(R Z7248 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3488⟩,⟨⟨Z629,(R Z5328 u100 100),Z629,Z629⟩,⟨(R u84 Z1440 84),Z6756,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u112 (R u80 Z2490 80) 112),Z7557,(R u112 (R u80 Z2490 80) 112),(R u112 (R u80 Z2490 80) 112)⟩,(R Z4042 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4687 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z903 84),(R Z5521 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1759 u100 100),Z6906,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2825,Z7771,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),(R Z4838 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1118,(R Z5766 u60 60),Z1118,Z1118⟩,⟨(R Z1971 u110 110),Z7117,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z492,Z5198,Z492,Z492⟩,⟨(R u121 Z1280 121),Z6502,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2185 u110 110),Z7274,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3550⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),Z5367,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1555,Z6802,Z1555,Z1555⟩,⟨(R u121 Z2548 121),Z7605,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4100⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4748,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z947 84),(R (R Z5596 u60 60) u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6972 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u116 Z2905 116),Z7818,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4866 u60 60),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u7 Z1148 7),Z5974,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),Z7145,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3351⟩,⟨⟨Z550,(R Z5233 u60 60),Z550,Z550⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z6638,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R u112 Z2280 112),(R Z7357 u28 28),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3690⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5409,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1600,Z6838,Z1600,Z1600⟩,⟨(R u116 Z2640 116),(R Z7649 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z4248 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4274,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),Z5421,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1605 u127 127),(R Z6843 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u116 Z2647 116),(R Z7692 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R Z189 u100 100),Z4773,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z997 84),Z5611,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1822,(R Z6992 u28 28),Z1822,Z1822⟩,⟨Z2913,Z7826,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z370 71),(R Z4892 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),Z5998,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),Z7154,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3372⟩,⟨⟨Z574,(R Z5248 u100 100),Z574,Z574⟩,⟨Z1375,Z6698,Z1375,Z1375⟩,⟨Z2295,Z7378,Z2295,Z2295⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4422 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R Z5449 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),Z6864,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7734 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z287,(R Z4797 u60 60),Z287,Z287⟩,⟨(R u84 Z1017 84),(R Z5660 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u117 Z1900 117),Z7027,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2956 121)⟩,⟨⟨Z446,Z4956,Z446,Z446⟩,⟨Z1212,Z6114,Z1212,Z1212⟩,⟨(R u112 Z2070 112),(R Z7217 u28 28),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3420⟩,⟨⟨(R u80 Z591 80),(R Z5290 u60 60),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u84 Z1428 84),Z6739,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z7527 u28 28),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,Z3996⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4531,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z885 u20 20),Z5494,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1729,(R Z6891 u28 28),Z1729,Z1729⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7753 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4821,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,Z5714,Z1077,Z1077⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7085 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u116 Z3106 116)⟩,⟨⟨Z481,Z5016,Z481,Z481⟩,⟨(R u57 Z1244 57),Z6386,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2151,(R Z7253 u28 28),Z2151,Z2151⟩,Z3501⟩,⟨⟨Z644,Z5346,Z644,Z644⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6761,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u112 (R Z2501 u110 110) 112),Z7581,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,Z4059⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4704 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z908,Z5543,Z908,Z908⟩,⟨(R Z1764 u100 100),Z6914,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u117 Z2854 117),Z7779,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z334,(R Z4846 u100 100),Z334,Z334⟩,⟨(R Z1127 u94 94),(R Z5781 u60 60),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1977,(R Z7128 u28 28),Z1977,Z1977⟩,(R u126 Z3303 126)⟩,⟨⟨(R u43 Z503 43),Z5208,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6538 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2198 43),Z7308,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3637⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5376,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u63 Z1563 63),Z6811,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7614,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4305 u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u112 (R u80 Z791 80) 112),(R Z5429 u60 60),(R u112 (R u80 Z791 80) 112),(R u112 (R u80 Z791 80) 112)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z6848,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2655,Z7698,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4779,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5626,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1829,(R Z6996 u28 28),Z1829,Z1829⟩,⟨(R u116 Z2921 116),Z7837,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4925 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),Z6014,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),Z7163,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3378⟩,⟨⟨(R u80 Z579 80),(R (R Z5256 u60 60) u100 100),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1389,Z6717,Z1389,Z1389⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7494,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4463 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z5456,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z6870,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2748 117),(R Z7738 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z291,Z4802,Z291,Z291⟩,⟨(R Z1047 u53 53),(R Z5667 u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1908,Z7037,Z1908,Z1908⟩,(R u121 Z2963 121)⟩,⟨⟨Z459,Z4963,Z459,Z459⟩,⟨(R u84 Z1220 84),Z6150,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2079 u100 100),(R Z7228 u28 28),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3427⟩,⟨⟨Z615,(R Z5315 u100 100),Z615,Z615⟩,⟨Z1432,Z6744,Z1432,Z1432⟩,⟨(R u112 Z2431 112),Z7535,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4560,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),(R Z5506 u60 60),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1743,Z6895,Z1743,Z1743⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7759 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4827,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5740,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1956,(R Z7097 u28 28),Z1956,Z1956⟩,(R u116 Z3117 116)⟩,⟨⟨Z485,(R Z5034 u60 60),Z485,Z485⟩,⟨(R u121 Z1268 121),(R Z6410 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7261,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3519⟩,⟨⟨Z650,(R Z5352 u100 100),Z650,Z650⟩,⟨Z1490,Z6772,Z1490,Z1490⟩,⟨(R u57 Z2516 57),(R Z7591 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z4071⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4734,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R Z5575 u60 60),Z917,Z917⟩,⟨Z1771,Z6925,Z1771,Z1771⟩,⟨(R Z2876 u127 127),Z7791,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4854,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R Z5835 u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R Z7132 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3317⟩,⟨⟨Z540,Z5214,Z540,Z540⟩,⟨(R Z1336 u94 94),(R Z6558 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R u43 Z2213 43) u59 59) u171 171),(R Z7322 u28 28),(R (R (R u43 Z2213 43) u59 59) u171 171),(R (R (R u43 Z2213 43) u59 59) u171 171)⟩,Z3649⟩,⟨⟨(R u7 Z720 7),Z5391,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1580,Z6822,Z1580,Z1580⟩,⟨(R u116 Z2598 116),Z7627,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4322 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u112 (R u80 Z799 80) 112),Z5435,(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨(R u80 Z1642 80),Z6852,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2665,Z7713,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4786,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1007 84),Z5640,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1839 u52 52) u164 164),Z7005,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z422 65),Z4937,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,Z6046,Z1182,Z1182⟩,⟨Z2042,Z7181,Z2042,Z2042⟩,Z3385⟩,⟨⟨(R u80 Z583 80),Z5263,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1393,Z6724,Z1393,Z1393⟩,⟨Z2336,Z7507,Z2336,Z2336⟩,(R Z3967 u60 60)⟩⟩,⟨⟨⟨Z35,(R Z4491 u100 100),Z35,Z35⟩,⟨(R u65 Z856 65),Z5467,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),Z6878,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u117 Z2755 117),(R Z7743 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z295,Z4808,Z295,Z295⟩,⟨Z1054,(R Z5682 u100 100),Z1054,Z1054⟩,⟨Z1919,Z7047,Z1919,Z1919⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z469,(R Z4989 u60 60),Z469,Z469⟩,⟨Z1224,Z6214,Z1224,Z1224⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7243,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3446⟩,⟨⟨Z625,Z5322,Z625,Z625⟩,⟨Z1436,Z6753,Z1436,Z1436⟩,⟨(R u112 (R u80 Z2487 80) 112),Z7547,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4643 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z899,Z5515,Z899,Z899⟩,⟨Z1756,Z6900,Z1756,Z1756⟩,⟨(R u126 Z2815 126),(R Z7765 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4833,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1105,(R Z5750 u60 60),Z1105,Z1105⟩,⟨Z1963,(R Z7108 u28 28),Z1963,Z1963⟩,(R u126 Z3204 126)⟩,⟨⟨Z489,(R Z5054 u60 60),Z489,Z489⟩,⟨(R u121 Z1276 121),Z6434,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z7268,Z2171,Z2171⟩,Z3545⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R Z5360 u100 100),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6799,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),(R Z7596 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4083⟩⟩,⟨⟨⟨Z159,Z4743,Z159,Z159⟩,⟨(R Z942 u20 20),(R Z5588 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,(R Z6961 u28 28),Z1788,Z1788⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7808,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4862,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1143 7),Z5954,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z7138,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3325⟩,⟨⟨(R Z545 u107 107),(R Z5220 u60 60),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1340 u94 94),Z6610,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u43 Z2246 43),(R Z7353 u28 28),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3665⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5403,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1585,Z6833,Z1585,Z1585⟩,⟨Z2632,Z7638,Z2632,Z2632⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u112 (R u80 Z804 80) 112),(R Z5441 u60 60),(R u112 (R u80 Z804 80) 112),(R u112 (R u80 Z804 80) 112)⟩,⟨Z1659,Z6858,Z1659,Z1659⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7724,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z269,Z4791,Z269,Z269⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5653 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1894 u53 53),Z7016,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u65 Z430 65),Z4946,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1203 u20 20),Z6070,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2055 u48 48),(R Z7205 u28 28),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3412⟩,⟨⟨Z587,Z5274,Z587,Z587⟩,⟨Z1424,Z6728,Z1424,Z1424⟩,⟨(R (R Z2345 u110 110) u125 125),Z7517,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3982⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4506 u60 60) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z873,Z5482,Z873,Z873⟩,⟨Z1718,Z6887,Z1718,Z1718⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7748 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4814 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u117 Z1064 117),(R (R Z5696 u60 60) u100 100),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,(R Z7058 u28 28),Z1931,Z1931⟩,(R u121 Z3059 121)⟩,⟨⟨Z476,(R (R Z5000 u60 60) u100 100),Z476,Z476⟩,⟨Z1232,(R Z6362 u28 28),Z1232,Z1232⟩,⟨(R u121 Z2126 121),(R Z7249 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3489⟩,⟨⟨Z631,Z5332,Z631,Z631⟩,⟨Z1443,Z6757,Z1443,Z1443⟩,⟨(R u112 Z2497 112),Z7558,(R u112 Z2497 112),(R u112 Z2497 112)⟩,(R Z4044 u60 60)⟩⟩,⟨⟨⟨Z87,(R Z4688 u60 60),Z87,Z87⟩,⟨(R u84 Z904 84),(R Z5526 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1760 u100 100),(R Z6907 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u63 Z2830 63),Z7772,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4839 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1121,Z5774,Z1121,Z1121⟩,⟨(R Z1972 u110 110),(R Z7118 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z493,Z5200,Z493,Z493⟩,⟨Z1282,Z6506,Z1282,Z1282⟩,⟨(R Z2187 u110 110),Z7275,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3551⟩,⟨⟨(R u80 Z679 80),Z5368,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u63 Z1557 63),Z6803,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7607,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z4111⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4749 u60 60),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z948 84),Z5598,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6982 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2908,Z7819,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z366 71),Z4877,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),Z5978,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),Z7147,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3352⟩,⟨⟨Z555,(R Z5235 u100 100),Z555,Z555⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z6642,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R u112 Z2281 112),(R Z7358 u28 28),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3691⟩,⟨⟨(R u71 Z742 71),(R Z5410 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1601 u127 127),(R Z6839 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u116 Z2642 116),Z7659,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4266 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4275,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),Z5425,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1606,(R Z6844 u28 28),Z1606,Z1606⟩,⟨(R u116 Z2649 116),(R Z7693 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4774,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),Z5612,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1823,(R Z6993 u28 28),Z1823,Z1823⟩,⟨Z2914,Z7827,Z2914,Z2914⟩⟩,⟨⟨Z387,(R Z4896 u60 60),Z387,Z387⟩,⟨(R u71 Z1167 71),Z6002,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z7155,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3373⟩,⟨⟨Z576,(R Z5252 u100 100),Z576,Z576⟩,⟨Z1384,Z6713,Z1384,Z1384⟩,⟨Z2310,Z7379,Z2310,Z2310⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4437,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R Z5451 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z6865,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7735 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z288,Z4799,Z288,Z288⟩,⟨Z1023,(R (R Z5661 u60 60) u100 100),Z1023,Z1023⟩,⟨Z1902,Z7028,Z1902,Z1902⟩,(R u121 Z2957 121)⟩,⟨⟨Z452,Z4958,Z452,Z452⟩,⟨(R u84 Z1213 84),Z6126,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u112 Z2071 112),Z7220,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3422⟩,⟨⟨Z596,(R Z5301 u60 60),Z596,Z596⟩,⟨(R u84 Z1429 84),Z6740,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u43 Z2414 43),(R Z7528 u28 28),(R u43 Z2414 43),(R u43 Z2414 43)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4534,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z887 u20 20),Z5496,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1734,Z6892,Z1734,Z1734⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7754 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4823,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,(R Z5715 u60 60),Z1079,Z1079⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7086,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u116 Z3114 116)⟩,⟨⟨Z482,Z5018,Z482,Z482⟩,⟨(R u57 Z1245 57),Z6390,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7256 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3505⟩,⟨⟨Z646,Z5347,Z646,Z646⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6763,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2507,(R Z7588 u28 28),Z2507,Z2507⟩,Z4060⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4722 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,Z5545,Z909,Z909⟩,⟨Z1765,Z6918,Z1765,Z1765⟩,⟨(R u117 Z2855 117),Z7783,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4847 u60 60) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1128 u94 94),(R Z5786 u60 60),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1981 7),(R Z7129 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u112 Z3304 112) 126)⟩,⟨⟨Z514,Z5209,Z514,Z514⟩,⟨Z1317,(R Z6542 u28 28),Z1317,Z1317⟩,⟨(R u43 Z2207 43),Z7309,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3641⟩,⟨⟨Z705,Z5377,Z705,Z705⟩,⟨Z1564,Z6812,Z1564,Z1564⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7615,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4206 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4307 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u112 (R u80 Z794 80) 112),(R Z5431 u100 100),(R u112 (R u80 Z794 80) 112),(R u112 (R u80 Z794 80) 112)⟩,⟨Z1637,Z6849,Z1637,Z1637⟩,⟨Z2656,Z7701,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4781,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1004 84),Z5627,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1831,(R Z6997 u28 28),Z1831,Z1831⟩,⟨(R u116 Z2923 116),Z7843,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4927,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),Z6018,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2024,Z7164,Z2024,Z2024⟩,Z3380⟩,⟨⟨Z580,Z5258,Z580,Z580⟩,⟨Z1390,Z6718,Z1390,Z1390⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7502 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4464 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z5461,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),Z6874,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2749 117),(R Z7740 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z292,Z4803,Z292,Z292⟩,⟨(R Z1049 u53 53),(R Z5669 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1909 117),(R Z7043 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z461,(R Z4964 u60 60),Z461,Z461⟩,⟨(R u84 Z1221 84),Z6178,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2083,Z7231,Z2083,Z2083⟩,Z3428⟩,⟨⟨Z620,Z5317,Z620,Z620⟩,⟨Z1433,Z6745,Z1433,Z1433⟩,⟨(R (R Z2453 u107 107) u127 127),Z7539,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4011⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4567,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z894 84),(R Z5509 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1744,Z6896,Z1744,Z1744⟩,⟨(R u126 Z2809 126),(R Z7760 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4828,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5741 u60 60),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1957,Z7100,Z1957,Z1957⟩,Z3120⟩,⟨⟨Z486,Z5042,Z486,Z486⟩,⟨(R u121 Z1270 121),Z6418,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7262,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3521⟩,⟨⟨Z651,(R Z5353 u100 100),Z651,Z651⟩,⟨(R (R Z1495 u94 94) u125 125),Z6774,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),(R Z7592 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4736,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,(R Z5579 u60 60),Z935,Z935⟩,⟨(R u43 Z1773 43),Z6926,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2878,Z7798,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z341 7),Z4856,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R Z5855 u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R Z7133 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3318⟩,⟨⟨(R Z541 u107 107),Z5216,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1337 u94 94),(R Z6566 u28 28),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R u43 Z2214 43) u59 59) u171 171),Z7328,(R (R (R u43 Z2214 43) u59 59) u171 171),(R (R (R u43 Z2214 43) u59 59) u171 171)⟩,Z3651⟩,⟨⟨(R u7 Z722 7),Z5392,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1581,(R Z6829 u28 28),Z1581,Z1581⟩,⟨(R u116 Z2602 116),(R Z7633 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4328,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u112 (R u80 Z800 80) 112),Z5437,(R u112 (R u80 Z800 80) 112),(R u112 (R u80 Z800 80) 112)⟩,⟨(R u80 Z1649 80),Z6853,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2694 116),Z7714,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z247,(R Z4787 u100 100),Z247,Z247⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5641 u60 60),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z1844 u52 52) u164 164),Z7009,(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z424 65),Z4939,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1191,Z6050,Z1191,Z1191⟩,⟨(R Z2052 u48 48),Z7185,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3386⟩,⟨⟨(R u80 Z584 80),(R Z5266 u60 60),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1421,Z6725,Z1421,Z1421⟩,⟨Z2339,(R Z7512 u28 28),Z2339,Z2339⟩,Z3974⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4494 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,Z5468,Z859,Z859⟩,⟨Z1706,Z6880,Z1706,Z1706⟩,⟨(R u117 Z2757 117),(R Z7744 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z296,Z4810,Z296,Z296⟩,⟨(R u117 Z1056 117),(R (R Z5685 u60 60) u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,Z7048,Z1924,Z1924⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z470,(R Z4992 u100 100),Z470,Z470⟩,⟨(R u84 Z1225 84),Z6218,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2115 121),Z7244,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3447⟩,⟨⟨Z626,Z5324,Z626,Z626⟩,⟨(R u84 Z1437 84),(R Z6754 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u112 Z2488 112),Z7548,(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4644 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z901 84),Z5516,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1757,Z6903,Z1757,Z1757⟩,⟨(R u126 Z2816 126),(R Z7767 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4835,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,Z5762,Z1108,Z1108⟩,⟨Z1966,Z7110,Z1966,Z1966⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z490,(R Z5196 u100 100),Z490,Z490⟩,⟨(R u121 Z1277 121),Z6446,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,Z7272,Z2177,Z2177⟩,Z3546⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R Z5361 u60 60) u100 100),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1553,Z6800,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7597,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z4084⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4745,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z944 84),(R Z5592 u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6964,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7809,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z363 71),Z4863,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),Z5958,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z7140,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3326⟩,⟨⟨Z546,Z5222,Z546,Z546⟩,⟨Z1341,Z6614,Z1341,Z1341⟩,⟨(R u43 Z2251 43),(R Z7354 u28 28),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3670⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5405,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1590,Z6834,Z1590,Z1590⟩,⟨(R (R (R Z2634 u52 52) u59 59) u179 179),(R Z7645 u28 28),(R (R (R Z2634 u52 52) u59 59) u179 179),(R (R (R Z2634 u52 52) u59 59) u179 179)⟩,(R Z4246 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4392,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u80 Z805 80),(R Z5443 u100 100),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u1 Z1663 1),Z6859,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7727,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z270,Z4793,Z270,Z270⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5655 u100 100),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1895 u53 53),Z7017,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u65 Z431 65),Z4947,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1205 u20 20),Z6074,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u112 Z2058 112),Z7208,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3413⟩,⟨⟨Z588,(R Z5275 u60 60),Z588,Z588⟩,⟨(R u84 Z1425 84),Z6731,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7522 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3984⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4507 u60 60) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z882,Z5483,Z882,Z882⟩,⟨Z1723,Z6888,Z1723,Z1723⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7749 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z4815,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1067 117),(R (R Z5700 u60 60) u100 100),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z7061,Z1937,Z1937⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨Z478,(R Z5010 u60 60),Z478,Z478⟩,⟨Z1235,Z6370,Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z7250 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3491⟩,⟨⟨Z632,(R Z5338 u60 60),Z632,Z632⟩,⟨Z1447,Z6758,Z1447,Z1447⟩,⟨(R u112 (R u80 Z2498 80) 112),Z7561,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,Z4055⟩⟩,⟨⟨⟨Z88,Z4698,Z88,Z88⟩,⟨(R u84 Z905 84),(R (R Z5530 u60 60) u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1761 u100 100),Z6908,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2832,Z7776,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z331 71),(R Z4841 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1123 u94 94),Z5776,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1974 u110 110),Z7120,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u43 Z497 43),Z5203,(R u43 Z497 43),(R u43 Z497 43)⟩,⟨Z1288,Z6514,Z1288,Z1288⟩,⟨(R Z2188 u110 110),Z7279,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3613⟩,⟨⟨(R u80 Z680 80),Z5370,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1559,(R Z6808 u28 28),Z1559,Z1559⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7608,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R Z4115 u60 60)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4768,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z950 84),Z5602,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1817 u107 107),Z6985,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 Z2909 116),Z7820,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4881 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z5986,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),Z7148,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3353⟩,⟨⟨Z561,Z5244,Z561,Z561⟩,⟨Z1368,Z6658,Z1368,Z1368⟩,⟨Z2284,(R Z7359 u28 28),Z2284,Z2284⟩,Z3696⟩,⟨⟨(R u71 Z745 71),(R Z5415 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1602 u127 127),(R Z6840 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u116 Z2644 116),Z7660,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4267 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30558 ok30558)
