import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s36501 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119853613269003) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 8412634130898297126964) (lf 2617548835) (lf 2617548835)) (node (lf 46734412128323) (lf 1103512759717183496) (lf 46734412128323) (lf 46734412128323)) (node (lf 62129856716849) (lf 6493929530858903093260) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112711552868493) (lf 83569729257496) (lf 112711552868493) (lf 112711552868493)) (node (lf 101166882259080) (lf 1026940568519524406) (lf 101166882259080) (lf 101166882259080)) (node (lf 6375989323) (lf 1103478676064174106) (lf 6375989323) (lf 6375989323)) (node (lf 2105589) (lf 1071938082557263892) (lf 2105589) (lf 2105589))) (node (node (lf 99516071190675) (lf 1026906483658768412) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695672337) (lf 954868681233039424) (lf 62125695672337) (lf 62125695672337)) (node (lf 2040025) (lf 1103492971191943216) (lf 2040025) (lf 2040025)) (node (lf 3244315) (lf 7453277329477995986980) (lf 3244315) (lf 3244315))) (node (node (lf 102815008776339) (lf 8412580083304722071596) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622809) (lf 1117009263874359380) (lf 16711622809) (lf 16711622809)) (node (lf 6913040483) (lf 5534689829625983565832) (lf 6913040483) (lf 6913040483)) (node (lf 981870486713761803) (lf 1071975470918910040) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 1089541) (lf 1117018059967332363) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 8412724202890844700724) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289221) (lf 134699570298892) (lf 117111747289221) (lf 117111747289221)) (node (lf 974899) (lf 855785093665898508) (lf 974899) (lf 974899))) (node (node (lf 647199) (lf 8855301930079440338968) (lf 647199) (lf 647199)) (node (lf 102266259734699) (lf 136347495743542) (lf 102266259734699) (lf 102266259734699)) (node (lf 1745107) (lf 1130500274499485732) (lf 1745107) (lf 1745107)) (node (lf 17249018049) (lf 7453250300183650320406) (lf 17249018049) (lf 17249018049))) (node (node (lf 7822122132367603810436) (lf 9150503880653881835548) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030833297) (lf 9150611986836148224064) (lf 132503030833297) (lf 132503030833297)) (node (lf 51683154083866) (lf 16443179088) (lf 51683154083866) (lf 51683154083866)) (node (lf 3178801) (lf 972878685722574886) (lf 3178801) (lf 3178801))) (node (node (lf 10537361549) (lf 9150539918246993887276) (lf 10537361549) (lf 10537361549)) (node (lf 1126004372998078634) (lf 9150666044325327929434) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1099008066820260036) (lf 6051225685288554807304) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1026919677798285323))) (node (node (node (lf 11074117765) (lf 9150287705672744402968) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436579) (lf 954865381221548086) (lf 125906229436579) (lf 125906229436579)) (node (lf 99739700883462732043010058) (lf 1130507970007253012) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 6493929535256949604372) (lf 2056371) (lf 2056371))) (node (node (lf 11879456909) (lf 8855419023669752184856) (lf 11879456909) (lf 11879456909)) (node (lf 130303739076749) (lf 954865382429720634) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330671253) (lf 134702523793446) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178761) (lf 909809595080851478) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 1080949679992913948) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170899) (lf 9150566957436944203852) (lf 12148170899) (lf 12148170899)) (node (lf 15101305045) (lf 1130534361105285182) (lf 15101305045) (lf 15101305045)) (node (lf 3244369) (lf 7453367404769078444074) (lf 3244369) (lf 3244369))) (node (node (lf 1302679) (lf 1080958476085968940) (lf 1302679) (lf 1302679)) (node (lf 4228341791) (lf 9150666049822886068324) (lf 4228341791) (lf 4228341791)) (node (lf 61030076801099) (lf 765686708812726280) (lf 61030076801099) (lf 61030076801099)) (lf 864793387331960843))) (node (node (node (lf 1253513) (lf 7527082313574408159256) (lf 1253513) (lf 1253513)) (node (lf 11678310562) (lf 1116998268757737526) (lf 11678310562) (lf 11678310562)) (node (lf 42336164282380) (lf 1103478675795738646) (lf 42336164282380) (lf 42336164282380)) (node (lf 2040055) (lf 7453250299084138692628) (lf 2040055) (lf 2040055))) (node (node (lf 12013756563) (lf 7527046286976412385308) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 1080966172667330618) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568621060246) (lf 138001058709546) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3293455) (lf 7969759136447480545306) (lf 3293455) (lf 3293455))) (node (node (lf 14564139161) (lf 954857684640120876) (lf 14564139161) (lf 14564139161)) (node (lf 34638307680295) (lf 981901274113589332) (lf 34638307680295) (lf 34638307680295)) (node (lf 123710025195679) (lf 138004682096720) (lf 123710025195679) (lf 123710025195679)) (node (lf 3342697) (lf 96764003221552) (lf 3342697) (lf 3342697))) (node (node (lf 12953297049) (lf 8412553066105004310580) (lf 12953297049) (lf 12953297049)) (node (lf 4362584112) (lf 1103478674856214536) (lf 4362584112) (lf 4362584112)) (node (lf 7584211051) (lf 5682263784414951669772) (lf 7584211051) (lf 7584211051)) (lf 112157300195339)))) (node (node (node (node (lf 286727) (lf 1117012562409111559) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 8043735278220454035508) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021381) (lf 1130485979237498892) (lf 55531042021381) (lf 55531042021381)) (node (lf 62129789599792) (lf 6272586616372495335436) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 112711552966797) (lf 7084387477402337886232) (lf 112711552966797) (lf 112711552966797)) (node (lf 58826892337187) (lf 1117012562409111606) (lf 58826892337187) (lf 58826892337187)) (node (lf 62128917192781) (lf 1103492969715548186) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007261) (lf 7453178242589612261398) (lf 2007261) (lf 2007261))) (node (node (lf 117110136283283) (lf 8264979100320919928860) (lf 117110136283283) (lf 117110136283283)) (node (lf 91882494649641645491191824) (lf 8412697187890150195264) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123709622493337) (lf 1103500667773452336) (lf 123709622493337) (lf 123709622493337)) (node (lf 3227941) (lf 7453340379872779288612) (lf 3227941) (lf 3227941))) (node (node (lf 837756402579759250) (lf 7822338316140471222316) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638576115739) (lf 1008926170412744794) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181459523) (lf 828743704423596040) (lf 7181459523) (lf 7181459523)) (node (lf 1080949679992307723) (lf 8191264200311683235902) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 4630585349) (lf 131948912394247) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338083) (lf 9150593965840568942644) (lf 29140078338083) (lf 29140078338083)) (node (lf 1777861) (lf 1130534357749841932) (lf 1777861) (lf 1777861)) (node (lf 64877763379250) (lf 1071957875780075532) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1433745) (lf 918817893713018904) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 7822284280641524072506) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728659) (lf 1130514568150859812) (lf 1728659) (lf 1728659)) (node (lf 1157561459784024256) (lf 792716003158392854) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 7822230220957885309060) (lf 8855392004271011168284) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607889) (lf 1080969471202246720) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610245066907) (lf 16443179112) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162431) (lf 7453340380972290916390) (lf 3162431) (lf 3162431))) (node (node (lf 10537312397) (lf 981879283881033772) (lf 10537312397) (lf 10537312397)) (node (lf 9224227823600260169882) (lf 9150612004428334268512) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1099008066820014244) (lf 7231817306008113594376) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1116991671687872523))) (node (node (node (lf 13221798021) (lf 7084324427007554584600) (lf 13221798021) (lf 13221798021)) (node (lf 12148056197) (lf 102261426962486) (lf 12148056197) (lf 12148056197)) (node (lf 14631403723) (lf 134700107169812) (lf 14631403723) (lf 14631403723)) (node (lf 9224480056518695862450) (lf 675621314945531924) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 1008889886529028120) (lf 1204243) (lf 1204243)) (node (lf 1062944631225090188) (lf 981886980193992762) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002017000365523092) (lf 1103492970520854566) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293449) (lf 738675006653104154) (lf 3293449) (lf 3293449))) (node (node (lf 48380189507592) (lf 9150666010240467468316) (lf 48380189507592) (lf 48380189507592)) (node (lf 29140480991253) (lf 8855446073854818779212) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832803997) (lf 138002265931850) (lf 14832803997) (lf 14832803997)) (node (lf 3178841) (lf 909820590197129258) (lf 3178841) (lf 3178841))) (node (node (lf 12819095707) (lf 864790088797044788) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405487) (lf 1117024657037197418) (lf 106115691405487) (lf 106115691405487)) (node (lf 60480320978986) (lf 909828288926007304) (lf 60480320978986) (lf 60480320978986)) (lf 102261695397895))) (node (node (node (lf 614411) (lf 8412526029114077249560) (lf 614411) (lf 614411)) (node (lf 12416589991) (lf 1026932871938015286) (lf 12416589991) (lf 12416589991)) (node (lf 130305886871693) (lf 1130507970141470742) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121139288) (lf 792714903646765076) (lf 8121139288) (lf 8121139288))) (node (node (lf 29139004465171) (lf 810733698457960476) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040468655) (lf 9150666026733141884986) (lf 16040468655) (lf 16040468655)) (node (lf 66526426865689) (lf 134701583564842) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227925) (lf 882806692369694746) (lf 3227925) (lf 3227925))) (node (node (lf 50031738724379) (lf 94564845535276) (lf 50031738724379) (lf 50031738724379)) (node (lf 531458844581576742) (lf 1008922871609426004) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1843297) (lf 134705073422430) (lf 1843297) (lf 1843297)) (node (lf 3342703) (lf 972881985465417790) (lf 3342703) (lf 3342703))) (node (node (lf 15101075613) (lf 7527136372163099492404) (lf 15101075613) (lf 15101075613)) (node (lf 12953575601) (lf 1103486371437723656) (lf 12953575601) (lf 12953575601)) (node (lf 7449960527) (lf 6493920523659648335884) (lf 7449960527) (lf 7449960527)) (lf 981901273039798283)))) (node (node (node (node (lf 286739) (lf 123152148201483) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 954862084163272756) (lf 6644129827) (lf 6644129827)) (node (lf 11953940565911115702276) (lf 1130494775330652172) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 140753663541484) (lf 8781343810401557757964) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 918828892453732493) (lf 9150422813661565763608) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90068884478223274941366282) (lf 1080987063388209206) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298487312) (lf 134700510019610) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986864191) (lf 6272640665065582018582) (lf 7986864191) (lf 7986864191))) (node (node (lf 99516071190661) (lf 9150422815860589019164) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030849709) (lf 8412724209487914467392) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101272217) (lf 134701986414640) (lf 15101272217) (lf 15101272217)) (node (lf 3260711) (lf 828755801064947750) (lf 3260711) (lf 3260711))) (node (node (lf 981886983952621714) (lf 8855355984270085161004) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34088820293658) (lf 1026940568922259546) (lf 34088820293658) (lf 34088820293658)) (node (lf 15302680738) (lf 5682272789415183171592) (lf 15302680738) (lf 15302680738)) (node (lf 981879282806915083) (lf 1071967769371213898) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 2483200005) (lf 1117024657037197323) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275589) (lf 98963160875060) (lf 55528894275589) (lf 55528894275589)) (node (lf 14497120392) (lf 1103473178103300116) (lf 14497120392) (lf 14497120392)) (node (lf 2007251) (lf 8191264172823892541452) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 8412670144302153367576) (lf 1140957193) (lf 1140957193)) (node (lf 26391299309604) (lf 864793389882146874) (lf 26391299309604) (lf 26391299309604)) (node (lf 46734814781461) (lf 1130525563267301412) (lf 46734814781461) (lf 46734814781461)) (node (lf 3219847) (lf 909828289865531414) (lf 3219847) (lf 3219847))) (node (node (lf 10256632912558071889926) (lf 1008892085283848220) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3959857203) (lf 8265096220299510841420) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675162) (lf 1130514569895690302) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195205) (lf 8191264187117543702566) (lf 3195205) (lf 3195205))) (node (node (lf 1302559) (lf 1008900881376870444) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 1080987063388291168) (lf 4362592315) (lf 4362592315)) (node (lf 65428391780391) (lf 8781343808202534502408) (lf 65428391780391) (lf 65428391780391)) (lf 112155286749191))) (node (node (node (lf 1122313) (lf 8264916047727113371672) (lf 1122313) (lf 1122313)) (node (lf 125905692565637) (lf 918839882200645686) (lf 125905692565637) (lf 125905692565637)) (node (lf 1786059) (lf 134700107366420) (lf 1786059) (lf 1786059)) (node (lf 2007221) (lf 828747003763834900) (lf 2007221) (lf 2007221))) (node (node (lf 1812127763) (lf 1026904285038542872) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 8412724206189379584058) (lf 3288719399) (lf 3288719399)) (node (lf 14967054487) (lf 1103500667102363686) (lf 14967054487) (lf 14967054487)) (node (lf 3244301) (lf 828753601236353050) (lf 3244301) (lf 3244301))) (node (node (lf 10268893321) (lf 7822230229749414133804) (lf 10268893321) (lf 10268893321)) (node (lf 3557064724) (lf 9150611993433217990732) (lf 3557064724) (lf 3557064724)) (node (lf 6510338139) (lf 138002266128458) (lf 6510338139) (lf 6510338139)) (node (lf 3162463) (lf 855785096081817648) (lf 3162463) (lf 3162463))) (node (node (lf 14966841503) (lf 1008905279020384308) (lf 14966841503) (lf 14966841503)) (node (lf 105565935583390) (lf 1130484879457419272) (lf 105565935583390) (lf 105565935583390)) (node (lf 16175177933) (lf 909801896888844296) (lf 16175177933) (lf 16175177933)) (lf 1116994970222804999))) (node (node (node (lf 42334217674757) (lf 9150395792063801491480) (lf 42334217674757) (lf 42334217674757)) (node (lf 11879620745) (lf 981901273039798326) (lf 11879620745) (lf 11879620745)) (node (lf 990904631520952460) (lf 1130522263792844822) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9445854497302812229816) (lf 7453340371076686266388) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 46732801155093) (lf 810733701679185948) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 918839883945574464) (lf 12819226791) (lf 12819226791)) (node (lf 1549304248486494232) (lf 134701583761450) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 3162391) (lf 7969903251635556663322) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897477251082) (lf 7527109346167288709164) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115288703129) (lf 1026937270118940756) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510329936) (lf 138004682096744) (lf 6510329936) (lf 6510329936)) (node (lf 83569729011723) (lf 999906881764573252) (lf 83569729011723) (lf 83569729011723))) (node (node (lf 15101075601) (lf 8412580087702768582708) (lf 15101075601) (lf 15101075601)) (node (lf 17248559281) (lf 1130514566271811592) (lf 17248559281) (lf 17248559281)) (node (lf 16108085422) (lf 7453151215494289850380) (lf 16108085422) (lf 16108085422)) (lf 1026937269984591883)))) (node (node (node (node (lf 1204357) (lf 1117015860944044043) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 8412697181293080428596) (lf 15235063971) (lf 15235063971)) (node (lf 15369674949) (lf 1130500272888872972) (lf 15369674949) (lf 15369674949)) (node (lf 140753663541424) (lf 7010528436916257636364) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 253969) (lf 8265006119719660945432) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 1080989262411497526) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107603027) (lf 1130494776941264932) (lf 6107603027) (lf 6107603027)) (node (lf 7919616062) (lf 747680006884605974) (lf 7919616062) (lf 7919616062))) (node (node (lf 117108525670533) (lf 8412580074508629049372) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953460909) (lf 9150593972437638709312) (lf 12953460909) (lf 12953460909)) (node (lf 52232909905947) (lf 134702926594110) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195179) (lf 855785095410728998) (lf 3195179) (lf 3195179))) (node (node (lf 1946370060) (lf 8412670155297269645356) (lf 1946370060) (lf 1946370060)) (node (lf 105015911276699) (lf 1080983764853375066) (lf 105015911276699) (lf 105015911276699)) (node (lf 57181383442500) (lf 828744803935240200) (lf 57181383442500) (lf 57181383442500)) (node (lf 1116987273641295883) (lf 1071978764487688286) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 10000343173) (lf 8412417942723020161048) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 1116991671688314932) (lf 11611185315) (lf 11611185315)) (node (lf 58829040083011) (lf 1130500273425743892) (lf 58829040083011) (lf 58829040083011)) (node (lf 2023635) (lf 1071933684510949388) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 9150539907251877609496) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292645) (lf 8043699252721969889338) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734747664404) (lf 1130534359360454692) (lf 46734747664404) (lf 46734747664404)) (node (lf 3293443) (lf 8781532967083465801750) (lf 3293443) (lf 3293443))) (node (node (lf 10671562903) (lf 1026906483793362972) (lf 10671562903) (lf 10671562903)) (node (lf 3959840803) (lf 8855392030659290234956) (lf 3959840803) (lf 3959840803)) (node (lf 15101305051) (lf 1130525565012131902) (lf 15101305051) (lf 15101305051)) (node (lf 3162443) (lf 855785095679164458) (lf 3162443) (lf 3162443))) (node (node (lf 4228112407) (lf 1026915280154820652) (lf 4228112407) (lf 4228112407)) (node (lf 4362592303) (lf 1080989262411513956) (lf 4362592303) (lf 4362592303)) (node (lf 66528037642343) (lf 7453232278088559411208) (lf 66528037642343) (lf 66528037642343)) (lf 6845546503))) (node (node (node (lf 1188963496369373188) (lf 8855211858086892765208) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10846928735012479320070) (lf 1026926274868150326) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 1130488178931875862) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 738671708118220820) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 1116976278525493272) (lf 14161191059) (lf 14161191059)) (node (lf 4228243499) (lf 9150593969139103825978) (lf 4228243499) (lf 4228243499)) (node (lf 1728663) (lf 137999850209318) (lf 1728663) (lf 1728663)) (node (lf 3162383) (lf 6494019610548032061466) (lf 3162383) (lf 3162383))) (node (node (lf 12416393365) (lf 810742498040643628) (lf 12416393365) (lf 12416393365)) (node (lf 1098979476296319124) (lf 9150666036628746534988) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6376087631) (lf 138003608223824) (lf 6376087631) (lf 6376087631)) (node (lf 3342687) (lf 909823887121399856) (lf 3342687) (lf 3342687))) (node (node (lf 12953313433) (lf 1080962874132054068) (lf 12953313433) (lf 12953313433)) (node (lf 1581121) (lf 1130493675550572552) (lf 1581121) (lf 1581121)) (node (lf 15906480301) (lf 8781559980984648679432) (lf 15906480301) (lf 15906480301)) (lf 105559961894923))) (node (node (node (lf 81000834017446539126980612) (lf 954846689523843096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101166882275492) (lf 116555346772022) (lf 101166882275492) (lf 101166882275492)) (node (lf 1062970472097415308) (lf 1130534358420930582) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056379) (lf 909808493958610964) (lf 2056379) (lf 2056379))) (node (node (lf 83417800140907063963435012) (lf 864776894657511452) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 8043735284817523802176) (lf 1450033) (lf 1450033)) (node (lf 16711885013) (lf 138001058758704) (lf 16711885013) (lf 16711885013)) (node (lf 3293463) (lf 1071941381092147226) (lf 3293463) (lf 3293463))) (node (node (lf 120407194837147) (lf 7527136367765052981292) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614280857) (lf 116555346919508) (lf 136901614280857) (lf 136901614280857)) (node (lf 17248821471) (lf 6493884492663606050824) (lf 17248821471) (lf 17248821471)) (node (lf 85765531074571) (lf 111063023288394) (lf 85765531074571) (lf 85765531074571))) (node (node (lf 1008911880251736208) (lf 9150449850652492824628) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 5570650179) (lf 1103503963624030216) (lf 5570650179) (lf 5570650179)) (node (lf 1958062) (lf 666609717644263436) (lf 1958062) (lf 1958062)) (lf 1080980466318344203))))) (node (node (node (node (node (lf 155653) (lf 119853881704455) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 918833287144243252) (lf 2885984291) (lf 2885984291)) (node (lf 55530505150531) (lf 1130534357481406472) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454063665) (lf 7453160222693544607756) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 95118293049477) (lf 83569997692952) (lf 95118293049477) (lf 95118293049477)) (node (lf 1400875) (lf 119853613269046) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 1130500273828397082) (lf 7449731147) (lf 7449731147)) (node (lf 2105581) (lf 8781623037976501747732) (lf 2105581) (lf 2105581))) (node (node (lf 117108257235091) (lf 85768752513052) (lf 117108257235091) (lf 117108257235091)) (node (lf 62126769446929) (lf 8855392024062220468288) (lf 62126769446929) (lf 62126769446929)) (node (lf 1777817) (lf 1130514568956166192) (lf 1777817) (lf 1777817)) (node (lf 3277083) (lf 855785095276511268) (lf 3277083) (lf 3277083))) (node (node (lf 120407194820755) (lf 864785693569187884) (lf 120407194820755) (lf 120407194820755)) (node (lf 1116998273120764056) (lf 9150666041026793046100) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 7181475939) (lf 5682263782215928414216) (lf 7181475939) (lf 7181475939)) (node (lf 1026906483658555403) (lf 130854232637544) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 872488965) (lf 7114375179) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 1008905279423381556) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 137998105182220) (lf 125907840311429) (lf 125907840311429)) (node (lf 811091) (lf 882806691430170636) (lf 811091) (lf 811091))) (node (node (lf 647215) (lf 9150449835259330035736) (lf 647215) (lf 647215)) (node (lf 102266125508770) (lf 131948912394294) (lf 102266125508770) (lf 102266125508770)) (node (lf 14698586323) (lf 134702523777060) (lf 14698586323) (lf 14698586323)) (node (lf 17248952545) (lf 765694405394120726) (lf 17248952545) (lf 17248952545))) (node (node (lf 7822230220957885309074) (lf 8412670146501176623132) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953460881) (lf 105560230641728) (lf 12953460881) (lf 12953460881)) (node (lf 51683154018330) (lf 16845832272) (lf 51683154018330) (lf 51683154018330)) (node (lf 3211569) (lf 999900283486847014) (lf 3211569) (lf 3211569))) (node (node (lf 14832345243) (lf 8265123224305089069100) (lf 14832345243) (lf 14832345243)) (node (lf 1126004372998078618) (lf 1026943867188707424) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1099008066820260004) (lf 6125012661583527231496) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 98962892029963))) (node (node (node (lf 13221601413) (lf 6641602569237720039448) (lf 13221601413) (lf 13221601413)) (node (lf 12148121765) (lf 981886979388424246) (lf 12148121765) (lf 12148121765)) (node (lf 99740291179273090748661770) (lf 1103489670777962516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 828744804740546580) (lf 1859795) (lf 1859795))) (node (node (lf 1187977) (lf 9150566928849641881624) (lf 1187977) (lf 1187977)) (node (lf 792728653582860428) (lf 954865382698156090) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406084) (lf 138001058676774) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211529) (lf 8781559988681230073878) (lf 3211529) (lf 3211529))) (node (node (lf 48929945346069) (lf 1116978477548748828) (lf 48929945346069) (lf 48929945346069)) (node (lf 12550824099) (lf 8412724216084984234060) (lf 12550824099) (lf 12550824099)) (node (lf 15101305037) (lf 1130514570298343492) (lf 15101305037) (lf 15101305037)) (node (lf 3293521) (lf 909820588586516522) (lf 3293521) (lf 3293521))) (node (node (lf 1564831) (lf 1116987273641803820) (lf 1564831) (lf 1564831)) (node (lf 4228309039) (lf 131948912394342) (lf 4228309039) (lf 4228309039)) (node (lf 61030076604459) (lf 7453277314084833198088) (lf 61030076604459) (lf 61030076604459)) (lf 981886979388424203))) (node (node (node (lf 106507) (lf 7822230218754297856024) (lf 106507) (lf 106507)) (node (lf 11879637157) (lf 954875276826345526) (lf 11879637157) (lf 11879637157)) (node (lf 43985633050636) (lf 1130500273559961622) (lf 43985633050636) (lf 43985633050636)) (node (lf 2039929) (lf 765693305882492948) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 8264916049926136627228) (lf 14161240211) (lf 14161240211)) (node (lf 11879702699) (lf 1116994970223165498) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 1130507971483648042) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 7231916395095520575514) (lf 3326223) (lf 3326223))) (node (node (lf 7969822186296669536392) (lf 981879282806997036) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 30239992635415) (lf 8855419056655101018196) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101321375) (lf 134704670769240) (lf 15101321375) (lf 15101321375)) (node (lf 3244399) (lf 972874283515314224) (lf 3244399) (lf 3244399))) (node (node (lf 15100780697) (lf 837768493851426868) (lf 15100780697) (lf 15100780697)) (node (lf 532528) (lf 1130500272620437512) (lf 532528) (lf 532528)) (node (lf 62129856929871) (lf 6051198665889813790732) (lf 62129856929871) (lf 62129856929871)) (lf 1080976068271767563)))) (node (node (node (node (lf 548871) (lf 1117012562409111563) (lf 548871) (lf 548871)) (node (lf 3422871587) (lf 8265096207105371308084) (lf 3422871587) (lf 3422871587)) (node (lf 11953868503918561476612) (lf 1130488178260787212) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129386946608) (lf 6493947545257412608012) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 774704907479523460) (lf 8264979098121896673304) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 58827831877675) (lf 1026943867054456886) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396716473473078771788) (lf 1130514567479771162) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1941725) (lf 8781343815899115896854) (lf 1941725) (lf 1941725))) (node (node (lf 86321931657349) (lf 8412553052910864777244) (lf 86321931657349) (lf 86321931657349)) (node (lf 11216124835161333678096) (lf 981890278728876096) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16711885013) (lf 1130522265537675312) (lf 16711885013) (lf 16711885013)) (node (lf 3162407) (lf 909817290051633188) (lf 3162407) (lf 3162407))) (node (node (lf 981871590655615122) (lf 8265060173910305767468) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638576050203) (lf 8855446081551400173658) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181459491) (lf 7453151213295266594824) (lf 7181459491) (lf 7181459491)) (node (lf 1116978477548142603) (lf 909831585313407038) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 1409392645) (lf 131948912394251) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275619) (lf 1026919677932896308) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613961) (lf 1103464382010146836) (lf 1613961) (lf 1613961)) (node (lf 2023669) (lf 7453340366678639755276) (lf 2023669) (lf 2023669))) (node (node (lf 1433759) (lf 8855355973274968883224) (lf 1433759) (lf 1433759)) (node (lf 26941055131661) (lf 8043645209526441345082) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 134701180911652) (lf 14698569875) (lf 14698569875)) (node (lf 3162371) (lf 792716004769005590) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 9150539909450900865052) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320592) (lf 1116998268758081600) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245001371) (lf 134706147819630) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277119) (lf 7453367402570055188518) (lf 3277119) (lf 3277119))) (node (node (lf 14832345237) (lf 8855419034664868462636) (lf 14832345237) (lf 14832345237)) (node (lf 1564735) (lf 123152416686176) (lf 1564735) (lf 1564735)) (node (lf 61029942616103) (lf 7453178234893030866952) (lf 61029942616103) (lf 61029942616103)) (lf 102258474139655))) (node (node (node (lf 73735) (lf 7527046284777389129752) (lf 73735) (lf 73735)) (node (lf 15369412773) (lf 102261695397942) (lf 15369412773) (lf 15369412773)) (node (lf 1671371) (lf 1103500665894404116) (lf 1671371) (lf 1671371)) (node (lf 2040053) (lf 8781325800401094754324) (lf 2040053) (lf 2040053))) (node (node (lf 1543675923) (lf 8855446045267516456984) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693858444) (lf 981886980462428218) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834291348) (lf 1130514568285077542) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326217) (lf 8781388854094412939290) (lf 3326217) (lf 3326217))) (node (node (lf 10268893333) (lf 810742494550982700) (lf 10268893333) (lf 10268893333)) (node (lf 3557179428) (lf 9150593979034708475980) (lf 3557179428) (lf 3557179428)) (node (lf 14832738461) (lf 1130522267282505802) (lf 14832738461) (lf 14832738461)) (node (lf 3227993) (lf 8781559999676346351658) (lf 3227993) (lf 3227993))) (node (node (lf 14966579355) (lf 918833285130797108) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405471) (lf 1103458883646619656) (lf 106115691405471) (lf 106115691405471)) (node (lf 60480320782378) (lf 972878683709308936) (lf 60480320782378) (lf 60480320782378)) (lf 102261695397899))) (node (node (node (lf 1155085) (lf 810731502655930392) (lf 1155085) (lf 1155085)) (node (lf 11879637129) (lf 112157031759926) (lf 11879637129) (lf 11879637129)) (node (lf 121509793800333) (lf 1130514567211335702) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303956299961) (lf 909828289731313684) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 46732801122323) (lf 7084360458003596869660) (lf 46732801122323) (lf 46732801122323)) (node (lf 11745452199) (lf 8043699256020504772672) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769369) (lf 138000118448170) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277077) (lf 909828290133966874) (lf 3277077) (lf 3277077))) (node (node (lf 50031738740763) (lf 94565113970732) (lf 50031738740763) (lf 50031738740763)) (node (lf 531458844581576726) (lf 1008922871877861460) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 53332690018385) (lf 138003608305758) (lf 53332690018385) (lf 53332690018385)) (node (lf 3252619) (lf 1071961177267748926) (lf 3252619) (lf 3252619))) (node (node (lf 12953264273) (lf 7822284277342989189172) (lf 12953264273) (lf 12953264273)) (node (lf 17248559295) (lf 1130507969201946632) (lf 17248559295) (lf 17248559295)) (node (lf 7449960495) (lf 828743704692031500) (lf 7449960495) (lf 7449960495)) (lf 1008922871206674439)))) (node (node (node (node (lf 548883) (lf 123152416636935) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 8855392017465150701620) (lf 11208532131) (lf 11208532131)) (node (lf 14295867589) (lf 1103475376589717516) (lf 14295867589) (lf 14295867589)) (node (lf 1153054011731837104) (lf 7453223273088327909388) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 918828892453707908) (lf 7527136356769936703512) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90068884532267570048622602) (lf 1117015860944044086) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396716473473078771728) (lf 137999044902938) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7449862207) (lf 6494001593950499291158) (lf 7449862207) (lf 7449862207))) (node (node (lf 117108257235077) (lf 7822284264148849655836) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953460911) (lf 1008911876493148224) (lf 12953460911) (lf 12953460911)) (node (lf 16711884953) (lf 138000521297968) (lf 16711884953) (lf 16711884953)) (node (lf 3309863) (lf 7453250308979743342630) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 9150503889449974857772) (lf 1286173) (lf 1286173)) (node (lf 34088820228122) (lf 8855464095949909688410) (lf 34088820228122) (lf 34088820228122)) (node (lf 1876069) (lf 6051207670890045292552) (lf 1876069) (lf 1876069)) (node (lf 94565113888779) (lf 118754235842640) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 4630683653) (lf 702645108377616408) (lf 4630683653) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 1080962874132447284) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663051) (lf 1130494775867523092) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 909804097522712588) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 954846690732048408) (lf 3288473613) (lf 3288473613)) (node (lf 26391299309580) (lf 864793390150582330) (lf 26391299309580) (lf 26391299309580)) (node (lf 48933972254741) (lf 134701181108260) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227907) (lf 972878684648833046) (lf 3227907) (lf 3227907))) (node (node (lf 10256632915856673923078) (lf 1008892085552283676) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3557187619) (lf 8412670172889455689804) (lf 3557187619) (lf 3557187619)) (node (lf 9224371956933029609626) (lf 138001460625470) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227973) (lf 909818391173873702) (lf 3227973) (lf 3227973))) (node (node (lf 2080595991) (lf 1008900881645305900) (lf 2080595991) (lf 2080595991)) (node (lf 35738356211759) (lf 1117015860944126048) (lf 35738356211759) (lf 35738356211759)) (node (lf 531485236149411938) (lf 7453223270889304653832) (lf 531485236149411938) (lf 531485236149411938)) (lf 112155286749195))) (node (node (node (lf 9739988966106397196292) (lf 8412490000317058220056) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229436549) (lf 954868679756480566) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679437) (lf 137998642249748) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 7453178241490100633620) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 8855464059666025971736) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 1008908577958264890) (lf 4228259887) (lf 4228259887)) (node (lf 2023641) (lf 1130522264866586662) (lf 2023641) (lf 2023641)) (node (lf 3260685) (lf 7453232287984164061210) (lf 3260685) (lf 3260685))) (node (node (lf 12416393367) (lf 8043591158634331406380) (lf 12416393367) (lf 12416393367)) (node (lf 99517816152213) (lf 1080976068271980620) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690034719) (lf 1130534361910591562) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211615) (lf 909828291610361904) (lf 3211615) (lf 3211615))) (node (node (lf 10671595673) (lf 1026919677798301748) (lf 10671595673) (lf 10671595673)) (node (lf 864796144299262110) (lf 1130485978969063432) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16175177901) (lf 7969903241739952013320) (lf 16175177901) (lf 16175177901)) (lf 1116994970222805003))) (node (node (node (lf 42334217805837) (lf 837753097467379736) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416491657) (lf 1008922871206674486) (lf 12416491657) (lf 12416491657)) (node (lf 1062962225558880396) (lf 1130525562327777302) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1121531563521802424) (lf 7969849205141493235732) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 29139004465157) (lf 810733701947621404) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040452263) (lf 918839884214009920) (lf 16040452263) (lf 16040452263)) (node (lf 12691900407449987481624) (lf 138000118644778) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3211543) (lf 8191264180520473935898) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957988797898440714) (lf 8043618180232095678508) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 136902151184565) (lf 1026937270387376212) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510280784) (lf 5460866824533992112136) (lf 6510280784) (lf 6510280784)) (node (lf 1116976278524854279) (lf 111063023091786) (lf 1116976278524854279) (lf 1116976278524854279))) (node (node (lf 864778000343957648) (lf 864790091347263540) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 1153027620231119024) (lf 134699301863432) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16108085422) (lf 666609716033650700) (lf 16108085422) (lf 16108085422)) (lf 116555078336523)))) (node (node (node (node (lf 1335429) (lf 125351171489803) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 981883681927544884) (lf 11476983971) (lf 11476983971)) (node (lf 14295801989) (lf 138001058463756) (lf 14295801989) (lf 14295801989)) (node (lf 140753663525040) (lf 7453250294686092181516) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 385041) (lf 8412580072309605793816) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 1117018059967332406) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107586627) (lf 1103475378200330276) (lf 6107586627) (lf 6107586627)) (node (lf 7382745150) (lf 747680008495218710) (lf 7382745150) (lf 7382745150))) (node (node (lf 117110136348821) (lf 864776897207730204) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686289) (lf 1026926275002662976) (lf 11879686289) (lf 11879686289)) (node (lf 52232909840411) (lf 138001461477438) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 882806693175001126) (lf 3244331) (lf 3244331))) (node (node (lf 15944663597068) (lf 954857685848326188) (lf 15944663597068) (lf 15944663597068)) (node (lf 105015911211163) (lf 1117012562409209946) (lf 105015911211163) (lf 105015911211163)) (node (lf 57181383442468) (lf 7453160220494521352200) (lf 57181383442468) (lf 57181383442468)) (lf 98959670804491))) (node (node (node (lf 11074084997) (lf 702645111598841880) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 9150666023434607001652) (lf 12148056227) (lf 12148056227)) (node (lf 58829979623499) (lf 134702523645972) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023603) (lf 6051207677487115059220) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 8265123213309972791320) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292621) (lf 9150503897146556252218) (lf 97318390292621) (lf 97318390292621)) (node (lf 48384216432660) (lf 1130496976098770982) (lf 48384216432660) (lf 48384216432660)) (node (lf 3318163) (lf 909809593470238742) (lf 3318163) (lf 3318163))) (node (node (lf 10671546515) (lf 8855464061865049227292) (lf 10671546515) (lf 10671546515)) (node (lf 3959840787) (lf 9150539935839179931724) (lf 3959840787) (lf 3959840787)) (node (lf 14832853205) (lf 134702925938750) (lf 14832853205) (lf 14832853205)) (node (lf 3195211) (lf 909828291207708714) (lf 3195211) (lf 3195211))) (node (node (lf 6375596055) (lf 9150611975841031946284) (lf 6375596055) (lf 6375596055)) (node (lf 4362592287) (lf 1117018059967348836) (lf 4362592287) (lf 4362592287)) (node (lf 66528037642341) (lf 747672310303211528) (lf 66528037642341) (lf 66528037642341)) (lf 6845546507))) (node (node (node (lf 1188963496839159814) (lf 9150359763266782461976) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 10847144907794593103878) (lf 105559961894966) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 1130493676490096662) (lf 44535388872717) (lf 44535388872717)) (node (lf 974951) (lf 828753600833699860) (lf 974951) (lf 974951))) (node (node (lf 10403111059) (lf 1080947480969691160) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 1026922976736215098) (lf 7449468971) (lf 7449468971)) (node (lf 2023647) (lf 1130534359494672422) (lf 2023647) (lf 2023647)) (node (lf 3211535) (lf 7231889373497756303386) (lf 3211535) (lf 3211535))) (node (node (lf 119309428007061) (lf 9150395803058917769260) (lf 119309428007061) (lf 119309428007061)) (node (lf 9002839869819446395028) (lf 8265123246295321624660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376087583) (lf 16442523728) (lf 6376087583) (lf 6376087583)) (node (lf 3309923) (lf 909823888732012592) (lf 3309923) (lf 3309923))) (node (node (lf 15100797081) (lf 1116991671687888948) (lf 15100797081) (lf 15100797081)) (node (lf 4362584112) (lf 1103473177297993736) (lf 4362584112) (lf 4362584112)) (node (lf 1080994217999302828) (lf 74773770665992) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 105560230330379))) (node (node (node (lf 81000834017453136196747268) (lf 981868287690719256) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 96768164659336) (lf 1080980466318344246) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465227) (lf 1130493676758532122) (lf 5436465227) (lf 5436465227)) (node (lf 2105595) (lf 7969903248337021779988) (lf 2105595) (lf 2105595))) (node (node (lf 83418980732527781374738436) (lf 954848888547098652) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416622125) (lf 8265096213702441074752) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564368537) (lf 1103486374122078256) (lf 14564368537) (lf 14564368537)) (node (lf 3326231) (lf 828753601907441700) (lf 3326231) (lf 3326231))) (node (node (lf 102814874558611) (lf 7822284272944942678060) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526425) (lf 1080980466318491732) (lf 12953526425) (lf 12953526425)) (node (lf 17248821465) (lf 7453115184498247565320) (lf 17248821465) (lf 17248821465)) (node (lf 864776894657298443) (lf 1071967774337515594) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 1008911880251703440) (lf 7822338320538517733428) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 6644392003) (lf 1130525561388253192) (lf 6644392003) (lf 6644392003)) (node (lf 1974385) (lf 8781316788803793485836) (lf 1974385) (lf 1974385)) (lf 1117009263874179079))))) (node (node (node (node (node (lf 286725) (lf 119853881704459) (lf 286725) (lf 286725)) (node (lf 3422855203) (lf 8855355988668131672116) (lf 3422855203) (lf 3422855203)) (node (lf 55531042021443) (lf 1103463281961631756) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129789796432) (lf 8781325796003048243212) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 112710479093893) (lf 1080947480969265176) (lf 112710479093893) (lf 112710479093893)) (node (lf 32438747504683) (lf 119853881704502) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449862223) (lf 138001058578458) (lf 7449862223) (lf 7449862223)) (node (lf 2105565) (lf 6272586621870053474326) (lf 2105565) (lf 2105565))) (node (node (lf 99516339626131) (lf 1080949679992520732) (lf 99516339626131) (lf 99516339626131)) (node (lf 11215908654132681342992) (lf 9150539929242110165056) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711884953) (lf 134701986218032) (lf 16711884953) (lf 16711884953)) (node (lf 3293467) (lf 909828290805055524) (lf 3293467) (lf 3293467))) (node (node (lf 120409073901723) (lf 8855301941074556616748) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 8412724223781565628506) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 6272559592575707807752) (lf 7181492323) (lf 7181492323)) (node (lf 85768752300043) (lf 909831583702794302) (lf 85768752300043) (lf 85768752300043)))) (node (node (node (lf 1409359877) (lf 131948912361483) (lf 1409359877) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 1008905279691817012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 1130525561656688652) (lf 125908377182341) (lf 125908377182341)) (node (lf 811059) (lf 909828289194442764) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590002182) (lf 8265060162915189489688) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102266259726498) (lf 136347495776310) (lf 102266259726498) (lf 102266259726498)) (node (lf 14295916691) (lf 138001058660388) (lf 14295916691) (lf 14295916691)) (node (lf 17248952513) (lf 8781415873493153955862) (lf 17248952513) (lf 17248952513))) (node (node (lf 7822230218758660702340) (lf 954848889755303964) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174817457) (lf 1080969471202213952) (lf 16174817457) (lf 16174817457)) (node (lf 50033282596890) (lf 134704671424600) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244337) (lf 101166210678822) (lf 3244337) (lf 3244337))) (node (node (lf 86322065875085) (lf 8412697176895033917484) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998013082) (lf 1026943867457142880) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1099004218327990436) (lf 6272586614173472079880) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 98963160465419))) (node (node (node (lf 11074183301) (lf 774702702415675416) (lf 11074183301) (lf 11074183301)) (node (lf 11611185285) (lf 1008908577555300406) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385855918090) (lf 1103492969312894996) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859763) (lf 7453160227091591118868) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 8412724187497681911832) (lf 11879456905) (lf 11879456905)) (node (lf 1062946280693907620) (lf 8855392020763685584954) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002018649834406036) (lf 1103486373450989606) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227913) (lf 6125057707475405668378) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346057) (lf 1080949679992946716) (lf 48929945346057) (lf 48929945346057)) (node (lf 12550824083) (lf 1008918473562914892) (lf 12550824083) (lf 12550824083)) (node (lf 15101304989) (lf 1103500669115629636) (lf 15101304989) (lf 15101304989)) (node (lf 3342673) (lf 7969903260431649685546) (lf 3342673) (lf 3342673))) (node (node (lf 1826975) (lf 9150666019036560490540) (lf 1826975) (lf 1826975)) (node (lf 4228309023) (lf 136347495776358) (lf 4228309023) (lf 4228309023)) (node (lf 58830516477995) (lf 8781442887394336833544) (lf 58830516477995) (lf 58830516477995)) (lf 1026922976333217803))) (node (node (node (lf 221195) (lf 8043591147639215128600) (lf 221195) (lf 221195)) (node (lf 12416508069) (lf 981896874993221686) (lf 12416508069) (lf 12416508069)) (node (lf 112713566560397) (lf 134702523662358) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528373178456) (lf 7231916391796985692180) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 7748434236364146507923) (lf 774704904928591900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 1080966172667363386) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769429) (lf 1103492970789290026) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178773) (lf 7453277323980437848090) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 1008900880973873196) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 9150566961834990714964) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967070879) (lf 1103512765085892696) (lf 14967070879) (lf 14967070879)) (node (lf 3285391) (lf 8781623053369664536624) (lf 3285391) (lf 3285391))) (node (node (lf 12953297041) (lf 8855274923874838855732) (lf 12953297041) (lf 12953297041)) (node (lf 106115691389105) (lf 134702523547656) (lf 106115691389105) (lf 106115691389105)) (node (lf 7584211047) (lf 6124985642184786214924) (lf 7584211047) (lf 7584211047)) (lf 1117004865827602443)))) (node (node (node (node (lf 155659) (lf 1026943867054456839) (lf 155659) (lf 155659)) (node (lf 6644097059) (lf 8412670159695316156468) (lf 6644097059) (lf 6644097059)) (node (lf 11953940561512599404548) (lf 1103472078054785036) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132507192107185) (lf 7010456379322219577356) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 918820095555379332) (lf 837753100688637976) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 58827831894059) (lf 123152148201526) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396644407632502292496) (lf 137999044706330) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1153058959936815324) (lf 6125057705276382412822) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 99516339658901) (lf 837755299711893532) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702701) (lf 981890278997311552) (lf 11879702701) (lf 11879702701)) (node (lf 14564368537) (lf 1103503966308384816) (lf 14564368537) (lf 14564368537)) (node (lf 3211559) (lf 909817291662245924) (lf 3211559) (lf 3211559))) (node (node (lf 981886983952629915) (lf 8412634126500250615852) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 32439015923739) (lf 9150593986731289870426) (lf 32439015923739) (lf 32439015923739)) (node (lf 106993846205060452603936802) (lf 666607517010395144) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 837764092583575563) (lf 1071961172301643838) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 2483134469) (lf 136347495776263) (lf 2483134469) (lf 2483134469)) (node (lf 29140078338053) (lf 8855464075059188760628) (lf 29140078338053) (lf 29140078338053)) (node (lf 1777801) (lf 1130485979774369812) (lf 1777801) (lf 1777801)) (node (lf 2056437) (lf 909804095912099852) (lf 2056437) (lf 2056437))) (node (node (lf 11678236816) (lf 9150503878454858579992) (lf 11678236816) (lf 11678236816)) (node (lf 24741897609229) (lf 8265006138411358617658) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1103500666968145956) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 8781442895090918227990) (lf 3187075) (lf 3187075))) (node (node (lf 84022336846697872777953286) (lf 9150566931048665137180) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 9150666030031676768320) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 138004682702958) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 909818389563260966) (lf 3350935) (lf 3350935))) (node (node (lf 14832345229) (lf 9150566939844758159404) (lf 14832345229) (lf 14832345229)) (node (lf 35738356244535) (lf 1080987063388258400) (lf 35738356244535) (lf 35738356244535)) (node (lf 65427989127207) (lf 693629114774667272) (lf 65427989127207) (lf 65427989127207)) (lf 102258474139659))) (node (node (node (lf 188423) (lf 7822194189957278826520) (lf 188423) (lf 188423)) (node (lf 15369281669) (lf 1080966172666970166) (lf 15369281669) (lf 15369281669)) (node (lf 14631403723) (lf 1103503964429336596) (lf 14631403723) (lf 14631403723)) (node (lf 2007269) (lf 6272586620770541846548) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 9150593950447406153752) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 8855419042361449857082) (lf 1433647) (lf 1433647)) (node (lf 1777875) (lf 134701315129382) (lf 1777875) (lf 1777875)) (node (lf 3178765) (lf 6272640667264605274138) (lf 3178765) (lf 3178765))) (node (node (lf 84122774184073) (lf 6862999537914772619308) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557179412) (lf 1026932872072429644) (lf 3557179412) (lf 3557179412)) (node (lf 1826911) (lf 1130525565817438282) (lf 1826911) (lf 1826911)) (node (lf 3277145) (lf 93465468338218) (lf 3277145) (lf 3277145))) (node (node (lf 12819095703) (lf 954862082686631988) (lf 12819095703) (lf 12819095703)) (node (lf 864796144299262110) (lf 1130480481410842632) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 58830449360938) (lf 1071957875511640072) (lf 58830449360938) (lf 58830449360938)) (lf 1080966172666970119))) (node (node (node (lf 24740152582149) (lf 810731502924365848) (lf 24740152582149) (lf 24740152582149)) (node (lf 12416508041) (lf 1080976068271767606) (lf 12416508041) (lf 12416508041)) (node (lf 130305886822541) (lf 137998776270870) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153058410315284696) (lf 972878684514615316) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 29139004497941) (lf 8264952078723155656732) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226795) (lf 8265060184905422045248) (lf 12819226795) (lf 12819226795)) (node (lf 1549304248956297300) (lf 1130522265135022122) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3293461) (lf 7453340374375221149722) (lf 3293461) (lf 3293461))) (node (node (lf 85231410240267290920763402) (lf 1080958476085542956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 531454995955236886) (lf 8855446078252865290324) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 53332622901328) (lf 1130534363252768862) (lf 53332622901328) (lf 53332622901328)) (node (lf 3187075) (lf 909834889216999492) (lf 3187075) (lf 3187075))) (node (node (lf 15100747921) (lf 8043645206227906461748) (lf 15100747921) (lf 15100747921)) (node (lf 12953526449) (lf 1103489669972656136) (lf 12953526449) (lf 12953526449)) (node (lf 110620845065368920025317422) (lf 7010429357724455305228) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1008922871206674443)))) (node (node (node (node (lf 548899) (lf 123152416636939) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 9150539922645040398388) (lf 11476967587) (lf 11476967587)) (node (lf 15369609413) (lf 1130496974353940492) (lf 15369609413) (lf 15369609413)) (node (lf 132507124990128) (lf 828753600296828940) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 139275) (lf 7822284261949826400280) (lf 139275) (lf 139275)) (node (lf 90068884532267569981440010) (lf 125351171489846) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396716473473078755344) (lf 1130534358689366042) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7919747166) (lf 828753600967917590) (lf 7919747166) (lf 7919747166))) (node (node (lf 117110136316053) (lf 8043645193033766928412) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686383) (lf 1008911876761583680) (lf 16174686383) (lf 16174686383)) (node (lf 1794139) (lf 1103512762401538096) (lf 1794139) (lf 1794139)) (node (lf 3326247) (lf 828759099599880230) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 8043735273822407524396) (lf 15944730714125) (lf 15944730714125)) (node (lf 32438948806682) (lf 9150612001129799385178) (lf 32438948806682) (lf 32438948806682)) (node (lf 57731139264549) (lf 6272568599774962565128) (lf 57731139264549) (lf 57731139264549)) (node (lf 1080958476085461003) (lf 1071975465952673872) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 4630814725) (lf 7084252369413516525592) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 1116991671688282164) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 50033081294923) (lf 1130496974890811412) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056439) (lf 8781559983183671934988) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 954846691000483864) (lf 5435957261) (lf 5435957261)) (node (lf 24741830492172) (lf 8855301948771138011194) (lf 24741830492172) (lf 24741830492172)) (node (lf 48384216547396) (lf 137999715991588) (lf 48384216547396) (lf 48384216547396)) (node (lf 3252619) (lf 7453340372176197894166) (lf 3252619) (lf 3252619))) (node (node (lf 10256632915856606773254) (lf 8855446047466539712540) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557187603) (lf 954875278034370636) (lf 3557187603) (lf 3557187603)) (node (lf 9224362949183415074970) (lf 1103500668712976446) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260741) (lf 8781559997477323096102) (lf 3260741) (lf 3260741))) (node (node (lf 4228112411) (lf 8855446056262632734764) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211743) (lf 9150666047623862812768) (lf 35738356211743) (lf 35738356211743)) (node (lf 62129454243941) (lf 6494001586253917896712) (lf 62129454243941) (lf 62129454243941)) (lf 125351036895239))) (node (node (node (lf 9739988966106397196292) (lf 774702705636900888) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 981890277923356726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921925) (lf 1103512760522489876) (lf 44535388921925) (lf 44535388921925)) (node (lf 991351) (lf 7231862348601457147924) (lf 991351) (lf 991351))) (node (node (lf 10403094675) (lf 9150611964845915668504) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 1008908578226700346) (lf 7449485359) (lf 7449485359)) (node (lf 1777815) (lf 1130525563401519142) (lf 1777815) (lf 1777815)) (node (lf 3293453) (lf 747682205907861530) (lf 3293453) (lf 3293453))) (node (node (lf 119309428007063) (lf 8264952087519248678956) (lf 119309428007063) (lf 119309428007063)) (node (lf 101716973625493) (lf 1117004865827815500) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510338127) (lf 134704670638160) (lf 6510338127) (lf 6510338127)) (node (lf 3244383) (lf 1071957878195994672) (lf 3244383) (lf 3244383))) (node (node (lf 12953313437) (lf 98962892046388) (lf 12953313437) (lf 12953313437)) (node (lf 105565935485086) (lf 1130488177992351752) (lf 105565935485086) (lf 105565935485086)) (node (lf 15906676941) (lf 8191264170624869285896) (lf 15906676941) (lf 15906676941)) (lf 981890277923356683))) (node (node (node (lf 80999653353768227677749252) (lf 864774695634255896) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416589961) (lf 1026937269984591926) (lf 12416589961) (lf 12416589961)) (node (lf 1062970472097464460) (lf 134700241584150) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1153058410180837560) (lf 7453367392674450538516) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 46732801187861) (lf 8855247889082935050268) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 8855355995265201438784) (lf 16040583343) (lf 16040583343)) (node (lf 15101272277) (lf 1130534359763107882) (lf 15101272277) (lf 15101272277)) (node (lf 3227927) (lf 909811794104107034) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 837764095804915756) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416622745) (lf 8855464092651374805076) (lf 12416622745) (lf 12416622745)) (node (lf 15101321437) (lf 5534653800828964536328) (lf 15101321437) (lf 15101321437)) (node (lf 774704900767711243) (lf 972888582535184458) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 1008893188419813520) (lf 864790091615698996) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 5033730115) (lf 137997836746760) (lf 5033730115) (lf 5033730115)) (node (lf 16108085422) (lf 7969660049559096819724) (lf 16108085422) (lf 16108085422)) (lf 116555346771979)))) (node (node (node (node (lf 1335443) (lf 125351439925259) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 8855419039062914973748) (lf 12013854883) (lf 12013854883)) (node (lf 15369543813) (lf 1130507969470382092) (lf 15369543813) (lf 15369543813)) (node (lf 974947) (lf 7453277316283856453644) (lf 974947) (lf 974947))) (node (node (lf 647185) (lf 864774698184474648) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 7114375222) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6107586579) (lf 1130496975964553252) (lf 6107586579) (lf 6107586579)) (node (lf 17249018097) (lf 8781397859094644441110) (lf 17249018097) (lf 17249018097))) (node (node (lf 117110136283269) (lf 9150449837458353291292) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174686381) (lf 1026926275271098432) (lf 16174686381) (lf 16174686381)) (node (lf 50033349713947) (lf 134703731900490) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260715) (lf 909828290939273254) (lf 3260715) (lf 3260715))) (node (node (lf 1946320908) (lf 954857686116761644) (lf 1946320908) (lf 1946320908)) (node (lf 102816351084699) (lf 1080983764853407834) (lf 102816351084699) (lf 102816351084699)) (node (lf 55531914428452) (lf 675614716265152520) (lf 55531914428452) (lf 55531914428452)) (lf 837768490630152203))) (node (node (node (lf 13221568645) (lf 702645111867277336) (lf 13221568645) (lf 13221568645)) (node (lf 15369281699) (lf 864793387331960886) (lf 15369281699) (lf 15369281699)) (node (lf 58829979639883) (lf 138001058529300) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056419) (lf 6124994653782087483412) (lf 2056419) (lf 2056419))) (node (node (lf 9731940489) (lf 8412697165899917639704) (lf 9731940489) (lf 9731940489)) (node (lf 95119232770189) (lf 8265096210403906191418) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 1103478676869480486) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326211) (lf 7969903249436533407766) (lf 3326211) (lf 3326211))) (node (node (lf 86871620378770) (lf 9150611967044938924060) (lf 86871620378770) (lf 86871620378770)) (node (lf 12550840499) (lf 8412697194487219961932) (lf 12550840499) (lf 12550840499)) (node (lf 14832853197) (lf 138001460822078) (lf 14832853197) (lf 14832853197)) (node (lf 3178833) (lf 1071957877793341482) (lf 3178833) (lf 3178833))) (node (node (lf 6375858207) (lf 1080958476085936172) (lf 6375858207) (lf 6375858207)) (node (lf 34638576148511) (lf 1080989262411546724) (lf 34638576148511) (lf 34638576148511)) (node (lf 1621357445551800420) (lf 6494019600652427411464) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 7113981963))) (node (node (node (lf 1122437) (lf 810731499434704920) (lf 1122437) (lf 1122437)) (node (lf 10847144912193109417990) (lf 105560230330422) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 43985633099844) (lf 1130494776001740822) (lf 43985633099844) (lf 43985633099844)) (node (lf 974903) (lf 7453232284685629177876) (lf 974903) (lf 974903))) (node (node (lf 12013723795) (lf 1116976278525526040) (lf 12013723795) (lf 12013723795)) (node (lf 4228243495) (lf 9150611983537613340730) (lf 4228243495) (lf 4228243495)) (node (lf 1826967) (lf 1103478677137915946) (lf 1826967) (lf 1826967)) (node (lf 3244303) (lf 7453250302382673575962) (lf 3244303) (lf 3244303))) (node (node (lf 12416393353) (lf 864785690750533676) (lf 12416393353) (lf 12416393353)) (node (lf 1098977826827436180) (lf 8412697198885266473044) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12913153249393756454942) (lf 16845176912) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3228009) (lf 8781560002974881234992) (lf 3228009) (lf 3228009))) (node (node (lf 15101075615) (lf 7084387492795500675124) (lf 15101075615) (lf 15101075615)) (node (lf 4362584112) (lf 1130494775062216712) (lf 4362584112) (lf 4362584112)) (node (lf 1957999) (lf 1071931485487497224) (lf 1957999) (lf 1957999)) (lf 1080969471201902603))) (node (node (node (lf 112709673787525) (lf 1008889885857595416) (lf 112709673787525) (lf 112709673787525)) (node (lf 101166211170440) (lf 1117009263874179126) (lf 101166211170440) (lf 101166211170440)) (node (lf 6376005711) (lf 1130494776270176282) (lf 6376005711) (lf 6376005711)) (node (lf 2056429) (lf 8191264177221939052564) (lf 2056429) (lf 2056429))) (node (node (lf 83418980840614172431630340) (lf 981870486713974812) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737416605713) (lf 8412670166292385923136) (lf 35737416605713) (lf 35737416605713)) (node (lf 1843417) (lf 1130507971886301232) (lf 1843417) (lf 1843417)) (node (lf 3162395) (lf 7453232293481722200100) (lf 3162395) (lf 3162395))) (node (node (lf 120407060603027) (lf 8043645201829859950636) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711688377) (lf 1117009263874326612) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564942040) (lf 630578719991365640) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 918820090991050763) (lf 130854232637520) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 1008911880117485712) (lf 8043699249423435006004) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 441397848425660483) (lf 134699302060040) (lf 441397848425660483) (lf 441397848425660483)) (node (lf 62129856913489) (lf 6124994649384040972300) (lf 62129856913489) (lf 62129856913489)) (lf 1117009263874179083))))) (node (node (node (node (node (lf 548869) (lf 1080983764853276683) (lf 548869) (lf 548869)) (node (lf 6644080675) (lf 9150503893848021368884) (lf 6644080675) (lf 6644080675)) (node (lf 55531042086981) (lf 1130484879725854732) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129789796400) (lf 6125012663782550487052) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 112711552835717) (lf 1116976278525100056) (lf 112711552835717) (lf 112711552835717)) (node (lf 58827026571307) (lf 1080983764853276726) (lf 58827026571307) (lf 58827026571307)) (node (lf 62127843434573) (lf 1130507970409906202) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007277) (lf 6493947550754970746902) (lf 2007277) (lf 2007277))) (node (node (lf 117108525670547) (lf 1116978477548355612) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124826914795126800) (lf 8265123235300205346880) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101272277) (lf 138000521101360) (lf 15101272277) (lf 15101272277)) (node (lf 3195173) (lf 101166076461092) (lf 3195173) (lf 3195173))) (node (node (lf 120409073868947) (lf 9150449846254446313516) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576115755) (lf 1008926170144309338) (lf 34638576115755) (lf 34638576115755)) (node (lf 6913024067) (lf 6493920521460625080328) (lf 6913024067) (lf 6913024067)) (node (lf 85769020735499) (lf 7969903271426765963326) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 2483101701) (lf 136347495743499) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 8855446060660679245876) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839556) (lf 134699570495500) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 679987) (lf 101164465651724) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 8412634115505134338072) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 1117024657037197366) (lf 1417261) (lf 1417261)) (node (lf 1794259) (lf 1130507971080994852) (lf 1794259) (lf 1794259)) (node (lf 17248821441) (lf 7453277321781414592534) (lf 17248821441) (lf 17248821441))) (node (node (lf 7822230220957683957892) (lf 954848890023739420) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686353) (lf 1116998268758048832) (lf 16174686353) (lf 16174686353)) (node (lf 122610379350219) (lf 138003608961118) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309873) (lf 1071957877524906022) (lf 3309873) (lf 3309873))) (node (node (lf 121506572230797) (lf 981879283612598316) (lf 121506572230797) (lf 121506572230797)) (node (lf 1126002723126591642) (lf 8855464099248444571744) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9003074083391570215076) (lf 6493947543058389352456) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1080962874132037643))) (node (node (node (lf 13221666949) (lf 6862963498122637312024) (lf 13221666949) (lf 13221666949)) (node (lf 15369347237) (lf 1026922976333217846) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385788735498) (lf 1130514567077117972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 675621313334919188) (lf 1728691) (lf 1728691))) (node (node (lf 1450129) (lf 1008889886260592664) (lf 1450129) (lf 1450129)) (node (lf 1062946280693907596) (lf 9150539925943575281722) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9002984002601856041108) (lf 1130507971215212582) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260681) (lf 7453223280784909303834) (lf 3260681) (lf 3260681))) (node (node (lf 48929945329673) (lf 1116978477548781596) (lf 48929945329673) (lf 48929945329673)) (node (lf 1482805) (lf 1008918473831350348) (lf 1482805) (lf 1482805)) (node (lf 14832804045) (lf 1103512763743715396) (lf 14832804045) (lf 14832804045)) (node (lf 3342675) (lf 8191264189316566958122) (lf 3342675) (lf 3342675))) (node (node (lf 10671579287) (lf 837768490630168628) (lf 10671579287) (lf 10671579287)) (node (lf 96111964126363120197550110) (lf 1117024657037197414) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 60480320979018) (lf 855785093397463048) (lf 60480320979018) (lf 60480320979018)) (lf 102261426962443))) (node (node (node (lf 352267) (lf 8264952076524132401176) (lf 352267) (lf 352267)) (node (lf 11208532105) (lf 1008918473160097846) (lf 11208532105) (lf 11208532105)) (node (lf 121509793849485) (lf 138001058545686) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121139304) (lf 7453277320681902964756) (lf 8121139304) (lf 8121139304))) (node (node (lf 1220629) (lf 9150359765465805717532) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 1116994970223198266) (lf 12819243183) (lf 12819243183)) (node (lf 53332287332377) (lf 1130514568553513002) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195157) (lf 792718202181648410) (lf 3195157) (lf 3195157))) (node (node (lf 50029725442067) (lf 1026915279751790636) (lf 50029725442067) (lf 50029725442067)) (node (lf 65425170161703) (lf 8412724220483030745172) (lf 65425170161703) (lf 65425170161703)) (node (lf 123160269373598) (lf 1130534362850115672) (lf 123160269373598) (lf 123160269373598)) (node (lf 3309935) (lf 909831590682116158) (lf 3309935) (lf 3309935))) (node (node (lf 15100780689) (lf 9150422829054728552500) (lf 15100780689) (lf 15100780689)) (node (lf 12953575609) (lf 138001058430984) (lf 12953575609) (lf 12953575609)) (node (lf 7449960551) (lf 6272559594774731063308) (lf 7449960551) (lf 7449960551)) (lf 981901273039798279)))) (node (node (node (node (lf 286731) (lf 1026943867054456843) (lf 286731) (lf 286731)) (node (lf 3422904355) (lf 954862083894837300) (lf 3422904355) (lf 3422904355)) (node (lf 11953940565910645915652) (lf 1130493675819008012) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 141303419363505) (lf 7453178237092054122508) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 918828891648401540) (lf 8855274908481676066840) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90067113590792198824411146) (lf 123152416636982) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716465226540220432) (lf 1130525562596212762) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7986864223) (lf 7453223278585886048278) (lf 7986864223) (lf 7986864223))) (node (node (lf 117108525703317) (lf 8855274910680699322396) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783085) (lf 9150566950839874437184) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950553) (lf 1130525564072607792) (lf 16711950553) (lf 16711950553)) (node (lf 3227943) (lf 8781559996377811468324) (lf 3227943) (lf 3227943))) (node (node (lf 981886983818403986) (lf 918828888829296684) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34088820293674) (lf 1026940568653824090) (lf 34088820293674) (lf 34088820293674)) (node (lf 15369789603) (lf 8781316786604770230280) (lf 15369789603) (lf 15369789603)) (node (lf 954857684640038923) (lf 111057654382666) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 4630618117) (lf 136347495776267) (lf 4630618117) (lf 4630618117)) (node (lf 55528894341157) (lf 9150611980239078457396) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564237449) (lf 1103472078591655956) (lf 14564237449) (lf 14564237449)) (node (lf 2007267) (lf 7969903243938975268876) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 8043735262827291246616) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 8412580091001303466042) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972369429) (lf 1103503965503078436) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195139) (lf 855785094336987158) (lf 3195139) (lf 3195139))) (node (node (lf 10256524826167014998022) (lf 8412724189696705167388) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3691421747) (lf 8043735291414593568844) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029675210) (lf 1103492972131467326) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178821) (lf 7969903258232626429990) (lf 3178821) (lf 3178821))) (node (node (lf 990878240020267148) (lf 8412724198492798189612) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35738356244511) (lf 1117015860944093280) (lf 35738356244511) (lf 35738356244511)) (node (lf 61029808365607) (lf 7969687068957837836296) (lf 61029808365607) (lf 61029808365607)) (lf 105557411676171))) (node (node (node (lf 319495) (lf 8043555118842196099096) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 1116994970222805046) (lf 125906229502117) (lf 125906229502117)) (node (lf 14631403723) (lf 1130525562193559572) (lf 14631403723) (lf 14631403723)) (node (lf 2007253) (lf 6493947549655459119124) (lf 2007253) (lf 2007253))) (node (node (lf 5570207763) (lf 1026904284770107416) (lf 5570207763) (lf 5570207763)) (node (lf 3288719403) (lf 9150566947541339553850) (lf 3288719403) (lf 3288719403)) (node (lf 1827033) (lf 137999850012710) (lf 1827033) (lf 1827033)) (node (lf 3195149) (lf 6494001596149522546714) (lf 3195149) (lf 3195149))) (node (node (lf 101715094462613) (lf 7527082324569524437036) (lf 101715094462613) (lf 101715094462613)) (node (lf 29140413874196) (lf 8855464088253328293964) (lf 29140413874196) (lf 29140413874196)) (node (lf 53332690034767) (lf 134703731245130) (lf 53332690034767) (lf 53332690034767)) (node (lf 3342681) (lf 1071950177185366058) (lf 3342681) (lf 3342681))) (node (node (lf 14966579351) (lf 981883680853508148) (lf 14966579351) (lf 14966579351)) (node (lf 105565935583406) (lf 1103463281693196296) (lf 105565935583406) (lf 105565935583406)) (node (lf 16175177957) (lf 7453340364479616499720) (lf 16175177957) (lf 16175177957)) (lf 1080966172666970123))) (node (node (node (lf 42334217707533) (lf 8855247886883911794712) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416589989) (lf 1117004865827602486) (lf 12416589989) (lf 12416589989)) (node (lf 1062970472097464516) (lf 1103500666028621846) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1153058410315284664) (lf 999900282278887444) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46731190542357) (lf 8412526031313100505116) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452267) (lf 8412634137495366893632) (lf 16040452267) (lf 16040452267)) (node (lf 1549291054346960920) (lf 1130525563669954602) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3326229) (lf 909811792493494298) (lf 3326229) (lf 3326229))) (node (node (lf 85232590831888008332066826) (lf 1116987273641377836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 9150593983432754987092) (lf 12953526453) (lf 12953526453)) (node (lf 6510329944) (lf 134706147213416) (lf 6510329944) (lf 6510329944)) (node (lf 3219847) (lf 107764488208452) (lf 3219847) (lf 3219847))) (node (node (lf 15101075609) (lf 8265006135112823734324) (lf 15101075609) (lf 15101075609)) (node (lf 17248559289) (lf 1103492968507588616) (lf 17248559289) (lf 17248559289)) (node (lf 1966319) (lf 7231790286609372577804) (lf 1966319) (lf 1966319)) (lf 1026937269984591879)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080987063388209163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 8265123228703135580212) (lf 12013838499) (lf 12013838499)) (node (lf 13758931077) (lf 1103478675124649996) (lf 13758931077) (lf 13758931077)) (node (lf 1153054011731837104) (lf 7453232280287582666764) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 139271) (lf 8043645190834743672856) (lf 139271) (lf 139271)) (node (lf 102816082665643) (lf 125351439925302) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 1103473179177041956) (lf 1728595) (lf 1728595)) (node (lf 7919747134) (lf 7453232285785140805654) (lf 7919747134) (lf 7919747134))) (node (node (lf 99516339626117) (lf 8265006121918684200988) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607919) (lf 8855446067257749012544) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232909905995) (lf 1130534360165761072) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162411) (lf 7453277330577507614758) (lf 3162411) (lf 3162411))) (node (node (lf 1946370068) (lf 8265096202707324796972) (lf 1946370068) (lf 1946370068)) (node (lf 105015911276715) (lf 119853881802842) (lf 105015911276715) (lf 105015911276715)) (node (lf 57731139018789) (lf 6493929528659879837704) (lf 57731139018789) (lf 57731139018789)) (node (lf 1116987273641295879) (lf 1071975465952804952) (lf 1116987273641295879) (lf 1116987273641295879)))) (node (node (node (lf 9463472261) (lf 7822122132363240767512) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 1080962874132480052) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 50032947060803) (lf 1103478675661520916) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023651) (lf 76972793921548) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 8855392002071987912728) (lf 3288473609) (lf 3288473609)) (node (lf 26391299260428) (lf 9150449853951027707962) (lf 26391299260428) (lf 26391299260428)) (node (lf 48384216547348) (lf 1103512761596231716) (lf 48384216547348) (lf 48384216547348)) (node (lf 3260675) (lf 7453367393773962166294) (lf 3260675) (lf 3260675))) (node (node (lf 10268893331) (lf 9150593952646429409308) (lf 10268893331) (lf 10268893331)) (node (lf 3959873587) (lf 954875278302806092) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956382669815962) (lf 1130522266477199422) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3342661) (lf 7453277332776530870314) (lf 3342661) (lf 3342661))) (node (node (lf 6375596059) (lf 9150593961442522431532) (lf 6375596059) (lf 6375596059)) (node (lf 4362592311) (lf 125351439941732) (lf 4362592311) (lf 4362592311)) (node (lf 66527500755045) (lf 828753600028393480) (lf 66527500755045) (lf 66527500755045)) (lf 125351036895243))) (node (node (node (lf 1188959098322862084) (lf 774702705905336344) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1368103) (lf 1008911876090232886) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1130534358286712852) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147495) (lf 7453223277486374420500) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 1080947480969658392) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 8855446063959214129210) (lf 3154468903) (lf 3154468903)) (node (lf 1827027) (lf 134701315325990) (lf 1827027) (lf 1827027)) (node (lf 3326221) (lf 8781397861293667696666) (lf 3326221) (lf 3326221))) (node (node (lf 10268876937) (lf 8412526040109193527340) (lf 10268876937) (lf 10268876937)) (node (lf 1098979476296319140) (lf 1117004865827848268) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510338079) (lf 138003205521488) (lf 6510338079) (lf 6510338079)) (node (lf 3318163) (lf 7453340386469849055280) (lf 3318163) (lf 3318163))) (node (node (lf 15100797085) (lf 98963160481844) (lf 15100797085) (lf 15100797085)) (node (lf 105015844126878) (lf 1103472077786349576) (lf 105015844126878) (lf 105015844126878)) (node (lf 15906676909) (lf 909801898499457032) (lf 15906676909) (lf 15906676909)) (lf 1008911876090232843))) (node (node (node (lf 81000833945388945089052676) (lf 918817891968008216) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 828759099600830600) (lf 116555078336566) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8707854107422429315212) (lf 137998776467478) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056411) (lf 882786896194338836) (lf 2056411) (lf 2056411))) (node (node (lf 46732801122309) (lf 9150395794262824747036) (lf 46732801122309) (lf 46732801122309)) (node (lf 8781505959783715651750) (lf 9150503900445091135552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777877) (lf 134702523875376) (lf 1777877) (lf 1777877)) (node (lf 3277079) (lf 8781559990880253329434) (lf 3277079) (lf 3277079))) (node (node (lf 102815008792731) (lf 9150422824656682041388) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 9150611997831264501844) (lf 16711622837) (lf 16711622837)) (node (lf 15101321433) (lf 5682227753418909384712) (lf 15101321433) (lf 15101321433)) (node (lf 810733698323546123) (lf 999910180299456586) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 1008911880251736216) (lf 8855301945472603127860) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 5570601027) (lf 1103500665089097736) (lf 5570601027) (lf 5570601027)) (node (lf 16108085422) (lf 8191020978444014092300) (lf 16108085422) (lf 16108085422)) (lf 1080980466318344199)))) (node (node (node (node (lf 10872832132) (lf 1080989262411497483) (lf 10872832132) (lf 10872832132)) (node (lf 15235080355) (lf 9150566944242804670516) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 1130514566540247052) (lf 125908377247941) (lf 125908377247941)) (node (lf 974931) (lf 792710505600253964) (lf 974931) (lf 974931))) (node (node (lf 385055) (lf 864774698452910104) (lf 385055) (lf 385055)) (node (lf 95669055742114) (lf 131948912361526) (lf 95669055742114) (lf 95669055742114)) (node (lf 12470404363979179180050) (lf 1103478676735262756) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 17249018081) (lf 6494019608349008805910) (lf 17249018081) (lf 17249018081))) (node (node (lf 6641530511650192507012) (lf 8265060165114212745244) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607917) (lf 8855464081656258527296) (lf 132504104607917) (lf 132504104607917)) (node (lf 51683154083914) (lf 138002266783818) (lf 51683154083914) (lf 51683154083914)) (node (lf 3309867) (lf 101166210482214) (lf 3309867) (lf 3309867))) (node (node (lf 10537361557) (lf 8855392013067104190508) (lf 10537361557) (lf 10537361557)) (node (lf 855786745484361882) (lf 1117012562409242714) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 125909316706469) (lf 8781325793804024987656) (lf 125909316706469) (lf 125909316706469)) (lf 864790088797028363))) (node (node (node (lf 10000375941) (lf 8855139800492854706200) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 918836583665713206) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979607107) (lf 1103486372243030036) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056403) (lf 6272568606372032331796) (lf 2056403) (lf 2056403))) (node (node (lf 1187981) (lf 981868288764755992) (lf 1187981) (lf 1187981)) (node (lf 97318390243469) (lf 8412670162993851039802) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237781) (lf 1130500274633703462) (lf 121510599237781) (lf 121510599237781)) (node (lf 3350935) (lf 8191264178321450680342) (lf 3350935) (lf 3350935))) (node (node (lf 1253401) (lf 85769021341724) (lf 1253401) (lf 1253401)) (node (lf 12148170915) (lf 981896875798642764) (lf 12148170915) (lf 12148170915)) (node (lf 14832853149) (lf 1103512763341062206) (lf 14832853149) (lf 14832853149)) (node (lf 3211601) (lf 7453340383171314171946) (lf 3211601) (lf 3211601))) (node (node (lf 1302683) (lf 1116987273641771052) (lf 1302683) (lf 1302683)) (node (lf 4228341815) (lf 1117018059967381604) (lf 4228341815) (lf 4228341815)) (node (lf 1621361844068098148) (lf 7453250292487068925960) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 131948911968263))) (node (node (node (lf 1187977) (lf 7084360455804573614104) (lf 1187977) (lf 1187977)) (node (lf 88859811120685952352403462) (lf 1080969471201902646) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 43985633099788) (lf 1130496975025029142) (lf 43985633099788) (lf 43985633099788)) (node (lf 7986798647) (lf 7231889370199221420052) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 9150666008041444212760) (lf 14161207443) (lf 14161207443)) (node (lf 7449468967) (lf 102261695758394) (lf 7449468967) (lf 7449468967)) (node (lf 2023575) (lf 1130500274902138922) (lf 2023575) (lf 2023575)) (node (lf 3260687) (lf 765696604417376282) (lf 3260687) (lf 3260687))) (node (node (lf 14563877001) (lf 918828887084285996) (lf 14563877001) (lf 14563877001)) (node (lf 1098979476296204436) (lf 981901273845153876) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101321435) (lf 134706147213392) (lf 15101321435) (lf 15101321435)) (node (lf 3309929) (lf 972874282441506864) (lf 3309929) (lf 3309929))) (node (node (lf 10537345169) (lf 8264979113515059462196) (lf 10537345169) (lf 10537345169)) (node (lf 532542) (lf 1130496974085505032) (lf 532542) (lf 532542)) (node (lf 62129856929895) (lf 5534689831825006821388) (lf 62129856929895) (lf 62129856929895)) (lf 1026932871938015243))) (node (node (node (lf 112710479126669) (lf 1026904284635512856) (lf 112710479126669) (lf 112710479126669)) (node (lf 101166882275464) (lf 1008926169741606966) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449747535) (lf 1130496975293464602) (lf 7449747535) (lf 7449747535)) (node (lf 2056413) (lf 909808495569223700) (lf 2056413) (lf 2056413))) (node (node (lf 86321931657363) (lf 1008892084880850972) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446957) (lf 954868680964603968) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711950553) (lf 1103489672657010736) (lf 16711950553) (lf 16711950553)) (node (lf 3195163) (lf 7453250307880231714852) (lf 3195163) (lf 3195163))) (node (node (lf 120409073885339) (lf 8265006130714777223212) (lf 120409073885339) (lf 120409073885339)) (node (lf 136902151184537) (lf 1080980466318524500) (lf 136902151184537) (lf 136902151184537)) (node (lf 1859683) (lf 8781280757807751200776) (lf 1859683) (lf 1859683)) (node (lf 954848888546885643) (lf 118759604682840) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 1335331) (lf 8265060178308352278580) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 137997836943368) (lf 1613893) (lf 1613893)) (node (lf 62129856913457) (lf 6272568601973985820684) (lf 62129856913457) (lf 62129856913457)) (lf 1008926169741606923))))))
set_option maxRecDepth 524288 in
private def p36501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6cc0dd8677190a1d8c69346ad860242241768679079e0f640e19037090642846708009183641c4642903721120bb467085c320ee120c03490a105aa19f433d86171a4602ec30086ac981f0aa460750a99546179454e5077a11642b2816c02500a51d8e8519058860342a484587630602419c665501f8ede1b3a401d02d060d0c0681b83010ec619dc2d584511aa11ab6104804f0cf219dc5ce90c10d5a1c8483b830a8ec707348188301211640dc3b18c7d0b56324a3b1d0370ec60c04845901f1005430e05d8cce9007170c40184dd19a9407e81b8301075616c480f8698a1831b6438b80a502d60a5285fc4dd1ab141e626e8c24a03f0c0481b87630b86200e33e867b0cee146c2f2861317391d8e0e69031211a0c0481b90a105aa422c33c8677197631fc027845109ba1d8c6738cef090606dc05286d90d5a1c841e783d90bca0c2a358c04101150c060e69031206e428416a908b0cee114426e8301215232ec6778c7f19ce12140348763009e13746778679036e41e426e8cef0a3606dc034804f0d6202943b1c0bb19d51ac61538069009e1b6c36e86b10d6a1bfc39d870f04b6004400a901f02de11040c9845300e6024460a4301839a1374818903721420b5484583010ec6170c8488c7d10063352848c067009e0824855907b85221c345cbc76f0e31200e81b908b2142073418087630b8619dc28d8b968ec7019c0e684dd0cee11448188c8b199635340db8485217e41ea180c06709ba19dc228903105aa1d8c30085ff0602200c6458ccb1a9a06dc02790ab090a40ea414d0910e1d200e33b85c31ab220a402790c3100520a62418d5900ce20a435a870f21563362414c6dd014a06dc646476389ba40c416a90c10906170c2f687630d6a1c3c4148cd5218b013c85548298cfa19ec309867710522e7485590c38a3631f2860c06709ba19dc228903105aa322c6658d4d009e42ac24281b70e1e1ad436e80a5217f02ec6a450bd814a01dc85dc6d90eda1b3285cc043011d42de01b808aa16b19e42f08adea16702ec0598c228d7f029435f86e2a1631b7405250a9839a42a2857c1ff054942b681a8cc2a157082412d50a98cf241f2853c01d0549429617682a4a14707a42b350a18cf20f3c1f38cf89abb18042ff8d5c937b26f42f389c0a13f180446b85e711b5002603382ab0166002284ec053000604b2847c0bb08fe423a393c7270149426e03a83050d9e42663b78722a12f1dac37a50959652179c59250938cfa19ec30950918ed61b72847c0a50c021c9e37083090d771aec393400985aa19dc182902f0e42002402686ad18be1c5c22882910b8631aa846c06500ce31fa845c2f1211319e40e183d6a04b06a481250878eda1bc282ac04d20a942160299083814a40a681486c0a1031d94381507f8cf2086c152507d85da0f5a83dc2d1009e19e483cd02f20ef0f641e7507585e20f5a823d0470e1541ce0d9812ca0e3068482c506f8eda1c2a836c76f0dfd41ae1659069842a0a92833c67708a1419605290638dfe41863b786daa0bf070c82ec67920b70b9c1f483d2a0b319e433b818ca0af19e40e183e707a541560689053814a1b74828c6b50dea04ba827c1c920254136069813ca0971bdc3b28710a09304b402986f1208f1db436050458ede1b9a813d0271ac1410e33c83d6a0831be41048259207f1aec389503d8b06171a81dc713014a1aec37050398cf20f3a818c6790cee40c281bcd2d206b19e41f383cea067082412c503181b60642817c305205b0294815c72120531db436c50278cee02ec18287210d5a1b64052847b2041409601f808aa04719dc240902188a2354a80fc679203b029c80dc0a907ad406632d8696a02f19fc31f862d0832130a80ac24b1fc5404e33c867703210f4632a8666879f0f4405583cea023193c20985470985403e32784f90ce1087e10e821f0c914036325850b0cd9402e313852080ff01fc23c500982d2065a803c6550d314016325869d0cd9400e10c801e9ffb192c25084f91ff9400624c85209fff197434c4379821a0de27fec11b09890de6325833d06f20d627fdc64f094213ec2a4810f09893fe6325866c865319e41d183a506860a7a18bc329062e02b27fbc01d0b2118be31e862f1f693fd6176829c9fe70bac14f4ff18932127420580170e5e1db43554fef8c9a168434584c29fdb085c10a83a69fd70e8c1d382151fd30bb414f4fe789ba135c0724fe58d0a150c0fb81f503860fca7f1c65106de0d5a5a9c14b01a6047a5a7cb4f16a616d42dd8b5496a72d642db8b52969f2d445a785b9169919d634f86749fc31db439043a78cf20e9a394c76d0e513f7e3b286f69fbb0cf41ab4219842e08643244fdb8cc219b27ecc0c3038205440f94fd78c22186c7eac2e901593f4e2a184749fa31a8433a4fcf88f612427e6c5510ae13f2e06181c102a207d23a8c76d0ea13f260a58fc781a604820fec54308f107de0fe80a703ed3f1628786749f87192c33a4fc1818e0caa7dfc2e90bed3ef65f8851b17f53eee328824b0b5109061298241003d3ee632c8fb789d619a27dac54b0d193ece21d851e9f6310ec2e54faf8c7e18c47d6c5d91f57150c3464fa988761492071c0e303153e9e32c86689f4b129400f4fa38cd218841a54fa18a1a21ba7cfc337075a0e3a7cec21b05d609827cdc2ff0561) (ReplayFast.packedGroup 6 0x32d61528ce295bf19dc33d867d0cf231fc84990a107e60df40df8191031a41c400e81e9058e0b2c152824705de159c3098adf0cee0efc5428aa5151e2a5c54e90a90aa216dc7cc4adf8cee19e45658ae715aa2b6c56f85510b6e35aa63fc3d90cf231fa1e0cb230cf2321c1e083d918ff32d487b43c186722c8c6439093070e320c169867b0cfa42841f983c118fe423488382c518fa09cc1048bd5052202dc7f0c7171fc20c121e0c3871646321c83f8c8306720bac1778c7d192a013c1e091028f7b0cc41ca43c185a60efc1e087bd211e3232850c6792141440e64a8c830cf619f433c8c8d0c2e43ee3008ae4a1cf082483dd07b206541fe5918c87070e0ce483f8c7d21ce440c87d507fa0fe441e643867d21260b141328c84a12719e48498974a1f70e1c591867b21ce0f641f9837d06f643ea881c677038207140ee8c59191e0d945428551151d43ee1c38c831646321c169833921f642bc385876d0e420c1405d8c8ca1f743ec59183bf190d43ee1c38c831646321c16983390cfa19e44ba8a4b15ce0d9462c813d003a0a9463f82c52122091c64985b715b5439e5918c870cf244145918cb5190d42be0278679206609648578c7ea14332d45594b23870e42848738c82870f0ce41c390a106720e1c33c83cf07ca32121c3c387164632d418c9093877e25aa65ac3bf07622972591ccb505f234f41ee863d0c5a09bc33e85a32126260c58e831d165216d4591509386320df419289c1137216ec4e14cb5870e32d418c909312d532d61c38cb514ba424e1df8d1a996b0e1c1d88d1a870f19e44ba831d06322acc82f91030cf22b94316863d0cfa09bc2d18a4b15b60edc69e85b515bd0ce619c905f070d0ce61c383390c5a190431e867d0cf232d46438c8504de31ec2d18adb045e278c7f19104996b19e465a8a4b21f6424c55950fb86260c8c82bc1bf015932d617c862d0c7a19f433c826f0b46292c56d87c915660df41b7832515ce278c65a8ae48f930edc1ee4387867219e482b83870f9233f487d9105a1ee2aca87dc2a70676337c8188c6319fa441433c8a4b037e43ec1b28265197d1f2688286790cee1f24559837d06f6292c573888d037e06340f48fb915a91f2688286790f9243de1db8a4a8f930bf417d82a7067640c433c87cb0f9231a467190f705520aac6638ca7183a082413990ff052a2fac620871b220205043b586c500a5441633d867907e62acc881ca4b21270edc68d4387990a320c19c9057190e19e41538677220602a4055838718f60aa41578c7f18160a8c177801b192a022c3498c8f0ace424c57282ff03d22aca1c3c33920ae321c64191030cf20a9c132827317aa02dc1c38c7d190e320c16986790f961f2463f82f704120a5438d87190ed61dbc387872320660edc18585fb0bdd440e169867906721f2c3e482a7054231fc154910518f62f5413280b718fa324c10482950e361c643b5876f0e1e1c8c81990ab076e16ac1858c950bf617c282bd0f92142415c64250f784ca09a465382a919f9404e69884831a810cee33c833a870f0854151433b85460a8400e80ab20250ce619d8387072a0ce419b833122060ec488390f714b9441e31686770c8219e44eb8359037e03540c85103854e19dc33c8c7f05460a8410d82cd05c60bbc2288c7d19063254645804f04b201a424187130eae1b8464680bb078202921c3c285070e0efc1d89103190a4414132826f17aa31f46498c83009602dc819870b0eda1c8418586031919440e63d8c850c5a18f433e85a314ba2a5c11790f6870f0efc1c34cb5845e16ec65a50fb85060fb48388c0f18320ab46504387870e0ec487d8227220629741a590f6a207089c31686770c8218d433d867914ba06fc3378191031a2a9406a81e103d20d644418a8f13ae13ac7d150fb8c8243ec7f18a5ca1f718b431e867d13ae0d2c11785a3152d0cee1c8839306760cdc198828521f6440c8508bd5190a441613a827319060aa463d5103854e321c5f59103183a02f40d090b6a2070ab41558ca704e233f287dc6770cf243ec643903118d206fc0c8907101aa307462080b10282440a818c1c72061440e880804b054e014c36086c30eda1dbc38586e72066331c8818c1d055a0aac653826319f9440e33b867921fe310407c8193031a063c0538019011543fe33b867921fd440633b86790046009460e8c4121ff03540d2818ea1f719e487c90a121f6070c1e950fd8902419c64550fb990a43de1b789d6a14343e433c81c921ee42841e950f985ea0b9c18050a1839219e4850831307ad43de0e4867905f20c0487ac2f507ad43ce19b83bf072143c605f9024a1df0cc41c850ed98fe170c64550eb893218a27decfbd17a943a633d867d21c5439e17c867b0cfa0c04872c2f521c7186c2fa50e1890242b286fc0bd216d07360e6813ca1bb05741f380c303e5436e05290610e3143363b68716981f43346078c14a1b319dc86bc45119cd43561ec830aa1a71dac38750d1828204b2867c0b701662f32866c2af05563272865c76b0d8940b6027902ca193170c66550c78cee120c856c45119951d8e0268762a13302ec052507786620d2a6a1c42b1a850c0633c83cf06020f9c8338d1ea06b2c8c2f29094860340d41804763814a1b7435ac6b50dea04d2356c71921320c1a180c30118ce070c33c83cf0d5a)) (q (ReplayFast.packedGroup 6 0x1a4c6a651718716083e2e1820ea2df31cc28d8c6aa2db35b428d9020a2d731e42418c6aa2d345a416c82db0bf235028b4d10b19c617e4870516788f635828b2c76b0d65456e870915aa28b012c47c5023815619dc2fc9023228a455a810c6772041458e33b8d3908a2146c6985161a1b2146c677515d8b8634c28adcce305b635028a9c0430115450e0a08054a27f002488581bf21db0ce48768c94888f170c22350e185b244fa108d0cb0e81083e14a86910a3a08441078628a15f0b641c58013002a05d421f8294a1270aa467150898db20292834c67d0c3540ee8a382d319c500260e08008a07312046a4502ba0560c2a65accb505be0b846634cb599b60b746a04a3d804e015a47cc0a50e4f1b643b686c100ad0f6e34783da8c7f0d9c1b0c3610c510fee2e18aca87f340ec12d4009801202ac1fc85f918f10fe600481c518e602ac349908918d10f6e1fc83fb0c51002639383db001218fc1b28cb501a20b740d8804b038a28f447c820122b928f633c8d271a1e0fb48aa9093147918fe39383db00120d9465a804b016e456431f81c51ada019416e86770cf240e4677838b1486450c5255039836202ac33b867905420a9c228902f0906353231fc04b05ba0d948ac8cb500ca06fc0d880ab0c7e1a4c33c902722620a9c1504cb585ba06fc0559153215e1c4c3ab86e10d9206fc0d8804b191a02e423e80a50002015a47cc0ab0c7e0e2c8348cb507da45540b4855111f2075c52b4cb599c24484652463f8cee19e431f8a42801306fc81c8c870e4e04ac05581c521c20f6c8ad8d1b001232d48ac8d40996b06fc6438065196a04ac0d880ab009619dc16f848522c244e48af825b0e261d5c37080a520ce02c46988c1d0a3644a458685c319c5458616f804b016e029436c86dd0eda1dac390870f0616096c2fd85df206900260df8c8700ca06c405380ab009619e40ea83ed227202dc16891591a82121481782a70542338c00482a9183a1ac46535159815617e281cc0ab211132c62ee830087b706fc0558cb1038a0f6c8448c8687b702ac0958cb121c20f6439386792072456c1ed82d105ae0b7c8ac913887b732d4025916104b61c4c3ab90671a6212041ed5161815617e46a0915f8b5634f21edc0650362012c37080a5016e0f6a8adccb501a206c4025915b22bb44f412c515b815619e416882d705be33f48accce31a820a8418e85f4a27b1c4c3ab86f9026943868448d3899631c9c0df804b05ba0d9489e8c7f21c2454c03281c51962343c05b9143836219dc8a1825d0e261d5c37080a5087a455e2288d4ca28702ac8a14cb186ca0b74055804b19621d5c389825d2287179c8a14cb180961b24693826f1962356401380b900ad424e03282dd0156012c33c838b02d233bc15282a1225207fc1538c2504b202c4011807521261c4a8a9c1c5191d43861b2913d076218fa856c4511a9118fe2a6812b0c6a19e431f8551148a13f42704727837e02ac33b8c7d211207146638cd50e4e42b464cc3b722791c9e0e28cd521c202ac8448cc7037e31f403281b1009619dc33c915319b617d42fd8c9919760a8415384511996146c8aa831f197e02dc1698726a2ab19dc33c8a55077e2aaa64cc1c519aa02ac8448cc7037e31f433b8679071632648568aaa993302ac8448cc705b2454c66d85f50bf6071466a90e103aa326465f83ed198532660df8c7d00ca06c4053804b016e1c9c15382ab055230443588c98a2a7071466a80ab21121a4c66350ad8a3642b202dc04b0de2016a8a5c04b22954146828871aa2a3432c3925083a106016a8a7c04b00aa1bc6360876d0de204ba65ac0ab0cf207fc1048cb4a29b012c02d514b804e014a8a4ccf5224232e286bc67700ce01a486b514785b20b3c67e5029809640a28a2c0ab0906450e2fc8d6ca1ff008c0128c1121fe30ca8a0c04b00520152870c67721c144fe1708cf4a13b11446985049809642743ab871304b200440029048a13b012c36486f92139408e2429022905320a412e513d8cee19e41d88a428e571d94395513b877e1f0289cccfd06ca318a89bc0d10366019c1c5836502da446484b8700a0c3005c05290610d5d44d63ab871ea0d319e4650906919bd44ce17485f8a26344c464a5121842a4482898c38b19e944be3b58732a25b0854163512b81a60732894c67905760a8285dd0bb0149449e36d80a4a0c70e2c052906302d944961748610a247337c1c58cfca24319e415c82a2a23f0efc54f511d809602c403a80552237432c368511981a204b288bc38b051d445617383d2969b2e3c21d8b4ca227019c1475111828e0514616510f87620f72886c2e30549442e33c907ea2131d9438e51078e8a1cb436b5103852243de03a90a18e3e424e3ab86d4a11f030415f86b08d7f1afc3a2507f84360bac152483d907a03b40788926907b22d407a883ca05340a402a4b23893213a425b4adfa12e1c6a38bc6e101490f06643903118d10e1e198834c86730ce41c38b2307822b7c67e86770cf206fc0c8818d20e2007406a8193183a310403180b3005601d436786cd0ede1db4391871720fe0a9416682ef060e35043008d32a0ff30740318cfd19c60b3c14882090406331c65382651a353e6667e86770cf20f640df8191031a41c400e80d5032630746208063016600ac03a86cf0ede1c8c18282cd059e) (q (ReplayFast.packedGroup 6 0x309281bc043011932c636c876d0d824622107c3ed03e5059e1079037001219e4658907502cd32c684590e519624394004905ca1cb422c2ee820f0cee46442289012a117083c0b38d4120870bd48214167841e34cc10790e52306350423f9169211633f416a8166a2d30024872867905ca0f5c10790e52306350423f916902cd4396004820f21ca350423f919120ba0c028c8ccb502cd439633d867d22ba439416690e2a1cb083c8ae86772106059c228847b1a61420e33d867d21c9059e0b3820f00ca012c69bc4dd099e31a469b81b3028a420a8aec00921d30ba43b150b58cf619f48ae4fcf818e3f3a570c679216a2b82107c1670012083c05780b7016202e46838d5707163f3c83390e8a31f0d942e18a4aa1d3153433c8d49217e333c1b291331496170c6b04fcf85ca02b26abcc2306c233aa6a5ccf506c230a251ec67b0cfa11fc8ae9020841f419c51e81b502ce083c6ab84dd099e31ac6a581451f9e460c6a9847f1a913f3e63582d922fe332a6abc167147a083c1c5847b087a19dc00485670a9a19e42678c7f156607bc44690bf028a355a107ca3d05b206d40b380650096029436d86dd0ede1dac38c86f51f9e083c26e8c6b01a2133c09781451a953f3e51e82d900ca06d402580a50dba1dac37a81671ace43a46698fcf0b62137463550e985e646448744d678096463c26780d1025e05146b3519185ca17e27e7c67702ce00242b38569147a0b6403281b50096029436e876b0dea1b6c3b787190db21db439e838b0a9a334c1048295087616c48c785ef0bf63f3c85fd0bf18d9463e26e8c788b6306d403285b0a313012c0038056841f0e2c16c8065041d46160208092a2bb0bcc8714d0b8ad2124a51ed067230a28f423f84831a9128f68c282e1036a059c032804b014a1b743b586f5147a442c676c4dd18be0344267812f028a33b251ed18505c201940da804b014a1b743b586f502ce44fc8c48cd3147a13742d88c6a947b059c0da82e100ca012c05286dd0ed61bd4669851d1479334e02584dd18ba0344267812f028a334a51ec2e10096029436e876b0dea1b643b68721075619e426e84cf026628f415182a7060a0c1c63f85df07f2082c8ae4a3d8dba1dac38786d90eda1b0402581ff042a09641b28a3d18b504ce02591391a16318c0a28132a31b04fc09e518b817e02b28c4c009230f0b8c3b1513f85c201940da8cbb09ba44fa8c2c1672302354c8b38cf52216336c1d58cb5036a019426e85b118f1452636e876b0e1e1b643b686c119ea442c66d83ab196a0024025867922920b8c100914b054a096409f801d06ca04f463c5181a302460e17985f8a30306d4899917d09ba133c8948cbb19da317c0a2917f86ca41228bec2d305ba32fa8b8c1b500ca13748948cbb227f16c462f51298cf619f4693c2ef21c51d8e06380ac8b6303441b2876287b7179c57241678cee114489f8167017235621b0c2e32251059e89f8d4d02ce34e41ed913f0602002433c82e71a4e0f4a0b3c3db227e35b42418065009606d417080a50db61dbc38c8167221645c4677416787b644fc6b6848300ca06d402582e1014a1b6c3b7871919aa059c67785c30716082414a4167a27e33541ed8d6d090601940da804b05c2029428e81671a1e0d842ff8d6a8b5f1704314436185c2029436e876b0e1e19e440182a7054607fc1fc82590b6216bc1b041678db61dbc35786d90eda1b3489f8065009619e4171912905420a9461282a703fe008c8b18075086e059c00b51798d26358281bc0b7017234cc82f8d069a8340dc6a0513fa0ce44fa8b1c02300f135462d58d50a2bb029436e876b0e1e0fe412e820d06cf0d9c314513f87b6146c89f915d21f234c289fc51b07b6354c00486790d2644fa8aec51b21eb1a4c6a943db8cee11441ed463f80ae1716865871a87b70f6c6a6851d21ea01940258d59017211ec2fc82cd05e60bd41778cd51a7233bc10481b5014a1b6c36e876f0ed61c6438782952066171431f4d2787ca349a821c0092085146605b80b118310f6e2fc82f522c617e417982cd0a32146c0db90f500ca19dc1ed845122b945d605291618db21db439e848ea2bb012c6a48ccb017211f410480a507f21b6c36e876f0ed61c64387829504b2161431f43db8a3606dc03290671a9211f41ed50f5a1ea458417a915d1a714586004867922ba0f5c69c513f87ae34c287ac67708a244fc28d80090cf243d4698515d8716408c677513f87164584811c2ef0bf10f6e025867919ce352488582ef01720f6a393c2ef05490f6e1528ccb042a0b7465480a5004e1c9a004c1bf07b602e464680ab0cee19e40e181c520ce408c2fc8009227e34e46a68d6d07160fea89fc0092046419c0e186770cf244fc56591750d2645728bac0ab07b602e42fc8d60a27f070c1ed80b900120e2c699400980120f6c05c910b19d5408e1ed80b920ce352428d83db017207146ac43db815619dc1ed84510bf244fa1edc1bf0012442c84681b10156012c8ba81c1038607148b49023014a1b6c3b786ff0e321cec2fc867708a245e48bd90af01a205d41c5838d1a7234c41ed8446a2f731e46a080d1071605d2857cc6918d642bc223517999c645de677869319e945d60df8009221642340d880ab009619dc0e181c522c645a48b09023014a1b6c3b7871922b211448b6917122e7) (ReplayFast.packedGroup 6 0x2b2464c90ff18ba450c6194c9980d2012c05286dd0ed61c3c36c876d0e421b34153800706720c1c81785df19320fe412e843b000a08041b2807918b60af46044ac98096318c61c8ac9197d04b633b86790012064406a80c9206204b467a4829800e32546ab8c83191631f40348483105240e60dc816718b3137462c4829816e001c19c804b0cf2029436c86dd0eda1dac36087210e1e417c62c8365105209642ef81ff2071417e05b80070cf2417c00e82a3054e0c1c3008c8ca0bf001c025905f2296014c63d8021042a007a82fc00923192b365668c78a083340c66f85c31a2d40ee10791569f9f332c6358c4706ca05048244519801241c428c4d51a28e40ec66f420f800e0ce433b915d1aa2350410785c32139083e6a8820f05c6338a6a8c0091f9e19dc228915d196a001c19c8009009619dc33c905f206206443b180c901aa0b8c67a90410b86332c6358c4704120d940a081310dee1d943888d5104bd41068188ce718be06e40964cf5809631e467a8cdb03720d948208cec825b19dc33c8009032203540649031000e0ce402580690906170c65d8c3518be05041b2812d0dee1d9436f80a5016241c460a505f801219e46ab82e30542410e18d80ac9aaf001c8764ced809631e462b8ac919b531ce0dc8c7918d62b362e18c5e95930d94868473b85ba32ea223c0252285083e00380090cee19e46438ce3214e06420b3c1b9037a31cc8188c8e800f001c05b80b91a0e417c0b38007016e02c405c820f0cee19e46838d331ac2355c1c58acb0bce2b22107c007017202dc05780091faa341a003c20f000e45ac1804007800e2b32099c19303e5001e39d8447000e083c0b386770cf234cc85a838b199e11446a48481026642fa669cc9922a91cee39d8acd888e001c33b8d61090642b239dc447041e44a467190d9090246046774447841e111c1809043088f001c69984470e76001c1078167071619e433b8acb0cf619f430b90af1ac1111e223910b000e33aa39dc447041e42d2223c00719da111c032804b159a32d405286d90db61b743b6876f0ed61b0439086ff0e1e334c6998167196a19dc33c838b1596419c39d90c919b51cee0038ced00ca059c1c5817500060324004804b2156014c39d813f027a45ea669c0071a66001c676806500962b3465a80a50dba1dac37a908319b6334c8105083800e33b4032804b159a32d4223820f02ce420a39dc6770cf2179c2f2873b1595420e33d867d19d6185c6b090830bca41d2841c0a50db21db4390867907f207fc64c82a3054e0c1281cc2a3054e200a810c69319a92b360038ced00ca012c1078acd228e029436c876d0e42111c0b38d3322e617ba676c1b51a652b3622380070cf2333c6758d3305ba0bbc15081b5054e431a223c20f1a0e001e107867b0cfa001c23f847b204228f4841861b08fe11ec810844702ce19dc33c85f505de436422884dd1a62332c635838b02670d945214007841e45ac180820f0cf619f48b5861702ce019402586770cf204cc003910b22b644c40da80a50dba1dac37a90390c021a4c56683fb071633b281cd16b000e442c8ad80650096059c107867b0cfa185c0999131036a029436d876f0dfe1b643b686c102ca40e2003d17922d604cc107867b0cfa185c0b3800722923502003d16b196a019402580a50db21db43908133041e19ec33e861702ce19dc33c80070c022b3439dc3b10615001e8b58cb500ca012c05286d90eda1b04099902100ae019402580a50db61dbc39d86ff02ce00840038003004611040b790c71852114c0c982a7012544c633b8d4119c61804228913ea18f01940258167193240ba81cd131207104ce107867b0cfa45ac30b816700ca012c67e8d17218e06d4170910b014a32fc36e876b0dea04cc8c4c6931a1d04ce26e84cf026545e60da81b31ace31a626e8c68a2e717ec64c830aa2d7083c8abc67b0cfa186c2f751498c0241d289fcd310b862e7281cc16700ca012c81c50c78cee19e48918d17159642be2f08acca0eb19dc5ce85e7173133b60258cec87f719dc33c8cef1ada11441c583fb1a99083e10782e500121d8a81cc1750006015a6b3c1b5036e34e2107c0090cf2416c10748299052029269bc2d72065083e1078d33041e059c00486771a6e359c874845109ba45ac6b090c706ca17a45424d678cee114481c8d589a6f06d40328009009634dc8748cb5014a1b743b586f519a634dc107800921d232d42a685b1217d34de107913322f23562107c20f08fe11ec8ae9020841f359c10780650096457465a8d36a0bb1dbc39d4d678012359c23f847b21d240826b3c1b5041e059c0328009009619dc8748cb5014a1b6c36e876f0ed61bfc38c873b0dea359c669845109ba16c48579187227d32c617180ac841f059c032804b0cee111c1078d39036e11446989133196a350405286d90db61db43b786c10e76462483a44478cee11f423d9156841f44cc65a8065036a012c052867708a21b6c3b7873b0dfe1b643b686c1036a059c032804b196241741c5817102ea064c0018055027e083c2239172841f00241078d2ca0bb19dc22886db0ede1cec0b3806522921a4c82e420f818e083a8c1c06505ba45a602580a50db21db43608057000a0fe2872c3210159422e06381f4a0eb111c2208ce308ae0d8460e505d9a9a33bc220836108ae)))) (q (q (ReplayFast.packedGroup 6 0x41d41c486910b2a147628e86288dc3001c33c8bdf17ea0e2c2e190fa84bf0f6433b81c5000e300c68b8d61018609cc23d80bb147a2fec61482a7214642da096c28f0dd6097c147806d025a1b843498cd50cf619f43098d6b0bfe16ac84a83b115c104b60968d6c84bf0a3c375867b00da0fcc147825f1502408454086e10cf619f430986931ad617fc2d5911f15c1304615780b3205d2a0637083d922fa06d403280070c5a19dc31e867b0cfa300c66d8d6d02ba09cc027851b0c26168c6b88a8106ca31e40e08c1095032a0c54385b51501304633c813d003a0a8c1539026947b32e405982af17f51b868c48d1684bf01b4003825f0dc22f7212fc06d051e097c51e4bfb99b6013c8174971809e096a1e0c6792082448c882428f8cfa01b414782ef0cf6438a147c28f015617d433d806d20d10a3e03680070cfa0a3c5f88ce7071625c41e082c504e6347a4bac15d1a3d25ce05d847d014925c66738d03000e2fc433f867d0cf20b1c60f82ab1a9211d44b8845b1a851bfe32d86948dbf09cc16243618dbe0292147c06d0cfa0d841478cbb07161bfc1e082c504e6330a37fccbf1976333c33f867d0cf20b1c23a8c1108ae0aac4b846e197f63352147c06d06c245f40da80650cfa013c12f89730dfe0e2c10483c1054e0b144ba828f04e61c7c3ab86e11a462ae623d9098878300dc061867f0cfa0f024bac67d058a09cc67c46ffa2fa337c67580bb0dfd25ce33b85670ad215348be867f0cfa19e4163847515720e2c60a8d0718460aac4ba8973087625c260ac47b182a306405d85b120f2302260ac47b009e06d403280b508ae029436c876d0e7a123255cd17d19be305467580b30dff11ec8b8425f809e45f40da825f15720e2c1048bfb1ab211ec37f4bfb84be00dc061867f0cfa146c5ec8273058a0f0237fc0c300ca343c05d80a50db61dbc37f8719051e0a9c85b90f10326313c066816c957300dc061917d036a019433e8cdf19de33ac05d84810a3602945ec86d904e61db4162873d011e33cc2298603091d097e33f86770cfa19e4163847504be0e2c5fd8ab91a0e3564155851b12e52fee33e82c70cee19e460c8c250a3625cc607827317b319ec1f98cd2957319dc33c845712e22ae4155851b1a1d097e33b8679182a33bc675851b04bd0f06047842b08dd0d868be81b500ca001c5ee8bf517be2f8c02780bb08f60e2c10480a50db61dbc37f8719051e0a9c15582a9179a2f6402090f1017e2f4404580cd032605b2036c67900da02ac0d883c1190e322c63e8069009e0b748ac90ed192a44841b082a1090631ec60582a7005a2fec06280b519192fee22b8c8c87832fec1e0800717e209d468f4c338cf619f43088d61185235c422b8b4e878301b40e283c08def170c88243fb809e44da1e0c6f718660fec141836107810fee8bb838b07f619dc33c8a4b1486170c8b64c33a2b201b251fc6770cf2292c521843b147d2fee00385188def0704036d18700d90f0633d867d0c2219fc23a83c117f62b2c37b836520ea333c2fe8cd895972b2c60ec5e721512fee66d83650cee35846a5916d08ae2992565c67715062a7421d8a6a9593054409e4a3d800e300c3498bfa8f57005c8b286d0878319f433f84750cee19e48b78c6d1812097e22b8ab9077e2992062d0bb00f101b603691792072321a036d08d000e0f0487490ed147a14641078679071601b46658c6b1aa6013c10480d106ca292c2f3913d04bd01b6107838b15920314036867915960d9413a8c6687f71bdc1fd8cd30d260fb469646f78a3645bc1b28cd480db0e2c33b86790f56290c525843d159a170c21f80d119b608242d881350dee1bd43b2876b0d6e1c743808017051e05b4010806d054e064c0458c288a3314645f54acb99b6170c63f8cc307da2aca564c0070cf22f745e9918f180528f687490ed0782083c0038bdf19c632ec62f804f01a20d9409a86f70eca1c441388c9d0dbb080412c451984ea346a1e0c67f0cf60f0487490ed0dba031426e8151147a135428c4a3d818a20a618980ac8e770c5405646eba1ea353236ec0070cee19e45f58bf118060e2c2e18acb09ba3ef228cc57d03f50f060038bdf04ea3382107c20f05b20b5c663420f8e76338a096c51b19a500263b286ea800f001c87c867900120f5c003c677025a4274003812d041e0ce41e08cc72216338c2e190b51a810f060348007025a0f0464386770cf200240c880d51882050482c8193041e1464880902d0d861dbc3678d3320e2307422b8076825b19dc228812c888f1804247412d800e0ce481d812d2216355c8188c73207604b48858d570cee19e4004819101aa083c28c903121c2012c2238c6b188e339c012814100ce40a40528a3d1a91111e81d812d2216355c33b86790012064406a820f0a3240c4870804b00d2111c56480a4888f001c19c910b159a012c36c876d0d821b742e1844718691b7636c876d0d82012c2238c56825b40ec1078007001219fc33b867b0cfa19e465a8829206241640c880d5025a06e40b38c6318f231ac2b39071099e078c30b8c6d08ea3024638860108ae4444455412d841e40ec65a88290cee19e4004819101aa14648188fcf207632d41078829025a1b74564c48322cd1b7619d80690cee19e4004819101aa032428c90310096029436c86dd0eda1dac36086f519da) (ReplayFast.packedGroup 6 0x16c478b8f131b723a5c70b82d30716012c06882ab0d6a0a4a4dec57703ed16c60da8065009e0b742d88f371d4e0e2c10480d112eb0a5435ac6b50e3516c616e804f00ca16c43e6c38b04121c8614a871b0ed61c3c81945b185ba06d47508dbf016e41240a28f45099e02dc7a382dd0b621bde23e8f428cff19fc2678f468cff0b742ac85b08cdb3ca47ab8eed1e7e373c715804f05a2019410480b700460aac31f82908c6b3b4c7728e0f1dba013c16e80630556439a2f8c39f052914661d2851914860dbc1c389ce8a33129c29b428f851e1c021e0c567094e14d21cfd1090e050ce6032804f05ba0d947538d9b1d42380c05b838b0412008c31f8294851f1dac362805684cf1a141f9420f841e3c7212fca8514ba14dc1d88647073e292a107c3651d61059e3b686fc80db059c68f806d02ce346a036c06d037e41640cf907100d205948188167067219ec12f83f30a32334c21e843b041e442c6a88c67009a06e41478267181e329461e8c1b006202cc062428f84be059c67c420f80da05948188167067219ec12f83f3037e41c433f867d051e11d41e0416784be01b4818800702ce2fc46988d0318d609b4139917d009a332c65483650402096438987570daa06fc8389059183e064c03180b3055e00b403a416782ca0ce4818862d0c8219f403485f104da09cc0b381bf20e2030c0ae90590596064c0cf833b06ba083c37b8721181e18d41ec81e91f3201a433b81b9216640bc240843d0ace33541b289628c6b18b431a867b03f60e0c287866c8e43083c33e82cb02ce01a433b8cbf187230646508cdf227200c4156820104b2258c389843b0eae1b5403d46f782ce31746318c7718b630246168c0f040202cc01580750da21b3c370c76b0ede1c243878723046a096c2da83068be3001c5f5851980d206fc82c819f032641c4818800717c62f4c8678bcd17a20b4c02681b90056146403a86cf0ede1b6c55c8bf48a33001c15382ab06762f7a12fc00704be09a41358be684bf01b400385190cee19e40df8191003a1c84063907102ca0ce4818825f0be23f5433f867d08ea1b822f8c62d0cf640c40b28339037e41c412f86350dee19bc31e82710cfa168c1478313064a17c468f867f0cfa11d45658c3284bf0fb413a825e8e4319e488643c18782334a147c28f18cd1bde0038be684bf334c003867f0cfa2f745f88bd306ca10ec23a825e8dc3347c6698acd0876097c1b28cbb0b86336a1e0c43b04bd0a3e1b28cc284bf0f045284167809a013c62e406d800e01b40b38bd504da32120b3c06d000e097c036867b051e1bdc370826d07e6347c85a81668dc30a3c036910b216a001c5f18bf10cf619f460186170dc11bde036910b000e2f7c1368ce0851f01b4135828e8dd70704056428f800e09a45f3425f97d609b468d41678dee34b2096d0db052901b6036812d1916059c6418c8d18fa013c0348c8722fa0a3c12f87211571097e64680bb08f607140038bd50db21db439e825f190a0574375428f8cee07142b38c83191a02ec23d800717aa030c0278069190e19ec1ec83f303d209cc63d828f0e4306e462c428f800e2f548178c11054e42dc6054167825a322c034806d190e323c0b386931929059e64790fd190e059c63e804f22fa320c0038bd50cf619f464680bb12e61b643b6873d051e32140ae861b1926180c37580ab0be10a3e64381671906013c64789730db21db439080bb07b20c2c12fc603192504b60368065025a34c46638cfd04be3504809828f1a6602ec4ba8d1b000e2fac1398ca704020b44027915f07f10a3e147825f998e33f40038beb04be34cc3e68ca704e6346a3e6c0650f9a25d60d98c688f9b02ec168804f15721b643b685ef0bf21c842fd82ef21260c1a12fccc700ca359c69c84811a3633f40038beb04e60b44027867b0cfa34cc6938cfd0176329c67182a904be200a17bc65d0c510a3e69c851b1a8233f433d867d0c2634f42ff907484bf180c69e412d80ca01b400381b522fa0a3c09681c504be2fc46658d031aa63524027847f0176180405286d90eda1c8439e82f712ea1bae06186e39a1607ea17bd0d51a05097e147806d0cf619f40968617038a45f40da806504be2b8424186eb05ee2f643718c7f1986348c21d804f017618048b08ab88dc71b8c33c8ab5077e297a371c6011a450bde036828f025a071412f8ae10dd6120c33d867d0c2e45f40da8065000e19e451f82f717ba430c66780c302ba18040fd856909261d1439686e315720ec43e642f780da45f4147812d0cf619f430b825f038a2b8424182f70dd628fc31686410c6a2fec061815d04e607cc0fd8d5d0aee19b44de81a906ba0e0a4dec04f036a019433e867905960a8c4de81ff05fa0fe42d885ab15012fee003867917ea180426e8bd306ca0ec45264a3f9aba4252375c6eb19f10f061d88a3e85ef01b4147812d04be0bdc5fd83c08def19e41c586f697f719ec33e8617038a2b8437080c301592b868be81b500ca345c66d8d61009e11ec05d80a50db21db439e8d2d0176001c60180c302ba07ec6b8856907b7180c249425f8cf619f430b917d036a01941f9825f0dd635741ed4a8189ba31da1edc67915020efc1ed8ae09503307454f4a3d814a180481546eb8cf619f430b80070c5a18f45f18cbf1a0e09cc65085a31a2616ac2fe8ae11772)) (q (ReplayFast.packedGroup 6 0x97c029828f04120fbc09f815302961ccc3b5871b052a0e2c77547338d8a37247358713816e40b21f7c20903820b4c09e801d0032032406e80d307521b747298eeb0382322436d81ad1b56009405b8209009e02fc03382d30c7e0a5414882a70552023c76383ef03f61ccc1d690330e261d5c36480568e673bd46d584fd1de23bbc26e81470c0615f435188a087df0fbc34685d506de095231fc04f0c7d1b7605f838b0be2064c046808b03ea07cc2ec86a70a861a34328864f188a20f44f1428f84be014c6dc8ed3051e054c78e428f838204f40698e5d004a032400c838b036a02dc0258cc900ce1b6c0c9828f02d91b6e05f808d011607d436e81f284bf014c12f8ee51e2e3cdc03281b507160b7410482950e3e1d5c38286db1c3a1b7c387c1c115911b7e03280c901a605b40ca8e668db73cdc16e8209006e07040a886df027a064c06485f084bf014c12f86db0e1d1c862ec82c48e3314047ed470f85a607040a8813d01ba034c3878e1b1e76398401580b3018633941398eff1e920804157871907b20d74381470f82a2070409e80190dbe06b439082010e1d1c860a881c1027a006406980dd05a63cec73080c319ca09cc77f835d1e9200c438183d907de1a347a180bb0c061c64153808f08da17442ea8f410b2e2ef238cc3050e4a1dac38482350b2e10ac7a0470383f60e0c34f84fd1fb51b86027871b0dc21c6236dc20900ce0b4c06181c102a204f406480dd01a60ea436d87031c1e394c05982ab005604ce14887190e3e1dbc3ab87230daa0c1403a83d902651c0e0a8820900ce0b4c1c585f1052a064c38c8fd90ede1c8c3818e25032a39aa381c3d904e60dbc161870305560aa47094703860a211c4a680b301da37c236dc151038204f400c80c904120b4c36f81930be21b6c0de84dd1de51b6e1698eeb0412019c02782731d8e0aa414887190ede137436d8ef312e63bba2f8c067036a0e2c2f8816c8dbf030c7ec8fcb216e023435385d90dbe0fca12fc2d31e263b4c0da838b00ce07040a8813d003a006406480dd01a6397412f8e1701660aac015819521ee0a4a12fc0c31992097c7ec8fcb216e023436ec6a71f59097e06180671992064c0b687010e061dac3b287330e3a0a541498015000a080c1538efd011e09cc229835904aa164c20a840d1e55014e029825f1e523d5c79f8eed00ca16c231acf0904e63d9a2d8cf670b6202ec7c245b184120b441398f091f160aa414887190ede3e143918603060d097e12f8ee51e2e3cdc7538065036a0e2c068804f05ba08241b2897484bf0b4c12f85b10c6a1b72387ceff04e63cea31ac2d300ce082431a8e891c060e2c14a871b0e321dac3b787090e1e1c8c75882ab0166082402782731d1e00b48558307046a16d4760463586ca0824033804f05a618d470782ab20f518d61b2820900ce013c169838b0e4116c61698f131da63a5c70b8067036a0e2c02680d101660aac14987190e3e1dbc3ab86db0e461c140b68193032a39740618157060a0f640f981c50c6a3cc212fc2d304be16c436ecedd1d4206d41b286dd1e751bd62ec846e8dbb0344027913d009e09cc36e8efe8b630b4c2d88e8906ca0824033804f20661c3c3b5871b05220aa476382731dd516c6104806705a60e2c14a871b0e3e1dac3ab870f0e0a0e2c0da804f05a640cc10783650b6202f485b8037011a176436f46f1836a013c1b2911884bf3b4c12f86b581763cb2358c04d20a1097e74b80d1036a3c4c1c5806705a6097c0c9816d0e061d9438e829504063bf4184c2731e39097e05e82d3216e146415387190ede1c8c1838f3302e3180c79640538612014c7948f571dda3cfc6e78eb5009e0b440328209036605c409f814502823e1c73880bf04bd05c606881b304120194168804f0cfe39c405f9025054e05c233fc0d1036619b605b804f0de240b212fc1a9204a0ce41538f8905221c643b786db12e63e120b8d0510521014e18480531e2e3c4c6dc8ed31d2e019c1c581b501a2097c0b681930096019c16980bf0a321c6c3b586f50cda3cc40b8812e8cdb1c643b786db0d69146603382950526080c15386b11df9097e05b838b00ce0b4c38087030ed61d94362871d052a0a4c00282a7009643c48a18e5c82e304fc0a283391e5d014e184804f05ba097c10783651d123a9c6cd8ea100ca06d41c58209052a1c6c38c871f0ed61dbc3ab86c50e121b6c391870500a614540b88ebf016e06d405f81c50a320f642d881f3027e05648168e448b6301940c981a902da03347224519838a02dc16e8305054e159c87885771c8a3af40a3902c82e325cc75d4053816e01940ba81710192000c066819300a6391409f803f023e0d1c1aa8e8f055208ca12fc2dd009e097c6d58ee51dba3a2405b8067041206e481990490e1e05043b58e530e3643c4153829084bf0b7402780650f9a06d416e8f371d4236fc05b9049017e3cec09f814502823d1473081a9067219fc12f4339838a15dc0fa425f8a32097a184c66d0b62083c19c8f171e2636e47698e971c2e0b4c033838b009602dc0da802305560a4c38d87190e3e1dac3b787570d8a1b6c39186d5014a458c03a8193032a39740ac86b51e620c241ec81f70aee3cbc0a2805486130b4c18484871e591ad602582d30c6b25cc796433986ca0ce474445b18cda18d43368065036a) (q (ReplayFast.packedGroup 6 0x6cc0974acb84120b3c1488b970e460c1c0e18a811ba218046ec46bf97f601840298171055200dc05f82a7011e437c0d68c11009e1afa317c4150baa18bc2d046bf817e114c0e182cf00ce347c7828d1d1ef23024565868d07d607ec2b485791ee63ddc24a81b708fa1afa33ac6c5209619d260ac2f50159304601b80bf054e023c22982a90386082416783e704e6057478681fb0ad23c2c30184950e821cfc8698b97218a0a542d583851e1e303e17a83cc97f7014c5fd817098173de4604c6031ee5300e78686031e152ffe73f86031cf12fee104806704ba0eac1ef4bf5870a0f641e64bf185222fae38d90cb22992f9e101802717c70a442e2805497bf00b4101807517b342841484bd1a12e04ba184c0670552080c12e417180a605c470b80b305560eac5e88efd17b239740ca802b00ea1b4486583091b7201540a081471d2e13547974bd99e3a0eac70b8bd11dfa02cc15581c3059e0f9c0ac82731b72008c5ec80a9079a0e141498bdd8b8a015a5ecc02301660aac0f9819317ab01d43688bd3a196015a5e8c0b30556019c1018bcd87be0972570c2c11596215c17f889e959b06dc39b4acb80820b0404785d111b505c60b88f1c9593180423f848e95030bd41ea417182e236e405b80530386332c6648a811cba2ae60ac876c95032ae40a98a811d2d2ae61f38a811d2e2ad60e680dd074e0f3a540c025019a06cc0a0914e94bf1b04528d087025d05c60b88f1c947f00dc387801d01ba0e9c1ac8a3f05821a341f583ce947f02fc047825512eb175435ac41508dd05c616782731dfa3ccc154820302e20a445cb87230d6a0c1a029c06d00a525ce0ca876a929b02cc01682af0ecd211e84b8134907b064c045476f8aee1bde37b8f468edb00fc0d486da8ed703342f8476981a204d212ec2cf04b91d9e031909a818b018c06243f9809e0fe23b2c49b1fe1111e05d84468be30b642f8476180ce445a3afc0b909191d76031911c8eb7192c7ed47598a963f923abc6791fd51d3e03191628e9b0b5c848474b8c963f1202bc04b00ad0166025805880ab012c02a416d80ca05b212cc04f04b101e6031807880f7018c03d429180ce0a420b7c06502dd05d6032817480eb018c03a444380d2110a09ac04d026904be026812e82630134098444180d21102222c069088901de03180768e8f122422e429580ce0a52149c067052505ce03281728e33192c38c46b38ed61aca3a2c76b0eb91ce63b5874a8e131dac38446e98ed61ba239bc76d21111aae3b686aa8e5b1db439c449f8e5a127a399c72d0ed11cc639687608e3f1cb43ac470b8e5a1d3a383c72d0e891bf639687368b1b1d5c2c646e78eae1d9a36fc7570ebd1b663b2874c8d5f1dbc35746cf8ede1cc235ec76f0e0d16363ad858c893f1d1c24f40178d7a005a35cc6b9002d1ade35b80168d671acc00b46af8d5e005a355c6ab002d0f1e1c581b505b20f1a362c04f1a6d19d6068804d20e519ce0e190dc8ce315247fe466f8cc2403a31fc64b0ce916c63258fd08b4719342d1435b8ca20d6a1aec65106b90e8e33c83a2898b193c26245318cee14c2299c6770a6514d633b85348a5f19dc29745a18c9a16822d4c64d0b51169632685a48b4f19342d344cb8c9e132a263c64f098d130e32784c28993193c26443598ca20d621afc65106bd0d5e32883568b5b192c33745378c9619ca243c64b0ce10e9633c83a4874319e41d043ef8cee14da1d4c14f22550e263288fdc851f001c5f840df800e2ffa052cf3508fe3cb2029c053014a037c794425d9fc20a4206fcf3f04123bb40328f5705a20d9c73880df1c5602cc155802b032a440a06fc0df02a63d9a06fc3671ce23bb412e8dcf1eae02dc0e08f3f04120194168804f1a5e04f400c80df0db6064c0d68535051e02840db8f8909a23e1c0a3902d0d821db486088be851f0a3c0a384d51f0d0a3e01280b7019a082403282d1009e40b4360876d0d561bf4385801702da05bc85590330b0e126c1c6825f8cbe18a212ec0651e7e16c47ab40a580a6097c14780a51dca3c5c79b8e1d00ca06d416e838b04120a5438f87570e0a1b7c7a9825b8382054c09e40a587523b7470d8f131b7e0d9c730825b041608343e681951e2636fc05b804f036a019401280cd05a640b436086c30d8a1db43b7876b0db21bf438586cf0dce1c94052816d02de01dc07d849907120c2c1d6862904ba16b47a44389890e3d0a12dc7cd032a02dc02781b500ca009406682d3205a1b043b686ab0dfa1c2c00b816d02de126c1c4825a87530d9c16980670752394c7698dab1c1e009410480b7055618fc14843a980ce0d9c0e082d3036a0e2c1d48209052a1c6c3b583ef027a04fc0a9873287df0b4c033838b04120a5438d876b0d8a013c06485f10dba02dc1f78df10046015a36ecd8b032a35ea1d4c0671c2e397415580cd032a0a4c1cf816c86cf07040a5904c851f014c1478ee51e2e3cdc16e82091ea607040a9813d0032032406e80d307521b72147c25f00a60a3c76e8dbf06ce054c79d436783823394789813d00320d9c36d47cd828e13547a24367838204f40698e610326032426a8f45028e009405b81b500ca0b4c81686c10d861db43b786ab0dfa1c2c373816d02de03ec07c83890932096c100907684b7013c00b825904b6161c1b343ef804a015a147c06705a6) (ReplayFast.packedGroup 6 0x19fc7898ce51b7e19b451f8e60956b297c8a54a3f83862ae23a6c331071d19b676e80cd0dc23a840d981410cd91b861f386bf82a62ad233fc0bf0dc204fc33f8209059e122c0038dab17ce05640a98ec71ca63a2451f8041004a1c4c06582a70d821b0c04590cd208a064c35f4725866e0e42370c67f04120b3c245828f00a6001c6448dab03860f9c0f98ab90326394c55a80251d1205040658be70dc21c4a33fc1711da5122e029867f1e2e3d640ae80bd006e3d6c79b82d704123b940e183e70ce607ec0d481930ad22ad47338ea7019a06cc1cf83850e861d3486282a70e2a023c38384530e4a122c2fe8c0f1eb91c9623f87248e8716ac392cc151eb919fe029867f1e263d0c0ae80bb006e02f41398f491dfe180c39282a70116023c22981930402180c05d8edd05a2070c1f381fb21e215a455a8e61092a3a8406687410e7e1d0c0d990d320da1aec0b682591f3e0c2a392c20105a20c1c392870908563d0401a8597046919fe0038ed31dde082405d82731dea3b1c301867e9817007412a4c03820a2fc611d801e97bb12cc07d4bcd913e0bfc46d483d854e20f24dec2f50bed1b6e0e88c148d5b0744540467f85521ab21c6c38d06d509760d4813382b207ca003c00704ba02dc0b882cf00a6070c09980a90db604fc0f5876d0d82015433f802302b2389236dc0b704120b3c36d89bd1c4a0aac0118bdd052126f65f880b704120b3c03383ab07ce0ea45e681c30412013c7168e03036603440a28e2f0e7a019c14a871d172e4204893816d08fa064c4de8e3097e308241678bf11c4a0aac60190cd05212fc60e180b7059e0f9c3b686c118062fc46f84c038d8202dc5ffc02300ad1b6e05b8209059e1b6c0e180b7059e0f9c5f1c76d15c31b048a6476d8412433414a873d870a0f3233fc0b70e2601540118df08267001c12e80b702e2082416780530cfe04cc09f81590db738942bbc2ab00462f8a099c1c3016e082416781330db638940e18209009e019c1f383a903f6380c0d981451c5e15dc7168e3108fa1c5c89a8bee8db708240e18133016e38941d486db1c0519fe003825d02e21cf409f876d027e054c51f82ab1be219fc7014a3f84120b3c148871b219628fa39ec1710412097402981c30266001c39e8e24826702dc16780670556008c099476d84120b3c7128e6b05561c4c2e282908e7b070c1f381fb15c207ca36dc0d10366016a1cfc16d073e0a522bdc38502d9001e12e817100a61b6c003805104fd0b0610c8254800f04fc05f81c3016e013c167806707ce07ec0f9854503521db455a82c10082001a160c0250282051c75e85771d763afc0db847d11f1001e05f8007188a39140a28e7b0af639e434682c108a615a40d981451cf615dc73e847d0e6e1cf43af476d87ce08241678bff038602fc09f83e703e606a405b876d17e3009402b476d816e395c381c02700ad1b6e05b8209059e1b6c87882a717e11b6e36d876d0e0601045f380bf18052b2605b8ac8980708241678e6b019a1c4c01286c10d8643348228291052a0a9c045819309211db6381804102b2054c5f380bf04120b3c51f86c10d8643348228291052a0a9c04581930eda033401284908edb421c6118e448e072f9c7828be702b2054c72b867f1d1d1b6e0e18c03181601045f3800704120b3c68e876d0db639ac0c987029817300c7828be7816e0b3c1548be69807082416783e7147e2ffe36090cd17df302414a4acb8ca2192c1c14a3f816e4532381c0cd0e260094370c6c10d86433482286bf852a124683b80f884bb05c40298491185a082403383ab04ba2f346bd449182e2124405d8dd10176014c61280bb0d7e0aa478546bf817e070c05d874d1f1e16ac60a8f90892302fc02981c30d7e04fc0b883ab0dc20a3c5f7876d1b160c246d980410e060a9c0478dc908a602fc0e1813f07ce07ec6e88491156a366a248c569009e0b3c03381b30286374c2bb8dd508fa1cdc39e8c1909211c0e10486ad18323742160c2c1011d0c261ef83088dc3014c0b886e104e6302c15390f104e61c0c86f81ad21e209cc68f8d1d147d1c0e7358eb1028610b47ba46e184f202fc09f81c304120b3c1f38673182206a414886ad17fe1c6c60180310e121b841198d4f068e1c0a35fc6bf159630b605980bb1c592b2e35f80bb1ba2014c05d8acb035219cc7b94acb81762b2c1548f0b184b09cc7b94acb80a605c46128aca98533de42d58a811ef5309613980bb1ee52b2e10482cf05221c6c84b8099159605440ae8e6b1d6203340974acb84f22b2c1818857058a174c46d4acb87ce227a35fc17100a61afc5654bcd85562f32565c209059e09746bd82ab05221c6c89a90970daa2b2c1b38d9b184706cc068812e959735ec36e8acb1b15302e1048c0b0d5909761d5825d04e63894155820900ce2f3260dc1fb15c315140d7425d875608241ef8067061209741558e12959700ac03a46bf82e2014c35f820900ce070c05f90f103520a9c12e83d903e6055c0ac8dc88d5b0b3c35682908d7f05c402986bf1b92362c06680bf0386013c167806707ce2b2c15382a91b6601040458193035a2b840a981e31b3606cc6e8828f20a611f41e08dd49833180c6eb4ae197de0a3c05f81c3009e0b3c03381fb15c21a346e885791baa06dc23e8361210205b4604c385079d2b2e1f38aca97f7))))) (q (q (q (ReplayFast.packedGroup 6 0x73c3708ea0839f009402a86c1210e03345fd412d813e3cec04f8053077a001c76e8f3f039e386c01180550d86411480f81b5009e019416e86c120de45fc750826f1dfe08044b8812d06ce39820e7cf3f1dba030416e81b522fe3a84032804f04de3bfc7a4820122961b04837873712e216ac7a582e9015a073c37b43bd813e001c6df812b84ea3cea04fc053000e027c09582e705ae0fa40e18be28257027c095800700a60ef470782d704122fac14882ad1d8e09bc77543bd9dda2f7c1de86c1229601547638025211e06a472943bd85ae082483790cd0d8a0ef414a4bdf9dd6030477682d7041245fc744838d0352394c01280550d8241bc86686c5077e0a52525c02308b628fe02a8973a23601da3b7c6cb0e0e124a0a7c14f023d15ee2bd8e24871b07041c645879c0625cc72243fd839e04f21c6c3ed02a607ca096c16707f904ae0038053013e04b42c38f670b0e04ac3b782d70412452c360906f219a1b1486282950cbe0e322c3c2d704120e2c5f5829487fb03340ca86ab02de01dc07d8587093610041fe473d841238941b3857b92e639aa096c2d7041204b475a838b0af60a540c9871b2196452c02a8e8f00461cf2096c2d7025a41241b28f6701a22ad43b7c26f1e111cf68478e02813f001c04f872b818e18d2387c2e70e1e372235fcd9b1b920f9435f413387ca070c1cf819302661b7238ec193032a07cc0ab8e6a8e1f0f941e646e383860f3438780dd074d0e7e0e183e905ce0b5c10481b301a21cf41cf46358386167e17380ac813f001c0638007013e0fee6d582751dd5027e0298007013e08241e3859f1b9e25cc1fd8d8b06ce366a2cfc2d70b3e18d416b8209071617c414a80c90e36434c38780a4878f01ac16b8209032606541078dcf0dba0e2c14a871b0e3a425c39586f1078e366c0e08285829607ca107c6e305ae08241c582950e361c74869872b014a3f641f683c71cd5029613a820f0d89027e052805305ae0824003809f1b9e35ec1c585f107f60a540668d9b0e3a362c0e0814b0e5606a41e381f2813f02940298209013e38ac2f883fb01921c3c701409f814a014c0038275013e1dbc142409f800e09d40528053013e1dbe0d487299ece08242f880cd1cd51b8e13a8f668a330c6486f40a5814a064c02982d704120a146e7838b052a1c6c84b86f10dd6366a142c05305ae082400382851c560e2c14a871b212e1bc43758e02850b0b5c10490df054e0a4438d909706323f6413a8f670de23ac2096c1b503663ad2052c193013e014a051d0970de1027e00382d70412013c05280ab03e6001c1748067025a028c1428dcf013e3762142c30d21bd04b67c28dd107163f640ae820f074a292a052c30f07da389486f8dc88147019c7158e35013f0e2c0da847f0259014e0038ed31e26014c6dc85191c2e029439482e70162008c06383e9038628fc3b7809f0146015436086c30d96059c80f870700ea0a9c142832b02da17ec0688f2d1d2e052c371476f800e3c4c02985191c2e1dbc0524a3f9da636e439480b100463974066876f013e28fc02a476f9da61dbc6dc4bcd8b02167252fc0b10046015251fc6c10d86059c80f816d050a01d23b7c7290162167c77e826f1e391ca60c981951cba031c1f481c303e6056478e40a580a636e428c8e1701623c4c7698f290af63b4c78980531b72146470b80b10046001c02a80c7032a39740c98f29036a0e2c16c80b10096019436086cb219a1ca439b870705260a9c03980a5078e0cac2fd8f2d08fa12547988569038a07e21e3c3d907da0f1c1b3820e814b0ba4052457b8af61b0402a8003000a17c22bdc38b05b2059c86687cd00220a5228ccf1d0ede014c6dc80070a3206a472e80250af623e636080588af73b4c06683ed1e26059c3e68f2905ce070c3708e97079a06cc2bd47cd871606d40b6476f83263c7428cc0071da63c4c02985191e5236e48478efd004e1b8474b81b301a2297a28ccdb9211e3bf401380c105b20e2c28c871b21960162029c0531e391d0e1e580ac8ce7048409480d706ad17b627b84a12021014e13a800780a63d4c02980071e75122e16885ab0bfe17b2003c053000e3baa147d14d0422123207ccc292189014e029828f01f2122c78b459f855a2f7a245cf371c3a070c1f3848b1b8602c40118f5b05ae015c360906f0eda4314054874289230ab4248448b9e6e0b5c70e82730ce63c040c982ad17be02d47ac41ab8b3e19220b8c45b00ed03e60b882d1051e014c07c8edd1c1e082415580b305221c6c86581ab17fe36aa0d5c2730ce63b1c0c98bde81f305c4168804f051e014c0038e1b0166122c6df80f903563a841d487cd1cc106ae09f8065036605040a28e611e8a386c01183e71e8623e40e18ce70ede11f40fb8f4703560f0207cc48b1b7e008c1f380b300aa1b0c364901f208a1b7c51f8ea102a60ea412d8e61003a0064064819501f201d41a382a7055e0e0c77f866304aa3d242c98bcd0bf616fa51fc0230cff0154336c6c1210e308a245c0b305a209cc3398eff03260804157802d00ea1b4436a870921a61aec11a8971060e16d47a441719da605c4789428f80a6122c147866d1e2e370c79b8d010dc228fc7538e670282009433f4ab99fbe1ada33fc67f1eb5297e52f80588cff02fc0e182d700b21b048378743218919b6245828f00a6) (ReplayFast.packedGroup 6 0x1144293855f035e07e2673c1c3015933961f38ce383861b5605483d4852700ac16782ab19c60a4c38d913521961b5402a8075032a3642671c2ab08a2338c6cf85c31b35338e01580550d86407c3a7807508ae06547444ce19c7e360416782ab0046015436090cd1996444c71d820904ca38f266fcde71bf637846f98067059e06cc0688cdb88fe334a66cc02500a933562e184511c1d334e02690528b8b1c4c2e29112999f1804564830708a6115c15584491db92f4606581950e0306cc5e8870102d9332e10182ad2225332634f8ff8998f0b3c10182a9052132fe300830a997707241cd8c3299730e6c7fa4cb580e6118a654c5c9194f0eac14183a0994b187434a4ca18182023a64ec5810b3532661bb8358992b0df42d84c93821a0d62646c24306ad32161ba8358904f04541b883589023150434648018a82130a094c0d50311048e094801902451e162f086968dc3018c370878500ca0662394c4150b411b8637088110e52209c34f8c8d19091b8603480650dc2311c4004c8f8986190c2d04c8d8dc220043948827189e13fc4084c8987fe12ea643c4a32021209617683d49047128c26146e18a7e19dc034806710461b843ec88248dc31ca4413864b0d3a1b843464c858cc21ca47fc882699071a743464c7f80c6019c63ec22f056931ee312859c98f3173c30d4c77865e0d2a639c5510add1db629d84a309891ca6411876d0e5131c625184c898db0ec41c94bdf80c6019c5ef424f849e0d725f1c08908f11fce0bf81ae8ee31a9419286128edb19545f1877110221db432a866909ca1fcc635c41918371284263481b89ca19a23b8c76d1036318c63487f30dc61e1460d81e309d21dc2634c4190995318e32a8be298bf13a43344c5b8d4e15f23e3c0c70afa07147eb47bb8d461a323d1c4a109891db63b6880101ce019403480630d6214940cd87f30c4e1e8c3c2476d8f76318c3b647bb894e316c40880e70a720194031819b0f0a317c3e387bb02fe401c2a6853098c701a40338c6298cf138c2be4c6390461f662f085ca8f770eac29c867702fe0e8c319868d0f761a9c1db87d898bf019487987ba98b314fc62c4c5b98b61fcc62ec4e51869316e073806500c6316c0cd878498b719540878fb70ee131660bf853098af10647f74c4f80ca01a4623c5510a4531162818c4180c210c261cc06500d21ac261ac6550cd130ce17683d2985b1a943464c29896e187c33447a382360d343d14c258b1e007a60dcfa70f753066251852e982305fc607c4a70a612ffe18890e497f713d42be4beb83ce075c0564be389c619a25efc2ff05652b7e07a819a956b092c1ab481b80ca01a429c8541103523e6326868c90371fcc35888008edb1b84412476b85de1cf610a829e8e531bdc40d471d80d2018c378470f86de0e2237bc06900ce1b12378c48908bd1b8e032806303311b8603480670b9e206c41186c58b06173235fc11b09891ac624c85248ceb01a424187368be314f429a4587827e01522bdc0b9016202dc70f4577a10e1b32294c0290a3302dc02b43fb806e02321f2c5d908ed0f1e29480e2877b16c431f81f886c70b5c10487130d8241bc86686c5052a0d8c1b28390873f02dc16b82090aed0e3625385390abe14ba142c0d5037e067c0c441cf89fa15f2099c1c303f504b628c8fd88257431432f836a81f3164432440a584de3a3a051c5490d19027e173832a80a7019c16c9062800f027c02980071b7e02e47a1409ba08e25c2003c0070256014e04f80a301723bbc04f80a30162026c0578053000e029407c812d1c5638940e183e90752056470181f303260e7a096c20907160a5438d90970de20d9c70140f99be2033407c8e2b03860fa417380250eda23e207cc209071617c414a81930e36425c3788587071a15ea052c09f0146026c0578053000e029409982e707d2070c878812d0eda0afc78286c101f104ce052809f014602e4029809b041243c415382910e36425c1b38f850de23aea052c09f0146014c00380a50172026c7b983e905ce070c3b686c104de04cc01280588267395c07cc02700b1029604f80a300a6001c057809b017208247c28e790716033414a85f10e36064c84b86f11d760e347b940a3800e0fec04f80af00a6001c05180f9014a073c6e483a90266366a0e7c275039d097625084c2839f389405a8f72814b03e405281cf1b91083e0d48284839f02bc1f2812d83860972052c09b0352029207cc0f9025a1b741cf86be825b09d405783e9038604b40a88c1b1fb104b60e183e9015e389438e839f1d6103e604c809b01f2362c6e481c3019a1b846cd82090e1e0e14358829481f3026c0528193073e0fa417382750dc63ac2052c1c304ea0fa410490df054e0a4438d90d301f1028e051800700a6027c04d80af039e04b46e4809b014a38ac05a8f84814b08241c582950e36434c1b380a4825b026c13a83670259073e07381a9041e073c6e440a380a6001c04f80af0136028c39480530412001c04f80af0136028c13a8dcf0ed6362a0e7c38d04ea04b61048dcf1b360e2c3788adf0529028e0e78dc903260f1c0518fd90a321cf471540a3841204b471290df054e0a4438d8f6701463ac20e7c193071a09d4096cdcf1b360d9433a409f800e027c1de812d1e763b740e78e6107523a8406881b304de2ad477f41cf9dba)) (q (ReplayFast.packedGroup 6 0x18d41f38a8100de05ac6c58dbf0dba2f4403d838505160f34178800682d706cc068812f0de6411480f812b17a206541c2807700f60f3405982e7092236f2095c1b301a204bc379905d172e018c6c28d8f05b6170c241844319a6005405982951b0e0e1488a406f838618d40378d8b08ae3632037c0d10366018c5e88195070a0f3416682f105ce01bc6de8dbf016610d4669406f825e1bcc80f8b9700c601bc03a8cd3055610d46e1406f80de02cc6e18db508760824148400b838618d46cd8d811b3e36546c8802b032a367424185c305b602d422b80770d9a43343968443088a002c00a867502d60a52052c63b0c8e05840a981c307ce13845408ce50c6a05641cc817300d60f04228815d027e008c058859f073e04ac1498309014a115c2938054814b008c7538e45032a1d7415680a48a4f1b2c38386c3203e02c40118077032606540fc8e4b0ad211fc24643098162008c71f8ea1032a115c51f42938162008c540845105263a94750847f0c02115c02a8211091d0a4e0588a8106120bc4149430985560b3c05880230a4e392c1848e3c8a4f02c401181950a4e0152149c39915020f341c2829319c104ae67281730b3e070c09580ac8b0f12647d9412b8162008c0e183e7150218d40a98159027e0cb41d582cd05e20b9c0958ead1d261c4c74f412b827e391c751812b1d310e7e31d864702c2054c0e183e709c218d40ac839900d60f04228813f073e054c0e183e70c8e058431d84e107322a04745815900d60f042288e890162008c2c384570d96339c38382e715923a1a2cfc1730162008c0e1863b0c8e05840a984e119ca0f9c0ac813f0b3e171422b847b00aa1b0c365901f0e0e01dc0c981f90ad212322e2c3630162008c0e183e7150218d41cc806b0782114477b80550d921b2c35d870707aa3b7416d80b105ce333c772459f827e05840ac86470c76054c2708ce502e60d8c0e183e70c6a0e6403583c108a20e7a293d11b00e90e7e0e18a811dde3b7c77c83d50b860bc41738ed5073e3b9a1e0c1c30b3d0d8e01180b10cfd05ce0e18ce50c6a0f9c1cc8a8102b2057409f817306c601940d980d10782462c16686e70a4e2f742e28bef016e334c2418e8097df070c8c582e71cd1171609f812f1fbe1b1c01285c497bb02e423d8cd28b8b04fc02c45278dce070c1f38ce50c6a0d8c0b981b301a204fc09786f320da2f9c28a815902ba0e641e083cf038611448c582e7027e03440d9812f1fbe1b1c1a283430a4e007c01085c51e023d6405c914a8dcf070c1f38ce50c6a0d8c0b981b301a204fc09786f320da2f9c28a845102b205741cc83c123160b9c17882cd0df21b9c5cb909717ba370c6df8db904120f3c1c291130a4e0aa46d94be7981205d25eec1c323160b9c17882cd03660194026863507ce2a040ae8bdd1b6a36f46e282090b862fba5eec1c323160bc4166863507ce2a040ae8bdd216202ec6dd8dc11bba170c2458dda97bb070c540848308f637723b7c03317b918d617680ac878304fc06881b300ca0f022e2c0b700a915ee3638054878304bc7ef86c703862a041ea82cd05ce0f046f48e1f1af2009405c8054878304bc7ef86c7078235fc6be80bb19b50f062bd8cd919bd0d8e0b981c307ce191c0b0863b02a61384672815902ba0d8c17880ac86c70f3c1cb81c307322a0409f83c10b3e18d41b1459f8abe07e429f81ae87830d0c1a28397070a070c1cc8a81027e19048c582cd05ce149c00f80210086167c1e08d831b4a36bc6d18da91b42032c10484b30552444c38d86e90e7203ec0c981f90ad213ba1e0d18b059a04fc05b8ceb078215a40f185c500aa1b0436386cb219a1b64383876f0412444c15382a901223b24765845315911dbe7268ee11db612cc27745c59d9a3b5c7698ec50b862f9a2cfc04d1db2369c7678e4f1dc6019c10480cb00b21b0435583f519d63b921b1ce091c1637846bb8e111c0e33541b1439987320f3a0b9c1c302a633940ac81730b8a1dbc2cf8e008edf054c0ae81c323160b9c6cb876f01723aa2293c0410c661904323863b0a4d33b61a2801e8edf054c0ae81c323160b9c6cb802507ce2a0475682ed1d3e0bc474982cd027e1c4e02a86c120de43142d58eaa8b8b070c7208ddf05ce462a0b9c15319ca05640ae813f19ce0b3417882ed02e638f471f8d81016e070c1f38a811c9618ec31986410c8e0c2401080271c76149e10c801f068a0f3a184c0550d8241bc86285ab1c9105ce67283e702e60f3a095c7130d8241bc095417382a6070c1f38a8102ba05cc05d80b71b3905ce1a1834507320e5c1c2863b0c8e05840a984e102b2057409f83e703860eac67382cd05e2149c00f802106123a946ca8e851d2203342e2871303f2159c36081930a2a059c0b945c58ad23a8c300847f0aeb1dbc02a4309803e04fc2ba80210082171438d90cb00aa0c246c945c5852a331c1048e8c8aeb18ec32384e1027e18cc3208ceb0782078c2bc85750d1a1314676808d012200840218041054e33bc6cd8e8f1d2e080c2e24cef80ce33ba676c06708da17642e8808b004201046768cef8b86367c74e8e8b1d72012c3898209019a0fd435786c299db3b0c75e8e8f1d763adc15486010966267a1e0c1f9035a0f02675c4510896007c2af808503f1149e6ba8e051bfe37f438982090d82433414a85c31c06) (q (ReplayFast.packedGroup 6 0x19c3c9425d89ee097240ec06500ce1ef2306c7910f42018c033860d0f2720ac3c985cf18fa2072306c7a10f223904724860d00ca01a40338edd0396018c70d8e3301821cea719c06700d21a0c30c85dd0b9518363d087911c8238f410d860d1ba302a414f8215064e030c13d460d8f421e4471e8e491c82392c727806300d2086c6e8860d1c6638d42d586e09c9f018c03480651c1e072c30a8e4d85de02b2725c21b0f4e114c047801b006e010414f82e304f539263d087a71c8f114c2254e458b0a1732720c7a71c7a114c3cac7950bb601a40318067056a11842e6822707fe15fc2d24e3d8bae174c5efc6f7103d1e4e41585d30f251e463d08e4718fe01943c887a700c61c7440a81e903321e1a3c8cc7f0a9a1e9c032806900c61e44720871d08c2148c40a83ff080e201427e8e3d0fe91e467248c7f0a9a1e9c032806900c62f7c722871d08c2148c40a83ff080e1e443c784f51c79392663f87da9c8f1e8463f87a71c8e1c7440a4e478d161a0c0e74e458f2639062eb881c9c7f039c1a847e382fe380a3d3c06900ce1e9c2e785d50fbf1f843ec87e28f4f1e9c3ef85d1103e207463fc06900ce1f623d3cc7f1c7e17643d34e3f8dee1e4a3d3c6f70fc11e9627b84c28f4338fc3d385cf0f4a1bdc3d04e3f80d2019c3ec87a49c7b128c40040fd896603f271dc3ed03f138be19e83a28be70bbc2f94e1f83a2159a70ec5bb0b722eda70bc4070731382e2a084c48ebb008c3ae420184020b7412c43fb817a0fea703c03901a605340904e05935e101c4cb4e03894614c2094c1cb0251199627286649c031a9430b4dff87ea115422043d7874e0f5a10dc21b1fe5083e0e080bf041d37f601a85970819073606d81cc9b6315143518db09bbb084c1304ddb83ea359c0f94dd9865e18a26ebc6d10e1208d24b8c1a101191c3638689709bab039c6644dd38a56062a33fd113226a19fa6e8c06300d2385a6e7c0cb025d08ce15782d1129a373c1ec86d10e1208cc1a383829b9f0abc03a4dc985fe0f8a6e2c26f0b4536ae0dc8daa9b8714f423a46af80ce08243574dc1855e01e20b9c3e702e536fe2ae871f0df536f610082589b7717942d94db98bca36d61db90189b6708bc1a8472385ae431235ec6bd0e4536c62e9868c9b5f151c12e420d8c420d32105c20d041618a26d6c6511f6936ae16e917e9b531a946b64da78a8e1e8a6d2c6550d292f8e2ec8be29b4708046bf4da1836641526cfc499096936762e785a09b3700a402a840d1b2f1b3c3614d958bae1a326c9c6611a9d364607884ba9b1f45441834d8d8cb6362e2f286949b0f0edc7ff4d8585f209ea6c1c5d70b5136060ed80ac9aff0b441fc4d7d84020b7c4b84bd3824a047c2a484c28e0b12345e9874080e302a42fc400387160aac382816d0006004403847058e0a420489a86d30ec2001403a41758a3605d2038c2cf00e11da60d987689af7011c00f46158c2a1a0c30c4d79837204d26bbcd771af220e407889229af303b407a88b09aef21a447780ef141935d644085b710fd35c6039819c9adb19e43464d6b8b760f426b3c6a70d1935862c185989abb187c25b4d59838618d26abcd4b0c46171a6a9c6550cc9354631184b10b39353e1be8d129a9b16042cc4d4b8aa2147a6a4c5df0b0a171a6a1c5d901120b1a6a0c41d003d34f600c84269a730edc1ef4d378086024a699c4970c5134c6121835e8137026c02b4d2f80c20a02693c65f0b0a18a2691c3371a3f0efc36e4d1d81ce12da68dc5810c51345e2808fc29a271a842d64d0f845e0d3a685c0e70971341e20384b49a07173c3464cfd8a9611d267cc3250c3533d628184e099e703c41a64cef81ea0d32675c5070985338632c866699bf0cbc66dc0ed06993366197834c99ab1a2c1634ccf81ce06ba664c54109ea1e8a604c5830b352fc62728c2897df139c1844be7887617325eec49909ce03c425b4bd986fe3f0a5e8c28b0b912e5e19b86dc8b1b163435c4ac9893215447d94a818aa2148251fc4a70a691c4e011805522361d3a379c4e51f4d121e33085050d42121a373c5e720311b76145838e8dab1a0433d82218442088c32446bf8c92088c1d3467f80ce0b3c38b4675809e080435545c5889611442cfc53d181d149e16e81bd216108ce100823289ff0dc4088c11106bd12460e4839b0311120e0638445838a02b2221c2e305720a7610a829c886b195c33342918b72199a0b9c17307060a440e181f3079e0f5417683a7033e05ec1ae83c184922fc21cfc54509ea128435f43998b061672184c499096d0a5622b84551bdd0a4e17f83dc85230cf41e74173838607ec005c661001505ae6fa81451bbd057605f8df282570aa488940a58046115c03b4071855601c203dc045024901c603a90a1222501be05481fa800f001c31d83e700de001c1f381c30daa07ea037c3cf067a0e0c005c4ff1991001e31d864707ce070c0ae816102b2054c2708ce515020e6431a817300d60f0422880a5000e36ac6c18da51b6200ac16d85c30016339c17882e71b46369c10480b305562f6403c400b88ae36b2003c13f02ba05840ac81530c8e18ec2708ce503860f9c540839902e601ac1e0863508a2029400581b301a204bc3798b9720da2f9c0038005005636146c78d8b05b6170c09580710521001e0d980d1025e1bcc80f806b0386) (ReplayFast.packedGroup 6 0x197475ec3b70d2d074e0e980ac9d7710543f84eb987fe1fc275bc0f5070d390672085cc9d430b8c7504e8594123a145084eb587be0edc53c4eb18cae0a42756c3b715493aae1db89d69d5324d42728ea79f4e2412752c2270b4d3a5e07a8e969d3f284474ec4e51d333e9c4eb4e9799b22a92749c165032d3a2e37988e89d0f105422145998b0216d42cc415f82be07d2742ca13193a282a12fc32f04bd39ee73d8b7e9cff3e7413c4e7b8bca2de2727c5e10bce2dea725c5e11ca5392600f83450952192271ec0f501e220d2700cbb30aa22e7a6ffc5511b0d320e36a8a8e989b192c6414ae581de2c8a540c49915010c6e18f861a81c3038429e80890f2a0c6c0d7853109562b941658215008a007a572c2e3018e0a94658801b03a6049218dc17d02f2022457282cb063632c2572c2151587091400f49e5815607ea070c53d01c2303a4f0c5e11b49249e18c82ca921f3e9c48046d581ea336215ec0f5096d0386141843302ca038436a86a70d461a7c15e89e513c239fc493890e93c30a0c4f0824715860b2c1718e9705492b0e23285a893c33a945618d6b13c12b0e3de8ae493cb10cc1418e491c9e1f6414189e4924f03d42e6890d8c4a0d3247cc41708f11b5636a82bd1d3a049c33b853d08660a0c0b289271d3239f42f988f90d19242e4a480f5170523e6326890d0d8a242c47c80f51cfd243648688f901ea2b0a47ccc4d187e1a4c62a46d582ca14f433b828308660af436a88f91d25279663689e4957b179480c49279d3206fc0c4801d054a32c475046d588660a0c29e86771ace0af432681650da90e5618f8e00857b14f40c382991c96007c0408e8681c305941418433057a038449383951c7a37fc3de85cd1cf62af21cac4330506277c51285cd0c4a0e52493c9270532061c29e801f1d03108c23c49278532061c29e82830866249c725801f1d163a045b5893301ea3a12745c32108f201241654e859d0a3a2611383509d031b143ec8ba6924f0a0c21989269cf718946774e3d8f7a2b52070c2bd01c23a2a71dc57f0b992b6e07a835093c70ec41ef49e18f7a2b6a36ac9e113c60e5419b89d68c1f195c3344443848e16a2070c52d02ca14f433b8283086611e47448e9d0c1e1b54070863708863a041418a130fb2284236ac165050639ec56186c50f7a2afa307ce891d3a14f423c852d0cee38ec36a80e08887183c30a84430b45183e30782ef20d51b5631b82470b4506ae31185cc81c31a0436a82a505c6007c16580e1035538ee29686771c763a7c7538e3c92171ef44854ea7863a0b2c10a82a51d470bbc30a4e3b88663a7c3298e3b0d421a940b28ea3003a06fc0c44ea58f7a2b9a751d07f07fe0a0c15282e31d4a3a8c4874ea589ca139c215827f06f6235436288dc9c770a0c3528e3a9d3f3a743408e9e9d4703d425d4e8d81ea065a745ce8b1d323a32750c2ef0c253a7e11085910c92038400f4e9d8036006415280ab03113a6605480a7054a00740c4412781aa049a74bc2230b453a3615e8e8b1d19243e487890c9d272784724ce4913e93a460df81f89d1f0c7430d4e8d9d1a0b8c82b4e8d9cfa0b2c10a82a5015607e40fa837b07e53a2e15e8e898a7a061c14c8e4b003e3a1e23c80491d0b0c6c16542bd82ca14f4141806b08ca021c04082bd1c963a144ef90f313a13a167428adf1bfd3a163de8abc9bff1ef4484492794421b1451242bd857a01ac6ff85a902ca0a0c21989270d8a06644914e81958639fe3de87d91589249e0cc89269cfb0bb40e480ac95871ef45614e7b941a1b145084dff857a16a46ff4e538bce28ca6ffc06b1ca637fa738c4b71cbb189c1a6490f8f7a1f64487490d8f7a2432729c165050610cc7258adf0f7a2434362890a9c970a5c0c280ac9bff0aec035852d02ca19dc14184331bfe00740c382a505de185472581990fb223d2727c7d913ed392e0cc88f293c317343128583072a27826ffc2bb050610cc8118dff0d02185400f82210ca638ec71ec6610d5138ee3508e3d1c75392663689e29bff1a3430b864b050610cc71e8dff1f4e354c4e985bb13b138f62728dfe9c7719a46ffca3b0fb228e26e9c4e509ce21c2382c0b90e09000e1698002980709246014053836a014a3b3c0b30ecd03f601980fc886b16dc21a4dbb8cb636ea65fc0bb197d149e02785269ba311fc2234dc1818e38ea6abc02d1b811abe02786ae993b17846ab4175836e05d20b8c0b502e11c06068870099171a8c30d4c118ba2186a525c0b514951d8616c876097c7150467547e38a761f8a5efc47b1bfd2f660e58dd28fe3152c5f147a78b6a32723d0c2f304c11e5629f8c108f2714145ec474f81621d3a3c8c0650cee01a42288c8a8f1f19dc33c818d08a20724036474b867a0e82243c69f0e950dfe1bf8486878f072c1e346198c32018c03382b50f1d18663c7822f0fe118363c887a10f4e114c3c9860d0f2a175c5ef460d9c7a3924306861900c638f403380691c92386c2e9821b1ba1186603480631c62018c03380691c36019470786831c9638d430c8cb103921a4c7154e4b80ca018c0348e0f00ce386c17790569c7b1e843c88e49017e38f2720c6230a4938f63c98e3d0f4e114c048806500d2019c72081a11db93906229808f0036086c14f82e308a6023c01b804104f538ce0bf882b8a62191c1d3479380c6)))) (q (q (ReplayFast.packedGroup 6 0x151c82a4a19943227c45108ef713a54156042842108f1414e1d38fe90745414632785d10a8e36a2824c6271a95411e3138a00a0830e9414185cca0770cbc500c34f1402167281cc0e719b140ce2c7823d0b4508361068668847f163c11f85a2a06313241ff83989dc3112c07084a30a761f8c7708530a05f194c3344ee18ba2104c77084c9007e11e2500c3ff01ce13224abca0100e6255a816c5ed01c140ae27d88d4a0533e245d7502799b23e9c07384e309893b2e765899ca04b1a9467c43958ba60e52810c3ab0749404e2a88d8714f901fe2a5807e81c30384228500f880e367a7fecc7b06953ed633c8fb49fe73e4450346ff8bce1bfa6a8cd510c513fc61178fef98ee2a221a4c4b306920e627f5c22f1f453f761ea83289f8703c46144fad832a11827c2c16507493dde2a1857c9ea70cb41d34ecd8bba1852070c0e10ba2112a745c07301ea0672487c627069d20ae2ee83250c291fbe66c8a9a8c330c9c30d43e189ca288a070c44b0a7a3c3c487844b0a7a19e4626882b01c21e54491892b0caa199c2db892481c3112c29e8f5301c10a1e2d485a308463092070c82b089614f433c80e1189a1a8c2be84e308660f8461a8f8516ed0386225853d0cf2313421980e1089620ac143861908661fbc29e84331d163f72765c22f18ee29e275ac32507e53a2e745822f207a0e642ee83ff1d961852745cafd12671a9474547ef933226747bb897a8c3310cc070844b105614f41438a11141a3b344f542879f5a3ad41438fc309c6064c29e86190fde2ddc117839907fe24ca3f7c6550cce3e242fd83df07c60ee41dd82f905fa18542ee903d1b4a1fbc5b385bd0aaa1d148584fc39332267481e85e713350a1e22985fb050e0f8661a8b80850f3f0c30c8c3516ee1fec5b786c5207a15bc14385e90ae6155c349917505fa0f827e1cc3513413eb65088a0d207a179c5074f9fa24a186a7add1330c3520ae415844b0a7a3d4e787890f8a7a19e44874f338c8a1d5a74ec2270b4538ce271875a926711e486f8430921f193420a84790b4216a432186370082400a472c0ab03e520ae487882b089614f407089331d3a38cc7998f5911c938ce29e8e9d086638cc29e8e9d08663e7c219891d1d9b1a946d48631207a14c42ee8fee9d3b19e474e8f59189a1a945904e9d92323fac49e4933921e20ac225853d01c224cc74e879511cb23cc4728947045e1a747e183ff18223b2e23c82f900d60ada499c90f1056038421989331c6610cc7658fad045e3b347c24f4789c63fe2766c69d18ee241a765c8f70d3a40f42ee8ecf0c2524ce3ca89329d270eac34c49339a722402487c82b089614f448789330d46318e631857c9d170c9460849338f2a24ca641c3270159243e641882b089614f407084331d161a8c2be84e31eb23e144874e8b88663a2c7498e339d9a38ca749cc3509ca238c7cc88fe9d171e547a94c8390563d1c415844b0a7a19e42198c831d161a8c2be84e31d2605fc7ad4e939f4e23a2745c5830b9a0a0c7198e8b11d9320e3ca88ee9057112c070882b1d26320c7654fe1845e2b6a765c0f50a7a3a746d98eca9e671a9434e8b2a9d9719e462689c29d3b19e46268bbe990714f407a8c2909c63b2c7948c829d270384225882b08663a74362828301ea14f47494e9d81ea10cc66c8f891529319e1a8834d0c4e188425c85970ccd20ae29e882b18ce28e4325869d1ad9319e29e86631e66275c7d38c671d393cce3518f32905720ac7f28fe09fdf061418b86129fd7192c6d44fe588663e127f0c4331fc214f44e989f10cba36a431886330a62061418b86130bba172c65386969fc33e144e98f799ef23afa415c6a30d4a1a7441589c913de1bcc4fc4955864e1cea415c4331fc21b1481e8283105605944aa89db12b60edc7f2495592aa3fac1db89d09fd71394349856e92ab25547f2c19905560f827f0ca2f18ba28827eeca791f322dca7edca7d1f3226827e8c22f17993f3e257834c9eef3ddc81e4fc585f218527e1c59d0b0224fa7dec32f05ed3eb64738f9f8d3a3e127ccc22f18ed3e4620386c508c20ab470b4e338a7e38ca7c7c69d0e3120ae342882a9f1705942984e939d2620aa7c4c5850bce171a4aac9551f0f13947d3894a9f0b40f47bcc5dd0c213dde2ee87709eeb01cc0cc4f5b8a6218c43464f5982fe35b431885309ea731744974f498ad612ea7a3c79511e53a86750829e9e8b01cc2304f418082023279dc32f1e2d3cde18e82c49e673a7451c4f31863a3be2797c06b05913cb671d85a69e570eac1ee4f2981ea2fc2499cc5d12653c5e113834a9e270fec1654f0f8956061c2984f0d8d4a186a785c06b05950386070844a9e1303d4782ce5d09713c0607a8c289d3b3a745124efd8c8e0e8a77cc24705893bde2a88ef5876e401a779c3a10392062a777c3d507410386070853d105606140c38eee9de3021c1634eef97fe0b1416380870472007a775c06500c62b7a773cfa5098a041c00f4ee58206007a771cba91f4e2a2a770c54708263b8406a84c89dc3151c20990110992143408f40e181c2114276fc0e7070d3b6e0b287bc9db318742e64ed7865e0d3a76ac65518bd3b0e2a88ec29da7192c34f868c9d9f0be41f14ecd85061b12765c6a30af93b260788b229d8f361c54d4ec581ce0d32761cd8714f13b0618e82ca9d7f) (ReplayFast.packedGroup 6 0x1a3e5a2868f221a168c113836198ee2a4217dc2fd05f60d825a3cb8b169243045d64b45a21a173c89385a3065a3c5a59fc287162a2c2c59f87950a9a361c5474b3f93662c545d882ff21ea2dac8868b8909322cfc14182b10566089c03585a30b4a1a2c1ff8d0b035d2cfe1d283ab21b12c2e7c787e695930a1c2e047938bca181a2e0c5d51e66108c89042878fce43d40bf82870d4242bc2e08b0b02ca1e4c53f832f03c20d3407888ba8f271a8433087931e8e2cfa2e0c6a116d62a3c197879319e62322143c17f02ca1f9c87a828715921704585468f8d061c622e0c5c1160e34e453f45c189321ac47d4852121aa2bb434785c0967f12647d484b701e22292585cb5b16623ec47c78b6c95932c547c788b5951e0edc86c47e9a16a2c1a2e0c5c11bb10a1e74085d502f60a1c87447e78e5203ac3f387950a9a1fa445a8ac9161643fc5378b37891215c2585c6ff178d2b265e48d8d178922d65d98bb521fe2a4a409c5e10d291fb617f84890bc218223f3c17f0a7e1f9a3f4c0eb0e521e542a6817f0a7e401c1d587b307451f9e2e791270f67191c3d8c44b0a691cbe1d2820b85061722075c0eb0416287c50b90f514121394882420b81d6082c51c8729140e10ec6a58a288a3b3e9c4ec443787fe367a105c72901d643d41058e9f086e139428e86450aa2367c1ff8d9d13c2281228ed0f50e5203ac8998437a1a227ea105d0f51416126451289ff087643e40b284370416288a24eca2513fe43e47d88165144e0fde2e791271e660d0c1a28d4081d71ca407583f7093912c67e78d26893b43d45b284b115120cbc7e7849d173d12c65cf8a890a3a0cbc88d90730e5e12c41a6472f897603c40f088c28a3b0cbc24ecd2717350fde1fb849d17662a042a88165221a2a941978fff07560ca41d183a505360d146a090ba893b12745408ac90a3912765a5843b20510fde87a913716dd03ae39480eb093a0fdc2728fa70cd2195c541470199522c2a36fcca9167d1aae10a90da87ef43d424e8b2f132a1f9c3f48b610326164c538832f1f720f441a6834b006208a438080cf01f61b9437686ab0dbe0fdc21c8f890e8e16f2380cb611a4e2d7a2c6c4e91f8512765c490f516b629fc1978fa7069a12bc6938b8681d71ca4075849c82db1aac397840c81d705b427284991f4e367c1ff84b701ce03ac07b858d0e0205948869131065a42ea380c4e509323ea485186688b1b0ffc272859312be16340b2910d21523e8a2c6c7b10f66139435883f5081a1cbc35582291f4510de32c86571519082e2c28e450c520a0c7a9420788ae18220b6c207093210dc24c8fa903260e1461a84e90e023ea4032843b03260e1432a858d065e0db41a5834d009e082c018816c8b1b3e24546443794ce0cbc6938b44845b15346d242078932164c5a38815102626cc32a8a8f065e0f44314834b069a15fc1038227045a039c07585a50b46107434585cf22562ec40b285b90d6210dc2c6458b98ee00c41978dd90b1605b22c4c5cf0b5112762c4849d21ea434432a8a790aa23e9c34c84eb076e22d40f08b008b13127487a8b370aa21bfc59a449da1ea064c2c983850fda1fac4cb8b6b166210ec539832f0cb20d341a5822d045205b4311849b093a173435582ad0e5e103c230416d9f6618a47d481b70b1203340b641ab88761174230856b055a06ac28f451d96ae29bc6a5865d0aa20cbc28e85c10d2905b60b690810d6d44de5c090d1167544ce24c8a811b3e12dc0b283ff01ce44c6886875720a6169c00d868b225706bc05f808ea25312647d45127a21a1d5c2d1512588761172891c24d0b51448688685d50b463fb4874511f8cb2195c53b511d8cba1a5a394c5d51d0244443944e818a9617540428e80a2372e7c88cc6e71735445e197865906d144462c790e8a21b19142c79052a217049487b510999da0e82112c225053602b2143c23d050d0386070846ea20b3e9c4e751038aa2286a880c5850bbe172287fc5e121fb197434a4a05940a28748688a36a1f705943ab50f9942e27fc7d48a24a1ef438c0e183a2a1eb10643d250ed99da0e8a874cced21cf007c872c17b20a533b61a18ceca1c706bc05f81faa1c3006c04750dd97920bfc4e150db85c60a7a86ccbb113660a4c58a50d594fe3ea453350d18876352a3d2c4a10a921e92867c43b1939432621d8af71b0e29ba863ce5d0a4132a62c285e719524062862c61f075617242908f8585063e12861c549021e143426550c188763e2285fc32d06953ec62f0843b1f6242b42e382830756188c1d281651f512bb65768ebf14cd42ee78b85a49e67168479985a8a16f10ec3ec828307420eac85650998942426285acebf14fd42ce05581d1065142be32685d51f69352e2a88c471a960594311861f0b9a1a64810c283204142b62f085c70c3a1a5a667c34f056a01ac66749c1938208bc63b8aa2a157424c4d950a9844e169222fc48900e6117a853c2ff0c11428e32b8659153942861578350a13b3e64542509b8baa168284cc50b098542562a88698a12708bc63b8a8ea1231744626508d938642267cc8aa4a10717e430a507b843e0c5413b502d845e0e62770cee1205a113a83cc22f140141d66c389daa0e72a241db8b0ea0e337fc4b7506b9f322a4a834ca8920c73e644d64ec78aa23b1a82fc4f71dcd41660b28328a0ab)) (q (ReplayFast.packedGroup 6 0xde45ce85c10ce218744d44671999e18762f0861c8b8319c42a885fb1d0a17042b8467195d62c344f6897d045e0e6470b871907fe2be43429098887b12242b94379886e03ac33c854b21220de421e8b1f172615446c38a988a0b361c54b443d86f203ac21b8505087a37244dc443d81d610dc1bc8505087a17846e4843f0bda2662282cb1d1612154487f8a58887f15446528ec2887b37244d243798cf2152c848866108a610dc4ae89ab06f210f42828ffb0ce210fc4e08a36887f3fec2a8868f087e361c4b6443f8b0615440c98d4b1d8601a421f85c31502361c0b289d90f7e08bc58b839905620ad419a833308120bf43d580768d1f284c4cf822f18ee29ea338c679212227dc5948985160608bc2c18ec31a96170c2198ff9056a0e64341806b07fe11da21ec4370a9619e4848895d1356154421e88db0ade139c2f68b7e887b10dc2a58679212225744d583790ce2154421e868f0f662162347c4ad0b0615446a58ec30b862a046c381650d1e0cb458b89d8887b19e42a59091087a17b44cf443d8aa219e42a5909108a6352c034843d0dfe287484c83ff073208bc5194a1d8fee0f7c1dc83bb0ae20f8c17e91748ce322844fb8b29130a08bc1cc83ff21322f7458143798cf2152c848867106f20cf421b895d1356154450e8d8714f62a040b290f701ce2fbc4424a1d8cf2152c8488671086e25744d5855116060cf41bb900121f60d5a4d5c9ab16c228741178c77150d2d8619e837706ae300c1ac495d92ba2d842a88f471ea63e166c3896a9ea73a145b04f479b922572742c5510b06178434d90c50d292d864ae843716c226a42f08ebf12c5342e27380f11ce12d865ce895d0a9610dc5b08ccfa13a286a5b0c5e1207a3afc5c3822f139d0ea625084f90f46041c08c8b6119da007c0bb82210e520e841d4853692bb19845a48437199e25f44c18e8512b9333e5ce8437199e15446858f4713ea2f7444f4f47886e2e7466785511a16160c2f08ec29e67140429b4ec38aa21a6c54085c907563e12742c55121fd342e68585ed1601342e2f690ff14a5333e44b89ed045e17b457c8c9981e20d425cec6610a020ddc29b4b8b85062bca5c4c5050cc22d1a5c3c43305fe0adc035839907fe11c25b0c6610c96128408c8ced0d7d2d262828b47870214da5a2c3ff0b392cfe1db8a96966317845794b2f8ca61a6258bc22f199d10de0bf853f086e14fc0bf864b0cc21e5425385650d7e33b47ee810b00dd1afe33c86bf20a5042e0858085035d2c2e1be866e960f0cf408d8c9895e7160c2e4468f8d1e414a578c01b003a0492576c43b20792b26117834a956b03c46d9499d9ff62672502cffb10d927f644b8a5513af03c466c48c9845e385a412c33d0eae0ddc1c447298ace13822e0cb2909122bca075c0eb02fe1704075817f0a7e10de25387b087ef13a47d3428796462262075c2870cc603ac1fb8729050e198c07583f7086e0a1c33180eb067a20945c48b8b1192405458348c98bc242d2412c43721ea0a1c33180eb067a19544128b6b0cd222d627487011191209621b82870cc603ac19e90f5104a2cc485b8b6c904b10dc143866301d60cf45a387010caa0cf433484e9216e229221bc2870cc603ac1fb84370e5342bc143866301d60cf480a86a8886f0a1c33180eb21ea10dc19e8c5d202a209221bc2870cc603ac1fb90f5050e198c07584370e520cf42f08c5d132a2cbc24490a7202a2be2394cc5d16c510de87a8437050d1c061ba8c92886f31742a889e10e022ce2143c287086e1ca45128bb307ee364c45a8b148e531ca421b89d701d60fdc21b89d701d60cf45cf855121ea2e045ab8bc9091227f459589e911ba139c2b649fd96ae2f2424489c3214e27ee2f28bc493af0a1c55a91031b260a1c4e5c9f5093b361c4eb4437850e10dc24e8a17156a2e3224ec729086e12740758b41135a272c1fb8ba093970cf42f08489214e4054587449d850e2ad44fe849d1f1e287224ec5e10912364c4a990a713d910de3948437093a03ac5a583f7067a42dc5da449da1ea0a1c55a8a0b0932127221bc437139603ac19e901493d30dc464949cb9b2610de39484368f67139c2b74437a1ea10dc07587b3167610ec64e83f717051ece21b80eb0aa2272c1fb87b2939710dc2a890c919391ece24c8fb316b110de14390f5156a10dc7c789fa886f12643d9863b0c8a272c50290051b3a138c21b49cb8aa23ecc87f89ca8f671ecc7c78a048f67154485b87b313d12ad619e8ab487ef0cf412991110b9e0fdc56485a2956b0ddc55a4ac982f60902532c24b0b4927ee4fd8a09142210ec74247e78aa2059480047b39b0e272a129c11704a60d72143c3470fce364c1434701a1a22d8a36fc043035d0a1e143853f02fe1e5485985c10f661fa230ecebf12c62b2453242879616187414387e70e521c0436f864506860d1438c86831a8216824d3c5e11d7d1c066a5855108761bfc5788d8714d51b7e36f870119522e643f689a695931224853461d850e1f9c7c7861d173a2c346e489a88c3b154430e482596c23b0c58047e9874e20941d1472f85fe181a347c01b003a442a30ec61d0cba361c81a86948c3b2a8c6c68a9c850f1f9c6c98ac9050e1f9c59f8b450d1e1e542a687e90bc21a5434d861d07561cba3f4c54d162e361c548468f8d1e17845768fb10fd1) (q (ReplayFast.packedGroup 6 0x15241b0821b0aa220243f3822f162e261a404d07513f11f9e1a8834b01ce18945a284c88e1f28e44ed85830b9a43fc21d8a3b20a2281a311c623208d1b36202836104361b341128a1f135a2e7c1178a890b0612842a4903a8d9b086c1b086cd080a0d841d387e9050642cc3f18b9b173e179c57946cd82fe2ca22d7c5650fd1086e2d7840518ba086a2d7c11b0a3f15241114441894240c2111c4f70f45086e10d8fe306de1d5c0cf83588437086c2028c3509d626e44ff83b70caa42544d9421b82fe0e9c3ab90530436088c575443f844e3f8a070c5d101c211bc2a684330a3d10161b080eb080a2ea45bb8bbf0882191c1968a9b0cba17ac5ca84991a9616bc21f45eb977e31642a686ff177517a60858d870aa22e52220c40506c203ac5df8ca9177510267638b94880b0d8420289b70bd641ac51444058bd60d84407870f080a256c4e185830812191c4b7844112da26b2220c361138605fc29f853508663e244df440986c208944d685510fce0e8c5ce896e880b1c3c40785eb080a18cc196864715920d8451c89db0b06197420490eb143d10261b08a3902fe14fc62c85350a9a10cc4048ff2880b1c3c40785eb06c208942028b9f0aa22a040b283a3173a2a92202c58306c2064c586822f1c0a1014141868f15120cbc32e8d51069d10161178399081210142c186c50b9231f415885e10bd202cc03b86cd0dae1cb43838441091e3f32586c36113b6287c3f38551173a0e8a112c17f074e086c8298757044705fc1d3822307460f2c0f282249013329487f8a3a8e1f0d843878b0d10112c5e6c3896e961b1c3c1b0880f0bd63b0c1968b1516522a040b284990b062c34314854b1a9610fc32e85c3162e276a761c361101e17ac3878c0b02ca2a045944e05a1a2385c1178a1e961b2ca43d58b0c98170e8c0e187e88e1f2bac085c53f02fe191c62c85350aca3f7405481fb0216112a2f5c5eb0e1e08ec12490e88bd70d842f58b191a722a4a5c8c5d108f12bae0bf87e921661e522f5c5eb067a26bc601870e935f0dbc1ac45eb86c226bc2f58809935a41c44c345eb86c2203c4d785eb154a2a242c18ec30bce2a822f5c5eb16560edc57545eb935e064c6058e2f0e960594141865d1db20edc362869917222a0403485570aaa089c4048ebf056a0ac41cc8e170bd6381276cca81161d3816059802f2179302e4d7833d07562e443ab8165150244625c8c33d06ba039c08683df17212fbe2a888c29723228c5f78b0e935f0cf40bf853f1c5e0e9c3f483ab050642cc29984330d8a2baa407c361134226bc407836116de2e445b28a7d0aa219445c08c0b02ca43fc5c18ca51676361621d8c46999f197484a4ca58d4a0de2605c5511c5e2e761d58ffe97230cf4407817f0eae3f8a407c36116de203c5c5cfdb1429203e582880f20262d92407c17f1c5e0eac407425786d20f7412b8d84970f268c2c1849912ca19646ec4b85a20e1232380c70111750a1e19e835d01ce04341434b6199c229ca5a1c5bb15f12cf67f59104965341a450f4b15a11228e2586ca0716173e64537461d880e1872583c22707312be6604860705522bca575c3df165529b608b824906b919fe10482cf0cfd27fe380887893731c0444a49b394e23e9c2758701115d26be50a822f130b31dc53e48258bba2e2a407c3df160920367f2846e8b833e9c4e8458b873212cc1a843a9864e18521bcc5d11f690dce0f280ac86c30d841bc80eb07520dcc4c28b6686e717041b0837901d62a2c5d28b8509320dcc510832f086f349c5d1437386e60ea61b0837901d62a2c1d48b670a922c1c510832f069a039c3f643a986c20de407583a9168626bc5888ba5101e20340c98385086e2e1421d87c9093244a40b2882514420cbc63b834d05523b642c543a986f203ac1b08a8b06c20de40758b110cf2152c8488ba7134e2e921b0c37906c226cc1d4909314490ea61b9836106f22c5469c8a8e86c32e741b085c106f203ac1d489b91346262c21d903d0f7e178434e89b49373152484c83ff0f7e1a741cc822f142e27fc7d88a26875319841d489a3131638144cb8fb11b3e26d4271900487530ea44dc8e170f5608bc50b49b993fe3e6453343a99352282a1b0cd930cf2152c848837914da2e741bc86790a9642441d48a27045e19e4848836087532e7433c854b0cc217041bc864b075227042c18aeb13722bd62f08aa295d72bec52b896d13dd2a8e5c3903c94db25fc4da85e11d7e259250ec01d21c9270650b8f9914fd26e611789ab934e27424d4c997134b3e6453945c182fe1e542b284370d421702085c53f02fe042c67649858d422c2a1bccd9306f125b624c8fbc8f4f08bc3d347ed89f21e8a2e0c1e5015a0f241d28cb106fa0fca1b9c66106e6344a282c34520a512760228c0a86f303ac21b8379093a17043f6855112da4344282496d8aa2361c534495d994a17223f6c9a517222cf43f68f8f1725170658e8aef21a22c2224ec379093a25742e0896d21a23e3c2a88d87154525b62a88f8f1b0e29b22e0c379093a25744b690d10b8125b67c78af492bb10dc24e8f8f13551efe330900c8f5710ec7c8461d8976385c073822706b917067c78b28893b0de421b8b9d0b8218742a88e851f0a12741178f9b050642fc347c55107420e9c1d581650d3219c630f8520893b154424e461d886e) (ReplayFast.packedGroup 6 0x128481343b380de03ac0858ba519522e8a1b0c06f01d6042c1b08ee2821701bc1b080eb02162efc1d984e509d62dcc7fd88d0876703ac037810b152e03ac1b0806f02163e9c5df410b8766042c2a4840509c608963d1811919d9042e075810b076618cc112806f081230d42728b5d0aa2434459989e1194a2dd2204c10b0766191c112817f0a7e14d4219880f08090ed62c285c887670ed407583b30a92089403784a11ff61014275887f204e21a2202cc3504490ed608585210767089403780eb186a13946548b708217089403780eb076a191c19e810b076615247fd8408876b089403780eb076a152436684a11ff61014204ca19186a409c275887e880b11041dac22500de03ac2d783b3986a139453a8afd1bfe2d721a4c4eb11610896075806f06c210141a482250c8e2a6c1d98b950aa243445a8905121fe2f021d9c06f01d60d842f54225869201bc1b080eb080a08945ca855121a22d44828868f17820a0c2f0895c869301bc1b080eb16420d242f48a9a869301bc1b080eb164210143668408835740e454d406f80de06ac19e8349215628921a4c3490356191c2a483b309c6131408c834321d10ece1d983490a9206ac1968860876706ac19e806f0b820d8403781ab067a28a432383490a9226dc19683b286930d24311840500de162c1da8b87132d162e1a4862300de0ed429f81ab0c8e05fc29a843300de3e244d843b58b1626921a4c4050b0601bc0d5833d065a27445058659069243ac50b434980de06ac19e84050c46282c274886703c2042a037c1ab068a0d0c32383490a920ed40d5806f0e1e1e5c196834b045e210a3cbc70f00de0d844e183490a9206ac32387e68e1f01bc0d5833d06c2153e74c8a38869301bc0d5833d080a188c27282879d962842037c1ab068a0d0c323806f0e1e153c1a4806f050e13ac272879703c221323cbcf9903c221e2143c54f050e0d2403781ab065a2b247d381e112c6258476488448a9f06ac1a283430c8e1e5c2a788128f2f0d2403781ab067a1e5c409cc3500dd0a1e03781ab0686191c0bf853f0a6a204c1438119186a138c773481382fe14fc0d586470a6a10cc3ca854d069201bc2b7880f89d613940f08f8911651e5e27584e503c2218a1a4c06f03560d241a283430c8e1c3e61a854f8a920ed627184c50232007a1a4c1ab021601bc19e8349076a254c2a88c3509ca25ec77a8960876b0d240d5832d15910d260d5806f067a0d247c38950869306ac085833d00de0d2461a84e513d63bdc4e6434992da2822037c3b5069201bc20281ab065a191c1b0854f12de26b42a8865d0e1e43444c9470fa0a2204c4e2454f8a920eca1dac1ab067a0d841a48a1f00de10141da8a0708763e2451a43b5a0a23a1451d4349880a15240d583430c8e05fc29a828702320d221d9c58320f10d262a4905e80df10142a481ab065a191c1b0806f06921c3c117898712de1e643cb89ad069a039c1ef83e30f4613241da83b309c60ffc2b785731ac2153c05d87e38c06200a387c5490b0628021a4c1ab080a01bc19e8361101e287a037cffb0fc605fc2b2806f1fb90a1e2a484c9035e119422541ab86920a1c0d585490e1e2594197886189ee3b143d1470f86921284387828690af1744209846e86930a1c0d590ab0c460d242028287035626a42c581e110c9162e117858a869306ac143840515d6188c32a858310ae218424c86290692319a430c3471382268a42bc1ab13520a1a311cc3508090a1e0d58623050e110608d8856850f06ac1438a2516d6110445a8c34909f05fc1d1428783560a1c311c62308810a1e22081ab109e0a1c4f4836f10c20d5a432c99709d22142143c84f088206ac1438357192621861138c090b6e2da4380c4e9118d0a1e22081ab0e020a1c42bc35d143a0f02143c355050e0f4408680e70b6e2da45918d3910f91c0642784410356215c09f810d06ba1d5c0bf870090af16bc5ad84e91175213e61a8440850f0a1c57d4623886a288a290c11b135d11060d58361145206ac1b084051766046c1ae82270a9211020d5c5210c4606ac4ca84eb09ca21842a8884f133a215a430c521132a139427581ab0c4619542a8884f10c2078421a885490c315444308ffb12f61a641db896090c321342f690d11095213e32a822f0d320eac1d1834b02ca402a421cfa712d5086e2f08b428357148410d899509d6139442181ab140a3a7a421c9511ff6210a0d5c5830a42265427584e30c46086c42785491ff6128426185ed07fe21840d5859c909f14844ca84e50c46086c2a886ff141d188e2908623044a22bc2a48ffb094221944ca84e309d6130c42788bf07fe40b2432c21b0c4608944578ffb10ca14847dc89ce915f188c1128521132a13ac27281e1115d265661a852090131a9475a46238a42086c31185af12a615247fd880909421f9a4a9c95318ba26524a9cb3d1f32139453846238a42086c2d7895312da28247fd862292db139459e45af82fe16bc3ca480992c63ee4427470f8a921f9a366c7e302fe16ba311c95310ca13ac59e452184360d8420286cd1012193c25085490aa21c3c4b68165136608bc31185209367270c4b7855121fe27148288d85132525b61d186bf07562cba387c55113b6197438782831d260e82387c5510e1d1f9e11787e6901f28e486885ed140d202620284a10d9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30c03081f496b72d7448b48ed85061d32471c91716b6238c5ae9025126a23b449b8eb1126123b61be8d13126218ec31b8fe30b4623b4497822f0b6a3c1a5aec2271262364c49b8435125e092c4768c7711fd2d6e18c8b5d125e2dac5ad893696d70df4350893107e60eac55e861b12692d6e1e885bb16b52d7618c8247058a2d1449b83d1126216e45adcf0d12692d161be8e7e95d7160c575859a9687012400f483d8ba636a23b0c7cd107a1d8235bc3f5006a1ada59ec4551bf92cbe0dd8dce9653036c5ec4b238a76380a206d12f08192c5e113827c962b05fc77e4b0d844e09ea585c4191b392be629d852e95eb0cdc1d6836895d72bcc113828305892b2604682ca954717746d24a6d85aa32fa3cbc53f0f2d215e2a3885694bb173c891499d8bae110a059c0b31aad208e29c899c8a4314fc290423f8bae08fa239c53b104508ce058823288e311cc3458470943b01946d04a198076400a50bc99500dd282e85083e294130c741218280940b16848198d409403142470549ff893203bc25b49e985d2120a4f2cf5b0c2127867368dcb02823aca4eec6390c760392211c5cf0846448a4d1cced003e03fc0bd84a9134502f605e808e800702cc00149c18b9e109489149b9876221ca4d9c1c3186526be05489e4832306fc0c849a9808e04924d2c58f12d9268e09b80e4933b157c60749958cf21eaa4b6c5cf0b4525ae038861492bb07441d1495387620e42464c54d181d14860be852082e300bc0b848c7867a0d620e3c1c701b604f2457c8af12b522ee00e904f20ce01b2387c6991ffe1c3a45ac2f50bf1210e29f84ab02fa1ec22f5c5eb10850f4e05480a707a522be4f3828b1471219e2d186450b1e0d74432c105003d218e19f8341003d218634a869b0cb62b8c1d88b2690b307148714843956e0efc530481387621a62407ca5d0bce296a3ddc5491dcd1eae2a287ba8f2b022467e410d821a0d7a3a1c4e514811c3e32d8aa08d9b2aa41df8a528bd70edc1d88a4e8b170ec41c741df81ae036432441d383be074a2b0c3b115791486255853086f327241df89dc85ef0f243a142878a8a359a10dc06f03d2086a112c37d090d086e037854504361a8c2e883790c66075c29087e90342114423a421b81c2138c03782250b160384037821b03c61e5210dc5eb0b16038403781e304361b34143421b80de151427184b50ac2086c17b456188a233b404287aa843713a410d886f1f32221217bc06f096a15140eb87e9034215842a6857905ee278453d42f78e1e0bda2b0c57d0d0615823cac79509d235ac42c47959ad6267a366c4e91ad6236a2c5c0e10bd61b342c5880f09c601bc112858b0b0601bc2a284b517161e54117906909323ef45308af5154d1e564fc8a3b134e276a112cc8704491b36037869f1c6603822f5c06f067a28740eb87950fd20d7436685eb0e960a6c536801e8f57105c23845eb87aa1cf43a540e18216038228bc5b70b7628ca112c5450826132c2a281a908a211c2070c0e100de15142f582250a2d1e5e0bf85348f2b075c0cf87e88a2f01bc07085170c3b067c66445eb81c213d403745c1937e08bc51a458b962a270a28bc06f03ae1fa2220c2e707a9038661a80e087670f041ab42f784362c0a070c0e107660bdc03786330d460de419e8441171617ac84685830a2e12642c58fbd12dd162e6cf84071615145e4d688c916810bde07083b3067a18cc196806f0a8a19e42c585db0d1a170428b85eb20d212646cf840716ae29bc2c182f68bd7281c51c895b0f56287a2e0c06f0c8e15e462c458b80de07a42c54517970229f45c18b650b060bdc2f0903d0a2e43fa2c5c06f096a0cf42a28b8b0b1641a424c84b701e217022f4c68308dd17060f188a30b5f34e4443458b93f228e451d895b143e12642e044418c8e01bc2a2817f0f610ece037869f0c761102070c06f01c21e5c25a858b0b5e2e7c24c83b28b5f03843cb858b00de12d42d7900f19522d522d7c9ad1682385c117861d143d162e070879700de2cec5c084b516ca10ec81e85e716f912d62af879481c31e5c08580e086c327141178a3a821707a403740e180de15142d785eb02162cac5cf84991b3e0ffc25b80e7096a1d5c1b0835d01c2437225ac5451025042e2d785eb021601bc2e886a306f219e46d6858b096a151424c85e8896b26b450f822f00de13f465681a10ead042e0858ca9137d042e2d785eb096a01bc2a2810b108612646548bc70b8317842e048438b5e3fc450f410b82162cb2407c987138a178475f896e896b01bc2a2880f093212d41ff84b701ce0d743ab881382ca1ac421981a108e1203e8398a891742203632e87848bd716bc58289a100de151433c880d101e2e0c35185d106f215f46d681e70a9a28542c581a10bd5203e5c089a714f9203627e806e8f2f002c037470f9b0e15342be46cd83c6079c0cf817306b11a3e03086238a2210c22f5c22f0eae0e8c65781d11fad17a62e884b507fe2032290c5d100de1a8c29045c1954612d42cb8af88b1717442b0c4511fa514862a2817f1eb20e8c1d381e70ac218d2287d05d0e7d11062878ff888130edc14943b39702341c5ab43619e560e8a085cb2b164e03ae2da85df15f101be1b084e300de03ac0858ba50766191c196833d14422a2c1a680e708122d9c21bc549098910262578436880b) (ReplayFast.packedGroup 6 0xd245b34e3396d213ac45947318e6228bc2da8a3a9bb321c411788d48e0313943804d1b8c9a192c3278be90c9619443988dd31451320e326864b0c9e19446bb86191cda2104600c92b01e223da30cceb30b7616dc30c48cb89ca13a44654be996ee2e0c5edc5b516f91cc6326864b1b9603c446f85b511a9186627488d681ef1864030864b0ca203dc3988bdb1c6628d44a181e1164e095e197865d076e31dc113825697b71cc4326864b0c9e19445ed8eb309ca2fa43b88a2b01ea078c49c4be99d6619442dd8517175a03d40f1894097b7018427186810c9e1a1c32887c7062a184c179827b044e2afe55f8c77141d2afe2728c7714451cc6271864d0c96193c53b8aa1152a13942dd8a8d0f8e2a7a07bc61900c21a043258687157e03dc2da8bdb0e623e7c5534bdb8d021a1c7cf8e6c8e63197c030861901ee1604325864f0ca21cc44958c8311ed1cc6030861901ee16d4340864b0d0e19443988f9f14751cc603081e10cbe186407b85b50b02346c5f48bdb0b561cc46004be9827e009402c86c70db213c42578be89a371a04325864f0d0e0bcc17286131706320e2578dd897d30cbc32f80610c32346c07b47318c9619441748f3b1a2d03de326864b0c9e19445bb8a2f01ea03dc49e87310c96193454d85e50cb61a5c326864b076e07845904731827e193431986810c961a1c5e085bf062a1cc430986cb05de0bd402c83a117d22a6c1df8adc957f01842db85b91906193431986810c9e1a1c3288eb3141a0c5430982ef05ea0bcc1d0827b157e3a1611390769907138c32686810d0e13946418e851f3e2e9a742c64d0f8e078c49d4c8389c619343288e8501ea1f1c51646199906138c74f864d015a07b430c8eb309ca3b0c5d385b71d253b0e326864b0c9e16e42dd87709d6719343278eb31d6b16e42dd8b709d6719343278eb196ea16dc5bd4e9f8c5618c409c81c509c1186634086870c313a4e344862b0d021a1c3188e9309c204e405681cf0c322eb2749c6810d0e071424180ad0c3607b45d64935926a13944944e858c9a194427280f51441320e326864b0c9e19446418b77145e03d40e9893c9907138c31586810d0e18c474284e102723a4c7368c830c353a4e31584e30c62138409c8e930b6a1a043258687015a074c063861b12913a4e32581d312853a16340864b0d0e120c0e9861b1c0a39b6325864f0ca238cc2da8b8301ea28ea719c64b0c9e19445be80f5146938164a185b512911f1e34486810d0e1f1a701c9e90c211f1e3e38c8a9baf03c446f4dcb8c96194446c80f11469270605d89c09b5b19741df86969b530dbc4044da18b063762575c2f915d5028e32780a29b3f04a42974d8f85320e9a6c2c03f012535f611790769ad7091c6abc5d70b45354606181f49a97151c20f84c29a2f09e413d8061070525760e5895c9a270ccc1a64991816e180c4c84ab99572452a683c5bb127133f632786770a761a3265fc5511b4932be29c8545031502f601b80bc829f12843d184c3008e053a652ccc90a8213d4649c047098532261df8337071d319e2f085c8981317542d44ba58a921322558cab1077e296a5cec0b100ad2e2e2a384ca805b00b41578dd701652e1e00e811e80eb008c03a4b6b85e209ea55cd1510609053e069814e94bb01cc42d4a3d80ce019470449c185aa28f24c8c2cf06151b5e37e86d6931f175c2d0498d818607040fd498b8382438a3b8cba316e213945dd45bd8b5635f438a87310b791c362e787708d5f1abc386498986f60c641f989798d060b124afc5d305890db61b68909009a2ae24a7c37b1011238605b8d8f00ad212e1798ddc9037012421345ad92be264c2d68637131e16dc2dc898d1322173c6ce84191312206c27284e91316212c3518c8b1f3e0c9c6c0481b92be264c81785ad92be264c2d689910b72263a311c4e31f4d16b64af8993131e16dc32b898d12f22dac311898b0b5a31ac40d89888b5b2dac4af8993131e16dc4c685cf206616b44c489c11dc916b64af8993131e16dc4c68b6b0c46262c27285ac8c4701842e790330d46322c3118f9f064e350405684a9026e158c67a45ad96d6257c4c9898f0b6e26342e790330b5a253c5c38a5d003e03fc78088e0970f039c6444b6b92be264c4c786570b6e2dac4c64b7388f6123a5b5c84b16d626244af8c5f13252dae4af8993094210645f18fb7131525e64af89930b5a253c271850309ee212c7e1898892bf2d6c1be895f1a7225e25adc6611e6516b65ad89930b5a26345b5869d132216d44c74b6b96b6264c1bb8d168b5b0ddc12583570c7619142d686830b452d6e4af898f0b6e16e44c689910496173c7dd85a3083219144c48fa709d2212c48fc375123d0406431801f02020d624cbc5410d462fea48fc5cf049640cc7dd835b008e040400f490986d20db40dc812e91c719dc29f8c4c90a3191c31d84e08bb7176c42884e510991d4e4d089b709ce216a2edc4eb09d2265a2d8c55d02de41b43a9415f922e238c5ad8b6b126e057c2ed893482bf0df419288090b620a040e180c302bd176e49886830bca2dcc17c85db123e175449785b50c0d176e229868312622dcc18c85e50bf60df42ed8d130b6223fc31d86370b4a40641d583bf121210bc1d08f9d04f92dce1be83f307562af25b5c93111c62dac758893496d7173c21a892e96bb)) (q (ReplayFast.packedGroup 6 0x9b46b980531bbe0324267816b026104d60298ddf019204d21fcc0531bbe013416b80c907f20b9c1718ded1bce06e403388470bea42c21fcc0b70ec500067ef80010af50b863b48de485bf0b846fd40dd86ca0962029c2d70192036c6f0806505be0fe40298dfb05d20bd417782f31bd237b46f38de5182a0e2c02784dd1bee17146f8817509024192029c2df00a637a406d82e71bda03747f38ff280a712146f2826d1ae6012c06d8de105be0bc46f682eb1bce30541fc80a900ca0b5c06480b71e0e1c5c02981370d76064c24583d903e5122e60a86bd1bf1121660a83f901b6378403284dd1bee12142458d731fca30546d18f9a89170fe404dc09b1bf10fe606d83f91bc10b7e06d8de105be0fe60db855685bf02dc056815d202637ec2458de90c0211fc05790051bda0b7c6f280db1bc201941fc90131bf60b7c7f28de4a04b14542285013a00a22d46f650058bf24012807c451089614f4298500d8aae402e23e8df2a00b37ec26e8ff38d2637da783c0dd01b612147f38df68beb3fc46f942e1803a1e8216bc2d7059a0b7e00e826085af0b3400e80b71bca0b7c16882d71bf637a46f3829f17fe17d211ac47f05c242c205bcdf3016e11f40e28df6816f37cc7f88f07016e37940d88235037e070c6b98de1230637b27f8c0b9180d3c1e05b8de5015637e42d585f91bf5026e16f809a9b7b088415240b7836209b40df81c5038635cc6f08df71bda01946f5826904ca37a46f180b705a6009c5b98df29aff1a2c30d4c15816e301e1368d728d7b0b5435e4c0581722dce23e91448ed309a46f546bd8bfe0c2a04cc0ad0c6a0bc41738de71bca37a40338209180a02dc04c8d7e8917031c375426d846a09b46f544478176180c5b942359be610ac2458de50ed2379c2fc848b1bca37e41748de90176180c223820905ae37bc6f18f07006a0aa418386bd0469122e2158df91bca37ec2458447180d122e6fc85ff0915301e6f18f070b792cf61fa8b3c8ed3030c6ac82ef1bda02b437582dd037e377c6f083650ed21be481f8dbd1f3530162d58c151bf52fd66038c0508fa3f746fb4ab9859e0aa455c8bf522253fae1cd81d120f93fa66f582651bc53f962d58df89f37111c6f1473380ce0b6485847158172015a245cde904ea37aa1edc0bb07b50c1e1548306814314ac2284099813216ac39187150e66122c2e180a11be1122e245849188fe37ca1fcc2d1009e0fe440181ff04120a9c7f48de6813716ac04d8f9a888f09cc6f540a18b5602840d88df308a23f946f684910c6a379c39187150e0e391c2234fe5837a06d46fb852b1bc112466f985ff092237840d981b71dc7377c2abc4dd1bed12462d580a10a5637dc0dd8ddf01b63b8c2488de70e461c54383855709253b8e05481d30399026e000800f013539966ef816b22fd397e1328dea9cab13a42758b669563174c18e8ee2955f395472f82a91cc910d62f58a49086a291e5238a59077e2aba523c3b70762291a524cab1076e0ec452444cd89a613343244fdd89ae136c10f4fdb9bba0a027ebc5eb0e873f5c1d88f85076e1d0a7ebc6cd09ca3f4e52b83bf15593b0e61d8ec31a49245e27280f5122d3f3e582891d01ea27e273bc96f19b2256a3a9c97b12fe13944c345db8bb61d4a14ac2951ced39e67e78e7908b237ca7e7c45b08aa37c27d8c4d502823192389c0b10e252dce22a8b729f471934327801b084d3e6e16f91688aeb02e42ba4f91a20e123a7c3c3a703920e82478c83b124a03c447849b9937221d27c2c3b1076e29121adc3c106b53d661d686dc9ea714fc51f420d81da0832634c5410a0e31a27a3c4eb18693cce2838e0a9e57106412e46118ba21842786c22705853c1e6f185971bdd3c0625383ee8a6f198429b4c4d8ba6313277ec103026e13ec0b14ef79dce3bd614c91089dcf007c0c390ec9dcb0b24060808c9dc7090c1624ed9866a03a41a64ecb919a12244564a6d94da28526ebc64b0c9e194451d8dd7170520ce42e887901ea20ca764c6810d0e186a763c5b711ad346e28b8a2b0b7228b2536c407140d1f1e1f386ac893f02e405b8d0481ef127c07b8a6d09661f1c07883d10c96193446a8d4d11b11f1e326864b0ca21f1c5178d4d14691f1e328864d09d23b24434449f94da03dc325864f0f8e127c07b8143028e13ac694849f0ad229b407b863318ea2ff44c683e71a76071c1d18d1a893f127c327864b16de2da4326843516cd1f1e76388b8893f138c3e3849f01ee1934325864f16ee2e0c5be85811b75127e07b83d0802f127c00b4ec98ca2192c438843510d53b1e670887894db29b41bd8ec381ee34a213bc26104ed3ace344864d0c9e1124213852b0dbd29b67598061027e03dc26e8bfd004a016436086c9210e1aec63a8ec31ab634ec356872b1ade34441ef8a6c9d8706e46e74eb389c603dc315863109c2054c6944e9f817245026e5c62b0c62138249bc93701ea2dba398c6810d0e3f5a30cc65d077e1a6207bc64d0c96194407b83490c323a7c3988dca9d3f1934325864f17d1186630c86810d0e3e7a68dc64b0c9e29f41df8ac68c330d2430c8d1b1cdb1a0434389e4990718ac31881c50382138230cc4e30f8e2fac641434989c619341a484e91cda1f1c30c88cf1d2716e44694e6d89d2139438085b711890d26271864d0c9e3acc3e38e330b6e) (q (ReplayFast.packedGroup 6 0xdf451b85ed1406122451881b90c09153e2a784e319290dfe2a78317144a1394273837e93c317641ce8ef119d9272e352832518f10df61928d9314721a941be861a8a9f364c2a748f38c9a340a393c2150e4d0dfe1bf8a3890db044c20d84c686ff0dfc436431791e60c5c0dc83d08c0b179430249b993ea3aac1ef49918bb235b24acc54117f523d63268d9491e7002c51c482382ca208a18bcf8f14720c5c35188f30d16073a479c8f309c63a62479cf8f0d460c5c2be85391436151447985411422322c7cf80c714722b946c0886c87cf08f41f3437d8ba625642e88a030d160df45128c3509c613942758a1110da1e8c7fd80e71ae223ca1bec68b0d060c5c631431b8c9e0c6a18bc54d0d4607144e5831711ea0eac1f9837d1472244e551861491eb401c1128a3891e3175c18c8ef884031a9410048e58ed23e741d048b39e7a38a41558f54908f211c5e385e71791211e2f089fa856f01cc15b4811882a36720dec5e503791f1e701861a83f7031c0fd4795879e3da23b4c2f104c107260e483d48c17122430547639b7225ba36bc02f08161b5c03b471781da03c448947158b223fdc00d811e831f105460441898312063c0e5852e8e23006c00e81208e0302a447246f986aa01ea35ec8f10d7a03bc07a886a8d7b22cc0768a0e8beb02fc048447188f214f422884708bd31a9c6b6440f8b2e01646cb840e8bc7011402081ae8af70a2c880435b86ea150408a84c50c8e12941ad45578ba633f2294cd9f147d124606a818a891703540df818a890b02fc217c03f01190fe6342868b19f104361ba810c87cf30942d243cd891218121d7c5d10d463eaa18dc6a310210c1e2e982451d810bd65029033184a350489142eb8d4a174c18d42e190c60d7216fc5a50c8a0d7216bc5d9059509b613680ef01e223d2136c92901da284a12dc7011c65096634183f2849f06fc6a8421d93c2087472181471b3108760a281431b11080618f83f283ff10ec29141bd8b6a18120dcca310b7228da0aec4a11a9504d627d87a2820b0d04082824e8263106426386431b3903261ba8a08816f18dc31c8c56815f0ffc583409d968601fa04dc5d900dd026634285e880b719e405140538bb21e52010c47d037a1cda008c2f519cd003e21787ba800f26e41db83bf111100060008021018e37a41678de705a23e746f2400180a60084057826d1ae600040ae847d08fe001c6fb8dfb1bca133c02d8deb0f8e37b2003c26d1ae611f40034001800200846728dea801b0cf41ae4001804202bc1368d730096014c6ef8ded0372000485890d3212e00346f2836501ba00446bc400d84da35cc00680271fd100360298ddf1bda06e41368d730096008405780010e6e1b0404c40019bda014c6ef800100ce003c6f3800d1bc608545a18def01361b0483780dd1cbe379204dc02104da35cc0b5815c801b00340298ddf1bda026c6f2836504021c447ef8d788137019c7ce8de6813309b46b981310041014e01080c709ba37dc26a8df504da35cc6f480c90e8237cc23e856b0135008609a8ded004202741368d73016e014c6ef81bb1bee1b6c04c8dfa80a737cc04e805304da35cc26a84dd1bea37dc2b580c90e82026a09ac135004308746f3809d00a600846f282d104da35cc60a804b016e07fc85880ad05de37ec0108de51fca1b8210ec09d00a600846f282d104da35cc60a804b00ce42c40ffc26d1ae6014c6f990cb02d637bc21480c882d700a438a4135837206f47714099813237e204ecdf3201637dc02980211bca0b4460a826d1ae6403404e805b1bda11fc36d8dfa813b133c8058df6804304d41798dfb00a637cc1758de700ce0bc46f682cd182a09b46b9809d1bc6084c0108007800e37da010c26d1ae600040de8b730042007a04ec0670096009c154820300ae1b0436490cd0d76331c889809d060a0ebc2f18736826b02dc056409d859e0c1a029cde91bf20b8402980b70b563f546fd405385c202dc6588de70bea1c8c83786c104da35cc8a68057027e00a40298def085205aa003c769099e37d402580b71bd213746ef816b026a432c04e8007015902767f882f105d60bcc6f68de71bf606e40338234800f08742718001016e37a46f5809d0002001c12d8dde800f1b0486681ff1bda06e405780a9000e09845fa815c83ff02a41328de3015e02dc1308f9d03fe2ae46f3421d9fd2009c098c0af00ad04be10e82608193305400080b72196453404ec13f027a05aa04dc3db1bf1016e6ef81b91cc9014e00080b70279001e0258f9d1bba379c6f1806705b2009c842400585ca0982000cdf300a6377c0008df7099e09b46b9816b000a06e40d98ded1bc21cac6f48feb1bce35cc7f88df9229a1b2435d83df132100160008df7099e014c1368d7302d63fc46ef80c900b500067f880531bbe06ec23e8c0700a6377c16b80c9000a04bc0008cd2800b12a400280531bbe0b5c05b816b085237ac6f78029013a37941b2809b1bda37ec8a283e7000e0bd403383cd01ca0e6c6f3409d85ae3e746f380672289026e136809b1ae5001602981311fbe1b1c1368d73000a379404e8de9026a05ac21485291bdd04d660a914c813b0fe424882de800b09b46b981311fbe1b1c37c903f05ae04d40028de9013a0fe2002c2d7000a015a09ac519000b001412c413180a6377c09a81bb1bee) (ReplayFast.packedGroup 6 0x92411d8982822f0d5c1af811710c5260e432886306b11cf652b8c5d14a507e603081150a1a058c0e081f883930cf41c4873d03921d5a39ec33d07121cf41d04711867e1c424bfcc5d14cd16b67cc85ad1f320cbc32c8fa7069a138c073834b0eda165c2ca8629092e382c813868b0d0a3de44bf898312fa10ec7d68c469e270c94352832f0cb20d2c2ca8629092e35fc8134c8786f634ba42bc857190e1142599c32f1a4e125c81344438ba60c74221824716660b2a4c0c9810589005e21d8439002d3c367d38a9e9e0f0cbc7ac470d8bba1c3277ccfa7152909365bd824d175938e62a68e38821b092c0864135947a04d2778c3df14b1243e0918000857b03d448782bc831314e40c44ee38d463042762cf1304f53b0617482789d57077c0904ea384b616e44654e8588323a1274dc24b05bd08f62d2823d09853a6611385a49d0f10cc7c44e858a0e2f8c2d2823d894a08f2455c86f049622aa5b1c5d71acd0e3645584e916fe063c7c48b39086643041c68b629157236c7c4818f086622ac1c690c111812fc60788bf09197232c5b684eb116d09367948940847b093411e801e92473e94491454f88a2153a713c44b0719280606c89a88f2f129c3cb45a58b4a16a43218e2685bf169416f858f1c6d248e51e8a008993006421289230c9a1684321863d0c6e1322732c107174930a612e84f70a7630a42704d77853e0b8c7514d6d8832430a4abc4190a1a255a614c1d10e512cce81b896b818225aa577c451099e1482238c5cf08e12666045908f12d526067a082c692af1684321858f1ad9248e2d485a3084a309248cc58f147923be27d815c90a73fdc0ef482396362bbc58490c1163917e62a086a30a0e33cc4aa86150e0217e225bcafd1232260444d8aef09d203bc03984b70932066c4118b08907335dc09180011072214c2c68923133201cc599485392ae23ba41cc839114e01cc4294bb78b6e1af45db8925141e282c4cd4bb78b6e30a4274883b10d63f8442a46118d4618442e88f5a969b2d345db4e5f8a1a28f43b648b1918a1394458491387c60be44894e518d4a09643094529894614ec29444cb883610c401c84ca997f0a641624b11962232fc5844e37823a38da210c5470842131651e84c48843151c7d28a3d0842132a308c6a30c21324e64984c49c8717443e3837e899326e42644d79863a35e271cc433143535760778d5c9c6f042400f48699e8e21a2719c0e7044538a649d8b751e5228b2713c68b0985388e19e8fe306de09243ab88c71c1f03540904e0387fe37ee2448cb49bf30bdc8844df79d0a0b5a667c3bf199d37d60e1901b03e92dce2a6895889eb13d45b94df382ca14fc6074df18ba63cda591c3bf1ffe15343928165164537be7628cc89bdb0a2c5984deb84420a8a284c3ab129d0d6e284835a9417282c0ce4de9861a410a0c8c5490eda131425281909bcf379c6f4845708aa388a6f4cf6d08b638926f3ce271ee611647b74191832206ba4c5c1c713151c46388835c90530c8c4144de5818202426f1c43307dd2bd6219903c95d7059414187bc875b176404482c8871f2bac303436b866e0eb432c8af51f4e0dac274838e962b2c543cb4de18c8e1e5a6efc0c10655373e27d876c9b7f12140d4811f024603648084865822e2192638c53b18e136960788f0485af022416b484f867a213a6d1c64706b1209e2a0857c8dbf011c36f40e38946038a1b8c8270c8e0dc46d1886d0201368e19f8826991f089c0c7450b8832142c7fc86830d0a323a62bc549099518e631b86390a16315a098c50d0261367e32781df097a26e26ccc5fd0c063d926cbd07f0589270623f89c09b2b2e542a88ba89b1301cc0004d8180c601a47074d798ba6322a6b9c40708c532765d48bc1177e32745ca4d6d947a131a324c6770c9212ae255801e9a972a9c59683ad15d1340e23f8601092533e61558e3887d3031c1f4832a99e707142be4ce788d640da566c0651599013e22a85c6809b01340278e9a8307060c2b28c0e99cb271455e89be907f09b441f80f510dd331e7a68e3705563d82652cf950bfe3d7a635c3cf18c733b43f44c19937e27142da89ba84a3175c128823f1a8111d623a915308dd30562838be309963104603c4a5023d27fe27389fe980301ac78640c5816a03125fdc3ad07bd05a60b490f297eb0c7463c425184a216825cec3831ca1094661282510b512b0e11c8ac2818b115c0624b7389422002062c47b01892c1e5838c0101de03b450a4b079172210407a8870938f0edc1d889c695a72b5c2dc8ad295832b142dc8ac095f30cc46794a4d870e33645264ae5976a139c5c14ab995fe179c58042d985ba0b647884aa3848e1622391c3b121dd0e3e392838f1846412c3914189831214d251ec1030226007a06ec2dd01b9086e2c9821a81c3164c0704003836a000a436c50d10d928e62ec8e868aaf1a942ab4a37863e257a4c6c023173905460a8898c9463050c5974a2589ee31aa50dc53b183112160d484848917067c2454a1180c628f2504c4a1194921866d288608e1f401c3874a058bae3cc2501cdbf1b9d27ee05480c713eb3f6c13f418b89423fec57c818a92e302fc4b849b9808a400a03ac2ab00e9153e2a1897486ff1a8c7bb41b9837226e2051c5d301450df603783178bb23ed20dcc37f14220c5c512854f1472)))) (q (q (ReplayFast.packedGroup 6 0xaf2221cfa7065e138c20bce990695100e1f08c3487533e9c27190391b4d0da628b8a2c86b70cbc46d88d30b0634cc8134307801e0c1c2db824d0a2d0c8651384e514250c1e7148ba6848b3abc0a28dc682372c7c12b8a98811f023c2dd8b0304ae284a047ca0d04ae2bf2007c08f001e0c7408d8ab0819313dc60d407188321622007c0c9011e174c331831d05d6186c30a825b0d0a091411c8fa5021a0e0c0388307020e2e94007884b04fd0c1e04785d3063a198c1758ac304b501c603885ed20462602086c50d0989032604780c9021a0c746a1811ba0461852086c08f064203242e98d79023604341834321811e198c190831d0ba6091c175825a8643023c064811b1af20c1e61a84e307f2109c62042f38cb2195c54a425b9a2e094e7ce82c48237020c18340c9819202a404783212105032604780c91472110a064c0c9011e35e420140c9811e35e433182eb063a174c03080c904b60bcc1298981052e19541308d17044e046c1ad85b7157e1cf21adc66308e21dc217ec18505fa14cc323895c85fb061429a42f3811e096c18e8615116a408c1d289e10741098e6cb827a84b7023c03080c91af20bac32a82fc84a7006c11c8ac883033b84299413b868a12a409d818101c9057e21484e0823719a432c8657223e0da44818f2913a9023e0af811b011e06462e785491616106426486431cca3092047c11b0b9e023c35189e4811f046c0af85cf011e0bcc129810d8496219a047c10d0322046c326815f0b9e285c32a8663186a176c12d81c905ea40cc00c82a3011e272c1e783830e861a5c7108f390b560aac1568f191ea2098c781422d90fa13a4539410d8236057c086822c85e7191419f8341051335046ce422d823619340af85cf142e195462e8c350e861a5c14485e70b5606e488b83df101d064608d815f10223a04612864d0b9e063c20a854b0d6a204431e8983142e198c0c8843104e2114430a85210bba153443041918b9e152c57786b48237057c179854902361a8c4cb8507099633cc0f4854d045a1874631411b82be0bcc2a4806f186a138c42b8ffb0752072408d835b11fe38cc20b411b8236064220bc86914420e1c568435b8b6e0d6c42a84eb13610d6e7cc8a231e8e21aa179c15f0cc60d6c20b86a30a8a07a461a84e3069215f467987c70cfa12045f589550c2a22d417782f30e960e8468b83830c8e18ec1a28a1904fd12062a6822d8cc608b4387441786b6100e61a83f984b616dc458435b82be0d6c1ddc375022d0d6e0af81e300de19540f082fd845a30d434b82890b6e179c2d5891f152d0a2639e8d391c1508b652385b71491057e0af86a3045a173c4f2422d82be08b414482fd06b617e217ecc3502be1844116828905fa0eec2db84b707be291c1db833d19522a5a1ddc3bb1a720bea1ddca7709d235d217ec51106ea310469e83c10222109a144c22d02be1a8c144864f0a82265c2838cf30f8e19f40e485f900c2128466484db015a04d408189b902b241ea144c22d02be18440e48091051220e42db8c35176e0bee57f84e911390a260af86110d46198c2888c411036109c4f2801b0d1633cc4aa86150f42345a116c15f0d4630d427183251916185434585dd045a15f20afc15f186a138c14485cf083208f44ab83f903ed0a2661a81c902be105c14481f907520bec2db87531f121bfc2f384330a9a3afc50d8b1085f734e444e84eb162507e61ba81f88513105c0af85ed05120bec2db89650ea627c4411853b16650bee0af85ed082e0a2469c8b1b0bda27cc2d6891a85130a242db87531202259c5348ef10f6e1ed44e98a591f121bfc4f18f7507763b64240817507c6420417d42898dc22a544ea8a5b14d62a744b48a8d0f72240c1ef8ed900e608bc15b83bb07720ad40ce839905fa244c14480f3080615548304417986a31741d48b5d02be17b420b85b710d224bc5108cdf118921a62758869114e23448608b330a7622f220bcc5d0752105c47fcba309d6233a20bcb5d082e13ac7898a22882f3174789886a875335d42758369951a16dc54541c980e20ea20afc3690392173c17a903302be0d144cc415f9b5230d420b81c9122e0da42e782f5068a23fc4b2815f19522c020afc4e502bd25961db8ebf0bce16ac48fd1170371057e4f786d502bd23fe1a288ff195229e247fc4e512fe274447f8e8b12c9245e2e782f504b61cf4030891f07c20cbc12b834d122e2bfa0e4cc351b520da432a81c90b6e11c63a985e70b0a1a5c2e483ab05061d2c238892f16ce2a2c36a8a2088e3139453a8d3915f9105e61a847109c636a41b481c90b6e22c4620841719da32a43a9ce51167e2c720e4c66304b61dc439e80610ea60f841ba81c88ea7198c7cc82570ea52666125905301aa00320e4c33d118e07241c4804501560c5411d875711ca12440c3827f00c204821f0c3e1141d1cf654684e514ed14160c3850486d330d43318da90caa3f5c34b89990bce16ac39e8369066e0f7c559473d87be1cf2728cef11a722c724ccc6630caa3f5c34b83df1c15247e1a0891e88e3063c20a899908e1382e58984e51571266602089989b531a9461a832518ba096c2db8c79116339544584c5d80c20dec6164b5d86de36a40e18b5d185b0c94140827f1bba0bcc1788e508323315c85c819094cf106c43149838b9e19346164117822e) (ReplayFast.packedGroup 6 0x3c1c56040ff8062003c2dc808f019e005c32c84e5095e2c4c314836b0afe2b4c6ab806e81f7003c0478ea31f4d033e007808f0cb2096c1d48ea30cd1023e047836d1d0a023c07480310b723e9c0f480ce811f023c15f901504b63e9c01885b9019f0bec3e485ff1d7d023e20c8c6905be04241204031801e00c4240835d001e00c4126825b002e35b41b4835b0cd100c60fc824d1ff6003c126835d0062033c030865901f63e9c1908cd901fe139404740ff97622e9c5b684af1b4103ee12681e103f1033e0fc83bb049900c612681f9006210542ea854b21360bd4321864501fe04dc07281a108f100c6007835d057a09340fc8d6d1f4e0c8419785930326196409f8cd918ee00c416d8b7f0ff22ce45bd85851a4e033c07d86e5210e242433a85bd0872171a16dc4e5095e2ec46938bac83f303a41ae824d00c20dd416d837113f607e216dc38d001e0d7416d86f31d6104061ba8863020200741d9438d849a096c074435d86ba03a40f1824c86bb0d7400782bd09010d76126835d06db078c074435d86ba003c15e836c86bb07bc126430796fe267c6918ac4857b093412dc24b057e0dd41ab424d801e0934240824d060e096a126c24d21ea0af2183c00f060e120400782bd060e09341cf8cc901ce336468d4307849a0af42838549083208f215ec2bd001e0c1c53d865907190d6e32b8a9e860f0d6c00788cb06ba0c1c2c6851c86bb092c15f866906ba187c68e438d801e0d6c465866886b7093400781e906b629ec69c8b0286b70d6c126800f03d2198c1c184fd071a221469c88a0871b003c2f784e91f02163472981b886b7092c1a3800f186a0e3400783f6857f191419f83411a82299212bc2bf194109361ad80e907521954126800f04ae19a2126c00f06b603a412583a9049a100c7d3838d89d20e345bd4403801e0d6c074824d068e0fde45588d6849b03a41ad83a9001e232c1268ea68753106474d424d801e232c7d3824d14f50d6e007848106b6003c1b6cd39163e16dc592425b801e196416d8fb704b50d6e07482bd06b608b61b78cc914120424116435b801e0b6c2408fb904b50c1e0078fa711090af60078c35057a13a475842bd801e096e76388d284af29ec2748884849b22146ae8fb7152108b643183b28457092427f40e981d2003c00b8d1b1d0a08ac11685b910d627541fb8a0e845b03a400780171a363a1409181b91466284c437883f09d213f42f785e71d0508ae074801703de08ac2dc89d51a7227ca115c01701d2003c0f789d9146625944fb420d87fe1a3a08dc5ad0b72341a074c11b0b7616e407480170a0e1504265800f0cc63a1460a8e1d12722a541ff841319b2409c5a7849709462e3c5a68fad1f51046e00b800f0caa03a42a08e85090216b408d832f069a03b41ad411b801e3a14240806103de0cbc0078e850caa1504813849718ee18a42ca811a81d3005c07485b9041a29dc66c86bd00c207bc12b8afe841b16e42c6820d11021b5441d420d8b72005c030868f041a240c0f78257123508361ff8f0881d3083400780e9001e083432a822b0cd213a446b822d11b508ae007820d0caa317c442420d801e1954106822b0daa25144a0822d865e12c4334422b841a005c007806103de095c581420d802e1a3c1ff800f14f63c2448240e994f622dc1368cd8802f0834074822b0832005c2dc8a2313aa3ee4286886a8457083400b85bb0b7228aa106c0e9002e16e411585ed083208342218902841b10644ce850d08be11cc271820d1f4e2202115c0e9002e16ec2dc800f0cc62e8c54a83a91f4e33645a784e311fe039c286876d07fe2d343a340e9802e16e420180170b7616e4007866301d208ac32c866909c63a8c3b88415188108ae07480170b721cf425440e9802e16e400780e904561964197822d0cd20af466c84e31d46089c0738c4107fe09345b48925166a1d1c244843b196a2d7c4cd84a704b509362728cef126108b65bc893f1e522eaa115ca7712061cf47e180f5110212ec030850307fe10c2114c22d09ca13ac43c40e9802e16ec2dc86630ee2145a00bc22b002e1064074800f144e27647dc830681d308ac00b8419088608ac00b8419001e2a4426284e309d631044424017801e12dc238800f098a24d400784c506d231dc113832f069a039c27188cb18820ffc126822b19de03a40798b390fee2dfc3fc8d27092e096c4cf8f450452005a12dc0610cc608fc2eb8d6b1a82191431b813719ea058c072837b0396370412d43699522139453d43079f423104437422b801e0da418385ed04550b6e5d385b7175908ae331800f169e16b4240832f0cb23e9c250836d0b6e2eb45e186e109d6160c8138cd90c5214ec07480f318ee2e6411582da86db003c2508663169e1204197865917722e9c5de881f0b0a349c275902719b214ec07480f318ee2e4c21d849b0b8e17342d5820306d914362868c4085b710ec24d86c5207a0db416d86ae896f284c51384e5096d16b64a085b71275117e2218903151a29ac4b48a9d08be2a0a2aac0e718e1145e2dd84c98b723be2262c00f0c1e3c3222fc43b08bd12de007851c88e3003c2388c8f060d12a625485b90b763e9c15e8c8f152912a60078f0d08e23e9c2db8227031e2a62240ca990b6e2a7a15ecc77120629dc39e82bc88e311c4754892888e331dc5488a7b09ca)) (q (ReplayFast.packedGroup 6 0x42636683b1076e2902002c281000a09f2074c0ff108e2c9c75f8aa081570424055833d0712231c6468249045902ae1148487006203a46468647065a02ac00380ff1122221c42081690cba1a64461854d072214e47c540ab8452042424380e9048634c4258805d191a00c41e780ff0bd613f411e904d015604bc13e40e981d200c40e740e9821208a40f880e9049200c41e784fd023a03fc0e485eb0d1608f41388c8a81d319441af835705f612c407386470c820d0401f83af01fe112c0c480e883e308ec1258031079e10d407f85ef03e108f61228f6884770424258805d0e2200c43808fc104ed08b67078756845716d446f4229806207da08ec86308bd042608e84f704560d64084823b045108ae1a98a67096d04761ab835f023a218a0fcc0ff0bd507c64238f6a81d3379c0748920839f03fc4488887066e03fc003885b11221b7446e40e9957640245a040a78156029c19540cf8bc22efa018c03104560402018c36f00621a9c0f880cf064a202464586150d161b6c0e740cf86de033c1af81f906b1033e01881e9006208b411d80cf0486388c01886a706de08b4074827107e607c4008824304763fd424383ab21e203fc11e40e9845a00c411d80cf0486388c018822d0476033c1b780e90d4e0fcc124812101aa0d4c1218ff503860f5c178827e847b120467240e9845a0924018823b019e092c074823d0626120a11ec6a7086215f42a1842681d313f401840cf8a82033c0748cea845b00c43288fe30c8e190431d8645067e09040f48eab00ba13943288fe30c8a00c4323833f048218ec32081e91d56017411e403186de00c41ac84ff03f30924431403186de00c440481c3064a07e40f280110c2907e60fa84af00be27d2018c4ff04762194018404d9a462b8a018c4ff048600c40268e2283072b9446f40df880e2e0a026c4ff047607e2018c4ff049208ec06f83530496090c1b7849b0d0a07e4090845f078200c40c183ca8063135c09080d509361a841ec84bd00be07d486f80ab03620a742fb8a11056e013401885db045a331c4e08cf91e9d00c6018858c8903211c45943c181be0dbc27f823b07820f2e6a884bc878302ac6ee842d04fd07e61b781090451037e27f8c0306460c4c05681c509fe0f0406a8313064602b41e5836f16b60364121824b0476092424082f901be07e48078f0083f307e415bc00f0a3a165428b41f9845a3dfa06fc4ff078203541898323015a0f2c11d836f049212041258b5b05f20d4c12182270ca2138c26980df0c92167c0fc8b4f0996133426489bb056e24f2266c5b50b76250c15b89be899730d44a482b7138907e627f824b099a07e42658d530c162ea2266c24b03f2354c5e043cb879638ba06fc4e304e2089c06f84cd0b2a132428b45958b6a16ec4a18aa1173605a457144cd986a147206fc4e301be13342bf859b1aa6145a2c6cd530a3b25245c18ba111be27fc5da44ff86de13fc02e851c89ff0dbc140823d86de0c4c27f422d845a181c1e88846845b08b4465823d09ce237a28ec86306ad145e49e8b9515ba05a454d44bb89762a9227fc35704fa0cfc13044e586de0a0226bc4af04c1132e6a98b50852b39e414a8e74898b130c34585a6897b12944fa86a7095d12ee4a38ae702d22e7a240c863090112de6d184c6828b3c840a28e94896319cc1af44af815202ac0fa44a985721aaa252c27f0ed20fca24dcdf507e500c60188f971ec618047c944819c6e0d62238c28b1341117e1ab8359008a3f1a1b8c84706e1110e4238dac85f70bec1af443f8cee14fc47a44399002135c4cb440f85ae0eb41718dbc880b0b5c6a187f100a608545a1852108a1100e1df8abc87ef13ec6d743e9863a2b0c2e98cbe87c3128c3d843bb850632221d9c6e30f110ea671e871711290e7e08c810718490e3612385d71cfe0b12136c83f04da22da1b8c5ef1f01072635181c909fa33cc0f94105820a09421b6c0bb1a0501d6058807486d712f450043698a7e1fca173c2e707d10d760328d8086b719e47244233804608ca190c027081d0c6e0db85b0860f01a435b42fb808e19ca16dc5d306350afe7c38eee857b0b2c164830d0549096e2258528849b011c213411184920442120c0cf17c508f61838a7a845b26d45d88a911a462b5a114ce3707820d7a0fcc57f0c8a10fc2cd40ff801e0f4207dc00f19c103a61b78647094a0eca067c41b1c6e3e94799408f801e199a018cd991949005e2a484f70446324c0838ced1586007c14c83a7034a0b0a007c017019e003c12d836c801f00c42dc800f011e1cf461a40cf801e033c01880170b723a1453b8ed51101033e01885b9001e023c0678a77151a27545f88880819f003c0478229006216e400b8a8d0496063c21e8a6a811f005c04790f501d1023e1d48017806216ec00785b91529003e007808f1ff61284074886d022a218c642400f801e005c01885b90b7623fc7d3400f801e023c00b8541019e101468d40cf8062023c00b85b90b7608b469c8b1a811f005c32c80310b7216ec3318b71011e1dc4334408f8062005c70e85b90b763e9c27488cf0bc23afc0f78b1a802f023c067801701f610642a48623047903ee07d800f006216e404780cf002e3e9c1f0832f18ee336411381e101fe2bfc12081f916f1090611f899d17f610744d18ac083f316e4007806f1336) (q (ReplayFast.packedGroup 6 0xfde83b822707ba1d3417c828312bd0e4688782f91bed0c3e1db8aa0809b0fdc02640e3852e0b1a026c39115c601340718297061e250c550800d146a337c46c81d903d602b2071c443001a28d4071804d15423cec390444386320132071c0e3061e250c00685df1469038e1c88ae308862f145e38b55175e1224071857107460e942a686470506433c3ec8de31735038e0b2830f001a28d44a18b55178e2ebc24481bf087a3a340cb84e316fa039c071876d098e2e6c1ff912517890c3e5e38443009a120c18781e9175e0e4457182971a862d541d2817f1736433c5e2448383aa0dca042c5d9010a007a221caa10cba104e1d585f887230e445e383f785d601321c8c5fb08862a82026c487072201344a18aa119be317446c4391890601344a185f7175e26fc5508bc707ee2d540398489001a28d419784c311b2104c5dd85c1069e039c1c88462898703b40ce4413954201342fb8baf09062f1c1fb8b550912003451a832f137e250c5aa807308c60ffc66f88d9094213ec12b84c301ce044c081868b069e309475243f7890601344a18aa1001a28d42098cdf07ee2362241c487009a120c66c8aa08bf3211c34b45f7801a28d402689430bbf2a8466f81ef11b101360f489bf15422f14037804c8b7b24342e44487801a28d21bfc0ff160d0876006821c862b241c07a8a7c852b089c4c2421d8d4615f410e81ed03b61a2c39d8c8a843b1a8c2be854506fe03fc29c868b104e048c10e8c8b1af20c9c18a8325086217d482b844904ea121c5838b9d052a39ac737851b16810876351857d0a8a1a2c6458327064a07cc0e08d7906fe209c09180ff08561d6c0488383043916e600681b88b6321f443b8489110916b6295844888e311c451745a780362e1a2d2c5fd091d167e0e8863485270a4c65382b08b3702fc7a042a180de0a8212ac215001a09522cac5e1215a1a6c28d87228b1b385c1138395104a28da2b0c63d1ad5073e2ef81ce8a8f3b6c51f450f845e143a28ec3cf00d9135e35384d68a2f3a7415844d78c9a135a287c00d13b5142e42d828b112113fe272850f17bd139623d84550ebd02f605d880322ea0a9c22980bc897b12f40d744d78baa3eaa269cdd910b5133600e801904a9132e6199115058d092e1258c9c89933b2c46f44bd837e07ea25bcbc717422d648608bc88123216c4568123160e02446c4884082632c2c48c81308847173c8198423003d12c62a8856c8937251c07a8b8089072df407a89428903268407a88e688f3239c076885a823313dc3dd811908362e92238ca3b0b6a28d2237c3ff044e027a22fc22102010fa61f4801e8873151c2374435808a0952213ce4b037110268088c071b4d04367d2810c87cf08448a640858a96021447c43e182f60e9a1ebc1c709c10f2e4d48478878303d41a743bb8d4e3ebc5f1439f8a0e10e21c8c3ff04ad0e36361805885bf0b7c15e43778b0208bc2cd437586f60c64697436f86f60c94697435f8a760f821acc01b07cd0d5e31c850a86a7150460a40178942005a1a0c4a118510cfe0068d16858300341604337807e36fa131c31d04c50b7e01f82de8657190c1cf8ba484b7096c3b6430d86320e3217dc31906010b7e080842f01520a9215bc29b1bf10a760dd8a0285132aec21d8ace84ef230c21d88ac84af13ec60d424b96a22e5421d8bbe81f3086407c42498082095a121cc250511090617c8f0a847710642d240df81be2d62097c3ff019102ae4d08b3b00e624aa04fc59d073216045e2403196ee139c5d4400d801a00c40558377013e041607f85eb07bd003601880ab06ee027c07f800d1656298455b8105130e0eec55841058bd629845cb8ab681d33e147e9409f867a02ac1bb803101fe0a741248ca91a722a92006c0ab06ee00c407f800d165a2a9c4238ebe801b00c40558377001a03fc2f580e8801b00c407f80ab06ee027c125812f001a063c082884701fe09dc80c83ab04760edc120884f21822a2202ec2832201003604f824b001a106416f400d813e092c006833d01560dd41bb80310e22090c472841d00b9090e70783a3075603a655e80e880bb02ac1ba809f04961c44006833d006219445328fbb0c8618dc2eb805d0d7d04be01880ff01560ddc5958b270b0a298432e85e1067a1a5c1d583a10506319a04fc03101560ddc07f8847013e17ac0979019178d04be01880ff01560ddc423809f079e17ac2f7812f01d216d47c6409f806203fc0558377108e027c1218283056e2f245798bc0856f00c40558377013e090c141833d01fe211c15b82fb061a03fc6dc8af315490c365798bc485f72efc4d38a9a8487090c006833d00620afc1d380a9061a1c8416181a5085d0ade07f829d965632a4593409f81fe211c04f8bc7165a36d4553409f813e03fc42380ff053a16d415b872f0ec50ade59580eb130d0a765938bc704ef2a8420489be849334e45504245a1fe221a067ca9b1a722c8204fc0ff019e2a6c75f8b2080bb383c02e827b21b60e84671809e848329bc1db8af6847b37a413d423b9d5a2caa067c0cf178107c646e85e111bd045e0f8811d0b762f6a055c117015508b65c08471158d08a67278e7a83e32dc42f28b74839f16d41c741c985d20caa0c4c5eb0d2d04462f08b8282033b9416240ab81560444080412f81fe2b745e08b210ac22eea08eceb11705) (ReplayFast.packedGroup 6 0x8c028814b008e15a40018a5f0d961c1c0d8845308ae3c7422481b30aea17ec0db86111e4d06de2b480c71e4a0f6c78a82e9015a07740e48ac304f906ce23e855f1e4506c60018a5f0d961c1c361901f0162011c2b4848d08fe3c9c2ff81f31e29050e0018f1f085636dc05c83e70285052e06880470ad2031c0d88e15085e052c78f414381a23c7c063842f008e15a405c81428297000c2158db70172052a0d8c0d31d2a0354768800308560d8c6db41ad808e141c06885110c81060e06880470ad2000c0c18e9f04221d7a068c0d1035238520a1c45308ca187424640759e2201d478a40d1835a067c768814301a206cc0018a511b6e000c3608a5e835b02cc0a18193035a1b4c0b88f1e835b000c7ef8c23033e3b420a8ca5f016225ca087c0610c8102f626e8f2280b336dc0018058808f02f478d8f1f06ce3a54023842b03e609fa023c10f1e46071405e8f1b008e3c7c00180c7085636dc05c80ad059a287476880d5033e0a1474882b7003d052e22984651e3a11ec147410f821e050e1b38e94821f3c7c23e81511e4215ac0a58db70286043a0a5c0bd0165043e001810e828706ec00190870ea2308c2ae8ed10a2a122a087c0b915c102f678f80bd1e4611f40a88f210ad6000c063810f1d2a050c0dd8ed1033e122c0df851503ea15740ab87551b6e432c74f4143817a3c8c0a88f211e3e043c74a847d0ad6000c0db8c230df61c7c2ae85150a36114478e410f821e031c0a581c1007207d40a18db6817b3c7c00181c509ba3a5405e81571aa2064c0d4819f1c2a3b440b88577184502f626e8e951e3e000c6db8e9f0d82421c3968623017900e60698039029a18e20a8c50302a1060e063845308b610bc70a41519e3e05442148f1a82a305442168db682a3000c0638e9f0d82421c0a181f5038206fc05e8e948287000c0c981a914963852087c4f71e4212b400180c70286043c2f6842f1c2a054436c86c714be055c6db4151800603fc278414581fe2d2a0a1c4f70a6e17b40a184191e4a3c7c001814508963c7422b84851c29051645388ad0b6e22a20a1cf211e3e000c78d843108e6112478e8455114a15ac79181c50f4a354208bc1171d26235208bc5b7045502f66118ed080f3287474a40039e3e000c09f80c700f200dc215842d001a3c6c79083371cb6050c2598e95028a06840d68c571da2033405e81510c7e15a476881931e4a031c6608cc309be136426e8c0f0dd63c8c2be847d06361a8c28d8f1d08921fc42a7811705823b0479340bd8006031c09f8079085a003419b8e5b1e42050c74a814503423b44032842b18ae070478d84b31e4a07a426e86eb10523c8c1668f1508fa06dc2b586030fd602f20a2c1c1001a00dc1fd8409077a0dfa03cc0030306396c878803f035212146db8079027e031c0a281c1041e3f241dd81f4828b000c0c18e5b090a43c42ec82a7035236dc03c8f1b005202e4025813f018e33046618e95028a0ce47918f2508fa06ec0d884671bb606fc0e18ed11e3201941368f1505a61f8a136c2bb049f0b6460241b1a1e200fc0d484850dea12fc3ac908f0ce5060e0c18db680f3000c0638cc1198601e472d81838282051c3038e9480f304fc24281a908d611b46ed81c10361000e0018f1b00f2060c6db81b1885205120c1c003016710ac78d40798382000c78d813f209a396c26a8f21028e182a01dc8cb030500b605a8f9100ed000e70a8003005a0be46db804b08b600bc05a813f03e605ac38286c30d96432c2b4901f0e0e05c43a7848f03260a9c2fd908b05ce06c478c8733162e0ac2016c0031b6e3c5470a860f08b61b443a0874f0166374415382ab1df617dc79340039c2a116c0178003007600e477d8e5b1e4a165c03c8f15016600b43688015081901e622d802f03e601e4897842d082212cc790407988b602d409f86d10e8205c42468193032a15a41278ed08007385422d802f016a3c9400182711df6165c03c8f270bfa16943a0912f0e8a10442df84e9046f10b479040799e4a000c0f98e1504e23bec03c8ed100a227a47918237225e2cf42e28f1c846f116c05a86d10e8205c424681950ad605220f9c47f08fa3c9c4f48f2280f3031c0df807908fe049e6f48955105207247934079837e3c942cb845b005e02d409f80790c6e05c42b486d121161c24897819f1bfa104472d801501e208da03cc1bf001a0ffc09f80c7032607d42b48353091a049c3a08e5b225e03bc20840039e4a003470a845b005e0ffc05a813f018e3c5413c860300063b440df8649091e1cfc80f817100f2064c15382ab03ea07cc78883530d4e09540938c7904da396a324c47b08fa3c7424ac0a11e45000e301845b016a04fc06386491ba212542478f270ad211f40088f231e32111425782ef0326000c788464988b600bc05a87410e7e44bc80f817100f2064c0ca82a70556396c788812304aa12b42c984108c87116c36b4641801a048a31cc00d024918de22d8b8502e1188e24585150a562f7c78e461d88f63c722d2c47f0b49031e06180c704fd18462fe8f248c1f432c4c6460b885636da303c4d51e4117fe38980b3054e0aac77d85f78ed63c422efcc5318a21a322e0caeb035d16567df84c385ae1c9c6a1444387621652187c90b147509061f1824103390136221804d061e2c9a243c43b2159110e02683df164d))))) (q (q (q (ReplayFast.packedGroup 6 0x22e3518c790ac62552043c5e70371020618a89da80fb0a24573402b940e00ac50f403f915a2974420403d810e0204351806f007a14f42e8809900fa11d404386a30132020405d803f001a01bc2118ee101421a7435280ff0036414c196854d0866013432d869907560e9414180ff019e1b14045407d80fa2e4204cc00d007a021c0598098817b34e454d403f801a14f401e8c71017a00fc5c840bd807a17440598438807b14f4043803d01021a8c03785d11b8625ac23a403d801a020404386a501663b8400d8049007a028405e8d77074902f60e883d512aa2daa05dc01d0a0902ce04386a51dc215940508c62812f085475040958d1a18cc1d0408d8a1e2a6a045c947037233bc5c040878ba22792040c081011614f404a82fd17fe1c84043808d030e2b0a040c08b0a7a025417e8081052e02b2046c5f10c8e363c255408b8116174429e86770a56025c04680b30d190236319831d12ba0e8c1d3863501020232059c31d012e174456180b1859625e40438299003d025e045852b003a00641a28ee712ba2ffc60886a518d5022e045853d1e1e025404383e8812b17446e1408d8ba20b1c1658b9105322d0a045c00d1dc101e66f083a680eb00344ec4059960e243a02ac3251dc5011e55385b51535010e07780ed139901063268b6280670a5c1e483a4805743040dc4029807e03540d2811e802b152c04485c10759004e68d84708013004c0048d3914e5004e5b7800f16c100266c98afa800700240018f2280133c7c0198db70172010401540038026114c00a8f1b1e3e002478e84571c2a010c00180331b6e02e44b88ed108f6031c0e280ad09ba0b3403c4013800600cc6db80291cb6009478f80b900aa1b2c38380091e3a11ec79280411e421234247856b1e46071400940158052396c0198db7004a000c1c680291cb6010479084b3000600cc6db80091e3a0fd40128f2506423bec06386cf208a102c22984591c2a3d040c981a1002a1dba020c0291cb600cc6db802500123c740348003018e10a478f8f251e3602e474f804708aa0fd46cd86c10d96165c39687071df62f7c22385a51e2a3c9c25484cf00223c8c78c8553049d00ce215842d1e423c7c0048f1d0052396c0018f1b00660fd422a84b308161cd436c8f25001e13c201bc39b214900560668ed08027031c301805880133c7c0098f1b000600243608e9f002a36da004c009210e133c0688f22802b10b400440138852002600a80b30026064c04a8ed100123c8c0148e5b019a3c8400184b30ede1bbc385810f1e3d004e0098e15002a00dc0048f231e4200a472d8003018e02342328f1f1e3615ac25984ef0ad611f401b80c7011a114c0148e5b0e921ce484387411462123474a80bb025a3c5200ac0091e4601d478f40098052004c70a80c71982330c225846708d200240448015038a025c6ed40158896004c70a8009011211a423380c71982330c0e280611bb500260148e5b1e42004c70a844b08ca3c6c25980331e3e2e2c22980951da2033400180c70082022c0c9876f0dca1bb43778009219a059c35d86fd0d8e1114208840b1d3e0b342c980151b6e02c413882551e2a3c4479280bb0ec2180c1ef830a816300a40098e15089611945c58f1b018e396c04a8ed1019a114c78f80410116064c0018f210ede00cc25986ef0dfa104477d85971e4901060148e5b1e4212cc0198003006e01046db8efb1d3e1b0c3679045082203f4117884d012f13740b14095892a004c70a81a1012a004c70a8f1f00ea3c840148e5b00060fec2328f1b171612cc0308836812b004c70a8f1f00ea3c842b5847d0052396c001819307f6114c2328f1b0966025424687410e7203fc27940959e3e3c840098e15032610cc03a83fb08ca3c6c0148e5b0066114c86f856b08fa05940018097012a02ec78a80bd0576423c74a8f111df6080c14e87650a4901d66db80b90055004e00980b11e4636dc03a80a11da101d60148e5b032a01d2009c0291cb63c7c0098193032a3b4405e8e95092a02d423e80ca817b06fc5948fd91f96036c6578c5a816336dc058802b9b6e3c8478f80291cb6000c01280550d82421c5188e9503821b2c383856b08fa02f479240138052396c015800301b2004c6db8e4702a1004e2158012821f15ac27740d98026000c0148e5b00563c7c78e845702a2182a009cf1f1e36000c5258db70052396c11b81710da21ba405a84b30ede004c32140758052396c015800314be054422984490b5a145403a8ed081a300a472d800309aa0342065c0630052396c00180c7019606ec66982cd20ad01d60148e5b032a033436086c302ce407c0b780291cb6065406381b51e323564395807481a32cbc74a40bd818e124c1ed80598bfa049c78a40479d3e08442724029808e03440a18f1b00523a5478f84f51c0e36dc0c1847d017900a60a18f1b0006043c06a8ed101b236dc014866d00b103660878047035a050c06c88010295043e0908ed1035a3c8406880470ad2000c61186fb1fbe1c2c36384ef095a04a40878db68253050c78d80031d3e3c7a090c1431e3606b406881291e46122c14284730242055c6db8f1f08fa060a094c143035a034402381cb17b20f1c09484911e3a200428a812102863c6c023856902ae3c7c27f8db68243048c09080450711052e068810e8287182c78f81431c2a) (ReplayFast.packedGroup 6 0x4661683250d4a186c30a825900be004203ec1c901f900ae33c851c80531f6446f401780fa088c00680e50142106c00b811f01aa035c014802b01fe013432d841907fe17b4327809f107a104c876409f8b4e039c026809f044e0b7c2e98d4d0b32004c1c38ae880fb01f43458029002e028420d85ed02023e7418c8ec480fb028406b802b01fe11ba00bc2370052028c01480a1001a035c01580ff0632013425084f7086e039c1ff8d4d0b6a005c08a402b80520bac050841901ae13dc2f6802b00fa1db4071824a80fb01f401580d7014210642f681350496028420c80e385e6023a05cd12d059501f605080d7083200ac2f6800d0836039411b864f023e1c5406a81df06be194c047824a8057028420c8029001a106c072823709ee193c66485410d4e15f4015811f0e2a136c0ef402b83d200a606b80a1083217b4014802b01fe389c0d2402b846e00a416d80d701ca065405084f70bda12b42b480ff06e2211c2f7804d09da1ce43a08e27089e3dec2158f831efa37342da80b908f6124a014c0a1001a03e42e980d701ca065420d84f70bda128407f8137027610dc07d810701ce113c0158ced0532070c15f802901c500ae02683cf0bd608740158f67066201f209dc0e503ed04de07281f709ee1db409ac5ed06be05fc14240f981fe03e406b800d014210641ff80e5009a04d42cc8aa71a9a046c66c41358b32050a07cc0d701ca028420c800d09ee128407c8a2f11aa2a6c197834d01ce03b421b893c81f303e41798ba705222e8a07cc2f30cd213ac08b866681af08dc2f684a10c9e198438c86830d0a088c06b82390442121416440d78142106c27b87190d0a088c33084a10d06106411b85ed0c9e1eec00f80d701f2077a050c137001a0bac09a82270192039c1a880c90942039427b8135008a2f4c06987a5133a325409d847304ba17b4009814d04ce0cdc09684491bce194c050414d84e610c2050c667014104ee18c81378f4a039427a81f6826b03943d284f503ee0c6412e868b0f4a17b427b82cb07f610c208aca4d028502864908a07014222b2072c50d022a07bc08a837b1ff604dc09a841901ca03fc08a84f7192a058c10089890506093c25d884715e504d608a85ed026e0394250886d21da442414c810d12e21a2c4934115826e0394250886d026a045477a813a822b0454170413b8bda3fec27b8163026e03fc20c83ff02760534330804d049e166403084b70ba6098a0a6c4f7094205347fd81630bda04d409b80ff10da08dc32784e10442153408086830ba61efc0268d8d096d05367fd84f70bda04d409b84a110da08dc32784df0442087c080868b0446053c0a6827c827704ec6648ffb094221b45a9413b89ee04d409b82370942193c09d84e1043e10ac2b1823c827703fc32986610bd635e42fc4135826a04dc07284a110da3fec2f6868b09820404115813b0d160af415280a919cd04ee250886d0bda43b409d89711bd20b2a09bc0e508320ffc250886d1ff617b43278227026e442477b821505720a5c0c589230032198407f804d21062f341254137846e12844368ffb09ee193c0b1818d0432248c00f813709c20714394418d9ff613dc0b18ac3026e040c4ee81bf0319093e54d8ba9172a07d66678adc8387007c6768d8e831707d400f40e58386062c2158239094221b47fd84f70bda248c72f810d147a007c2b381371dfa2144072859b1b8200dc66a418b8bda3fec0e1824f094221b4676818b021a28f400f868b026e039401b8100831717b4250886d19da10ac22582370c9e007414c83a703163f7411e424fa03a416c81b8635058508de33c85ed0cee113c03683cf116a0bea051c6a5014508ae064841b003d03e62c880f90036117a10ec04d069a00aa0d2c1a50099085e83b80c684232c1c1a8420f987630f4346420381fe39da0fac217042a3bcc7f641f3a0ee05ba021c833008623ec07888e883bb19146544019803a00647fb835a839700340a141c9870e03a208ecfc507c5046e08b800d002603c408e80ed01ce072428f811a8393147c702893c823b047475a8be8822f045c46b88cf036f16ec026404980920b020d9c69d0ba63a3a0d8c0ff12dd06b633c8c4d0a7e113203cc17f00f106965a88b9521822efa095c2cf040604aa0b7c873030605bc0c186611a9e22344d38888832b00341c141839122003c1e8889082df3e3c44741638946404412d415787ba41dc17c822711da0b120a8c7ed0d0a19ba065c0cb089502d60118150814b02d4052414b803a0d620a1c0ff147504b627a834080633954018412981da065a093c7ed0d0a1efa090c2270481046678283ff21520d42087c31911e2091c5a240fd823227bc07e810f144d046607f8d931451043e4d581b881fb03fc7c78a2881f7128408c40e38622038a074c00d13be291407e8009021e291409080fb1f4e2b64289838101d21e5207dc0fb1b262b6207ec0ff01f9048656a84e301f62b6464a812115ae1784522865d01d21a5a07dc0fb148903f607e8ad8824303fc7c78ad8821f275c44540fd89f2325407483df1559036e34e8bf481b30ea447540d1844e08bc0c78b94819f287c4968cdf15110236046896e819700f422840c7818e03fc43840c78cc2353c42f8d3910b902ee2a18990816730040cc40a199be29ba04cc27711b9022e04584fd0439)) (q (ReplayFast.packedGroup 6 0x160c0c984330506170c03c816f051a167423182310ece182204dc8d50b5e228c18f8029086622e446e858d115a152c04482d7015e0f92014c0290136237c2d782eb1145026e04d828311ba4404026409b8b5e228c01488b900fe026c1138a3701ae235418c8721058622b4264806b1ae5035e2d788a311e200a204dc029013616bc47888a2813716bc451802911aa0c6446e88b9001a031c70b88ad06a2350c583402980fe237400680c710b600a404d850b055a035a04dc8dd001a026c07284d30b9a172c2bf896d03e1039600680c701ca07ca04dc00d018e01fc11380d7044e026a014c85b11ba00a411381150a160ad208ac22701cb0034063807f01af01bc108402980fe237406b806f0a160394014800d018e237442d807f00de142c63e88d50ba21054093885a81cb112c46e807f01ae01bc285800d01ca384c70d84d3054626942648e2c81cb237403f80d700de142c0728eff00fe035c07288dd00de142c00684d300fe16bc4518f4313961322072c06f05420a8c05490e081af216c0068b070246016406b80e51bca112c72b82a91ccd03960068b07022a11940728c0909a5035e006805910b6035c08a846908ca049e15a88dd001a3cb42694115801a048c5838e57020f063c26940d7801a048c5838091012602a400d829f0896398203fc5af114607a400680c701ae01fa07cc3ff0de903960068351018d038e1c8816e81af00340738cc9160d0356310832d0c4a028e6338ca70f09026e0b7800d042d00560738014811f40f471c869480ff336444340698566081c2e5406781ce04ba032cecd15e5018e50388f700e6256a01bc27308620d5420c812280330064047865500331b8c00c8779003200343bb80d50ef600dc3ba806318ee0bfc3c4806900ce089c117878312da38ec3c34063803200dc07c8774806f026c06b807f0146038c004803700ca018c0cd80e7024d038e61c87fe81af00dc34f807f01ae019403488050d62148c5b987f481af01a40338e450dc1028e03f80190f02019403486b1002e1dfa04dc07f0032019403486e3188e1e0203fc037003204d403f809b014631fc40a853901ae3b4a051c71d0dc61df204dc0370032026c34e83b281371c6401b407f8a7a006409a8037212201fc00c83b280ff006463f86e30f0d00de00c86e30f15006600c882f0032041c00c80e5003200dc3cc801900ca01a4033882f0d8a208475d8e411016210c12840378032019403380a301c5006606a800b003100ae078800880330064037803700320194034806300ce00ac1e781c900fe1e343d683b71dda3cfc71581a701361f3c17f8f5705c6377a04dc06900ce1a7447987c50d8a1f2a01bc065034a003401b854d01361e7408a879a813700dc2a6881d1b0e1eb203fc07f00ca019c1c940378b8a068401b806300ce01fc1e78e1880ff01fc1db913a80ff1ebc1d887ac806f171400c864b0676114429686611bd5006601b801906ba018c03480671c36026c03f8e2b07a639f203fc0690032018c01b813b1c6a04dc03f413b806e0064034806300ce386c7c785f2803300642284137838a00642b3409b8032026c228805281370064226803700c601a41ae80671c360e6c71581770cf2006404d81a31899026e031806900ce386c2f985671c6a01fe3498e30803300dc09b817f00ca019c0318e0905320a5c00c817f08960d7200cc3690c96026c75d81d310ca005c09d81c5015a198403f80191af504ee29f817f06d21484298807b0c8e0b2c39583a2826f003409b80370bb219dc29f8c4d027605e4265806900c616540b1814f1c56053471a414f8cee14fc6268137006e04ec296814e82c7019403387cb0f7a06e20a7c6770a7e313409d817d0c961984561840e8277019403180671c1217cc4d98e111c1a1a4c348813b029b17840a687dc82771f2c40987da826f19dc29f8c4d006e019403180670392053c09b8e09136604ec7064137839204dc0a7413b82761c740a6c3b10f9d04de33b853f189a062a01bc037026e053434e85d3011201940348067035a3b7415d861a829b04dc2e988e3037e058a09bc18d030204dc3ee806500ce053401b80890106210c0e14137811204da0e4c065034b019c3e087bd001a1e7a09bc06900ce1c7409b41638fae053e032806718da03a201bc06900ce00dc34e81a502c605fc044814e837f01940338c4f0faa31b43e141a5806e1a740c6c06900ce058c044813b189e1c74403418b82fe053a0c0c06900ce058e40a87d9102d053e09d806500ce1c743ee814d98da1f3a09dc06900ce1f7a09bc7d90fc100de0d3864b006e035c346403780d2018c01b9067183d00de3c888bb0cee022486b8037089a01b208ac65d1025035606a8225022904d63c78790823f19e426b40ef81de031a08ac82f01aa041e37b8821011631fc41840f980c6019c15940d581f203546c98c4f101503e606a88190ffe325427c8c39001103566c980d481af003430640d5801a1ea406b882f001a03543c5853f00de05fc01981e518fe20c441e81810c66257405640d581aa039600687a881ab019403180e50f322b7c3fe819b01aa1552072ceeb0ffa01a4033855710621f6441740e38f7a1f4a06bc81d0fa503561ff806900c6019c63e88211e8a107c3f240a3854e01ba050cc49186e180462a409f86a241dc44880f1158d) (q (ReplayFast.packedGroup 6 0x584684407f800630dc03b864b0c9e19441bf8003008e1b0484390cb009601fc6308c230342320203fc00319ee30dc048807f01ee3422048c193000633dc61b81671902033405f81c102e633ec0da87cd025e33747268d1480ef011c361901f0d82012c001813f19ee01dc61b814702823424630807f012202fc0b98cfb05ba00642688d0c8123000c61b86890c96193c32881af06fd01de09f80030c9a193c32881230326024460b802302e201dc67f84530499024609f864f0ca201ee0d48122808f000c326864f0ca205ac67f8703131a015c8a68c9f182e009409f8c3719ee024c09180890499009e00180271a0a066c02382a91f3a33a2023c003004e356c04882650d0e094c0d3402780f6009c7ce864d0c9619440d18013001e01340d68c77008d06b600786510c9a192c0098003045e2f0430185fd0bde34520d1c0031a2232cc1548cf0804f3e74001868700f60b140d380270345069e326864b034b003c60c40278006344465980270bde35ba048c07b00060a0203dc2650426000c31986810c96212c3b488e5094a03fc048807a8347068c1328be483472ff4007864b0c9a000c5f08bf30c062f04328868717ae094c1b04027804e192c328860102860b54326864f11c2146411786cb17822dd438386550cca0db20cdccab04ca34820c6c5b5036d062e0018099182e30341548c128313056419b411182222e020c1c00304f5011e326864b008d04e607b8bf6824b0e1c56e40918c96211a03dc5eb1a7d01e66d58c3e803b0a0c598400380061934325865100f201ec009801d02360d4400186510c9a192c03d801301fe01e418c801d02363364046407b80f20fb4694407981fe000c03c864b0bde211c6b7407980f2192c07f804d000618ac319863100f609a41378acb1f7e02446f4813919ea25742b28e1f0bd633142d58d3e8123192c026864d0cb619440098c19012216ac2f28c97045e2f02048ccb7045e049203dc64b00f501e603c80ff0006192c0ca807b9f7e211c69540798c9603fc02680030cb618cc0ed81ed088232c41d08847031100760ec8828800701e413a80030caa34a403083490cd1000e00e807904ea09c418e864d0c96328c001808d00f631941b2872b1a3101ee327803909aa3b0a03cc01d0c9601e4192818301220c7456586890c9a1a0432786870ca209f45f284cd00f63b0c7d8820e8307060c0078cb304de34a20c1c32500f200741138acb04f901e619380790e610496326864b16423af454d40798a06320a00ec1830a0609a4192826b05ca1a2431986810c96193c343865117ca098400d801d024a083c1bf818b18ca050403c83cf000e34620c5c68917d6262a0c1cc8312a906061d88156824304841a8417d81da0d420bcc57b009905b6478805d0099058e4a3802919be2a920a7c0fd0e9a03a20a6d07715cd04ee3228d6a81b70bac06d8a05063a091c7ce833e821304ec52981091ad62bfc55c8645160236b46548aa88213294c00689eb065e03fc582897b16020424005806f069a2e241d4410994a627ac1978aa902121b7209dcaff02762c0c2f28afd0b6a1604529865f0b6504ee7c780ff160904de51e858f0b42367c2d140c18492030485c85a8826b2a2463b8a1e8083150c2b080408093193c10c8049086a131a010c00d052a285200cc019004104be00c8234824f0064293411580321cda083c0190d71039600c86b281af41dc07440af83ea2ea204dc017013502a600b8b64813f2d9436a8a88813733bc5b2409981320ab41578cdc8133326c1558c9e81271be41aa849c80ff05540e3403b822e00ec1fc80310b6a013203cc2e51f3a0afa01fc9490bc2251a014c07f119a024446f8079099222b446e81f10c1200a421987470de21f6481e85c707fe0aac46a857f131e216a014c8dd0122237c014803f14361534122403f80fe233404888df00f222b401480990e8e0ffc37880170f4a00fa048c079115a01fc46688dd012223542c18093118602645f785cd1f660a0c30f8c47212a05941d5838b074a060a049c09111aa00a42d788a3001a031c29d84a30aae1f9c42d4091805202442bf8b0a812301e446e85cf0b5e228c352802919fa026438685c680f317b4014c029012200340638079160e0d441138106805300340638079160e3a2404885d90b5e228c46e802911aa0c64162828315e617741ca81f080530244229800d00f22c1c42080291172031c3b9859300323c141a88cef07ea00d4102833502d9024600680c700f22c1c744800d018e01e458388b91e0a024442d88ad11720ffc2038d8311a90246456800d00f2048c583884100520a9c039809100b202a40608d37230a024c00d829f155e115472c8e690552398a03cc029117223742d788a3001a01e404d88df013e22b404c86770a7e260c46a84d31c2d027e2a5809b11be0034063807f00f201bc0b7833111ba216c2d788a3005210cc36e83ab00da260c269809e813701fc46e807910b601bc0b780290866026c2a589751bda235204dc00d018e01fc46e807900de05bc28587bd02ca00a42198f53013101e62d788a3005210cc03c8ebb013210fc29f88f1050602bc0c183eb162901e6014843300a601fc04d88df11aa0a9c2d78029086622e446e800d018e22b42648099080e14fc03c80af0f2e060a057c029086600342a380c680f3) (ReplayFast.packedGroup 6 0x2a201dc04b00762d040028b9500a2101c0544051800a2e546b08b9e8097003450f803b168200145ca89ad045e0d2c1a8862501ce16741ff840701922d92023c3ff073d001600280db173e2e840b6803180622c3a002c9ad000a2b3c0238ba102f22e7a002c047174200145cf880d15110016002810b20e5011e00080050b9e285c023403b80962b3c544803b17f62c3a01dc04b159e2a2401d8ba1000a2e7c0288d231359014618f84c30729012e002803b1742012c5ca821b001a0c7416b82270269012e00085d11d76285a01dc00500762e5475d85d51d02011c676903321cd011e5cf89ad159e003450f83311a3e2a2201ccfef007100ee01d89ad008e2b3c6f68b9e808f00ec10d80048077003450f800500760eb41138fee80770a0c5988b9e8073003450f40319a722a22011cf8f150d00160118f8f000900be00689ed13fa0422012c9d7112d0016002802f01fe001483983de804700940028023005f03fc5874023800a008c0068025155624544f6833100620e1a012c02313c634e45214023804a00bc0118005001a00e469c89ec807300141978d3919b200c667780e701da042444b838102a100be0128005001a273c52a8a87150a37241ef83e312c60eac17c802d05064404541402d87420e94196816501660d2a011c005001a009407f8a89143e2e84011832f013626b2012c8fd000a34e448a40239b922c3a00cc001017500160068d9301fe287c5448005172a418c00b80ff1b2600340118a1e800b00346c980ff000a033c01440059b2603fc0028b41004a26b40068a1f15120cbc49680d111de0f045b2400581fe364c01289ad151224b40068a1f003200b45c68cdf00520dec5448cdf005212241978cb507fe00145b284f7082d001607a834f044e01840a58004805b364c07f800d019e009e0f78028804b364c07f800d019e00a41bd830c8033364c00c80ff1741008e04f892c803303fc01180191b262e541758d9320d1008e00c8d9301fe2e846c98a89125a008c5b280f519be00a4197834f044e0dba011ccdf026200a200cc00d1b2603fc50f400f880e1672001c32b0b1e109487340018032000400186810d0e185c0308027001e193432580231a2a351c6af8d6f1a56180c1a482731782165c65b4023801e193c00c80610002000c34086870c2e192c4238229069213a4688909f1ab5003e00080030d021a1c309800f00321934325864f0046358c03080390236312a007c00100061a043438613001e00643258d6300a219340308024801f133c0118dca800300640078273003210b400080f71ac6000407f8019085603dc00186810d0e186c326864b1a1200b4656400181fe0064001864d0d02192c3438001004634246568d630856186c016cd551a8a180c2cb8bc0804710b400c4001804600b400080190ca2193c02f800f02461a1c00182cb09c6192c6418e4d03162b2c0f485da80031a1c001802d0596008c07f86890c9a1a04325864f0bbe00042ed8c8b183100b632580ff004600a4001864d0c9e1a1c013802d005e00ec61785970062322c2f7403b89c6003c3288188805f138c00786890d021a1c32881890bbd00b6271800f0ca20624621402788560062000c003185e30dc1578000804b046c0a48116801f0064007842d003201846928d2900061934325864f1d9200ea011c0610031003e6948019085a000c67b8d210c0639b400c86890c5a1a04325868719e615f40618e4d0db60fcc68c8095001e352a00cce6d0c5618c4017801902a633d4017801902a605840ac837b027e01dc001802d093e011c013802301ee35546688c6f0c0235946d586ad1a69008e001849f1862028461586ad00f10066017802d008e009c325864f0ca2006466680251892048c0118193035232ac1198c20804b0064326864b0236356a011c003093e193432786510246024c0c981a9054e008c6104019808e01dc3008603005e000c016849f004e09ec34486810c9e1a1c3288cd71ade0064360898d00ae309c012807b0bbd0066168804b012235a423e8019159a045469d8c910376073463a4091a0de1a243408687038a26f469d80910bbe009402b86c90d760714168864d0c96193c328819506fe0f640f283051c9a0a9c67884cd04120ff406e8c748123000c326864b0c9e1a1c3288123012606a416382ef06e6065203bc0770c9601fe07f8aa680ef000c0138b0d0c96194463b81428047008c5ea402f8006009c13f402d97ca00b40488bcf00ee056c218402d80ee10c45f9807717da01fc0488bcf0c9e1944091802d099e2fe2016c19308fa06a45e5845b005e00b2048c07f0272138c0488c351bad024609c816117c901fe0238bf30c062ff203bc077044e0ffc5f980470c9a192c5fe8603001e2f241cc8bc080ef009c0c14047800634145f0849f004e32f403b804719ee056432580030c9a045c6884047800634145f08027197a127c03b864b0c9e194461b807f008e0dfc0018d0517c2009c65e849f00ee01fc0238c3701fe02fa023c003182e011c361901f21961a24326864f032606bc3ae8a4b016a02941538cff08a634047d18eb31036343404c847d024e32e467d407f800630dc6828be1004e32f424f809100fd02fe32586510c9e000c6828be1004e32f424f807701ee342467b815506f631847e78dab07b9024607b800319ee)))) (q (q (ReplayFast.packedGroup 6 0x387c2ce8ee101f10686032831d0e41019618e806483370f7c084412f87be0542032c2830036036c03280a0816334e40ac409f8bb22b0c6f480b08037006c0978d39013d03fe07f8936814b03fc052411181fe0442050c0ff0141008607f802082db03fc0b6406381fe018a055c0ff0155020607f8080807f03fc01f402981fe00a2046c0ff0119016607f8058831703fc187404d81fe01320c1c0ff115d05f607f836082f703fc23c417981fe12020b9c0ff121505c607f8a6c81bf03fc06f416b81fe08b20b4c0ff108d059e07f8fce82c703fc55b416181fe2c620aec0ff1659056e07f8b3a82b303fc537415581fe264a0a9c0ff140d054607f8af6829b03fc5ac414b81fe24820a4c0ff1291051e07f88e6828303fc4fc413981fe279a09ac0ff13b504c607f8a14825f03fc595412981fe2982093c0ff14f9049607f89a0824703fc4e2411b81fe26da08bc0ff130d045607f8bb4822703fc549410d81fe2aea081c0ff12ed03de07f8ae881e703fc52740ed81fe2b1a068c0ff0fa1033e07f891c819b03fc48840c981fe256a062c0ff11ed02fe07f8906817b03fc49540bb81fe2e0a013c0ff0ff5006e07f801b000a009c57380bb128e05a455240bb81fe006c00281e91766009c05d8ae6804f03fc00d8005004e02f40f48bb3001a06e4062802917ba02fa062c1e1017b03fc00681b9128e027c66f8029017a07bc5d940bd81fe00340dc8947013e006c0138cdf005202f40b2865d000a154484a8695075617741d18343018a126c2b784e308420e545ab8b37179102f600681b9013e0cbc05e834c818b00340dc8cd9013d02f607f8947001a06e4076802903de03fc00681b9128e006c01380f3013e0014153882d1766380432e8199212a311c2b883c50786031204fc0ff1549006e2dc80ff017a058c01383750036009c04f853b019208e408640c981fe02f44a3800d0372089c0be8028813f02f411385b901fe2e0456d89468037032407f80bd128e00340dc809f02ca04a4014801b1cbd032607f80bd128e003406881b8813f16e407f80bd013e2a944a38cdf03d600a204fc0ff013e2a940138033017a251c17b80ad1c5e06e466f81d9005102f604f802702fe00cc241409f81fe027c05e800d019206e205ec1e101fe027c5c08ae700522be42dc409f81fe2b9c5918aa4804f03fc00681b91386027c050822f004e053204fc0ff004e02f40458bc9013e2af402640bd81fe02f40138ae7154a027c07f865d0d3243cc2a68df31c0102f607f8027001a06e405e80c989360e1c57340bd819204c407f80c9128e009c57389c3179223bc5ab807303de2ecc3788433019e14a405e40c981fe251c0138ae7001a06e419880c8804f003407f80cd1766009c4a38aa50372078401489d719b237545c040dd81fe086c85780a0804f03fc0668bb3154a06e407f8cdf004d03362dc80ff0ad201bc4a380cd01a32e0407f8e96819b03fc552832f0cba15a403789471386128466d802909f603345e480cf01ce040c089834f044e08bc050815d184a2d5c70184c4819f03fc27d82571b4e0ffc6fd8b56819b03fc828894f16ae0eac6b8869901ce373c70040c999b600a205fc017170102f607f8bb3000a02ee6678aa4817303fc55285e1154d00c60188142816b148400240618a860182059cf01000902be2a5817b079502160bd80890bb202e404240a98a5e0012052caa7154a433c53740a1814202f405f80a5015e028405e81ef1641028605480bd164202cc05280a1015f032401440a1953602a405a80af000a24f456e80a501423b7c6e740b5815202f459080b3816a093a054c0b3001a02a2059c0b30052003451780bb0193033449e40bb801a28bc059802901762a6c4eb832f1bde2dda05dc06f1752003451780b3005202ec00240b3817a2c840f780b281772f7405d40a1801a028451740a9815224f451780c90052033607687ee819302a449e8a2f014204fc8158a2f03561db2054c0b5164202a44f18adc815302d459084b50151030e2e886a5005d02d60f480c3175202d40378adc818700340f084a7005228bc00b8b7701e204940bf8c590066079422240bf83d22c8205dc01716ed02d654d865d077e15a41c290f3049e1a640b2853f119102a654d800d0cba02a45d4909501520f640028d870a7e129c2a6853117522c845178165016a00140bf872315b902d62a88671212902ce6ca8bbf0dfe0132054c3b7153502960068a2e81432ddc07a87ee809717642a1804a813f2a941df8ae681373dc47b6851b1dd1026683b8387002b089c00a40018002214a04ac001050d024e0008db0812300041be407b8002264203cc001062d01de00083ae80c300042f4405f8002285a02bc0011329014600087aa809700046b340398002087a017c0010d19009629e80048047005c0044005800a140464a8023005e005c0848a550cc200345a3802513d900be0028501192a008c4be8a55000a008c2808c95005e2c240068f9913d900be0028501192a008c1ab8b89005d008e0068d390046273a018c5e10371008e0188d39007200146e48022807300e469c8a7f00a2005c69c8a711a16012a028cd3912c5012e45f800510f63e3c4d388c080770ec41fb403980160012018cb89000b03fc0188039000a2e54113804b063200ec2cb8c870052012c0068a1f1b4a) (q (ReplayFast.packedGroup 6 0x54475f81588067044c19e803d00320e74196817f02ca028400d858306963ea411383ad003f3ef40ac4019803a19e40498113014200cc00c83a51c5e0e8c1418299068a006c2c180ad0a8a176404481af03c607f400f90551351006600e8091010615e400c4083803a024404181130142006c2c18679012600cc0e181a3050602b2041c1d103d2151404185e301361fa2048c0170121026e1cb844105850246052801d03d2151404885d9011207f436f8c6a81230eac00e81e90122066c00e811303d20284203812e812300740f481e3014a024401987e9032a18ec1a2813d03b2057c04d40ad8b922f9c0f840a583ae0072048c01d03ae191c00e81e90fd100ce00e854503be007404881e7006502461d2829717d501e605a81c2806700cc2cf80a4806700740068078803b00740198091019604643544033803a07040bf8033003a07040bf80ad00460e8a056c01d02fe02941cb8c0a814b07040bf83a70047191c22581ce803b029400e81130142006c01182eb00ca02b421d80b102a102b62c190408047006c0528023022a01fc0a6843b022602842c1865d2092060a052c01d0122032c0524023803a17ec0118091014b047c35440238226028400d85e100462bb40a240238036154486790ff02b100760b280a5003a0514011801a803b06140528319015a045408980a11a86007400d41858172029605681130142003401e801b0b06029404886a902260284056800d007a006c2c180a506320212052c01b0aa2029432e832f21fe060e3148499002e02ea056c165019602b40a28551002e40040ad40ad803610ec6238023a252008a019c03303ca043c056800482d7003401e411f812200cc0f283f1088a101208cc1d502fe00cc1b940ad839202b2089c04d133a036c0b4801b0b0a08fc6a0820b0345032e06580528173058469c811280f301e4044854b02fe06bc0f18579000a0dac3f84073830606140b5828b01e203a4036c4e71ce101a60aa8db302a501660918db3028501560d4834e809707cc112805503d20164025803100d20672018c225001a07a401881ea809708940f48031001a07ac1128055040a07cc025406999b206c4039815880b308940344055801a089401e81f305d6011e66c834d0156010603f8625065a1884051801a806308940068031007a0894018820505d60462018c041044a0154018800d02a6006c0e3843b03d2054c023806308c101560068225008204d432e854d03d9010611281e90062081405f8159036201cc0f9819c8063015411280590062003409a81f30082012e1a8834d011a047c0d44041809601040d2806d0142006c05c8af480630034112854d040a00c487e41ed80621a520d2c04b137a0c0208cc1f30a9a0d3431080b90d2903060dc80c8815706a41a64069801a07cc0628cd9017d016618c800d044a00a40d28e85023202ac060805900d2061433c809502f5016618c8225001a07b404a806300b102ae353818f082a07f4317908e80d304641128029034a3a14055806913ae0562055c3190182089400681e901560162034c319023206940608225001a00a474280690cf2025402c807313ae02fa034c319023206940608225064a003474282f903e6006c2f78169070e07d407b809500d20d441568058823308940068029034a3a140268319064a0be40f985d5003605a42c28119030a06e41c380ed01ee04346d2804f0c11061609280c915f2040a08cc225009a0c6432d800d034a3a142ea83130646080408c815300361e141d58329218206140564119809a006c0f98205024e077408c420583e63362100c00d044a0c940f9814319b201fa0fac63d1b8a34b20d2c22506320c9417c800d014201340f981f5034a36cc00941f583ea02841bb8793024507d63c9814283e700340f48dd5044a07bc1bf41f18bc205320bdc0c902f6080a0b8c3990035011e04580a1008e05c20f5c13b028200f40f5854309fa316a0f6c0c90cf206e20f5c6a712b2018c0f785f500b104ee09d83de83bf043c00241db8a2a159a0ecc515089d0016298800483a714cc00241cf8a6a00120e6c3ef000906160c280048393159400241c78abe00120c3c187000905fe0bf8004838314fc002416d8a760012087c4a70009023e087816c80433e3c010403d811e00f40a1413b876e04d2047c13b014217ec0e0801b006201340c6865b0b32071c0478170838f17641c741c1803604ec00280a10bc240f421d81530bb2073c026413b8382006c026813b1951070609c81c1028604d4201804c83830bac4f18140807b0bac01e8141037f278c09c41bb85fe17242bf85168373006c09c8d2302690686244815283330eac88e8134823b178434a80518cba04d201ec2eb00a2036c050801b007a0a0c57985dd023a050201ec2eb014203142c181410ba601941d283a102ca0cb409a865d076e361c314854d1dc206e40028a1b007a06841138f2f033106e633c9095093203f416d813080a301940658b15000a0bac0a086790ba6014407e8dff026906de66c8158836b33640a941ad801a054a0d5c127077e03b20d4c331065e03ca07cc153045e0552032c01700ca174c07c8f36834f0134373801a81f30bac1d580f9044e006c06d81a083470d141f041a1814204bc70b819a81f3003401e8d790036036c05085830342089c18e8c110d0a) (ReplayFast.packedGroup 6 0x10602c8080806f036c009c00d0026006c00b80bb0212269c0934013803200f402b80f519b201041a6400f801e042c007806f00061a2c0288013006e008c001801b0baa014c0d684991f52059402240538046000c2e781ca808b10ec24390210fb100de0098017001a04c2009c0170026049c007806f008a00da028c10f038e011e0bf8004808b03c400d834d065a32a40264013801e008c00185cf00de005c009810913ae00de0f180288027006c00b81e30052269c4eb80ba801f005c0098047008a003c2e88061006e022c02880a0806f022c0508017036202fc7f08126801f011c022808b0142004c1a38017001e00dc0288081024e02342038c7b069d01461978d39068e045c0b38d0e806f0d1c04d400f808e0114009834703e600dc045801700a6028400b822f00a21894197800f024d0146050822f03e60d3a022c0470026005c028806300ce272c0508055008a02f466f8c5d005101160498227045e0dbc0224055868e01540da40678026005c023805100c619e4061802519b20d1c1bf80ff0cba1544284869880c702fc093806312660562031ce8b0361014600b8013068e014404080bf0252282c0d8405180260d1c00b805100b3059c1db81a680a333640094047808e01fc00b801302e63362023c04700a202b40d84051802e004c023805080af02fc69c80ce80a301441a38cd91b92059a028cdc90251012e1bd804a808f0144023801a80a3014400d405582b603d40a540518026005c0f980ff068e02040bc804d0b0a03ac6a4825f014210cc24b8d8d195215342a8834501521a2c17a404781aa0d34009c00d002500c62a681d28027004c031882b002e004c0318199018a20241bd837f006212bc82c81968027050c00981eb0a9a047400d4013802e031403180fd008e043c028854d00260dfc02b81970ae6059404a80250009004e07e80510a9a043c0098573012a009400d80a91d0e0132009c54d021e050c2b5804d0bca406430286090756004c17c837b04b2099c17a81870009014602881ec808f03f40a185511b1a0132022c00d02f500e6023803c806f06dc0a940278506016a00bc039002e13dc0138059001a10645128f2b161601c42e780e70d0a02dc2bf858f044e011404b804d00ce04b48848055006d019e069824280b300e402680590072019c2a6806880cf009c01c800d00c6265c05c806702da1544034c6ff0035019e01c80170142097411183ff01ce3f4410140638276050202cc03900b2005c00680270bda13dc62e86a5064a05ec03380c500c606740738d7f0f45019e01c80670141016601c8017001a0284026858109ee1284011843701ce02ac01bc01b019204e40438bd0804f005c01c802709ea3a14053402781f613dc00b85ed0072003401390f51e56405c11d8d850d1605b405b82270036112c02c815300c604dc21d80371c49016671f80fa804f003401c80170142013407d80e70bda009c02c804d0142063403485e5079903ee01c801709ee289460d80a781420ffc006804d0b0216742cc817c809307140ed40398cc22d247c78017001a0d5c33084f9192a128438c800b0cf61a14024825d0856046407d803904f6029c0fd411989f2325400581f680cf08bc1a880671ff904566be80a080b7016c02640e181920e140dc40dd83de012a041c0cd01ea03b2029c147024a1b540d8402f8382014c041802f0b0e006a017c0830a92014c3458003038203b408483b1005d025607080fc8107152c00681530d16000c086815120ee0cc4345858b221e06041548154805f1a6430f802e80a700342a281c10aa21a2c00180e902c20ec407e814f07ba055c83b82a9023500be7d9801a800700bc00180830cf200640378095003612640298129009a32a41968d2680a7008c02f801b013a014c2f081bb0506068c17a405b803605a41da40038046016c11380190b461914001405b801a19e402d80950065016e02d802303221aa404e8cc901ce0d4406e411383c200a2070c1a10285008e011803280af03f46e981308047015c052802281bb03840a1409b81f231dc0ac4057804600340508057013a044c2f68083013603740a141138cf20254050809d02823e6409440e18282037617f87c9026902c617f829280471514058817f004605fc1d183a705da2faa058c0b1035a027400c80a101c202c42a2822f09c60d447fe80e709661e8c0ad40b18162006a065c00d028102c6860804c813b00640d88019013a02b669c8116814b1a0c00c80dc813b07a4019409b8136006410d409b845e31dc0ac8093880e3ff2041c04d00be02ec33c865b010602540848db9024d017e00c805e8107002401785511b1500be0bf802e80f30594540817e805f00cc33c81c1005e01e42bc800480f300cc00c8647074e414c14d8bea806700640374027822a046c3d380fc803b152c2ec8299052e05fc1d185e3068a027422280788033006c00c801d03d200cc65d817f02ee059433c809307aa11044de82f11a86076404d8017054e0e1404185e1087607fc3588f5d1e963cd42ad85590212009c181867e813700740f4867901260574029cd3900fd00ce00b803307420a0c08980a10cf20074049801902fe026c00d81651f52160c2e68af30866014c0f8409b8036126459880ba806700640bf801d03d200cc24c8091821234e4093408383e2))) (q (ReplayFast.packedGroup 6 0x640fb40478032224a022c0191135010600c8834807f0064450403d8032226201dc019113d00e600c89f6806f006444e4035803221d2019c019139100c600c8848805f006452b402d8e32000a00dc01b003f007c47d401b9f9a006c2b8402b80321fa2014c0190265009e00c89c706f1009600c8109076e2732010cb5b0005007e010801f14ea0064001800d004204247c78b89008629ec6e48961048e175c12040239712000a010c0191a720422005c00b0005007e006801f0032042469c8019021229ec4e68dc913c60f7c4b083e314820eac17c802d05062cc453c401f801a007c00c8003021234e44e689611712010c505401f8366000a00dc10f0a9a15440e080468033364c0014013805603f2008c845045e21fa007c89d1a722202001c017001a000c008800f018100460b580038026008400c80250206007c00180ed00360c6404780a100222cc4113828305861c84035810d004635ca012c00f0006006c06a8f17006d0086153800f0041004600c80ed00222b6c066402180320044022401f81ba004a00cc011068e00641bf8386803300641988385003e04940d58058803f004400c8eb7070a007c00d401980220e1402a8375002500460018013002207a400c802501d203b40138ebb048e008c01084b10ada153405a82508043139c01040278026044c0508011003200940768027021a101c00981e901d2139c6c840278022006401280ed00260c6416b822703c23264014402580220264008801303d200940c981e10036028400185fb00260f640148af920ee0024088805102b500960098003011e006a008c01303d200cc1a380030bf6006c008802900e6016a011c0e909120432008c1e10025000e009800305d6009400880330046009c09280ed20ee08bc4e580a0804f008c0178011002603c40894011801a004c0088027005f0034009800305d6003c060800300260bac00780aa804f0dec1bf40258022012c00940238026000c175800f001a04e4001801305d60382008c0030022004a00fc0bf028e348c06640038046003c03f801f000600dc113800d0072050a011c1cb01ee02ec02980f7003e008c04c81ca8047008c05080f7001a050c0be90768047007c07b800d0286323c83b401f829a02ec00d801f0142385c011800d02f9008e006814d003602ec00f80a11c2e089c06f801302863694010c3750051007e00d8013003e009c478401f824601fc69180248027007c01181cb005e008400f802302e60e1c00980f6805f007c0108023039605cc1c38025801e03da011c0210046003402081408047007c0108023012200f4012800d0275009600d80250bc203d41a8802f07620ee40688cef1e123b6468985bd0c4a00d42e383f5060e041c84091351996188456f81750d2900be34b862119dd009600d80cd007e052c1d88723088642b434d8165004a10cc0184023803e008c01780ed13c60422011c01b00421784011803d01a20334006813919de020c56d8f091db2189c199803b0b7a00d420080e50c121c6c095403d803e00ba01dc4b9069a1894027402f8026003a011c0210046033c75b80ca8047006c2f083b10f0a42b4243869b0c4210cc2a6895302ca02ca001c0a5000500860108019001d00860fc801f020a0574094865d0d2e178400d401f801a00ec09d801f070a07e41ef803a803f00ec00f802f004600f200fc01f001e008402b80ec803f00ec00f804d0079015e78480cc809b00ec00f85d303f2055a01ecd3901e500ee01e808b014200340a0803b02c600840fc874d050605c404580a1044e08bc6f88116807b04a400681090076058c0b08021077e333c3928619021e05942a681cd000a10cc01281c1025e059c7a4845c8077007c0074021801a00840a0803b022e007c0b1804d004200ec08b81091d7201840a8403b804200340a083ff007600bc011816300be41da01dc00d004205041538109019e3adc007816280430ffc006803d005e008c02b80ed026200ec09280ed022a173c01085a880af00f402b800d005e008c0df4057807a00bc01180570ba63ae402e806187fe101c55180a080bb06040864057807a0174017802300ae0184031808b01ad018e05080d7041a2ad40144061813a41dc081405787fe089c2c480a1045e015a02ec0570ad200cc1ff805d00bf089c1178589014101760d4834a807b00f402e806107fe003402f813b1a163114014406180ba022c0508407007a0034106837f00c2022c05086a31ce20d442718e4301f1018635181531d9e304202fc00d01fa03fc1c3800f01d1017601e89e3001e03b201ec01f001a00f42e9805d01060484066405d801a00ec01e40238cf2017c011868311e5016636e801a80af003c4f1810280ab089c83b808306a1014e75b814880a3122457983cd0c120a342cb894d08c501360b38386808b03cc06686d501d900e60c58ed6806f003401b8019003e0bac00b818b007100de00d8019009a00dc05085d7031e360c20e805d020100de0268585031a36ea00fc00d003e043c009801f002e006402b8019007a00dc020c16719b204a201bc01b007a34e401b854d1dc207340b28e8d024d00de37f804c803f00340228165006e028400d8013003219e401e80170082007c03b80b90aa2431a00fc5831cba3ea400f4045802e004c00c80651c5e00f41d1832d069a) (q (ReplayFast.packedGroup 5 0x1400680c7009a00fc004800700220cbc677803b0082002c75d803d008e433c0154011800a00d2003c035000e197400f80368013001400680c7006a005c018804d0daa010401d8d23005e05ba000c005001a031c0088045000200c41178c770069000600280110036002400680c7006a00040b78cd9002a41da000c01700010046008801b0012001400680c701c6005c00880018012006c2a5800d0bb20224005867900f6014400c81af000200ac81284768033005c2ec80890a9602bc030808480230064002800d018e00740b780211a72004403240219a72211200ec0c720ee34e4008401b8016001400c801b1a7221fc2d881bd1101006e0228047001600f424481bd006d00660028013910a34e401f40098016012a002c00d002e004c002800901e2014a009c017000a0024078804d076e0ec453d800b002e03c4026801b0025001600b8005004a009c09f800900520eac00580fd01ce04fc02b802d0d0a017403c83a300b22142002c00b01fa006409f865d000a1a6200cc00b002e03f409f89cd09ce15bc07e80058a9a154400240098016002400c801d0066003407e802509ce009c09f8020804b005c012402198e600aa00cc13f0032015c01c8033003a04fc0168683002e003457880630042067c1b38043057a0a9402d82c6808700ac1d1804910a100e6004800d01fa00e402b8e728073005c2738052806704fc025401f80be1a5a00ec00d003a002400580fd0066005c09f8dc9129625446c384e7003d00ce00b813f0012002c07e804d0066139c32e8309000a15342138694805f002c037401d801a002401c8d3900e90026005801700120134036800919b200ba004ccd90012007400b813f14f6139c3d9801f98e61534002401d8012002c66c8a908013002c0278cd9003a00242718055068e0d340218625065a18840518a8e8013005c005801d1ce2002200eccd913c6006e00b801d09ce290400d856b1b1a29da00ec017087a0f8c1ef8dc905f20eac6858a4112c2007c53182d71a8631cc00e402b805a1a14087800502fe07240e7802b068a027c2254005821e015c0168685009e0f5c0024065a17e02c202fc003183a003469c805f0bca000c01c405f9a72179400b804d0006008c4eb803e800300044d4402183120082028c0510041016e137802080a70f7c026404380a601f2014c043076e017c03280ef0099006602d8028801f0064007406580320362031c019135d018600c84bc80bf00641d4405d8032262a003c019000d016e00c8ce280b3006442c40039f1e000a02bc501000501567fc800280a71a7c00140518cd6000a027c6610005013600c81088097) (ReplayFast.packedGroup 1 0x6008c0028013000e00140008d391b922112000c001000e001400680091a72220a004c5d7018e06040b78d6b03ba003a003c0170002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36501 : (runProg 6 (evenMask 217) (s36501,get4 s36501 0) p36501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h80 h84 h91 h94 h99 h100 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u97 := (R u107 (R u100 (R u99 Z1793 99) 100) 107)
  have u103 := (R u107 (R u100 (R u99 Z1796 99) 100) 107)
  have u115 := (R u107 (R u100 (R u99 Z1799 99) 100) 107)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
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
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36501 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4631 u115 115),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z5367,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1717,Z6026,Z1717,Z1717⟩,⟨Z2888,Z6906,Z2888,Z2888⟩⟩,⟨⟨Z289,(R (R Z4808 u91 91) u115 115),Z289,Z289⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5482 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1992 7),Z6250,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3200 126),(R Z7166 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z469,(R Z4960 u91 91),Z469,Z469⟩,⟨Z1198,(R Z5613 u117 117),Z1198,Z1198⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6510,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨Z3445,Z7516,Z3445,Z3445⟩⟩,⟨⟨Z637,Z5241,Z637,Z637⟩,⟨(R u84 Z1440 84),(R Z5784 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u57 Z2509 57),Z6731,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4091,(R Z7765 u28 28),Z4091,Z4091⟩⟩⟩,⟨⟨⟨Z35,Z4687,Z35,Z35⟩,⟨(R u65 Z854 65),Z5397,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1756,(R Z6082 u104 104),Z1756,Z1756⟩,⟨(R u57 Z2941 57),(R Z6992 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4835,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5501 u91 91) u115 115),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6360,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3303 126),Z7232,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z488,Z5010,Z488,Z488⟩,⟨Z1224,Z5641,Z1224,Z1224⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z6550 u28 28) u104 104),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3545,(R Z7593 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u80 Z680 80),Z5275,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1495 u94 94),Z5835,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2607 u116 116),Z6765,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4749,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z899,(R Z5421 u91 91),Z899,Z899⟩,⟨Z1893,Z6136,Z1893,Z1893⟩,⟨(R u121 Z2960 121),Z7042,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4880,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1121,(R Z5546 u115 115),Z1121,Z1121⟩,⟨Z2180,(R Z6410 u28 28),Z2180,Z2180⟩,⟨Z3351,(R Z7281 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z548,(R Z5048 u115 115),Z548,Z548⟩,⟨(R u121 Z1271 121),Z5730,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2386 126),Z6600,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3691,Z7661,Z3691,Z3691⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5307 u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u63 Z1569 63),Z5860,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2731,(R Z6824 u104 104),Z2731,Z2731⟩,Z4371⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4788,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R (R Z969 u67 67) u91 91) u115 115),(R Z5441 u91 91),(R (R (R Z969 u67 67) u91 91) u115 115),(R (R (R Z969 u67 67) u91 91) u115 115)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6190,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7112,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4926,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1149 7),(R Z5578 u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2238 107),(R Z6456 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3388,Z7339,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z591 80),(R Z5212 u91 91),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1352,(R Z5764 u117 117),Z1352,Z1352⟩,⟨Z2431,(R Z6688 u104 104),Z2431,Z2431⟩,⟨Z3800,(R (R Z7725 u104 104) u116 116),Z3800,Z3800⟩⟩,⟨⟨(R u80 Z796 80),Z5334,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z5986,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R u63 Z2827 63),Z6885,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4641,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z823 1),Z5374,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1732,Z6036,Z1732,Z1732⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z6920,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z293,Z4813,Z293,Z293⟩,⟨Z1030,(R Z5486 u91 91),Z1030,Z1030⟩,⟨Z2044,Z6270,Z2044,Z2044⟩,⟨(R u126 Z3205 126),Z7182,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z476,Z4972,Z476,Z476⟩,⟨Z1206,Z5626,Z1206,Z1206⟩,⟨Z2281,Z6518,Z2281,Z2281⟩,⟨Z3491,Z7533,Z3491,Z3491⟩⟩,⟨⟨(R Z646 u69 69),Z5258,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1459,(R Z5819 u117 117),Z1459,Z1459⟩,⟨(R u57 Z2524 57),(R Z6738 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z4111,Z7784,Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4709 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z869,Z5401,Z869,Z869⟩,⟨(R u100 (R u99 Z1846 99) 100),Z6100,(R u100 (R u99 Z1846 99) 100),(R u100 (R u99 Z1846 99) 100)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7000 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4854 u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,Z5511,Z1077,Z1077⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6380,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3315 u127 127),(R Z7243 u104 104),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z492,Z5018,Z492,Z492⟩,⟨Z1228,(R Z5647 u117 117),Z1228,Z1228⟩,⟨Z2334,(R (R Z6562 u28 28) u116 116),Z2334,Z2334⟩,⟨Z3606,Z7599,Z3606,Z3606⟩⟩,⟨⟨(R u80 Z689 80),(R Z5288 u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1499,Z5841,Z1499,Z1499⟩,⟨(R Z2612 u116 116),Z6771,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4307⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4771,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z904 84),(R (R Z5426 u91 91) u115 115),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1919 u69 69) u97 97) u103 103),(R Z6150 u104 104),(R (R (R Z1919 u69 69) u97 97) u103 103),(R (R (R Z1919 u69 69) u97 97) u103 103)⟩,⟨(R u121 Z2964 121),(R Z7051 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z387,(R Z4885 u117 117),Z387,Z387⟩,⟨(R Z1127 u94 94),(R Z5561 u115 115),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2187,Z6426,Z2187,Z2187⟩,⟨Z3357,(R Z7315 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u140 140),Z5054,(R (R (R Z572 u16 16) u28 28) u140 140),(R (R (R Z572 u16 16) u28 28) u140 140)⟩,⟨Z1296,Z5735,Z1296,Z1296⟩,⟨(R u126 Z2393 126),(R Z6656 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3725,(R Z7676 u116 116),Z3725,Z3725⟩⟩,⟨⟨(R u71 Z745 71),(R Z5314 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1581,(R Z5869 u117 117),Z1581,Z1581⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6842 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4793,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5458 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1960,Z6200,Z1960,Z1960⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7123 u104 104),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z446,(R Z4937 u91 91),Z446,Z446⟩,⟨(R u71 Z1165 71),Z5584,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2258,(R Z6474 u104 104),Z2258,Z2258⟩,⟨Z3415,(R Z7354 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z609,(R (R Z5217 u91 91) u115 115),Z609,Z609⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5769 u115 115),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2454,(R Z6702 u116 116),Z2454,Z2454⟩,⟨Z3825,(R Z7737 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u80 Z800 80),Z5341,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u80 Z1640 80),Z5994,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u63 Z2839 63),Z6890,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4655 u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z830 1),(R Z5378 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1738 u36 36),Z6052,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2925 u104 104) u116 116),Z6931,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R Z297 u69 69),Z4824,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1046,(R Z5491 u91 91),Z1046,Z1046⟩,⟨Z2054,(R Z6286 u116 116),Z2054,Z2054⟩,⟨(R u63 Z3229 63),Z7215,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z480,Z4977,Z480,Z480⟩,⟨Z1212,Z5632,Z1212,Z1212⟩,⟨(R u100 Z2286 100),(R Z6526 u116 116),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3503,(R Z7568 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z651 u69 69),Z5265,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5824 u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2556 u97 97) u115 115) u117 117),Z6748,(R (R (R Z2556 u97 97) u115 115) u117 117),(R (R (R Z2556 u97 97) u115 115) u117 117)⟩,⟨Z4223,(R Z7836 u104 104),Z4223,Z4223⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4723,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z884,(R (R Z5408 u115 115) u117 117),Z884,Z884⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6118,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u121 Z2952 121),Z7024,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4862,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5516 u115 115),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2145,Z6392,Z2145,Z2145⟩,⟨Z3320,(R Z7251 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z517 u43 43),(R Z5037 u115 115),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u57 Z1242 57),Z5710,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2344,Z6580,Z2344,Z2344⟩,⟨Z3633,Z7620,Z3633,Z3633⟩⟩,⟨⟨Z705,(R Z5293 u115 115),Z705,Z705⟩,⟨(R u63 Z1557 63),(R Z5847 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2631,Z6778,Z2631,Z2631⟩,(R Z4325 u91 91)⟩⟩,⟨⟨⟨Z141,Z4777,Z141,Z141⟩,⟨Z909,(R Z5432 u91 91),Z909,Z909⟩,⟨(R (R (R (R Z1923 u69 69) u97 97) u103 103) u117 117),(R Z6162 u116 116),(R (R (R (R Z1923 u69 69) u97 97) u103 103) u117 117),(R (R (R (R Z1923 u69 69) u97 97) u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7058 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4890 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),Z5566,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2222 107),Z6434,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3375,(R Z7322 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z577 80),Z5198,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5741,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u63 Z2404 63),(R Z6668 u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3750,(R Z7688 u28 28),Z3750,Z3750⟩⟩,⟨⟨(R u71 Z751 71),(R Z5320 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1602 u91 91) u127 127),Z5960,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u126 Z2812 126),(R Z6869 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4413⟩⟩,⟨⟨⟨Z266,Z4797,Z266,Z266⟩,⟨(R u84 Z1008 84),(R Z5465 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1972 u104 104),Z6220,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3120,Z7139,Z3120,Z3120⟩⟩,⟨⟨Z456,(R Z4947 u115 115),Z456,Z456⟩,⟨(R u71 Z1172 71),(R Z5603 u115 115),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2266 u36 36) u43 43),(R Z6486 u116 116),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨Z3422,Z7384,Z3422,Z3422⟩⟩,⟨⟨Z623,Z5224,Z623,Z623⟩,⟨Z1432,(R Z5774 u115 115),Z1432,Z1432⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R Z6712 u116 116),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,⟨(R Z4031 u115 115),(R Z7745 u28 28),(R Z4031 u115 115),(R Z4031 u115 115)⟩⟩,⟨⟨(R u80 Z804 80),Z5346,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u80 Z1652 80),Z6008,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R (R Z2873 u115 115) u117 117) u127 127),Z6895,(R (R (R Z2873 u115 115) u117 117) u127 127),(R (R (R Z2873 u115 115) u117 117) u127 127)⟩,Z4567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4667,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z5391,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1752 100),Z6060,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2929 u104 104) u116 116),Z6973,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4831,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1054,(R Z5496 u91 91),Z1054,Z1054⟩,⟨(R u57 Z2089 57),Z6352,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7222 u104 104),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z484,Z4985,Z484,Z484⟩,⟨(R u84 Z1219 84),Z5636,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2308,(R Z6534 u28 28),Z2308,Z2308⟩,⟨Z3519,(R Z7588 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5271,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1485,(R Z5829 u115 115),Z1485,Z1485⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6754 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4247,(R Z7852 u116 116),Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4745,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),(R Z5413 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1877,Z6128,Z1877,Z1877⟩,⟨(R u121 Z2956 121),(R Z7036 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4866,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1103,Z5534,Z1103,Z1103⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6400,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3325,Z7271,Z3325,Z3325⟩⟩,⟨⟨(R u107 Z526 107),(R Z5042 u115 115),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u57 Z1253 57),Z5714,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u126 Z2377 126),Z6592,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3661,(R Z7643 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z722 7),(R Z5299 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1562 63),(R Z5854 u115 115),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2671,Z6812,Z2671,Z2671⟩,(R (R Z4349 u91 91) u115 115)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4781,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z938 u20 20),(R Z5437 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1931,Z6172,Z1931,Z1931⟩,⟨(R u57 Z3022 57),(R Z7090 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4896 u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1143 7),Z5570,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 (R u99 Z2230 99) 107),(R Z6444 u116 116),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3382,Z7332,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z584 80),(R Z5204 u117 117),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R Z1337 u94 94),Z5750,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u63 Z2415 63),(R Z6680 u104 104),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3757,(R Z7718 u104 104),Z3757,Z3757⟩⟩,⟨⟨(R u80 Z790 80),(R Z5324 u91 91),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1606,Z5976,Z1606,Z1606⟩,⟨(R u126 Z2818 126),Z6873,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4451 u115 115)⟩⟩,⟨⟨⟨Z270,(R Z4803 u91 91),Z270,Z270⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5469 u91 91) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1976 u104 104),Z6232,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7158 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z461,(R Z4953 u91 91),Z461,Z461⟩,⟨Z1182,Z5609,Z1182,Z1182⟩,⟨(R u107 Z2271 107),(R Z6496 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3428,(R Z7391 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z629,Z5236,Z629,Z629⟩,⟨Z1436,(R (R Z5779 u115 115) u117 117),Z1436,Z1436⟩,⟨(R u80 Z2490 80),Z6720,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨(R Z4063 u91 91),(R (R Z7757 u28 28) u116 116),(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩,⟨⟨(R u80 Z808 80),Z5350,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u1 Z1677 1),Z6018,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R (R Z2877 u103 103) u115 115) u117 117) u127 127),(R Z6899 u116 116),(R (R (R (R Z2877 u103 103) u115 115) u117 117) u127 127),(R (R (R (R Z2877 u103 103) u115 115) u117 117) u127 127)⟩,Z4579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4633 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z5369 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1718,Z6028,Z1718,Z1718⟩,⟨Z2897,Z6911,Z2897,Z2897⟩⟩,⟨⟨Z290,(R (R Z4809 u91 91) u117 117),Z290,Z290⟩,⟨Z1023,(R (R Z5483 u91 91) u115 115),Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6252,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3201 126),Z7169,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z470,(R (R Z4961 u91 91) u115 115),Z470,Z470⟩,⟨Z1202,Z5614,Z1202,Z1202⟩,⟨(R u107 (R u100 Z2277 100) 107),Z6512,(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,⟨Z3446,(R Z7522 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z638,(R Z5243 u117 117),Z638,Z638⟩,⟨(R Z1443 u91 91),Z5786,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R u57 Z2512 57),Z6732,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4099,(R (R Z7768 u28 28) u116 116),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4695 u115 115) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R Z5398 u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,(R Z6084 u104 104),Z1757,Z1757⟩,⟨(R u57 Z2945 57),(R Z6993 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4836,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5503 u91 91) u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u121 Z2115 121),(R Z6362 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3304 126),(R Z7233 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z489,Z5015,Z489,Z489⟩,⟨(R u84 Z1225 84),(R (R Z5643 u115 115) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z6552 u28 28) u104 104),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3546,(R Z7594 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u80 Z682 80),Z5285,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1496 u94 94),(R Z5838 u115 115),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2608 u116 116),Z6766,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4295 u115 115)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4768,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z901 84),(R Z5423 u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1894,Z6138,Z1894,Z1894⟩,⟨(R u121 Z2961 121),(R Z7043 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4881,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1123 u94 94),(R Z5547 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2183,(R Z6412 u28 28),Z2183,Z2183⟩,⟨Z3352,Z7282,Z3352,Z3352⟩⟩,⟨⟨Z550,(R Z5049 u115 115),Z550,Z550⟩,⟨(R u121 Z1279 121),Z5732,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2388 126),Z6608,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3694,(R Z7673 u104 104),Z3694,Z3694⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5308 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u63 Z1571 63),(R (R Z5863 u115 115) u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2735,Z6833,Z2735,Z2735⟩,Z4391⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4789,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),(R Z5454 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6192,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z3071,(R Z7113 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),Z4930,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1158 71),(R Z5579 u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,Z6460,Z2242,Z2242⟩,⟨Z3390,Z7345,Z3390,Z3390⟩⟩,⟨⟨Z596,(R Z5214 u91 91),Z596,Z596⟩,⟨Z1355,Z5765,Z1355,Z1355⟩,⟨(R u107 Z2434 107),(R Z6694 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3821,(R Z7728 u116 116),Z3821,Z3821⟩⟩,⟨⟨(R u80 Z797 80),(R Z5336 u117 117),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z5988,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2828,Z6887,Z2828,Z2828⟩,Z4543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4643,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z825 1),Z5375,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1734 u36 36),Z6040,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z6921,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z294 u69 69),Z4819,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1032,(R Z5488 u91 91),Z1032,Z1032⟩,⟨(R Z2051 u36 36),Z6272,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u126 Z3207 126),Z7187,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z477,Z4973,Z477,Z477⟩,⟨(R Z1207 u20 20),(R Z5627 u115 115),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u100 Z2282 100),Z6520,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3498,(R Z7552 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R Z647 u69 69),Z5261,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1461,Z5820,Z1461,Z1461⟩,⟨(R u57 Z2525 57),Z6742,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z4115,(R Z7785 u116 116),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4711 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z873,(R Z5403 u115 115),Z873,Z873⟩,⟨(R u100 (R u99 Z1848 99) 100),Z6102,(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,⟨(R u121 Z2949 121),Z7003,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4856,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1079,Z5513,Z1079,Z1079⟩,⟨(R u121 Z2128 121),(R Z6382 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3317,(R Z7246 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z493,Z5019,Z493,Z493⟩,⟨Z1232,(R Z5648 u117 117),Z1232,Z1232⟩,⟨Z2336,(R Z6566 u28 28),Z2336,Z2336⟩,⟨Z3610,Z7606,Z3610,Z3610⟩⟩,⟨⟨(R u80 Z691 80),Z5289,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1553,(R (R Z5843 u115 115) u117 117),Z1553,Z1553⟩,⟨Z2620,Z6773,Z2620,Z2620⟩,(R Z4313 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4773,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z905 84),(R (R Z5427 u91 91) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R (R Z1920 u69 69) u97 97) u103 103) u117 117),Z6154,(R (R (R (R Z1920 u69 69) u97 97) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u97 97) u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7052,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4886,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1128 u94 94),(R Z5562 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2188,Z6428,Z2188,Z2188⟩,⟨Z3359,Z7319,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z573 80),(R Z5193 u91 91),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5736,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u126 Z2394 126),Z6660,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3727,Z7677,Z3727,Z3727⟩⟩,⟨⟨(R u71 Z746 71),(R Z5316 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1582,Z5954,Z1582,Z1582⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6844 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z4794 u115 115),Z247,Z247⟩,⟨(R u84 Z1002 84),(R (R Z5459 u91 91) u115 115),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1968,Z6212,Z1968,Z1968⟩,⟨Z3104,(R Z7131 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z450,Z4939,Z450,Z450⟩,⟨(R u71 Z1167 71),Z5600,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2261,(R Z6476 u104 104),Z2261,Z2261⟩,⟨Z3417,(R Z7356 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z615,(R (R Z5218 u91 91) u117 117),Z615,Z615⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5770 u117 117),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2459,(R Z6704 u116 116),Z2459,Z2459⟩,⟨Z3854,(R Z7740 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u80 Z801 80),Z5342,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u80 Z1642 80),Z5996,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u63 Z2840 63),(R Z6891 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4657 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),Z5379,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1749 100),Z6054,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2926 u116 116),Z6953,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R Z298 u69 69),Z4827,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1047,(R Z5492 u91 91),Z1047,Z1047⟩,⟨(R Z2055 u36 36),(R Z6288 u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z3231 63),Z7216,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z481,Z4981,Z481,Z481⟩,⟨(R u84 Z1213 84),(R Z5633 u115 115),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u100 Z2288 100),(R Z6528 u116 116),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3505,Z7572,Z3505,Z3505⟩⟩,⟨⟨Z652,Z5266,Z652,Z652⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5825,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2560,Z6750,Z2560,Z2560⟩,⟨(R Z4239 u117 117),(R (R Z7844 u104 104) u116 116),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4736 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z885 u20 20),(R Z5409 u115 115),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1871,Z6120,Z1871,Z1871⟩,⟨(R u121 Z2953 121),(R Z7025 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4863 u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5517 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2151,(R Z6394 u116 116),Z2151,Z2151⟩,⟨Z3321,(R Z7253 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z518 u43 43),(R Z5038 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u57 Z1244 57),Z5711,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2345,(R Z6584 u104 104),Z2345,Z2345⟩,⟨Z3635,(R Z7621 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z716 7),(R Z5294 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1558,(R Z5848 u117 117),Z1558,Z1558⟩,⟨(R (R Z2634 u35 35) u179 179),Z6800,(R (R Z2634 u35 35) u179 179),(R (R Z2634 u35 35) u179 179)⟩,(R Z4327 u91 91)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4778,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z910,(R Z5433 u91 91),Z910,Z910⟩,⟨Z1924,(R Z6164 u116 116),Z1924,Z1924⟩,⟨Z3018,Z7062,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),Z4891,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),(R Z5567 u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 (R u99 Z2223 99) 107),Z6436,(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨Z3376,Z7326,Z3376,Z3376⟩⟩,⟨⟨(R u80 Z578 80),Z5200,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1322,(R Z5744 u115 115),Z1322,Z1322⟩,⟨Z2405,Z6672,Z2405,Z2405⟩,⟨Z3752,(R Z7691 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R u80 Z785 80),(R Z5321 u91 91),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R Z1603 u127 127),Z5964,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2813 126),Z6870,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4415⟩⟩,⟨⟨⟨Z267,(R Z4799 u91 91),Z267,Z267⟩,⟨(R u84 Z1010 84),(R Z5466 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1973 u104 104),Z6224,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z3121 u116 116),Z7141,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z457,(R Z4948 u117 117),Z457,Z457⟩,⟨(R u71 Z1174 71),(R Z5604 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2268 u36 36),(R Z6488 u116 116),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3424,Z7385,Z3424,Z3424⟩⟩,⟨⟨Z624,Z5227,Z624,Z624⟩,⟨Z1433,(R Z5775 u117 117),Z1433,Z1433⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z6713,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z4041,(R (R Z7754 u28 28) u104 104),Z4041,Z4041⟩⟩,⟨⟨(R u80 Z805 80),(R Z5347 u115 115),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1654 u94 94),(R Z6010 u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R (R Z2874 u103 103) u115 115) u117 117),(R Z6896 u104 104),(R (R (R Z2874 u103 103) u115 115) u117 117),(R (R (R Z2874 u103 103) u115 115) u117 117)⟩,(R Z4571 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4675 u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R Z5393 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1753 100),(R Z6064 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2930 u104 104) u116 116),Z6976,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4832,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1060,(R Z5497 u91 91),Z1060,Z1060⟩,⟨(R u57 Z2100 57),Z6354,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7225 u116 116),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z485,(R Z4986 u115 115),Z485,Z485⟩,⟨(R u84 Z1220 84),(R Z5638 u115 115),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2310,(R Z6536 u28 28),Z2310,Z2310⟩,⟨Z3521,(R Z7589 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5272 u115 115),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1487,(R Z5830 u115 115),Z1487,Z1487⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6758,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4255 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4746 u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),Z5415,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1879,(R Z6130 u28 28),Z1879,Z1879⟩,⟨(R u121 Z2957 121),Z7039,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4876,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1105,Z5540,Z1105,Z1105⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6404,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3326,(R Z7278 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u107 Z532 107),Z5044,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u57 Z1254 57),Z5715,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2380 126),(R Z6594 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3663,(R Z7646 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z723 7),Z5301,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1563 63),(R Z5855 u115 115),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2677,(R Z6813 u104 104),Z2677,Z2677⟩,(R (R Z4351 u91 91) u115 115)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4782,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z940 u20 20),(R (R Z5438 u91 91) u115 115),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,Z6180,Z1937,Z1937⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7097 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4898 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1145 7),(R Z5573 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6448,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3384,Z7335,Z3384,Z3384⟩⟩,⟨⟨Z588,Z5206,Z588,Z588⟩,⟨Z1338,Z5761,Z1338,Z1338⟩,⟨(R u63 Z2417 63),(R (R Z6682 u104 104) u116 116),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3773,(R Z7721 u116 116),Z3773,Z3773⟩⟩,⟨⟨(R u80 Z791 80),(R Z5325 u91 91),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),Z5978,(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160)⟩,⟨(R Z2821 u117 117),(R (R Z6876 u104 104) u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨Z272,(R Z4805 u91 91),Z272,Z272⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5470 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1981 7),Z6240,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3195 126),Z7159,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z462,(R Z4956 u91 91),Z462,Z462⟩,⟨Z1184,Z5610,Z1184,Z1184⟩,⟨(R u107 Z2272 107),Z6498,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3430,(R Z7491 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z631,Z5237,Z631,Z631⟩,⟨(R u84 Z1437 84),(R Z5780 u115 115),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u80 Z2499 80),Z6725,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z4071,(R Z7758 u28 28),Z4071,Z4071⟩⟩,⟨⟨(R u80 Z809 80),Z5363,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u1 Z1678 1),Z6020,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2878,Z6900,Z2878,Z2878⟩,Z4581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4635 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z819 1),Z5370,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1720,Z6030,Z1720,Z1720⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z6916,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z291,(R Z4810 u91 91),Z291,Z291⟩,⟨Z1025,(R (R Z5484 u91 91) u117 117),Z1025,Z1025⟩,⟨(R u7 Z1997 7),(R Z6256 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3202 126),Z7176,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z472,(R Z4963 u91 91),Z472,Z472⟩,⟨(R Z1203 u20 20),Z5615,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2278 107),(R Z6514 u104 104),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3447,(R Z7525 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z641,Z5244,Z641,Z641⟩,⟨Z1447,Z5817,Z1447,Z1447⟩,⟨(R u57 Z2518 57),Z6736,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4103 u115 115),(R Z7782 u104 104),(R Z4103 u115 115),(R Z4103 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4699 u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z859,(R Z5399 u117 117),Z859,Z859⟩,⟨Z1758,Z6092,Z1758,Z1758⟩,⟨(R u57 Z2946 57),(R Z6995 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4852,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z5504 u91 91) u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u121 Z2119 121),(R Z6364 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3305 126),Z7237,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z490,(R Z5016 u115 115),Z490,Z490⟩,⟨(R u84 Z1226 84),(R Z5644 u115 115),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6554 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3547,(R (R Z7595 u28 28) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z683,Z5286,Z683,Z683⟩,⟨(R Z1497 u94 94),(R Z5839 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2610 u116 116),Z6767,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4769 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z902 84),(R Z5424 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1895,Z6146,Z1895,Z1895⟩,⟨(R u121 Z2962 121),Z7047,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4883,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1124 u94 94),Z5548,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2185,Z6414,Z2185,Z2185⟩,⟨Z3353,Z7307,Z3353,Z3353⟩⟩,⟨⟨Z555,(R Z5051 u117 117),Z555,Z555⟩,⟨(R u121 Z1280 121),(R Z5733 u115 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2390 126),Z6614,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3696,Z7674,Z3696,Z3696⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5310,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u63 Z1572 63),(R (R Z5864 u115 115) u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2738,Z6838,Z2738,Z2738⟩,Z4399⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4791,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),(R Z5456 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1957,(R Z6194 u28 28),Z1957,Z1957⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7120,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z436,(R Z4933 u117 117),Z436,Z436⟩,⟨(R u71 Z1161 71),(R Z5581 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2254,Z6470,Z2254,Z2254⟩,⟨Z3412,Z7347,Z3412,Z3412⟩⟩,⟨⟨Z599,(R Z5215 u91 91),Z599,Z599⟩,⟨Z1358,Z5766,Z1358,Z1358⟩,⟨(R u107 Z2440 107),Z6698,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3823,Z7729,Z3823,Z3823⟩⟩,⟨⟨(R u80 Z798 80),Z5337,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1637,(R Z5990 u28 28),Z1637,Z1637⟩,⟨(R u63 Z2830 63),Z6888,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4649,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z827 1),Z5376,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1735 u36 36),Z6046,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2908,Z6923,Z2908,Z2908⟩⟩,⟨⟨(R Z295 u69 69),(R Z4822 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1038,(R (R Z5489 u91 91) u115 115),Z1038,Z1038⟩,⟨(R Z2052 u36 36),(R Z6276 u104 104),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7202,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z478,(R Z4975 u117 117),Z478,Z478⟩,⟨(R u84 Z1209 84),(R Z5628 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u100 Z2283 100),Z6522,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3500,(R Z7555 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R Z649 u69 69),Z5262,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1464,Z5821,Z1464,Z1464⟩,⟨Z2530,(R Z6743 u104 104),Z2530,Z2530⟩,⟨Z4199,(R Z7796 u116 116),Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4713 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z881,Z5405,Z881,Z881⟩,⟨(R u100 (R u99 Z1853 99) 100),Z6104,(R u100 (R u99 Z1853 99) 100),(R u100 (R u99 Z1853 99) 100)⟩,⟨(R u121 Z2950 121),(R Z7022 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4857,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z1082,Z5514,Z1082,Z1082⟩,⟨Z2136,Z6386,Z2136,Z2136⟩,⟨Z3318,Z7247,Z3318,Z3318⟩⟩,⟨⟨Z514,Z5034,Z514,Z514⟩,⟨Z1235,Z5650,Z1235,Z1235⟩,⟨Z2339,(R Z6568 u28 28),Z2339,Z2339⟩,⟨Z3613,(R Z7618 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u80 Z693 80),Z5290,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1554,(R Z5844 u115 115),Z1554,Z1554⟩,⟨Z2622,(R Z6774 u104 104),Z2622,Z2622⟩,(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4774,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z906 84),(R Z5428 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6158,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7056,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4887,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1129,Z5563,Z1129,Z1129⟩,⟨(R u107 (R u99 Z2217 99) 107),(R Z6430 u104 104),(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨Z3372,Z7320,Z3372,Z3372⟩⟩,⟨⟨Z574,Z5194,Z574,Z574⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5738 u115 115),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2401,Z6664,Z2401,Z2401⟩,⟨Z3729,(R (R Z7680 u104 104) u116 116),Z3729,Z3729⟩⟩,⟨⟨(R u71 Z748 71),(R Z5317 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1600 u91 91),Z5956,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6847 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4409⟩⟩,⟨⟨⟨Z259,(R Z4795 u117 117),Z259,Z259⟩,⟨(R u84 Z1004 84),(R Z5461 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1969,(R Z6216 u104 104),Z1969,Z1969⟩,⟨(R Z3118 u116 116),(R Z7133 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z452,Z4945,Z452,Z452⟩,⟨(R u71 Z1169 71),Z5601,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2263 u36 36) u43 43),Z6480,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,⟨Z3418,Z7364,Z3418,Z3418⟩⟩,⟨⟨Z620,(R Z5219 u91 91),Z620,Z620⟩,⟨(R (R Z1365 u28 28) u155 155),Z5771,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6708,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3866,(R Z7742 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u80 Z802 80),Z5344,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u80 Z1649 80),Z5998,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2848,Z6892,Z2848,Z2848⟩,Z4563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4659 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),Z5380,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1750 100),Z6056,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z6961 u28 28),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4828,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1049,(R (R Z5494 u91 91) u115 115),Z1049,Z1049⟩,⟨(R Z2056 u36 36),Z6292,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7217 u28 28),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z482,Z4983,Z482,Z482⟩,⟨(R u84 Z1215 84),(R Z5634 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2295,Z6530,Z2295,Z2295⟩,⟨Z3506,(R Z7578 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z657,Z5269,Z657,Z657⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5826,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2564,Z6752,Z2564,Z2564⟩,⟨Z4243,(R Z7845 u104 104),Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4738,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),(R Z5410 u115 115),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1873,Z6124,Z1873,Z1873⟩,⟨(R u121 Z2954 121),Z7026,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4864 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5518,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6396 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3322,Z7259,Z3322,Z3322⟩⟩,⟨⟨(R Z519 u43 43),Z5039,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u57 Z1245 57),(R Z5712 u115 115),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2346,Z6586,Z2346,Z2346⟩,⟨Z3637,Z7622,Z3637,Z3637⟩⟩,⟨⟨(R u7 Z719 7),Z5295,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1559,Z5850,Z1559,Z1559⟩,⟨Z2667,Z6807,Z2667,Z2667⟩,(R Z4345 u91 91)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4779 u115 115),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z915,(R Z5435 u91 91),Z915,Z915⟩,⟨Z1925,Z6166,Z1925,Z1925⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7087,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4892,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),(R Z5568 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 (R u99 Z2224 99) 107),Z6440,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨Z3378,(R Z7327 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z582,Z5201,Z582,Z582⟩,⟨Z1328,(R Z5745 u115 115),Z1328,Z1328⟩,⟨(R u63 Z2409 63),(R Z6674 u104 104),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3753,(R Z7696 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z5322 u91 91) u115 115),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5968,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u126 Z2815 126),Z6871,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4439⟩⟩,⟨⟨⟨Z268,(R Z4800 u91 91),Z268,Z268⟩,⟨(R u84 Z1013 84),(R Z5467 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1974 u104 104),(R Z6226 u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z3123 u116 116),Z7146,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z459,Z4949,Z459,Z459⟩,⟨(R u71 Z1175 71),Z5605,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2269 107),Z6492,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3425,(R Z7386 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z625,(R Z5231 u117 117),Z625,Z625⟩,⟨(R u84 Z1434 84),Z5776,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u80 Z2484 80),Z6714,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z4055,(R Z7755 u28 28),Z4055,Z4055⟩⟩,⟨⟨(R u80 Z806 80),(R Z5348 u117 117),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u1 Z1666 1),(R Z6012 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6897,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4679 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z5394,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1754 100),Z6068,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2939 57),Z6986,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4833 u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1070 u69 69),(R (R (R Z5499 u91 91) u115 115) u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u57 Z2102 57),Z6356,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3301 126),Z7226,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z486,Z4989,Z486,Z486⟩,⟨(R u84 Z1221 84),(R Z5639 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2313,(R Z6546 u28 28),Z2313,Z2313⟩,⟨Z3522,(R Z7591 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z5273 u117 117),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1490,(R Z5832 u117 117),Z1490,Z1490⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6759 u104 104),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4259⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4747 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z894 84),(R Z5418 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1885,(R Z6132 u28 28),Z1885,Z1885⟩,⟨(R u121 Z2958 121),Z7040,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4877,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1108,Z5544,Z1108,Z1108⟩,⟨Z2171,Z6406,Z2171,Z2171⟩,⟨Z3327,Z7279,Z3327,Z3327⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z5045,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R u121 Z1268 121),Z5726,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2382 126),(R Z6596 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3689,(R Z7651 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z725 7),(R Z5304 u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1565,(R Z5857 u117 117),Z1565,Z1565⟩,⟨(R (R Z2689 u20 20) u36 36),Z6818,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,(R (R Z4355 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4784 u91 91),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z942 u20 20),(R (R Z5439 u91 91) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6184,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7101,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4899 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1146 7),Z5575,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6450,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3385,Z7337,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z589 80),(R Z5209 u91 91),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R Z1339 u94 94),Z5762,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2423 u43 43),(R (R Z6684 u104 104) u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3795,Z7722,Z3795,Z3795⟩⟩,⟨⟨(R u80 Z794 80),Z5327,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5980,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2825,(R Z6877 u104 104),Z2825,Z2825⟩,Z4459⟩⟩,⟨⟨⟨Z286,(R Z4806 u91 91),Z286,Z286⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5471 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1986 7),Z6244,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3197 126),Z7160,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z464,(R Z4958 u91 91),Z464,Z464⟩,⟨Z1196,Z5611,Z1196,Z1196⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6500,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨Z3441,Z7495,Z3441,Z3441⟩⟩,⟨⟨Z632,Z5239,Z632,Z632⟩,⟨(R u84 Z1438 84),(R Z5781 u115 115),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2501 u104 104),(R Z6726 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z4079,(R (R Z7762 u28 28) u104 104),Z4079,Z4079⟩⟩,⟨⟨(R u80 Z810 80),Z5365,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R (R Z1680 u35 35) u161 161),(R Z6022 u116 116),(R (R Z1680 u35 35) u161 161),(R (R Z1680 u35 35) u161 161)⟩,⟨Z2884,Z6904,Z2884,Z2884⟩,Z4583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4639,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z821 1),Z5371,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1729,Z6032,Z1729,Z1729⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6919,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z292,(R Z4811 u91 91),Z292,Z292⟩,⟨Z1027,(R Z5485 u91 91),Z1027,Z1027⟩,⟨Z2033,Z6260,Z2033,Z2033⟩,⟨(R u126 Z3204 126),Z7177,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z473,(R Z4964 u91 91),Z473,Z473⟩,⟨(R Z1205 u20 20),Z5625,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u100 Z2279 100),(R Z6516 u104 104),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3489,(R (R Z7529 u28 28) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z644,Z5245,Z644,Z644⟩,⟨Z1458,(R Z5818 u115 115),Z1458,Z1458⟩,⟨(R u57 Z2521 57),Z6737,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨(R Z4107 u117 117),Z7783,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4703 u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,Z5400,Z864,Z864⟩,⟨(R Z1763 u97 97),(R Z6094 u116 116),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u57 Z2947 57),(R (R Z6996 u28 28) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4853,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,(R Z5506 u91 91),Z1076,Z1076⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6368,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3306 126),Z7242,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z491,(R Z5017 u117 117),Z491,Z491⟩,⟨(R u84 Z1227 84),(R Z5645 u115 115),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2323,(R Z6560 u28 28),Z2323,Z2323⟩,⟨Z3550,(R Z7596 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z687,(R Z5287 u115 115),Z687,Z687⟩,⟨(R Z1498 u94 94),Z5840,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2611,Z6768,Z2611,Z2611⟩,Z4303⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4770,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z903 84),(R Z5425 u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1897,Z6148,Z1897,Z1897⟩,⟨(R u121 Z2963 121),(R Z7048 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4884 u115 115),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1126 u94 94),Z5549,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2186,Z6416,Z2186,Z2186⟩,⟨Z3355,Z7314,Z3355,Z3355⟩⟩,⟨⟨Z561,(R Z5052 u117 117),Z561,Z561⟩,⟨Z1288,(R Z5734 u117 117),Z1288,Z1288⟩,⟨(R u126 Z2391 126),Z6626,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3706,Z7675,Z3706,Z3706⟩⟩,⟨⟨(R u71 Z742 71),(R Z5313 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1574,(R Z5866 u115 115),Z1574,Z1574⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6839 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4403 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4792,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),(R Z5457 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1959,(R Z6196 u28 28),Z1959,Z1959⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7122,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z440,Z4935,Z440,Z440⟩,⟨(R u71 Z1163 71),(R Z5582 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2255,Z6472,Z2255,Z2255⟩,⟨Z3413,(R Z7348 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z606,(R Z5216 u91 91),Z606,Z606⟩,⟨Z1359,Z5768,Z1359,Z1359⟩,⟨(R (R Z2451 u103 103) u127 127),Z6700,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3824,(R Z7735 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u80 Z799 80),Z5338,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u80 Z1638 80),(R Z5992 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u63 Z2836 63),Z6889,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4651,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z828 1),(R Z5377 u115 115),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1736 u36 36),Z6048,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2913,Z6926,Z2913,Z2913⟩⟩,⟨⟨(R Z296 u69 69),Z4823,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1044,(R (R Z5490 u91 91) u117 117),Z1044,Z1044⟩,⟨(R Z2053 u36 36),Z6284,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z3228 63),Z7209,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z479,Z4976,Z479,Z479⟩,⟨Z1210,Z5630,Z1210,Z1210⟩,⟨(R u100 Z2285 100),Z6524,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3501,Z7556,Z3501,Z3501⟩⟩,⟨⟨(R Z650 u69 69),(R Z5263 u115 115),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5823 u115 115),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2542 121),Z6747,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4215,(R (R Z7835 u104 104) u116 116),Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4715 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z882,Z5406,Z882,Z882⟩,⟨(R u100 Z1859 100),Z6114,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2951 121),Z7023,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,Z4860,Z334,Z334⟩,⟨Z1088,Z5515,Z1088,Z1088⟩,⟨Z2140,Z6390,Z2140,Z2140⟩,⟨Z3319,(R Z7248 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z515 u43 43),Z5036,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u57 Z1239 57),Z5709,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2342,Z6578,Z2342,Z2342⟩,⟨Z3632,Z7619,Z3632,Z3632⟩⟩,⟨⟨(R Z703 u94 94),Z5292,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1556,(R Z5845 u115 115),Z1556,Z1556⟩,⟨Z2626,Z6775,Z2626,Z2626⟩,(R Z4319 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4776,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z908,(R Z5429 u91 91),Z908,Z908⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6160,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7057,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4889 u115 115),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1132 7),Z5564,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 (R u99 Z2220 99) 107),(R Z6432 u104 104),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨Z3373,Z7321,Z3373,Z3373⟩⟩,⟨⟨Z575,Z5197,Z575,Z575⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5740,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2403,(R Z6666 u116 116),Z2403,Z2403⟩,⟨Z3732,(R Z7687 u116 116),Z3732,Z3732⟩⟩,⟨⟨(R u71 Z749 71),(R Z5319 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1601 u91 91) u127 127),Z5958,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u126 Z2809 126),Z6850,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4411⟩⟩,⟨⟨⟨Z263,Z4796,Z263,Z263⟩,⟨(R u84 Z1007 84),(R Z5462 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1971 u104 104),Z6218,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z3119 u116 116),(R Z7134 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z453,Z4946,Z453,Z453⟩,⟨(R u71 Z1171 71),Z5602,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2264 u36 36) u43 43),Z6484,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3420,(R Z7383 u104 104),Z3420,Z3420⟩⟩,⟨⟨Z621,(R Z5220 u91 91),Z621,Z621⟩,⟨(R u84 Z1431 84),Z5772,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R Z6710 u116 116),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3868,(R (R Z7743 u28 28) u104 104),Z3868,Z3868⟩⟩,⟨⟨(R u80 Z803 80),Z5345,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u80 Z1651 80),Z6006,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R (R (R Z2872 u103 103) u115 115) u117 117) u127 127),Z6893,(R (R (R (R Z2872 u103 103) u115 115) u117 117) u127 127),(R (R (R (R Z2872 u103 103) u115 115) u117 117) u127 127)⟩,Z4565⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4663,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z5390,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1751 100),Z6058,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2928 u104 104),Z6965,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z303 7),Z4830,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1051,(R (R Z5495 u91 91) u117 117),Z1051,Z1051⟩,⟨Z2083,Z6350,Z2083,Z2083⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7221,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z483,Z4984,Z483,Z483⟩,⟨Z1217,Z5635,Z1217,Z1217⟩,⟨Z2306,Z6532,Z2306,Z2306⟩,⟨Z3517,Z7582,Z3517,Z3517⟩⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z5270,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1484,(R (R Z5828 u115 115) u117 117),Z1484,Z1484⟩,⟨Z2576,Z6753,Z2576,Z2576⟩,⟨Z4245,(R Z7851 u116 116),Z4245,Z4245⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4741,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z888 u20 20),(R Z5412 u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1876,Z6126,Z1876,Z1876⟩,⟨(R u121 Z2955 121),(R (R Z7029 u104 104) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4865,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5519,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6398,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3323,Z7266,Z3323,Z3323⟩⟩,⟨⟨(R u107 Z523 107),Z5040,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u57 Z1248 57),(R Z5713 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2347,Z6588,Z2347,Z2347⟩,⟨Z3641,Z7637,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z720 7),Z5296,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1560 63),(R (R Z5853 u115 115) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2668,(R Z6808 u28 28),Z2668,Z2668⟩,(R Z4347 u91 91)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4780 u117 117),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z917,(R Z5436 u91 91),Z917,Z917⟩,⟨Z1928,Z6168,Z1928,Z1928⟩,⟨(R u57 Z3020 57),Z7089,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4895 u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),Z5569,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z6442 u116 116),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3380,Z7331,Z3380,Z3380⟩⟩,⟨⟨(R u80 Z583 80),Z5202,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R Z1336 u94 94),(R Z5748 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u63 Z2411 63),(R Z6676 u104 104),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3756,Z7699,Z3756,Z3756⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z5323 u91 91) u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5974,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u126 Z2816 126),(R Z6872 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4443⟩⟩,⟨⟨⟨Z269,(R Z4802 u91 91),Z269,Z269⟩,⟨(R u84 Z1017 84),(R (R Z5468 u91 91) u115 115),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1975,(R Z6228 u116 116),Z1975,Z1975⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7147 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z460,Z4950,Z460,Z460⟩,⟨Z1177,Z5606,Z1177,Z1177⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z6494 u28 28),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨Z3427,Z7387,Z3427,Z3427⟩⟩,⟨⟨Z628,Z5233,Z628,Z628⟩,⟨(R u84 Z1435 84),Z5777,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u80 Z2487 80),Z6715,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z4059,(R Z7756 u28 28),Z4059,Z4059⟩⟩,⟨⟨(R u80 Z807 80),Z5349,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u1 Z1668 1),Z6014,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2876 u103 103) u115 115) u127 127),Z6898,(R (R (R Z2876 u103 103) u115 115) u127 127),(R (R (R Z2876 u103 103) u115 115) u127 127)⟩,Z4577⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4683,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u65 Z853 65),Z5395,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,Z6080,Z1755,Z1755⟩,⟨(R u57 Z2940 57),(R Z6987 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4834 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5500 u91 91) u115 115),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R Z2105 u43 43),Z6358,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 Z3302 126),Z7227,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z487,Z5005,Z487,Z487⟩,⟨Z1223,Z5640,Z1223,Z1223⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6548 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3524,(R (R Z7592 u28 28) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u80 Z679 80),Z5274,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1494 u94 94),(R Z5833 u117 117),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2596,Z6763,Z2596,Z2596⟩,Z4263⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4748,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,(R Z5420 u91 91),Z897,Z897⟩,⟨Z1888,Z6134,Z1888,Z1888⟩,⟨(R u121 Z2959 121),Z7041,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4879 u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1114,Z5545,Z1114,Z1114⟩,⟨Z2175,Z6408,Z2175,Z2175⟩,⟨Z3328,Z7280,Z3328,Z3328⟩⟩,⟨⟨Z546,(R (R Z5047 u115 115) u117 117),Z546,Z546⟩,⟨(R u121 Z1270 121),(R Z5727 u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2384 126),Z6598,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3690,Z7654,Z3690,Z3690⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5305 u115 115),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u63 Z1566 63),(R Z5858 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6823,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,(R Z4357 u91 91)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4786,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z943,(R Z5440 u91 91),Z943,Z943⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6188,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3033 57),Z7110,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4901,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1148 7),(R (R Z5577 u115 115) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 (R u99 Z2235 99) 107),Z6452,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3386,(R Z7338 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u80 Z590 80),(R Z5211 u91 91),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R Z1340 u94 94),(R Z5763 u115 115),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u107 Z2428 107),(R Z6686 u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3799,(R Z7723 u104 104),Z3799,Z3799⟩⟩,⟨⟨(R u80 Z795 80),Z5333,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z5984,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2826,Z6884,Z2826,Z2826⟩,Z4531⟩⟩,⟨⟨⟨Z288,(R Z4807 u91 91),Z288,Z288⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5481 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1987 7),Z6248,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3198 126),(R Z7161 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z467,(R Z4959 u91 91),Z467,Z467⟩,⟨Z1197,(R Z5612 u115 115),Z1197,Z1197⟩,⟨(R u107 Z2274 107),Z6502,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3443,Z7506,Z3443,Z3443⟩⟩,⟨⟨Z635,Z5240,Z635,Z635⟩,⟨Z1439,(R Z5783 u117 117),Z1439,Z1439⟩,⟨Z2507,Z6730,Z2507,Z2507⟩,⟨Z4083,(R (R Z7764 u28 28) u116 116),Z4083,Z4083⟩⟩,⟨⟨Z811,Z5366,Z811,Z811⟩,⟨Z1712,(R Z6024 u116 116),Z1712,Z1712⟩,⟨Z2885,Z6905,Z2885,Z2885⟩,Z4623⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36501 ok36501)
