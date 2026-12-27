import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s14564 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080990361923141718) (lf 57349) (lf 57349)) (lf 4362592315) (lf 3424567) (lf 8412580083304722071596)) (node (node (lf 1543675923) (lf 11140726822) (lf 1543675923) (lf 1543675923)) (lf 101553901350691461298454544) (lf 85770967646236) (lf 98963160776756)) (node (lf 123708011454609) (lf 62129454243941) (lf 1035911484024504344) (lf 7114162234)) (node (lf 3288719403) (lf 206716307161192) (lf 819740901202378780) (lf 1080973869248593992))) (node (node (node (lf 73735) (lf 131949449314394) (lf 73735) (lf 73735)) (lf 869299194305052832) (lf 3162443) (lf 1080958476085723180)) (node (node (lf 18143619768329) (lf 15972810856) (lf 18143619768329) (lf 18143619768329)) (lf 6376087579) (lf 900819990092513334) (lf 1080963973643714614)) (node (lf 11611185315) (lf 1630361895557480490) (lf 1008889885857775640) (lf 1080989262411497530)) (node (lf 11215908654132681342992) (lf 3195139) (lf 900805693421453340) (lf 1026930674257133640))) (node (node (node (lf 614411) (lf 82472499068936) (lf 614411) (lf 614411)) (lf 113263121064070) (lf 3441003) (lf 819754093328646196)) (node (lf 1286173) (lf 1827022) (lf 7114162187) (lf 100062672289846)) (node (lf 12282290339) (lf 132507192058031) (lf 83570937511960) (lf 105560230428736)) (node (lf 1482805) (lf 3162383) (lf 1008892084881113116) (lf 126450683035724))) (node (node (node (lf 113261375783046) (lf 87970996813846) (lf 113261375783046) (lf 113261375783046)) (lf 99740291179273090748661770) (lf 3187075) (lf 8412616116499787612212)) (node (lf 6375596055) (lf 7181492323) (lf 8486276976612030644248) (lf 105559156588602)) (node (lf 90068884478223274941366282) (lf 140753663541424) (lf 8264916049926136627228) (lf 1026926275271098432)) (node (lf 12752183446) (lf 3260709) (lf 8855473069064303984668) (lf 131948912394316)))) (node (node (node (node (lf 1106053) (lf 123152416637018) (lf 1106053) (lf 1106053)) (lf 4228341807) (lf 3440955) (lf 8265042159511796252716)) (node (node (lf 10182728842672787832836) (lf 130853024677926) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 52232641372183) (lf 94564040146951) (lf 8486511179185817124916)) (node (lf 1335331) (lf 62129454243913) (lf 8412580072309605793816) (lf 126450683002938)) (node (lf 3154468903) (lf 2105533) (lf 85767678803996) (lf 1035937872303833160))) (node (node (node (lf 1122439) (lf 1035951066711900256) (lf 1122439) (lf 1122439)) (lf 1153027620231053472) (lf 3342673) (lf 1035922479141011500)) (node (lf 48930482233365) (lf 745501) (lf 7114014731) (lf 900819986133090358)) (node (lf 125906229436579) (lf 1957999) (lf 1080947480969445400) (lf 900825484630753344)) (node (lf 132504104607919) (lf 3318163) (lf 900805694495195164) (lf 1080973869248757832))) (node (node (node (lf 95118293049477) (lf 9127526408) (lf 95118293049477) (lf 95118293049477)) (lf 48933703852103) (lf 3482023) (lf 98961147248692)) (node (lf 1946378261) (lf 6510338081) (lf 125351037190155) (lf 1080963973643943990)) (node (lf 15503646887) (lf 131407076245678) (lf 8486529178191163850776) (lf 1035933474257289280)) (node (lf 12617949348) (lf 3195157) (lf 1008892084881145884) (lf 1026943867054456908))) (node (node (node (lf 2214731785) (lf 10067181590) (lf 2214731785) (lf 2214731785)) (lf 5436448781) (lf 3383707) (lf 98962086920244)) (node (lf 53330676293661) (lf 195720049893474) (lf 8486313005409049673752) (lf 109956934729786)) (node (lf 1417261) (lf 203417570787378) (lf 7084360458003596869660) (lf 109957203198024)) (node (lf 1414164371814629402) (lf 3309863) (lf 810742496966901804) (lf 7114276950)))) (node (node (node (node (lf 1409359877) (lf 125351439925338) (lf 1409359877) (lf 1409359877)) (lf 12886466742) (lf 3375425) (lf 8855337969871575646252)) (node (node (lf 84023517546404981246148614) (lf 108864402407486) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 53332287348761) (lf 900818890580885556) (lf 8855473082258443518004)) (node (lf 11476967587) (lf 66527500738633) (lf 900803494129762328) (lf 7114276922)) (node (lf 16040468655) (lf 210014640652350) (lf 7379562406379015110684) (lf 8412724213885960978504))) (node (node (node (lf 79791760533807327459983364) (lf 8855473108646722584676) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1646725) (lf 3244383) (lf 94566053789740)) (node (lf 88520954929289) (lf 1567305452923486236) (lf 109960223096904) (lf 8412616117599299239990)) (node (lf 12148056197) (lf 62129856929839) (lf 1026904284635775000) (lf 900825485704495168)) (node (lf 12953460881) (lf 3547567) (lf 85767947386908) (lf 123151745466444))) (node (node (node (lf 94568470151309) (lf 91268860657676) (lf 94568470151309) (lf 94568470151309)) (lf 57730333810761) (lf 3252619) (lf 864790089602433076)) (node (lf 12617777309) (lf 53332287299617) (lf 125351439925259) (lf 8412724203990356328502)) (node (lf 96768164659336) (lf 62129454063665) (lf 1035911484293300248) (lf 1026926274868363328)) (node (lf 1499191) (lf 3227927) (lf 1080949679992815644) (lf 123153356161100))) (node (node (node (lf 5436088337) (lf 91270471270436) (lf 5436088337) (lf 5436088337)) (lf 5302214727) (lf 3506559) (lf 98963160662068)) (node (lf 106113677893785) (lf 15839568036) (lf 8412535036313332006936) (lf 1035937872303685690)) (node (lf 26941055082509) (lf 8121147447) (lf 8264952078723155656732) (lf 109958276939848)) (node (lf 12953559213) (lf 3178801) (lf 864785690750566444) (lf 1035951066443415638)))) (node (node (node (node (lf 1122437) (lf 1080990361923141722) (lf 1122437) (lf 1122437)) (lf 175926223028272) (lf 3547567) (lf 1008900880974053420)) (node (node (lf 1253401) (lf 13288276038) (lf 1253401) (lf 1253401)) (lf 53332287234073) (lf 1008905279020367883) (lf 1008906378532044854)) (node (lf 29140078338053) (lf 58830516477995) (lf 8855337958876459368472) (lf 1035951066443415610)) (node (lf 16040583343) (lf 17248821441) (lf 8412580074508629049372) (lf 1008916275747618888))) (node (node (node (lf 7379382255801213173892) (lf 1080989262948466788) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1630279) (lf 3424613) (lf 8486529189186280128556)) (node (lf 87971199107208) (lf 6510338135) (lf 1008916276754251848) (lf 100061330112566)) (node (lf 125905692565637) (lf 7449960551) (lf 1026904284635807768) (lf 105559156686912)) (node (lf 8855301943827497320592) (lf 3227913) (lf 85769021128732) (lf 131948912230476))) (node (node (node (lf 1695889) (lf 10066509844) (lf 1695889) (lf 1695889)) (lf 13490512009) (lf 3449251) (lf 900818886621462580)) (node (lf 6375612447) (lf 140752589668512) (lf 8855139800492854706200) (lf 8486529194683838267446)) (node (lf 11812520072) (lf 132507192107185) (lf 7379472334386467536924) (lf 8412724209487914467392)) (node (lf 11437512780695877238806) (lf 3277083) (lf 8855446047466539712540) (lf 125352379449420))) (node (node (node (lf 11879456909) (lf 96768163708966) (lf 11879456909) (lf 11879456909)) (lf 16040845519) (lf 900803497418096664) (lf 1026919677798563892)) (node (lf 123708011454621) (lf 15973802182) (lf 864774695634288664) (lf 6040420410)) (node (lf 97318390243469) (lf 7986798679) (lf 819740899189112860) (lf 1008916274136924232)) (node (lf 12684992669) (lf 3391797) (lf 1026915279751823404) (lf 1035953265466703958))))) (node (node (node (node (node (lf 155653) (lf 131948912394326) (lf 155653) (lf 155653)) (lf 35738356211743) (lf 3522871) (lf 900814488574951468)) (node (node (lf 1812111379) (lf 11140792358) (lf 1812111379) (lf 1812111379)) (lf 52232775721031) (lf 819749693805658123) (lf 1080962874132348980)) (node (lf 864779649611399312) (lf 66527500755045) (lf 7379562404179991855128) (lf 131948912148538)) (node (lf 3288719399) (lf 206716307161176) (lf 8855256896282189807644) (lf 109959216545864))) (node (node (node (lf 188423) (lf 8486529217773582450784) (lf 188423) (lf 188423)) (lf 1153027620231151792) (lf 3195211) (lf 94566053675052)) (node (node (lf 48930482233367) (lf 6980042826) (lf 48930482233367) (lf 48930482233367)) (lf 52232909840411) (lf 105557411708939) (lf 7379562420672666271798)) (node (lf 12148056227) (lf 16175177957) (lf 1026904284635693080) (lf 1080990361923141690)) (node (lf 11216124826914795126800) (lf 3219847) (lf 8265042150715703230492) (lf 1035937872572366920))) (node (node (node (lf 42334217805837) (lf 87970057289736) (lf 42334217805837) (lf 42334217805837)) (lf 126457260597382) (lf 3457387) (lf 8264961099116549947444)) (node (lf 18143888236565) (lf 1843297) (lf 9060679756) (lf 1080963973643862070)) (node (lf 15503515811) (lf 131957436235982) (lf 8412724187497681911832) (lf 105561169952832)) (node (lf 169328347856932) (lf 3211535) (lf 1026906483659030556) (lf 7114276940))) (node (node (node (lf 1140957193) (lf 91269531746326) (lf 1140957193) (lf 1140957193)) (lf 5436448843) (lf 3219847) (lf 8486403092794760036404)) (node (lf 6375858207) (lf 7181459523) (lf 7379508360984463310872) (lf 1026926274868150330)) (node (lf 95669055742114) (lf 140753663525040) (lf 8412490002516081475612) (lf 8855464081656258527296)) (node (lf 12282282134) (lf 3211559) (lf 1080949679992946716) (lf 8053932108)))) (node (node (node (node (lf 1335429) (lf 1080987063388209242) (lf 1335429) (lf 1335429)) (lf 4228341791) (lf 3473723) (lf 8412616112101741101100)) (node (node (lf 1237015) (lf 792726999885283370) (lf 1237015) (lf 1237015)) (lf 12618104422856315822150) (lf 94567060668460) (lf 8855446060660679245876)) (node (lf 2617548835) (lf 66527500755017) (lf 8486367048604578218008) (lf 131948912230458)) (node (lf 7449468971) (lf 1941693) (lf 85767947239452) (lf 109958277054536))) (node (node (node (lf 1237127) (lf 8855473106447699329120) (lf 1237127) (lf 1237127)) (lf 1153027620096835744) (lf 3359063) (lf 1008900880974168108)) (node (lf 48929945329673) (lf 794701) (lf 131948912001035) (lf 900819986804178998)) (node (lf 12148121765) (lf 62129856929895) (lf 83570937397272) (lf 8265042170506912530496)) (node (lf 12953460909) (lf 3449251) (lf 8855337961075482624028) (lf 109959216709704))) (node (node (node (lf 774704907479523460) (lf 9127657480) (lf 774704907479523460) (lf 774704907479523460)) (lf 57730333745223) (lf 3359091) (lf 1008905279020417076)) (node (lf 18143888187405) (lf 53332690018385) (lf 126450683035659) (lf 1008906378532306998)) (node (lf 127005875298467) (lf 1974385) (lf 1026904285038542872) (lf 105560230510656)) (node (lf 1540277) (lf 3227925) (lf 1026906483659063324) (lf 1035951066443415628))) (node (node (node (lf 3288473609) (lf 7305766419586253045782) (lf 3288473609) (lf 3288473609)) (lf 5436465227) (lf 3408255) (lf 1008905279020564532)) (node (lf 35736342700049) (lf 1603338648727339044) (lf 7379517368183718068248) (lf 109957203165242)) (node (lf 26941055131685) (lf 991351) (lf 7379508363183486566428) (lf 1008916274136842312)) (node (lf 1414164371814563866) (lf 3195179) (lf 7379517379178834346028) (lf 131948912263254)))) (node (node (node (node (lf 1409392645) (lf 1080989262411497562) (lf 1409392645) (lf 1409392645)) (lf 12886466734) (lf 3408193) (lf 900814491527741484)) (node (node (lf 10201784454) (lf 12751290430) (lf 10201784454) (lf 10201784454)) (lf 66526426882121) (lf 98961147199495) (lf 1080962874669400116)) (node (lf 11476983971) (lf 66528037642313) (lf 900803494398197784) (lf 131948912263226)) (node (lf 11745452199) (lf 210014640521278) (lf 864776895462899740) (lf 8486511190180933402696))) (node (node (node (lf 9740205138888510980100) (lf 1035953266674679908) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 15369576581) (lf 3514795) (lf 8412724198492798189612)) (node (lf 87971199107208) (lf 1826911) (lf 109956934729735) (lf 900819988146356278)) (node (lf 15369412773) (lf 7584211047) (lf 83569997955096) (lf 8855337980866691924032)) (node (lf 16174817457) (lf 3383707) (lf 1008892084881031196) (lf 125351037157452))) (node (node (node (lf 81605370723245044590002182) (lf 765688909446594572) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 57729796874249) (lf 3375481) (lf 864790090541957172)) (node (lf 12617752716) (lf 17181712606) (lf 7379400274593406222360) (lf 8486511180285328752694)) (node (lf 11812520100) (lf 1657386792662138960) (lf 8855473066865280729112) (lf 105560230543424)) (node (lf 34638307581975) (lf 3277079) (lf 85769960767516) (lf 1035953265466703948))) (node (node (node (lf 5436219409) (lf 765702103586127908) (lf 5436219409) (lf 5436219409)) (lf 7449862223) (lf 3539327) (lf 1080962874132234292)) (node (lf 123705863938201) (lf 61029942616135) (lf 8486322012608304431128) (lf 109958276907066)) (node (lf 1351106279510458380) (lf 974951) (lf 8412526031313100505116) (lf 1080973869248512072)) (node (lf 12953559197) (lf 3211569) (lf 900814488306401324) (lf 123152416637014)))) (node (node (node (node (lf 11074117765) (lf 126451891093594) (lf 11074117765) (lf 11074117765)) (lf 175926223028256) (lf 3211591) (lf 1026915279751970860)) (node (node (lf 18143619768341) (lf 13288407110) (lf 18143619768341) (lf 18143619768341)) (lf 66526963769369) (lf 1026919677798285323) (lf 1026920777309962294)) (node (lf 55528894341157) (lf 1630363545429098570) (lf 900803496411463704) (lf 123152416636986)) (node (lf 1450033) (lf 141303352131776) (lf 864776897476165660) (lf 8486529204579442917448))) (node (node (node (lf 106507) (lf 1080990362460094566) (lf 106507) (lf 106507)) (lf 56630687899719) (lf 3539301) (lf 1026915280154820652)) (node (lf 10738671752) (lf 6376087639) (lf 109960223457352) (lf 100061598548022)) (node (lf 125906229436549) (lf 7449960527) (lf 1035911484024766488) (lf 1008911876090331200)) (node (lf 3691421747) (lf 3326217) (lf 1080949679992700956) (lf 8053768268))) (node (node (node (lf 1433735) (lf 10737680404) (lf 1433735) (lf 1433735)) (lf 13490503816) (lf 3473785) (lf 900818887292551220)) (node (lf 2080595991) (lf 17181712544) (lf 7379472332187444281368) (lf 8855464076158700388406)) (node (lf 11812503688) (lf 141303419363505) (lf 774704902915325980) (lf 8486511185782886891584)) (node (lf 105015642742935) (lf 3178785) (lf 1008892086491807772) (lf 126450951569484))) (node (node (node (lf 10805715081) (lf 104464745218086) (lf 10805715081) (lf 10805715081)) (lf 62127843418185) (lf 1026904286984699928) (lf 1035926877187522612)) (node (lf 106113677861009) (lf 15973802150) (lf 900803493190123544) (lf 123151745384506)) (node (lf 8707709976289488486564) (lf 7986667575) (lf 819740900128636956) (lf 1026930672914841672)) (node (lf 864795044384964764) (lf 3424565) (lf 94565114003500) (lf 125351439925334))))) (node (node (node (node (node (lf 548869) (lf 1026943867054456922) (lf 548869) (lf 548869)) (lf 4362592311) (lf 3359035) (lf 900814489246040108)) (node (node (lf 1812127763) (lf 122056931524646) (lf 1812127763) (lf 1812127763)) (lf 52232775720983) (lf 94561892663307) (lf 98964100300852)) (node (lf 1008894837687255184) (lf 57731273498697) (lf 864774697110732824) (lf 8053686330)) (node (lf 4228259887) (lf 206716307046488) (lf 900805692213379100) (lf 1008916274136957000))) (node (node (node (lf 319495) (lf 1026943867457142880) (lf 319495) (lf 319495)) (lf 1153027620231151776) (lf 3178833) (lf 94564040491052)) (node (lf 48929945346057) (lf 794715) (lf 109955995090955) (lf 8412580088802280210486)) (node (lf 15369281699) (lf 16175177901) (lf 1035911484024651800) (lf 900825483691229248)) (node (lf 12953460911) (lf 3252619) (lf 8412616103305648078876) (lf 8855473093253559795784))) (node (node (node (lf 81000833945388945089052676) (lf 91268592222216) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 126457663250566) (lf 3285391) (lf 8855256909476329340980)) (node (lf 2214830107) (lf 6510338137) (lf 8053686283) (lf 100061598629942)) (node (lf 12282355879) (lf 131957436235950) (lf 1008889886529028120) (lf 1008911876090413120)) (node (lf 169328347856916) (lf 3244303) (lf 85769021210652) (lf 131948912263244))) (node (node (node (lf 2214731789) (lf 104463671476246) (lf 2214731789) (lf 2214731789)) (lf 44535388921869) (lf 3416479) (lf 8855337974269622157364)) (node (lf 1318945) (lf 1876069) (lf 810731500911099928) (lf 1035933474257109050)) (node (lf 11678351531) (lf 974947) (lf 774704904928591900) (lf 1080969471202246720)) (node (lf 104465886920854) (lf 3227943) (lf 7379508371979579588652) (lf 131949449314380)))) (node (node (node (node (lf 10872733828) (lf 123153356161114) (lf 10872733828) (lf 10872733828)) (lf 106115691372719) (lf 3522875) (lf 8486403088396713525292)) (node (node (lf 47832447000599) (lf 104465013653546) (lf 47832447000599) (lf 47832447000599)) (lf 12618104422856315822102) (lf 864790088797028363) (lf 8486529193584326639668)) (node (lf 2885984291) (lf 66528037642341) (lf 8855301930079440338968) (lf 123151745499194)) (node (lf 11879702699) (lf 17181802684) (lf 1026906483658801180) (lf 1080973869248626760))) (node (node (node (lf 1368199) (lf 1080987063388291168) (lf 1368199) (lf 1368199)) (lf 5033746499) (lf 3490135) (lf 94565114265644)) (node (lf 48930482233353) (lf 794653) (lf 900825487650652224) (lf 900819987072614454)) (node (lf 11611185285) (lf 7584211051) (lf 83568924213272) (lf 8412616123096857378880)) (node (lf 16174686381) (lf 3482023) (lf 900805695434719260) (lf 1080973869785677896))) (node (node (node (lf 85771571798148) (lf 9395404812) (lf 85771571798148) (lf 85771571798148)) (lf 48933166964745) (lf 3391859) (lf 1035926877187293236)) (node (lf 2214830101) (lf 53332690018337) (lf 7114276875) (lf 1026920777310224438)) (node (lf 127005875364007) (lf 62129856913489) (lf 8855464059666025971736) (lf 1080969471202082880)) (node (lf 1482916) (lf 3277077) (lf 1035913683048022044) (lf 123152416637004))) (node (node (node (lf 5435957257) (lf 11140382746) (lf 5435957257) (lf 5435957257)) (lf 5436465223) (lf 3441023) (lf 1026919677798481972)) (node (lf 53330676293657) (lf 195719848542244) (lf 819738700165857304) (lf 1008916274136809530)) (node (lf 26941055131661) (lf 8121147495) (lf 810733699934355484) (lf 1026930672914759752)) (node (lf 1414162721943142426) (lf 3260715) (lf 819749695282135084) (lf 8053801046)))) (node (node (node (node (lf 2483200005) (lf 125352379449434) (lf 2483200005) (lf 2483200005)) (lf 12819284142) (lf 3440961) (lf 94563771973676)) (node (node (lf 100065759912070) (lf 12751405118) (lf 100065759912070) (lf 100065759912070)) (lf 66526426882073) (lf 98961147199499) (lf 900819985864540214)) (node (lf 93469629776035) (lf 61030076801067) (lf 8265042148516679974936) (lf 8053801018)) (node (lf 12819226795) (lf 17248952545) (lf 864776896133988380) (lf 1008916274808094792))) (node (node (node (lf 10268844169) (lf 1080989262411546724) (lf 10268844169) (lf 10268844169)) (lf 1876101) (lf 3375461) (lf 8486511174787770613804)) (node (lf 87971199107208) (lf 53332690034775) (lf 109960223178824) (lf 8855337975369133785142)) (node (lf 15369281669) (lf 7584211023) (lf 1080947480969527320) (lf 900825486644019264)) (node (lf 16174686353) (lf 3178761) (lf 1026906483658948636) (lf 126450683002956))) (node (node (node (lf 1187975) (lf 792710507210866700) (lf 1187975) (lf 1187975)) (lf 57730333745161) (lf 3408249) (lf 8265006135112823734324)) (node (lf 103364831715468) (lf 15101313184) (lf 702645110525100056) (lf 1008906379203444790)) (node (lf 96768164659336) (lf 1657386792662138928) (lf 1080947481506611224) (lf 1080969471202115648)) (node (lf 11437512784544503578662) (lf 3490073) (lf 8412724189696705167388) (lf 125351439925324))) (node (node (node (lf 9731940489) (lf 792723701350400036) (lf 9731940489) (lf 9731940489)) (lf 14966972615) (lf 774702707851493400) (lf 98964100186164)) (node (lf 106113677893777) (lf 57731273252903) (lf 819738702179123224) (lf 1080973869248479290)) (node (lf 1351104630041640972) (lf 974935) (lf 8855247889082935050268) (lf 109959216463944)) (node (lf 12685058221) (lf 3244337) (lf 94563100737580) (lf 1080987063388209238)))) (node (node (node (node (lf 1155205) (lf 131948912394330) (lf 1155205) (lf 1155205)) (lf 1441187619047604256) (lf 3260743) (lf 1035922479140929580)) (node (node (lf 13745439023113) (lf 130855172161606) (lf 13745439023113) (lf 13745439023113)) (lf 66526426767385) (lf 98965107179572) (lf 1035927976698921014)) (node (lf 55528894275589) (lf 1630363545429098538) (lf 83568655695896) (lf 1080987063388209210)) (node (lf 35737416605713) (lf 3162371) (lf 900805692481929244) (lf 1026930673317609544))) (node (node (node (lf 221195) (lf 131949449314410) (lf 221195) (lf 221195)) (lf 98530627489893313900199942) (lf 3457383) (lf 8855464070661142249516)) (node (lf 50031738724379) (lf 105784551419033653416149022) (lf 125351037075467) (lf 1008906378532192310)) (node (lf 1368103) (lf 7449960495) (lf 83569997987864) (lf 1026926274868248640)) (node (lf 3959857203) (lf 3195149) (lf 85769960652828) (lf 123151745499212))) (node (node (node (lf 1695879) (lf 11140382740) (lf 1695879) (lf 1695879)) (lf 58829979623499) (lf 3506553) (lf 900818887560986676)) (node (lf 6375596059) (lf 6913040483) (lf 774702703892070424) (lf 8855473083357955145782)) (node (lf 1400875) (lf 140753663541484) (lf 774704903586414620) (lf 8855446067257749012544)) (node (lf 104465886920854) (lf 3211553) (lf 8486529180390187106332) (lf 1080990361923141708))) (node (node (node (lf 11879456905) (lf 108862791794726) (lf 11879456905) (lf 11879456905)) (lf 101553310987325458780586000) (lf 1080947482513244184) (lf 1008905279020679220)) (node (lf 123705863905425) (lf 15503769766) (lf 83567984459800) (lf 125351037075514)) (node (lf 8707709976289488437388) (lf 66528440295513) (lf 8264961085922410414108) (lf 1035937872303800392)) (node (lf 1564735) (lf 3522869) (lf 864785691555921964) (lf 1080989262411497558))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1035951066443415642) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 4228341815) (lf 3391803) (lf 900814489514475564)) (node (node (lf 29139004497941) (lf 11140923430) (lf 29139004497941) (lf 29139004497941)) (lf 48934106488855) (lf 94567060308012) (lf 8412724202890844700724)) (node (lf 1008911880453062800) (lf 66528037642343) (lf 8265006119719660945432) (lf 125351037157434)) (node (lf 7449485359) (lf 2105581) (lf 85767007715356) (lf 1026930672914874440))) (node (node (node (lf 581639) (lf 8855464099248444571744) (lf 581639) (lf 581639)) (lf 9445602264933595480224) (lf 3211601) (lf 1026915279752052780)) (node (lf 18143619751945) (lf 745549) (lf 125351036928011) (lf 8486367065097252634678)) (node (lf 125905692565667) (lf 15906676909) (lf 83569997873176) (lf 900825484362317888)) (node (lf 16174686383) (lf 3260675) (lf 8486403079600620503068) (lf 1035937873511891016))) (node (node (node (lf 81000834017446539126980612) (lf 108860778528776) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1646665) (lf 3457393) (lf 900818886352912436)) (node (lf 15944730714125) (lf 6510338129) (lf 123151745499143) (lf 100062672371766)) (node (lf 15503581351) (lf 131957436039342) (lf 8855446045267516456984) (lf 1026926274868330560)) (node (lf 169328347742228) (lf 3293455) (lf 1080949679992782876) (lf 8053801036))) (node (node (node (lf 5435957261) (lf 10067050518) (lf 5435957261) (lf 5435957261)) (lf 5167996941) (lf 3359103) (lf 900818889574252596)) (node (lf 35736342732825) (lf 57731139264549) (lf 810731501850624024) (lf 109956263641146)) (node (lf 11678343330) (lf 811059) (lf 6715425576528734748700) (lf 109956934762568)) (node (lf 1414164371814629418) (lf 3260711) (lf 810742496027377708) (lf 125351037190230)))) (node (node (node (node (lf 872488965) (lf 1035953265466703962) (lf 872488965) (lf 872488965)) (lf 105565935550638) (lf 3350935) (lf 900814490588217388)) (node (node (lf 84023517438318590189256710) (lf 93465468289066) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 66526963769431) (lf 900818886352863239) (lf 8855464075059188760628)) (node (lf 2886000675) (lf 62129454227529) (lf 900803493458673688) (lf 125351037190202)) (node (lf 12819243183) (lf 210014640652382) (lf 1080949679992553500) (lf 109959216578632))) (node (node (node (lf 1630343) (lf 1035953265735155812) (lf 1630343) (lf 1630343)) (lf 1876169) (lf 3178845) (lf 1080958476085837868)) (node (lf 10330573015638421438472) (lf 630813) (lf 1080969471201902603) (lf 8265042165009354391606)) (node (lf 15369347237) (lf 62129856929871) (lf 1008889885857857560) (lf 8486403099391829803072)) (node (lf 132504104607917) (lf 3514795) (lf 85767678951452) (lf 6040502348))) (node (node (node (lf 94567664820356) (lf 738667311682322444) (lf 94567664820356) (lf 94567664820356)) (lf 57729259986953) (lf 3424627) (lf 7379562419573154644020)) (node (lf 10738704524) (lf 6510288929) (lf 8053800971) (lf 100063611928630)) (node (lf 11879637129) (lf 62129856913457) (lf 1026904285978066968) (lf 1008911876090445888)) (node (lf 12617949348) (lf 3211543) (lf 85769021243420) (lf 1080987063388209228))) (node (node (node (lf 3288604689) (lf 91270202834976) (lf 3288604689) (lf 3288604689)) (lf 6376005711) (lf 3473791) (lf 1035926877187440692)) (node (lf 87046200935750735069642768) (lf 195720049893412) (lf 819738701105381400) (lf 1026930672914726970)) (node (lf 24741897609229) (lf 8121147479) (lf 810733700873879580) (lf 1035937872303718472)) (node (lf 12953559221) (lf 3391789) (lf 819749697295401004) (lf 1026943867054456918)))) (node (node (node (node (lf 9463472261) (lf 126450951569498) (lf 9463472261) (lf 9463472261)) (lf 1581121) (lf 3522881) (lf 94564040409132)) (node (node (lf 12215050374) (lf 122058542137406) (lf 12215050374) (lf 12215050374)) (lf 66526963769417) (lf 1008905279020367879) (lf 100060658876470)) (node (lf 1351717) (lf 61030076604459) (lf 8412616101106624823320) (lf 1026943867054456890)) (node (lf 16040452267) (lf 17248952513) (lf 8265006121918684200988) (lf 8855446071655795523656))) (node (node (node (lf 13490135177) (lf 125352379498596) (lf 13490135177) (lf 13490135177)) (lf 15302459524) (lf 3391845) (lf 8855446056262632734764)) (node (lf 10268885128) (lf 6510338139) (lf 109956934729739) (lf 900819989085880374)) (node (lf 125906229502117) (lf 7584210991) (lf 83570937479192) (lf 105558888251456)) (node (lf 132504104607889) (lf 3211529) (lf 1035913683047907356) (lf 7114244172))) (node (node (node (lf 1433745) (lf 104463000387596) (lf 1433745) (lf 1433745)) (lf 12101532535098593321030) (lf 3424633) (lf 8486367063997741006900)) (node (lf 2214846487) (lf 140752589668512) (lf 8412417942723020161048) (lf 8855446061760190873654)) (node (lf 11141415048) (lf 1657386792259289136) (lf 7084324429206577840156) (lf 105561170067520)) (node (lf 11437512784544503578646) (lf 3195163) (lf 1008892085552283676) (lf 1080989262411497548))) (node (node (node (lf 10805715085) (lf 93469628776486) (lf 10805715085) (lf 10805715085)) (lf 16040714439) (lf 810731504870522904) (lf 1008905279020646452)) (node (lf 123705863938193) (lf 108203214782563847118798918) (lf 8855256894083166552088) (lf 109959216431162)) (node (lf 97318390292621) (lf 974903) (lf 7379517370382741323804) (lf 109957203279944)) (node (lf 12685058205) (lf 3375413) (lf 94564040261676) (lf 123153356161110)))) (node (node (node (node (lf 1351813) (lf 8053932122) (lf 1351813) (lf 1351813)) (lf 175926222913568) (lf 3457353) (lf 94565114150956)) (node (node (lf 48929945346069) (lf 852056) (lf 48929945346069) (lf 48929945346069)) (lf 6376087627) (lf 864791188308672523) (lf 100062672142390)) (node (lf 10773348923200854310916) (lf 1630363545428901930) (lf 83568924131352) (lf 1035953265466703930)) (node (lf 62126769446957) (lf 3187075) (lf 900805693153017884) (lf 8855464086054305038408))) (node (node (node (lf 352267) (lf 9126969352) (lf 352267) (lf 352267)) (lf 127007486189767) (lf 3391851) (lf 7379517383576880857140)) (node (lf 85232590831888008332066826) (lf 1835231) (lf 126450682920971) (lf 1026920777310109750)) (node (lf 10847144907794593103878) (lf 132507192058063) (lf 1080947480969560088) (lf 1035933474257207360)) (node (lf 3959873587) (lf 3244301) (lf 85767947468828) (lf 125351037190220))) (node (node (node (lf 1695919) (lf 720916) (lf 1695919) (lf 1695919)) (lf 99739700883462732043010058) (lf 3539321) (lf 8265042163909842763828)) (node (lf 4228112407) (lf 7181475939) (lf 774702704563159064) (lf 900825483422728250)) (node (lf 58827831877675) (lf 132507124990128) (lf 774704903854850076) (lf 8486529200181396406336)) (node (lf 12752183462) (lf 3244321) (lf 8855464061865049227292) (lf 126451891093580))) (node (node (node (lf 11879587985) (lf 11140677670) (lf 11879587985) (lf 11879587985)) (lf 101553901283135817486237712) (lf 83571944390680) (lf 1026919677798596660)) (node (lf 123708011454617) (lf 130857387475110) (lf 83568923983896) (lf 126450682921018)) (node (lf 1433647) (lf 1693419988264484952) (lf 8412535038512355262492) (lf 109958277021768)) (node (lf 35738356244535) (lf 3359031) (lf 864785692495446060) (lf 126450951569494))))))
set_option maxRecDepth 524288 in
private def p14564 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe0a125c02f049e00bc01488471092092c42543e783120f9a44dc46708ad2266192838c90c30da4229425587f2071a127c24f04aa093444d424f9132093c44f418386d60e3a085c10b0305216e10088e8887f0fe40e143bf877e01121dcc43f0385068e1dc81a283cb07f40f240a79092028c42040a190b60284053885890b7216c04e886089e7081446f82190753105c239418383060ea200bc01700ea00e21b0c05900ae0d221afc35f070e0d82278c4f3060613c24a6c455086e0ba24a5c36d06fd000e1cc800292930b7c174494786d60dfa4a2c32b05c20c6a119c2330019132e102821a862f21dc43f8317111110ee265843a82b700dc0ad494384f60d4a4a0c1bb010e071249fc207116524f622a83f911f10bae16f82ea9277057c18e493986f6233a481c3ad06a5102e20f840a87630dc41d848cb919611b21d8c1d707060ec422f4047801e00c4481804691b70dc40df81ff11b524de1ea846c926b0d94145493386e60e42498c311061a1e92497c30706160c0c3cf446788ce114a496c8b507010bb616f82ec9257237418e492986aa0eb422d4927921622a21e5c26500890efe1e583be839707dc0e54925836e1052475c20711d5248e09581c892430cb41c8491f86460d8a265c3fd038512fe07282d6839f073c25f41eb840207aa0b9c03b007e05ca0e7c2a7099504de09b81ce923b0e541c6491b872a0b6a48cc1bb040a075a48bc1ef03950c7e196831e922b03e4112491387160e241ae4911872e06cc115490f88aa0e0a486c041007e0c7a485c193043507b607b806082e7067c0b94163837a07b2088c11102c511a6020803f08d123762198440917f10cc1c1446985be0c820cac1950429119603b806087a305ac08683d088c707dc0e444618106022222cc02b00c10b46168827c88a3066445f444b84ea0902224c1bd03cd001e04788c1000d110e0cc8346873f014c1cf443f86d20fda1e8c18107a20582212c42504f910f603b804e87970f2c044443987fe0fda217c2a7017d0ad606e82b4875300941d4442986e210fa1ebc0db11b9011e01d8046806706241eb4021804200ca018c0210061058601f8160817f00f405f42618082098211ec0270479023e011808e8123008c048425f8082097a022c03b00890f5622c83d488031164200442188b210e21f7c46507dd0f2e22883ca80a71184029439d88c20e7220cc4610841105e20c8416881b106420643fd88320ff220fc4490885103e224843c87db112420f436988d20da21d3c40f08510e8623183a086d3112c1b442b1885e0ac2003c3a7000d0e861d08006873b0e7400340958056025204bc02b012d00e60148038812700ac0494243805e090a120c02f04810f660f8817a848b00bc122422987da0f62110c22907120882484c333102d04fe012813e889b005c03a804e888b09dc0304423834e01821e6c44507990f062318422809b0074026407f80fe0182023c00f008d014e1e0805287530ea409f43f588ca11341b443b987720fd2483c191069124160c9821e92070ee41df418f831e084a480c2010431237607080df11d207a4238c46b080f119420343ed888a0fb207fc0ff05b5064e219841482cf044c0c9816688af0dac1c0440591ba1012219c45908ad10b6216843308e123fe04d81c491fb06f40e244118432104420248e391c6070a47dc37505720e4a47cc1bd038523de18188b691eb06fc10381e888cf11a423388e8887f06f40f4840508d2114c1c043e588a20f921dcc451077110d60e183eb91c60e021e8c3eb07a2068a1dec46307790fc61f881a287d30da41f4843487af00fc012810f07ae05841f1846307d50fce07c822a87cf00941eb43db803a013a1e2c3c500a50f5e087813e87a3118c1f943c388a20f4215ac02305690e9623183d6874704440b3439f87b603ba15ac08500a60f041e183c5073e0e8c1d283db07ae0f4407780bf056a023a1e9c3d3088a0f9a1eec3dd0793118c1e443e988d2112a16cc0f905b10f1e232843e87530fa402983a9078d06860d083f180a60fc423083c0888f015c10a43ad875a111a479c36b072223c6457837e91df04cc46248ed84ea0b02459c36b1165100e13a82d287630ec420148d591aa1012475c8df07670ecc23348e986d60e4a466c8cd0809239e0de88e587060714471c45507f311941fc43ab88ae0eac20a821887670ecc229838286f30de411d828a91c30dac1c144118766104246fc377072523761d984110435236e10d81d711b310441ffc46907fd0fee1fd821b0756105246bc46711ab11a41fb48d383760712468c03704b5233e04681d68ac718cc155861a889f0ab42b143d5889e0da21d7c3af07a92336234845291970eac20081d6885711a421541b788b20fea0d4c1b703520182464c08d0519231e0c98162918b07bc0e44005800a230e4618301061a1f7a461c7e506061f72002c7d90fae0c1c3e9400383e20e32000c005000600041368249050e08f4047841d118311141e9405d80ba003245fc27900c122f603d80b1020904ee03f81b8825304ec094800c917707e41c648b9832e059245bc38105d622d622a843788ca10da459c38111630e44457c453115b11a423348ab86de0a541c148a986e20e0a1abc19f06ad229e0df81ff03cd2296452828f05261caa452c727052e1d1212bc23b04ad) (q (ReplayFast.packedGroup 6 0x27642f8849013a219a02ec32300ba27be09982f092ab0e241b14843834e0d041af405d8646017409782f0843f052445b418d83e603e4488405d80ba0c8c4748323132212c410f405d80ba06340d98955043e0494248c1410229087e11a800c80bb26b44218135072a049408b81a70366066c16d80e500ba27bc10f841307f20034248824b130a12824f7c4ad03d9210e4d681170366210c0928135001927b60f980f901a925ee15982d692c30e5c1b14843892212b425d824b094225ec10289bb037625e416681c2843b064c10e470d81e6033a053c20112c223e2050c0a1014e210a37dc9ed0e1a0a9c37d49ed854a0aac37c49eb82d611224f4c38901a9279e10081e8831b06340b249e583fa22ca4f1c081011d0fee04981e283870fec0e1419983320d2248cc201043510e64c28439123123560af88d48a5f080434a45158a5e14524aac02d00b62552458c36b11610a261b5828893c3084c0ef437985760de212bc27b04ad277e10081e691ab23e410088d493bb24f422b49558056084c0ee418392aa060a4edc0f3123527664ec8605053a137a4ecc293052a136a1dcc3710771275e153877493ab180c15386068f171dc4153878a93a70c0c18686908d030aec4d046718d060a9c33945418ce20a9c340452b8a820a9c29547e3903e0a9c3f1483b854e2082349c0f305b50c3e349830f0ccd0c16182883a83cb0dd40f249d1857623224e7c08d10cd273608d83669397081410c49c9865a24a44a349c787520e424e2c059058126f6147829b0a6119b6155866c851b0a944de41e5885622b415d828d0726022c0f2442d885a0a32233c36b08cd262e0c28073034122fe1cb898a887723ec45f846c8773046c1dc42ed88760bb24e1c123026200323ecc2a70fb123de1b888f6938306d41af49bf8436064c45543b983760ee21eac2bb118d0dee0dd837b07a926f615586169377231c46b8984883f107c4dcc2df063911160178444936f0aac3b6423b86de08ea458c8b1070526d6196899a936710f44d8c01d01a526be196896886e70dcc3be4355833e0d52085c0d9021526b619182f0887b034421e80d2925724ac1c044b983760dc40ea423b85c20cac11d4479849611e2258c24b09620aac25c49ab851e196a4d4c2e106560c724d3c2ab0ce519ae4d3866a8cc70c4c3314345865a0d124d3c2ab054a19a2297c29b051e0a5c28845158a2a0a5414e87788a2b1454149852e934b045c08a49a385560a9435d43dd81120f7407749a1865a060a4cfc14905f5240e22d827b0626240a4cec2bb0305266e4948456932f0ccc1838352916f0bf417d827704810e3e15d838e886b045c21a462b8c560a9c30c46cb8d960a9c35e479d82360c341b3c36b06cd10fe21f830d06261e7221fc83506221ea21b3c457116e11541b3843e901320244c6c2ab054a1f0a404c809054e1f322ebc98d0bad26564cb899493330aac3b84997855a26324cac7cd055e175a4b8c28f052e1dfa406c2b712e11f4615582a50f7d19d634282a70ce919f633e82a7054a1f4233ec80d05561f1a335c66b054e19f23a7c6d1054a1b3239dc9950e760a9c3a74995854a0aac39c49938f920a9c40248b585261fba1bfc8b506fd264609282f08bb726442de82ab0bb5264615782ad0fa1042e037810a8bab08142ea82cf058a086c1d488de8bab0814454892708a60b2445688de8ae715cc15582ad0b69165e2c9873b055e165a2c9c2ab055a164a2b9c7c9055e17522b8c5730cd60abc2b8457385560ab42b643ab8cda0abc2b942ff87560e020a7c35f05fe053c12d492d925a25224c7c0f101a9263615285ce921f0ce41b9838e91ef06ec1fa890e847708ec18582930706116c20782f685bb0b741b688f692b70b8419c895a931706cc11149878652261a483c90706c5262608d897992f222a2471c1bb11c60e0a211c1b50845261e0cd835e930b06ec0e1498384e60fc24c0c19b02f525fe0d6836292fb04bc0bd497b849612e24bcc1bb11c525de05e85a484ab09541c14975861a0c443324973861a0c442d5497185721f9a3d5c30d061e1eaa45fc36b117d25be14b82930fe512ee12584ba895b092c256496d81d2249e1028926920b24141c1496b872a0b4a4b4c377040a0e424b3c14905fd0ece170836d0765235646a844892cb080422b88cd089122661b688991289258e183895d12ab2554236494b860e252a4b0c8d70721257e189837e92bb0dcc199838e8f4b0cb419c87a484ab095422a48f3867223ca233c4670705256e11d82f692b30f5422083208f471e8c3d4495781160a32237c32d11e5107e20f846f07212556219845692670ccc49949538616208a248c24b092125462d6830d0b55253e1b588b6929b237418f40b5806e02d2498c32d127d24be2388390832f065c1a348eb86ee23aa423c303108d0196012806491e30c0c49848e9872a0d8a022c0130089231e10288de82c700f401f8162913323741c14861861a0c1c38f4833861e0c241898832909701e40bc81b88f470ccc19687a28f4f0c04187830d0f4d1e6e3d0892f0f350d161b588f1071d044e08988c6868707e41ca889880bf0d0c02f8344908f0db416e894d07010ece430838085130ecc1c7413f87c604fa070c0e10512023a1d0c19f043d0116065804480cb00fc08783a0808b0194022424f86de) (ReplayFast.packedGroup 6 0xa402d81ab009611fc2458481093a021c016884c8087245c02d402d8086130a014c02d00520562107c397123d074e1cc81f307e502e6195835481430c9c45d409d83f205ea02dc05b005f00bc014825a805700ac014809c80b712b402d80a101ca12ec05b8479005600b40ee81fd049626fc25a40a1805600a405c80a108f1016e12584a100b6083c12584b5095a08140e94837850e220a0e9c02b03a62194143889483a700bc016802b03a621aa256c029095903ee07d822a816f00a401580b68f570aac373443f887e20dc3d5883c91d3164405e872887970c9447440c78026031c1e545f586da17d249cc2ab055e27ea49ac29d052614d246ec72110b61d8a46cc8d90b760ab43e748af915222bc4b447f7929623744d445378eda0abc2d242918a2a1e64148851a870f0e1c34942998a2a14dc3c182990fed24ae08b88f88ba70a9c2e9485390a6086a494c2a90cfd10160ff840511ad24461568910922b0aa43c249138402064a488c2a5055616c2478c2b311e1241e2038401011e0752478c0e507b1064e10d819308ad12b6017825b095904b6090812d0019238e072897a91b30aac15785d891af07fc0f4430f92ea0c3a463c0e91231215642a88e08187030c48c484f840227da1e9c9730bbd023e0f481e7011e0f4c1f3428b85760a2a0d7c0ed109d068e0d781a2918b0dd44e847778eee0ae43c2407780ee0132047c0db011d213e48c8193109d2246194899e91170c9445d487383fe21ca0f0c95703c121d60a5811490e706fc49c43a986ea080448083a90725217e49483808c37186c22f4859852a273a42ac1931231179e19381f1035625f21b1c5e706c50196087806490a723640ea438d81f60e322e4c1fd0b9121060df83f485930804470846708be0b24420484f85362382420c417123120e608d8833927a2382289c20111f511160d48397044d0e360d8822a833309e40cc435b8a260a9c287435986b60d641c6440b80ae040a028c07700a1006e00d80d2863b0c7420581e6860b1114419830506220c2c4184305906620e41728833060920fe18688b28f5b261446b89688f4f0e5c3cdc325035e0d8a2e4c15d03cd07d60fc80d0826f07d409b416f8b920abc3de40fd81fa0b52052c16f10aa213c0b58852813b0274052885901562102052c0a5013e20fa375c39903e62452353c1bb10cd08a603783f082c3137447a8161045202fa046c207037e023414a83b08d4b057c26e405384de038c029422783e6089a0b7c6a5111605bc43a46a582e205b443944458f3623c43d387ac815b0644222406980d202b4018469d80e60d44140469b85521efa22cc4590d4a081c3714459840a080434d43e188b20814100869c879b14e4153852280c70f341f0404780c6011a297c2050a5d188632f88fd0dd90dce1ba8372839b270c0e645778d520abc2bb45938b261caa30dc417120118660a481588c2b22a446688a687b30f64463437b87120e2c4bf412b8256118a18dc25d06f6110418d437f86fe25221f5c201138e2462048c08101210fa61b883eb13090ba61f482e881bf037c4f1460386e2241a2fec3070a99069e07880ba828b069c0a281588bcf179c1ae45f585c20cac183892a8bdb07fc453821902ba2602005c00b046d0bc6097832705e1179e13c885e885b0dd4216839287bb0a9c2d740d78102035c1ee455f86d624b226ec207037e079a22cc6e5040e1a9a20fc15f0dce09743754411914e07fc20843d98752132a110c2a70abd023e042808e83d306fc0f441db83b60882032c18900c90b6e2bd82a70af10b461cc82da83a721f40e9889083b3168c15b85a0827f09241684023804600940ec406580ca04fa0d1c32507b1048e31181230c420c34501861a8263077c0f18159041a06c422c4123883e188c30a836f0246179c098860306220c2c30d861d135a045c471821f0bd901ae072891a804301ac0d1802084730c8c4b041318c4608e430e8303026108e626e85ed0c2e048c2f38623083e185447082bb11ee114c144842b06520be411c893489bb052430b841f0c2a188c0f28453049d121e07881f31221107e30a8623051e186414a84dd0526180c243841f0c420c34098441f806e0e5448d82d304b603f413a8061108609120e4c33f05f504c6117861a8247188c50288c5140e186c18683110c42180c0e481230262107a21dc28f0875107e243800c839307242fe81ef036622fc0a98147042907262f683710462121c30d820503920ca44b4861f08da107c200815d0bea045400645f5827a27cc2fa41c992260722503c133135a1884501c3131405231631188c5140b281430e48c5890e05240ef8a090c360c3431089c3118a281a504c13303920e2c1784a0782a6069c1094a0586060c2c30d8a03845e180a4f7c32313dd24de49b839294030ccc183893e93e322cc4cd81fd13e1262e13780e3131527fe13d899693fb05240a94961836625824fdc5b3054e17224fcc30708ad27960de82ec8233046447c41a180e609bc0d048df865a2794113819b133510e61bb843891970ddc46588de847b09c4116823c93ef06f40f449f5858e0d4a1b4c1bd06d127ce0df81ff03a927c60cd8222924707bc48842d987320b6207fc39901fd0ad601e82b4921707d4491490792160e02472c1bd10cf021c472485f832201fa424c90706b9))) (q (q (ReplayFast.packedGroup 6 0x3b607681af855600120c7c2ab0f650606155873c81db063c4de819303fa03b40c041938292024c0ee418f8292077c18981fd038a00dc0c7861881db06bc076819283b30a9440741c391c2117c20b88b1069e08620d7c8b111c20d3c10e4193887614c20c4c3291161060621d874682c324843b0410585f60bf411f834681df1e44189882681d30ae4147828881bb0acc16a40c58ee20abc2d440b7837610d204dc9990f29012e01784bb005e119404d802f08ca00bc25d80b7005e199c02583950e6a1bdc35b81bf0f42081c06286930a36222c21180dc818b00bc35b86f7040e084444a40b7805e072c25d4055888e0412017c02f00a9023e32f84fa80ab012c02a808f016e16942c28591037e081c1b8839705a60acc44d839311960c0c235846d080e10040ea88f509ba0f5c04283e707c60e94217859c817b07bc45f40b780aa15da047c055009614bc2bb80b7017a184c2c980c501de023c0748914811f06fc1b8821b03260f6446d81c310a6104c1818285035e023a077c1bf06e2168c15a81af08760b3444d839311960c0c235890708d903162d2879101d2058205ec8e108ce060422a845f080e105c0f481d9017a1ca44638784816f15dc29780b709c612d41ca82c306e214dc07781c301ca0b5c1598393018a11aa077c1bf05860dc415a80e505ae0acc44d839309e6232c181846b08da01bc1eb80a3080e100407784dd03aa06241ef42b587b2236c142859e82c31db420240b7872a238423384550566101c0b081e9016e23a20b0c1610dbd031620380c503d1070e0df83710436064c1ec83eb11b610144298413060609cc14283d7017a101c15e84dd086206261f283e6811f101c04741818dbe16144b686ec80ab0154064c1f308f5026e0c6804a80ab14bc02a81810386026c395843b0e4d026e0df8371038a026c0e584770192062444d40c98eee0adc15d8778813706fc06088a910aa03241d8845501ca026c0d783f90c420a860fb80d0838b1e4421d877a838701540c0804b0a5e0e5434981c30a06023439341c3872a070c05b81cb111612c40e284db0a22046c21c8285137507160df808d0c0a046c06e41c38a2e02343bd4181809614bc02a81810dda10ec37441818dbe0e5434984fb0cbe0e5423382b302c312fc493412d859e0f6206ec4390146070a064c1bf115223ac45788550762115422f8273080e105c26e89e71202060415040b7872a23ac471885480ab14bc02586b100aa1abc21d86aa80ab0e5434981cb068613aa025c04b0f1e275c025c04b00aa02dc4a8830d098502de025853680ab012c0e684e300aa15dc103845708aa101c0f48799040e115c22a840703d20fe40df80dd055203240e2865c80ab1ac433082070eda10a2025c0b7009604b4186802908f1012e05b805b00aa07340b0804b061a0c3c0df820706d61e043c682bb031324dc17389ba82c302dc02d83050c36058423a879082c312b4079869313d2043e00e810b916e050c00640b78182073405b810b025a062424580dd840e06fc1b88457127e226c22a8453066e101c45683ff09ba23d40eb81d501ba0214087816083131ad40c481fd0c7e1e742f581ab044e11fa0c4c8b3065a1aca096c1f301a203e4096410b8dde1bd434a86470f3a17cc3cb81ab03fa089c23e40b78182073429780b708ae115422983f9080e22b41ff810b066a0dc40df81e903ce075c0ea818901b60214087893f113609cc0b086650e66180c17f88ff054301bc15a4161913607a41b88921054219743ce8160866b1ad431f86a30f3a03940fa85ea8217115c22983ff115a14bc37a84a50d2a191c36f883f06e20d9c25c889b1266180c17f833502151e662d580bd0f19089e1cc80f9044d1e5e22b8453115a0dc449086f28f0f00cc25c461b80aa1e7c39688af11520d3c30d4775889a02ea3b6c9770f0d015602a86b08e4b03cc06846e7833e272a351c6b703261a8a297c52f0d4614bc10386de84bb057c16f825d12b1182615787668b4300bc2d046078c120a9430343b985be0ee232fc2950dd113ae31f85eb0d2a13ac08d893c8cb3130c2d544eb8d6e13ac45586aa8b431684153859c8c27161415686ec8b5b164415782ad0ed516462d182ab0b39138e2c282af0dcd130e157877289771dd415785ac896b164415787248207016408144b18cce138c14a865a895b1e8428b82950ef512863ba82a70f1d1276153878889171e34153877289030a543b3404380861db223fc6af05561aa223ec7ab0dd9007e00f846288f726c411b44798ee60aac3cb44779356197a23ac28f0ef511963ba82ab0f31114632f82ab0cb1108e2118666816f1bbc3d0879f0e5a02dc358444582ae054c00c807d0071007e00f823680b7016c37b44238236184a096c9b70f210026004812c86c700241b143f38012108a0e6c00903990a660048444852300244e14233801208ca03fc00900fd096e004846483db00240f6424b801211420d4c009035104a6004812880c30024030400d8012003205bc1ff06e20bfc301819f01ca07d4305405b8dde0c3437a40558d6a0c3435b404b8e660c3439a4043854e1e1a017c2af05521da2016c291053100ae481895e801300bc02d8009096200a607c82d0801300ac00480b7008600a402d81ab036611f423a847708f208bc3ce847a8013002405b804300aa) (ReplayFast.packedGroup 6 0xe5407d8035060609140e589db06d602bc169891b05660394127825d05120a5433d86290ffe046c46a870885130a244c3890484bb13a4270855102362354280424f93b60dac181850b0e92195c04386e4848b02ec07d803500420914081c91b02060fcc48d835f08160d22122c021006a02ec1888303033208962d382af0edd06661ca88d1080609120c0c75f06161cb20a2c30310521a2431a871902362792075c31112a502ee07d80210696066411280bb0eb206040e58687028a150c3f782951156115422f8407082e1c5c100883310aa2404458844901d60ce41e8414581f6066405d8225061605143c84181833215ca05dc181017606644de82c903c30aac37e40bb830208941b6830b033203ec01081e1051e1c1c3bd82bf101a080401b80bb112d078612e82b9049e10ec22981fd0856078212ec2c90e0d06060cc80fb030108960cc80350e3e066401a80fb0ebe208c100843b0ff10666181803503321f2c1538806833306641818035044a095614d82ab0a490896112803506060b2415586fe844b03ec01a830305561cfa106c75b051e1d220ccc0fb033205160108037028a08c40c989e0833300d418883030f261bc41888303006a03ec397820108761df207dc021072e00d407d825503660d7c0cc82d281f7245c01087a704aa07f407d8225065200d4106825d0fa21fbc14a88b084bb14e41528542841b0dac181820d11620a5414d87f0841b140427484e10a7614942a881bd04b903ee112802104aa083424380fb036209dc46842cd83e6263a12ac021042706cc1094225804206a60d9835e81f70e5c0d48061039203ea10cc9710f29084e1cb81c9044507b600e80d483d30cfc17c41dd91621bec100873a83930e2c4aa41b18ae60c442d641078a220c4429840af835a0f2a01ac021006a02ba082c1ed123500d60a483fb036618640a482cd006a08340e4806081fb170415787b0815f02bc01040cf852e0c4445a40af815e0b3205dc145042502be0a482fb0682084a045c1070175016e15388188043022c181830d0042016c10c85e080b70084045805b0396274a02dc08b061a0084181836b100202bc2a9829500b61c8a057c08b061a00841818305019e00dc05785e1055e230a057c0f30175016e02d824e810f22ac02dc45508a60fe40f44021844a0084067808b01fa04140e6830e8043016c045830d0362016c045836b00420a54043830d11ce0aa438940218042022c18680af00b50086010805b01160c3418881050985008602d808b061a00840d8c2a90fd50086045830d019e016c07e8021052a02ba08ec2bb10b50086045830d019e016c07e802105521d52010c05b01160c341b58311049e117422f83af082e02bc04380e7004102be154853e80430954482821b015e047408d8185004103f607e821e80b7033c045830d0622077416b805b0362245c2ba41b1839606c418742d78b8e06c43c0405b85ae0774067808b061a016c14a802909b1016e0ee808b061a033c1b5805b0b1e0af422a88e080b7022c18683110362074c02d81ab1072184216bc1dd01160c4408289510052033a0eec1dd04490af61fc81bd11f20b9c1fa41dd83ba033c045830d01fa0f4a0eec1dd019d07a647c82e706d1033e0458303061a033c0d7882a83270504006413b84f2064403040cf843e022c186813b057a033c0f487f50a8e0dbc0c989170e3a23943454193861a151c3ae88ab01ce117c20b8193043507a615680ce8277052401b861902ae07a40048105027602ea067c08b019e0c3415e899f0652064c45842bd857a1fd414a8546857b0a6c1478534838b269c34540e985561ee2067c14901160c3406785d901d2171a067c149006e055c004861903d20414425813b019d022e04581c50bbe0ade154881281170c1c04581c50bba0866157800481db172c15385b4811707140f180ed038a0adc0a48917011624a410c82950455086616681fd057a086438742bd86de06f415e42cd8292077a15ec8670455022e26b85cb052a022a15bc0ed06260714082853681db071407681e38b860aa43f340ed86260714076853681170aec0ef81e303fa022c21640ed838a03b40e1c59905521d42076c1c501da03f40e182950517135c115c2a90a71070e0e1819383fa064a07ec149006e18640ab800903d206e44e280fc844b05241fd41e983220bea0f2c8f9124a24020e2c1e5060a03b41b581e90ffa20c40768813057607142a6829511560a2422982f308560a2a0f4c3070ff200a4183875f038a152414a81e910c1079607681e50362087a0f2c1e50ffa08ac2a68225115508ae0f287fd01da07143cf8293049e08962298813115a0aec46e41e581da00a40f242198576119a0d8c1f301f20e64112820d036208aa0f2c0ed03ba0f340a482190e8e0a54455845303ca1d4210cc0ed03ba0f340a48219056b0a5410ec7e7054e1eca10cc8e103d2114c38381e50e1d07760e2821e836306c40ee806083d308040e141dd847e0b641258966838b03cc01b80ba81db03b44c941a7806e069a076c0ed031f0aac3eb40ed8ae6072c0d780ed031e26f40a482b9038a0a22076c0ed060e0c4c0ee828f0ff204143bd41dd83ba06ba082c0370c3206940a4810483bb0c4c336814903ba045c0ab803701d21dea0eec1dd10661c1a0eec14901d303a40e2c32905f5)) (q (ReplayFast.packedGroup 6 0x202439d81dd06d206f418a89de8177078405d80bd05e6175432540bd91c2114c1ff836b0376262401185fb090a08142f840bb8d320aac34b408d8042007c016848706d60e0c229842b08aa08bc33586fb057a1f443f7874f100a23142a1408b8a82046c4bc88f90d3d016e4218105067e08fc0a7405580ae016407a8215053100b602d802d003e02342cb802100c201542ea89fb0baa0abc29080e7124e0a543d8406183c6032202ac061036a0152030c29102b5015601b808a805b023400f802103de248c05e8061005a0152030c1b3072e00dc1c68159028e02ec030408d803e08bc010808d0ae2246c4b5802d01ca0acc07582af0ace0f642b440eb8c820f6432840c98af20aac2be408d811a032401082db01d6070c2b9891b11e225aa075c0eb123625ac07282b302020f642ab410182360ee44dd859a81d7175c1dc812305561582064c021005a15cc49c81230af20ee42dc408d855a0abc0918289011a246c4b5802d01ca0acc06483d90385032608d83b913761d02046c57307721f3202dc96b058223b40f4402d8366246c421835f0202023200fc02d003e016c1828129003e03ac016801f00b60c1409984630626007c185810a803f016c064805d003d032602d89ef019200b411283030a6d032602d89ef00b6007c08c405b8192016c08983070915044e016805b093a1dba075c02d0226196415783070edd03260fd80c900b700b4188830b00b60b240fd868c80b70c2c189802d01d6016a085c02d04861782075c02d0232042c057830b06220174075410b8232017408c818113b60c2c188802d00421b642a4829d02160c2c18889db0a920a74010813d0db106060fd8228829b0a9c155880681d70764075411983f600b4188830b049d044e2d383070b55042e1858311005a18e4417871f04e6060206bc15f0376229c0ff84110812101c0ce81b70802104c47e811903ae086c16780d6805b00b4178810a811b0cfc030402d804200b4046852f042222dc3c589d50226224c20f888c81df1aa415386ac805b00b4014814c805b02340a6847d0312026c1b880ef005a0e0c17a8606831305340468021005211fa094c12908c5053604685a082170234064c021005d02ee19f835e811b0c4418980bb011a032414982f10ff9032604682f1011a032405d83130622008436d814d0ec60adc2ef81f9021615343fe88a908a60ffc4398720829b008436d836b03560624485868f0d4e074c2ef410f821e16ec15385d0821f0abc15487c4821703cc08780d4811b032405d83130622023414987fd029a042c49a414d81760c4c046829304b9042e1c3814c811b00841888313017602340c782350215063e41a86db0c7a1c841398762831303fc2a6408d819200a405d8313011a0a7406480ff0a520abc26c408d819200a4046415381f20342046c15311de02ec18980c9004203fc0c7818905ae171c26c808d0b1d0b5e1b882af0d4e14a20c7c6c3055e160a0c4c673055e15d20a9c0bb06220be2064c0c905e202ec189815305260a5c3fa415381760c4c010836b05ae18dc36b882d0e3a057c1c188cd09b9041e15586c281df07cc067c0f101a1032605d83130622063c07740bb817602bc05d82f10176032418880cf004211640c481ad06bd03f60bd816702a503263d380bb819226b407e810702660c8c02e80ba858b15b4153856e85130084109c2af05521aea07ec0c904260a5c149805d01f9078e15681e2842703244d68133135a045c02e828883c70abc35e410781920e5c191802106ba0d0410a82128193078c11489db01920a4c14e8106819303241888021066a0dc41c1845f082e0b14457898713950b161b8838308aa101c16243358d7e0a9c3664229819208a2162c6010ec21a943714229819e08a2115c6010ec21d643a386e311f611c4352422980420c4416241e3862203b418881b1855e1a6a064c917019206c401480ce83630324149831103c504f60d983710706114c1ff822703fa12e409e8979022e055422689ec819303240d841e183c21c5a0d8c311045206c41d580ff01da0dc4353822a861f17e410388b084530c44010857f055e1afa102c205115e08a423342c58422116444a427382be1852114c33d1152117c20b88af04e6249c4e580d9045104b6162812c85f300840178313087e1b6c31e872111520bd646686a485e71954155865085af0aac152876906261f12164c2c9060e198a164c66506161a420efc2bb0f110086010822f03be0c4c183821f0ede0c4c183849c857f1ee415387ea84bb1ee415785c684870abc3ee41df804208bc12e81df00be008415f830b0f520ce411a8243113a0bd40c98888857f077c12e805b80b61f720efc25d133e052417e82770886077a09ac1ab03a5049609a812500190a262b888330df50916122884884bb07ec010424584f20b4a0fdc323029b08d44c8800c81f70aa415787c0817707ec48e40358682053417d4021851202ec0108035072a0b4c48d8363015e08c407b804f0716034a01ac021006a02ec057825d048a03ec256829d0616152207dc03501f6091414481cb03020afc18586610c160ae437742bf8c721a3438f82b991c2117c20b8455080e080441989eb12010a2612e80bb004203ec01a810284bb091405d80350042276c0cc824f061614da127c5dd055e1f4a122c0bb0042) (ReplayFast.packedGroup 6 0x18e04b813f0012028c04c82e501821bec1f48371070211541fc88d3002a06ec22983ff080e09cc0ff88d70c2a075c042810d023e018c0444097827e002405181ad036e066404b819c81fb115421b894881530abc07e409786e20e0422d83ad012e02a40178293125a1ff4313832d06a906661b88198836f06dc0d6813f005a0dc4004838108a622b43fe83d5102502a604b80a8838700b408741ad835a06760ce80bc836f0dc4004837e835b0dc40d641b583c209cc2b141ad8146276c0ccc0090702115421b808683030cb44a1413f830204fc0c08199045e002425a8293113d06660c0800906e224b40e141818e76042e05181018e4a039e1c48692815303cc0fc80d5009208da051c101014602a427a82950d8d02a605180a90216149a054c101052a028c1b880090e9602541c0845508be0fe420b80a901ce1712054c1cb0a82234c04f8868814702a405184ed054e13ba054c10101460a5435c82a70d89028e05480a3020208bc074c35b05261474153852c8153028c00481990799028e08080a3052a0a740c080e900120dc41c0845f082e11541fc81ad0c0a02a40d7c6090b3d02a60e5865b00ba234c3c080a9074106b6117818082671894154855c81d30604080829d052a08bc39340a3826604dc05180e9055e148c0cec3710313002449640e9814603a41b88009125a135a051c371001206241c0845f082e039c00481890202028c14a80e90b110626080829d01d2062411784b48313040414a8371001224b43a3413381d20404099818883330dc4496418986e200241c08455086e2524145822f03120abc0c7c51d0526143a0c4c4d50526134a099c101053a0a54074837100120e0422a83f9026608bc25889410b3d04ce0048371070211541fc892d026503a60e580e903120dc4004838108be105c22a840707f210dc0c784e7054e13920c7c1f9130a045c4a483cd064e17b427e82a709fd028e1b8838108a60ffc0df81ff03ae028c301418982020a741b8800901d20e0422983ff08aa0fe40c0822f0a5e180c05480a311a6075c0df86468303040414a800906e224b410e40e98202002407484f903020d0c498850c8303141c147850481d3040414d829d052a0dc400480e90e8a0d0c1c0837108a622b411787330a5e2482074c371001206041a18381125a114c45680e90ec50606080829b052a1d120b0c203073d056e4d186ca829f0cb44e4846f1342262c1a9414784260b6a0a2c32b128a098c1a941438c960aac324413f8b2a0abc39b413d827a0abc15487ae827b0f742df41338cf2170c4a08530825b03341d0405b80b616c2063c067018d0466038811882470dc4353411984da04fa089c1f908f5042e153853c820f09ec1ab41038ad200b42ba41018012227a07ec2a90cd103de3398651005a1902064c29d019103b614e82930a65039e07384ca810f20244a480868117022c2dc40bb86d60e0422a843701750326149850480c301842cb802d019103ae100846e81d311640b040c981920abc2c085650dce166a064c7410c3e1b9c36040bb801202f44a480b58116173c15385b881170aa415787c2803f025442c40098116007c0048021061a0cd200fc08b00120c3400f80878fa2264a02ac58d055a1c5a00fc01f004202d40458009061a015415a83cc80ab022c1b88009061a008404a80c90706114c456808700aa21643a3802d0ff5021e1b8838308a610ac456830d05b20acc4d0854b01d61fea02ac54b135e1422016c32d115d00260048021010e03b402a808b010e002400f80bb046200340e2814305f60ca407e802d01d203dc14782df0f9e0c6c40540fd92f223dc17387d1104d02ee0d780ba810f007c0438021016b032404bc0f3012e02d207bc82d05561f82074c0e90fe901560e5805481db041c36b408780aa0024010836b0396022c07684f70c8a1b6c36480870d4103b600480ed0a520a9c29f40ed804202540048859057d03ae16c82b31191035e3fe83031001032600f822f00aa0c3405ec1b101d902ee41383031055023601086db06061b72045c22f003d016e15285b280ab0024087402d904e0a3c3fe4009805a0dec0d68325001203f2016c01f045e016c016839512d6246c07b8363071602ea016c05b004200b4045805501d6084405e80c9011a035c08083db0456215c096889304ce1f2206bc1f7017502f607580c106d6026405e810301ae07dc4d940d7845604b40f0866b1012035c3194103860608340e5812d028902f601080bd051e0a94362405580aa016a080c3030202138414d86348203095441483b90d11022e02d802d0202072c4708455080e022c081810b061e0ce431d410b91c2115420381e10d4a263441241038c721c7c352882e81170084181808b02460aac31a408b91c2115420383f901162624352864c8203008405e81cb0556048c320869710721afa05ec021017903ae010845906060f8202dc0eb005a016c00f8199020503ae02d839503660d7c16982790581016e00f822f00b5032601084f1053602f636983030da102361b089c080b700b42b9893906061f2c15685b6805b007c016805b005a072c04680bd003e0df4118866b0e761bec006814305f60ca445c89a5014d02f60168055804207cc02a80bb87b6034a046c02d0396007c117834b011a008405d88e108aa101c229836b0cd6)))) (q (q (ReplayFast.packedGroup 6 0x157c22b845307fe115420381690daa1c6c103808f908e1e1c2244033811201f422b8453115a116c1d6808b02d2085c34584970932053c345864308ae114c1ff8455080e0dac3258207037e00ca045c0890cd6273409140898052018a03ec7a700fa06cc044808b127e0ca41af408b88ae115421b8143139a25242fd408986d605cc4e6892d0bdd01f60c6806280671374500803303a901c61b880b7002d018e0048062802f005c00180bc802f005c01080638abe02d200bc017002901860108132802f005c02d4051829200de01b8156802f005c0018051017a0c340874051800602ea00bc009015e06a40d9801700ca22e4052402b827e0a3c14d8532802f0144168400385e2018400b8003135a27f40a4899f02ae01f408f4017845e000c015801700ba0e6c004836b0702116c20783ad0142018c45280f10246031405c809680c7005c001800900560dac1c0845b081e017440480c50e7603ac37d4017845e00ac045810100c600240e6800306d60e0422d840f08a622b42158071075a08d403080890186005c0068141022a057405989210302080404740b38a8203b44b2808e811300241b5838108a622b422d83ad005607e41938003011226844e4832d033605ec0ae87f7019a250c0a680e90f6902261c084530856116c1d680c880e30dac0b080b3011201c4153878d1032256c3f540719006207408e876480c700ac045810100060b0c06081cd00120dac1c0845b08a6103c1d688ad00e203141b5838108a610ac22d83ad081e11541e380c9068a0cb41a9826f00c6033c0c080cc80c70514170889905ee08b414f806281931e2c06a8943054e2422062c0b3054e1e343f5881912b62072038c36b00e205844ec801701ee0d52059c7b90fc21dcc4ad87dc81170c8c1ca824506b9022638587230dea0de43894071853a032414980b2802f005c393873100e21cba015c22f135a00ac004808b06d60e0422d83ad081e11541e380c5055e03d40c08088818b031415782930b8900ae117836b135a00aa07ac5e30cb2171c4ad85e081e325bc10c40e98dfe04743e040d58fb61f0c1bc87b6802f0a4c00b40cf8c3a1bfc33782b90e7d02ce29a84df020e147200bc74d0e9227fc39b4003845e000c0d58017016600a406785148007005c05980d501d2000c28a40e981e207d206ac017019e074c28a40cf81e21dd416640b3802e03a400b80ff02b5005e00b81ab01660184004821f070a11541e38809012e1bec19c82e11276048a059c029002e26b40cd800901f601840c780ff0292111200bc06113fa063c0f980b3064e05ec0be816702a2033c00b40b3831e01840c880b3046a0354226803901ea27a206ac23503260542059c1f301e2035422680b28323063c0e981f30012088c0fe880911e6025a0c7c36b047200ae015810e816705440ed80b282b724e404540c3831e0a74240406180c2030c0ad41738c820aac32140618012030c03080150bce05741b8838108aa101c26e86fa80c3018400a81f31365048e146862a81870184042c0290029000e193800280c3005411c80610109022e06182930b41021604588d90116002449c894708b60eb404285b913f60d1419689f48117043c1178015039a00244a38453115a05cc04580c302461a042d84123855203fc0914173928e116c1d682a70b420abc0c085ce811305142d3402b8b4200ac04580890476030a015c2af054e00ac2e6832b0b9d058649a8781052a1462091c6bb0cd2048c28f414d8e72267439b401b803610f209fc7f3052a151209bc2a71029040e08182af0ba503a62d0829d01d104ce36d83070db104ae3ec8814823f06440dc410b86021552081c5bd05521f1a07dc99511b227242ed405f80be228407bc7a50f4503360ef877c81871ebc15485ae81470f6c4e282d4812f05343e082a50f95022607d85b680b724e402d8085855a0aa43de407185c20ce4487828305ed019603282af044101962ad82a90c2d018e158841904bd015642780c311f9008e08b8174802b005405180230202051a016c11706cd008e0ad8015802a02d40858809002b008c0518015005a015404b8061845e1684149813c805b025c011801502520192011c015027e028c011800906e224b40308137020200b41b8838108aa18544208319114500b601682af05521be2016c0630059018605e805581e60a82016c58704e6156a011c37100120e0400a8023025204dc22f841713de018446c4023801204fc00a8023005a242c02a8273089e18ca016c37106fd008e0048371027e0dfc0da812b002b005401680970146008c08080a88047008c117847680470a5c1498676802b0024051813f012e00b400a806505860dc41c0845507f2234c1f4811708be105c04c89ad045e043c2d082f1052604cc1d080cd0045019649c822f00ca0a5c14987b080cb1d9c147876a802b04fc051810100120dc41c0845507f2234c1f480150376114c1ff84070df60ecc1fa88d7114e27cc171808300c9008e1b8838108a60ffc0dd802308be105c22d83ad08aa0fbc0b983a106aa067c1ab807106620cbc0b082fe805b028c01680850202022407b40a981520b1207bc103055e03da044c1fb012d0216335802d812e04fc00480a307d2045c0168101135a070a031c2a70b1500b609f8063010a00b446c40858012025c1f481171359) (q (ReplayFast.packedGroup 6 0x277437d401f839a19aa002c01f009e04dc002404f814a0c0441d8004803f007c046830d00c1007e029801f01ae0c1c3fc401f803e013a029c04f061a007c06b404f80ae154c2a4830d014901362a0800905d5012600986fa808f0dc42198009070100e60048457065a028422d82ad1166060c0c282af075a00e41a9402f83f200ba022c30904ad007e0e8801e80670a3c0194027808603bc02384a1004e0084001811713ba138a013c045013a012401080450916009c22b40498042122c0f98399009203dc4f8402788aa116c1fc83ad009a008436f85f3033e0d540138329133e1bc2026c0b311f1011e23280090006045c4ee847c808b017400985ac807301cc13780528063008422b402786660c1c4cd4019822e118a009c91b06460e541b1896a8023006c00b400f83121502003c20101110006022885d10fe01344378007108a00440008247110201b401883b70792003c132885100ee0304230886c801f011400388450002091c42e8011110201b401883bb074e21fc1358887110609f413f82cb00ce2212000c881110e217400388450022000443f804504d601b4129803107760e9c225806901922212003c8811106221c128888300020964026886f001e006401c80b110c601640194001910221f44418001009a21bc0098007117a2114126804510ba00440368031076e0ef4013887f10ba031c436400790fa220c009804d10de000443f8271058622041248047000e2112023c04d10de21fc42e8045002201b401883bb074e09f4132802780ee2142009c0c1004e004c00e8850804f011c422887d1106093442e801110fe21f41168027008201144368881010601b401883b5073a04240064047809a21bc00080078162011a000c87d10c620dc43e887f10c60004003823d00f22202003c85d010221fc1168271008a003c20d841d07822304130809101c2037c0e8888510f6092c0ca83168003218c440885d010221fc43e822d004e01344378041008a003c132885100ee0f6c060886d01b6013c039887902ee05e4441887710e20a1c000810d000d013e06d885d010221f4026886f10fe013c1e783c3074a023c05f817f0546221412d82791112061c0c5887902ee21da027c0db10ba21f4022883713c5013603a8851001e013400e804f01ca07d203cc249110501d642e80cb0025019e0078351069a21e409d88888017002c006401390ba004c041886c80272204134888100ce21740098045077d01a600782810d3a0d3443c80ad11110166142824104ea221202bc0570bfa153a02bc3030215011e1fd8094808b220c0228863013e2172022c0990125003e007807910a1003e022805900ae003c437807f10f201d442280b900d20314023406980ea211444180ab10b901161348880801f01d4422800f110602e44408069076e0ef405d804480eb01d443e805904b2090203ac07510a2220405d888100f621bc03a88511106046421383bd00890326165888280f301e403a8158818b05a40b8816d10e2044443b40bb84ca21fa05cc881110609444434045808a217205ac15f065a079c18e840d06ca11cc49040af85f60bf413b819680a7014c21240a7845e0172052c81b054e1f7a03ec375065a0e3a019c033015d015605983e8806701f402a8727036600cc107877a80fb06bc3c08783014a1df44fc8453115a116c1d68333060e22cc0fe837300aa1c9c42f807d0336089c3bc409d825e000a02ac6e9014a0dcc019877b037a080405a80a70722045c2358473080e105c02a89df1202167c0ae819b02d61814193809c816b02943be83390efd00ce25984b7014a1df41b986e900661e0c025c2010606244c4b289cd1166226c17f806f01b2062c199898280671ba40de80a505ca0dcc3be84b709661c9c3c1804b06060e044ee80b708aa116c08b8605080e0eb40f880330f0222fc2e481a280670c0c4b1833306a620fc019899a815f073432d40a5816a02943c0877b017205a40578329096e12cc3c1836b061a266c459818307020614071845b075a0d4c05d81a0814b02e405a877b015e0ca43bf878306d6002405288b30702045c22a83c7137205740d187270177080437440b9816a1dec05783290c0a073432d811b01721aac3d6872700561e0a05cc605039a196c05a877b0f0602de01089cc816b087c17886ab015e0ddc3bf83290c0a1ba43528207125d02ce08b8002815f073432d8783001202bc4cf83e90d5502963bf82df014902be3c180090efe045c001855f0ef50296004894e814300244da4055882e0ff42068054812f04e4093800c811f009c02082710789006e045814905f60bf413b8035039a087c1188259001a0414098808f06b20554090801a811f022c0fc81c902ca066c43a873b0df619ac08b81e4811700ac00a4089804222ca03ec997058e2572024c99f02920bf413b8049034a0d1a024c12513f900ce104820b034100be02480d280570734004808b02d2018c172802b00660a6c14b802f034e0aac27284ed011213f2019c08b02d200cc2af802b05561c0404486c08067085c045816908ae116c1d6802b0066114c45682ab092612540a78540806701f40458169006619cc36187030113115c22983ff08aa101c1b58207125a023a019c2ab0057115c22a843701160224019894900c60b9408981a7005500ce044808b0066) (ReplayFast.packedGroup 6 0x343a9400f800a003c04e80170e22005c38780590009005e002836b001a000400781f9001200f43a8892d0ea5003e002800d002a005c00e800f003e17fc316832d000e17da00fc005001a1e743a880471021003e00f8017000a003400a803108aa0fe400e88f90e2200244da8005001a0054018845507f2007447c81c1002e17dc0cf800e803f02cc002401d802e001400681cd0ca6150402385e8802f005c0e68682802f001400481c1007602cc0068005002a00c422a83f911f21c4a007c00d0ca623e4370400d801a003c00081f3002e054c4024017801a1f44007c00100520014015800d000a00c422a84370042021a006c00103e6054c00280090006045c027801e800b19f4000801703f20014392852a800b001436787150002005c3f681f9039a1a140de867d003a1004068841501ca03e448c8756800b0014000801703f21c9433e40058002005c3f68375005e07343428715037a19f40078815001a207c16f802307ee23e408b82e90686050401980af0009008e0078815103e0b7c3f68375039a1a141b48714802f003c40a81cd0d0a18c408d8715037a00fa007c2f1000218c400788210e2a207c0e68685037a02d40fe82010eae1bac33e400f802619f2000c10300c60734054804106d6005c2e580130ba2002401a838108b60fb411785bf001e000414985cd008a16c200bc1b10046025c00b40238082004c0118017022e00e4018845508be0fe420b81c7006e0abc032812d0e7100e60048055042500d60e6856f007200d201bc2af0f89009e38980130e1d008e0118103004e008400b811713ba00da011c1cd00450106488816e804f040c01a822f004e000201cc0550af5009e0a38027062600d40e68055015100d60318034804f00e4013882100c6204a013c027008200e403186cd001201c2020c3970072009c40a879b0c62046c36781bb007f0bb440f40398072043a013c1cd0d061a14031867f039a004c2b8401d86ea081c467400189420734004801d0086022c0188455086e0104250801d0086022c0188455086e00fc0048063004e07e400089490e6200f4379402789420074021808b001227340188455086e2524307401d894200fc00e82e500120154013401d8026122c0e6848f0a82012400e856a809307342a0801309160024024839903e603e446f4049839a02742f285410026122c3278047833e028201fc03f00861284023803108aa0fe40248003125611f2024c1cd08a1011e01f80430942002400a891701de0154335403f8942022c004809b094203f4018403d9226039406840398026016a007c00f043d00b6009866a803b007401c4025803a012a008c01d07e1003e09289ad0466052c05788748017002c44f40018022122c3ce82e500420e6400781490002009401f802d007900fe00e860f065a27c401c81f30ab100f609a8016802300fc008802108ae115421b81cd007a01064a48540807b00f401f83950236005c44588470c1900fe08b803d80420734029843707f2013417588f90de500ee341862f139a204a01bc58b055e1be201ac5cb055e1efa019c4910019008e33482af0add007600e84c1054e133200ec01d0012008c234844108422522011c01d0046085c00a8033007a00fc0188455080e07ac2544033803a008c10b8015006611042198030806700740118217002a014400e8023042e005401981cf007a00fc01b80350062115420381eb094d00d600e8023042e00544d68035003a0024020803f0746223a01bc01d0046085c00a803108aa101c01b4033808200fc170832080470074011803306d60072019c00907020072011c023006611540e6805709920a9c25e4033806601242554033839a115420381630ce2004c22a840702c619aa011c033008e115401d801d0056134400e809d004500ee1e38041007e0c7a011c02309061154203803f09ba1212011c03b039a008a01dc45507de00fc01d8175022e101c0b1801d0056000c2534023803a00ac22a83ef007600fc24d80230006007202bc3c708d2101c02b8540808f073422a80470a821154203805782c612a2023c3c7003a00fc2fa890d1122073a019c01d0066011c029c4550061014600e8041007e25340184047880e014a019c0330382127c00e804708120142029c1cd00a312340b184a2806f00f401f84ab03d612ba019c1cd0919007626782a70989003e182805e801700cc0298009003a0a9c02882e50116015c07980e7039607b40068847001601741b7892d001e1f6c1b3814b022e00da02bc051003a0a9c02b829500bb1edc02cc36b0311015e00485270a3a0dbc4964051803a0a9c029803300a2030c079870d01ce07b4006800b0006049c0514051845e0074153803300a600243d987d5052a0dbc291838113b6114c3eb88ad00f900760198053010a015c019805300120dac1c08455086e00744a487e9052a14f200ec2e500120dac1c08455086e1c3400e800b108e24b41778051102d015e019805300ae03cc38680590006025c05140598066014c004805713b603cc1b5838108a622b4408881301ba268202bc0570fce0a5429c4057824a000a029c063027a0a4c2d0822f0179014608b8050806700cc029822f10120dac0c4899280a70aac152828f0f5d00ce02d80f100a60a5c019405386d606240048993000604a408b866b009f))) (q (q (ReplayFast.packedGroup 3 0x540028003000202dc00c4001801e00040538003002e001c0af8005004200343a881cd12ca19fa003c00f0696001a001c00f069600440018007804e1bea001c0110002001c0fc8005006211541fc8021001a006447c8117000600f43a8401980220734007802d0cfd004600b80050062115421b80211291001e2fb800d0bfe001401089130062117c20b890100de122422988ad10b60364007834b000e061c00b833b0021005e00b800f014e000200bc811002e0014007802100321c4403589128033005c002801d000a003c000801b06d61bec40384c7004a0b7400c866a803b00c422988ad05561be428987ae802f) (ReplayFast.packedGroup 2 0x24da00ec01d0001000e0018008801b000c006401b80360ea200cc1cd0031005e00b80290029007615d82a7001d006e15d8000800b00140954019800a19d200bc00502050056002867c80230014311400f800a1eea006c0050e85002e00287e48013001438240078fc60016004800a80070a9c000c00d000a)) (q (ReplayFast.packedGroup 1 0xa000c017001a00041538011054e00241538003002a003c009800b033e006a001c017001a00040018201003a00640de8005000e0b7c153800f06ea) (ReplayFast.packedGroup 0 0x105e2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14564 : (runProg 6 (evenMask 217) (s14564,get4 s14564 0) p14564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h69 h74 h79 h84 h92 h93 h102 h104 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u105 := (R (R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110) u122 122)
  have u98 := (R (R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110) u122 122)
  have u123 := (R u121 (R u105 Z2956 105) 121)
  have u125 := (R u121 (R u105 Z2959 105) 121)
  have u113 := (R u121 (R u105 Z2961 105) 121)
  have u89 := (R u121 (R u105 Z2963 105) 121)
  have u124 := (R (R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122) u123 123)
  have u97 := (R u105 (R u98 (R u65 Z1694 65) 98) 105)
  have u34 := (R u98 Z1712 98)
  have u101 := (R (R (R (R (R Z1922 u69 69) u97 97) u102 102) u109 109) u117 117)
  have u41 := (R u105 Z2083 105)
  have u107 := (R u121 (R u106 (R u105 Z2112 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2119 105) 106) 121)
  have u77 := (R (R (R (R (R Z651 u69 69) u73 73) u79 79) u93 93) u109 109)
  have good : Claims4 f s14564 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5808 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u63 Z1557 63),Z3575,Z5241⟩,⟨⟨(R u1 Z389 1),(R (R (R Z7592 u28 28) u92 92) u104 104),(R u1 Z389 1),(R u1 Z389 1)⟩,Z2055,(R Z4114 u124 124),(R (R Z5393 u109 109) u117 117)⟩,⟨Z804,Z2667,(R Z4821 u93 93),(R (R (R Z5538 u93 93) u102 102) u117 117)⟩,⟨(R u7 Z1132 7),(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4962 u117 117),(R Z5677 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5835 u109 109) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1653 u92 92),Z3661,(R Z5265 u102 102)⟩,⟨⟨Z551,(R (R (R Z7768 u28 28) u92 92) u116 116),Z551,Z551⟩,(R u46 Z2299 46),Z4322,(R Z5428 u93 93)⟩,⟨(R u84 Z891 84),(R (R Z2744 u54 54) u61 61),(R Z4852 u102 102),(R Z5574 u93 93)⟩,⟨(R Z1203 u20 20),Z3319,(R Z4994 u109 109),(R Z5696 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6754 u28 28) u92 92),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1813 u97 97) u107 107),Z3805,(R Z5316 u102 102)⟩,⟨Z652,(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127),(R (R Z4539 u102 102) u117 117),(R (R Z5460 u102 102) u117 117)⟩,⟨(R u84 Z945 84),Z2858,(R (R Z4881 u109 109) u124 124),(R (R Z5604 u102 102) u117 117)⟩,⟨Z1288,Z3382,(R Z5022 u107 107),(R (R Z5727 u102 102) u109 109)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R Z7192 u28 28) u92 92),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,Z1894,Z3866,Z5357⟩,⟨(R u7 Z723 7),(R u57 Z2518 57),Z4779,(R (R Z5513 u93 93) u109 109)⟩,⟨Z1046,(R (R Z2929 u104 104) u116 116),Z4930,(R Z5639 u117 117)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z3493,Z5048,(R (R Z5747 u102 102) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5819 u109 109) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u63 Z1568 63),Z3593,Z5251⟩,⟨⟨(R Z462 u42 42),(R (R Z7596 u28 28) u92 92),(R Z462 u42 42),(R Z462 u42 42)⟩,Z2207,(R Z4221 u109 109),Z5398⟩,⟨Z811,Z2672,Z4832,(R (R Z5554 u93 93) u107 107)⟩,⟨(R u7 Z1141 7),(R u126 Z3203 126),(R (R Z4970 u93 93) u107 107),(R Z5682 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5843 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1657 u92 92),Z3696,(R Z5280 u107 107)⟩,⟨Z559,(R u62 (R u46 Z2358 46) 62),(R (R Z4407 u93 93) u117 117),(R Z5443 u102 102)⟩,⟨Z899,Z2825,(R Z4856 u102 102),(R Z5590 u109 109)⟩,⟨Z1217,Z3326,(R Z4998 u117 117),(R Z5702 u117 117)⟩⟩,⟨⟨⟨Z290,(R (R (R Z6844 u28 28) u92 92) u108 108),Z290,Z290⟩,Z1823,Z3830,(R (R Z5329 u93 93) u102 102)⟩,⟨(R u46 Z659 46),(R u46 Z2458 46),(R Z4627 u109 109),(R Z5478 u107 107)⟩,⟨(R u84 Z952 84),(R (R Z2877 u117 117) u127 127),Z4889,(R Z5620 u107 107)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z3413,(R Z5029 u109 109),(R Z5732 u102 102)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R (R Z7255 u28 28) u92 92) u116 116),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u46 Z1939 46),Z3881,(R (R Z5365 u102 102) u109 109)⟩,⟨Z774,(R (R (R Z2581 u34 34) u54 54) u58 58),Z4794,(R (R Z5523 u93 93) u107 107)⟩,⟨Z1076,(R (R (R u57 (R Z2948 u41 41) 57) u58 58) u61 61),Z4939,(R (R Z5655 u102 102) u109 109)⟩,⟨(R (R Z1470 u30 30) u61 61),Z3505,(R Z5200 u109 109),(R (R (R Z5792 u107 107) u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5824 u109 109) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1602 u79 79) u93 93) u127 127),Z3614,Z5255⟩,⟨⟨Z517,(R (R Z7734 u28 28) u92 92),Z517,Z517⟩,Z2249,Z4266,Z5409⟩,⟨(R u65 Z843 65),Z2680,(R Z4840 u107 107),(R (R (R Z5562 u93 93) u109 109) u117 117)⟩,⟨(R u71 Z1165 71),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4979,Z5687⟩⟩,⟨⟨⟨Z163,Z5854,Z163,Z163⟩,(R u106 (R u98 Z1753 98) 106),Z3753,(R (R Z5290 u109 109) u124 124)⟩,⟨Z577,(R u46 (R Z2370 u42 42) 46),(R Z4470 u102 102),Z5448⟩,⟨(R u84 Z904 84),Z2829,(R Z4870 u107 107),(R Z5594 u117 117)⟩,⟨(R u84 Z1225 84),Z3339,(R (R Z5004 u102 102) u109 109),(R (R Z5718 u102 102) u107 107)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z6961 u28 28) u92 92),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1835,Z3854,(R Z5341 u102 102)⟩,⟨(R (R (R Z701 u74 74) u77 77) u110 110),Z2472,(R Z4679 u117 117),Z5488⟩,⟨(R (R u84 Z1017 84) u92 92),Z2897,(R Z4894 u117 117),(R Z5626 u109 109)⟩,⟨Z1341,Z3425,(R Z5033 u109 109),(R (R Z5736 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z7491 u28 28) u92 92),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1990 7),Z3885,(R (R Z5369 u102 102) u117 117)⟩,⟨Z796,(R (R (R Z2608 u113 113) u116 116) u122 122),Z4807,(R Z5527 u93 93)⟩,⟨Z1088,(R u57 Z3022 57),Z4945,(R (R Z5659 u102 102) u117 117)⟩,⟨(R u126 Z1541 126),Z3545,(R Z5222 u93 93),(R Z5797 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z5829 u109 109),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3620,(R Z5261 u102 102)⟩,⟨⟨Z546,(R (R (R Z7750 u28 28) u92 92) u108 108),Z546,Z546⟩,Z2260,Z4287,(R Z5424 u93 93)⟩,⟨Z881,Z2738,Z4846,(R Z5567 u93 93)⟩,⟨(R u71 Z1175 71),(R u126 Z3306 126),Z4985,(R Z5691 u124 124)⟩⟩,⟨⟨⟨Z189,(R Z5860 u124 124),Z189,Z189⟩,Z1765,Z3778,Z5298⟩,⟨(R (R Z597 u92 92) u108 108),(R u63 Z2407 63),Z4486,(R (R Z5455 u102 102) u107 107)⟩,⟨Z909,(R u63 Z2836 63),(R Z4877 u109 109),(R (R Z5600 u102 102) u109 109)⟩,⟨Z1232,Z3353,(R (R Z5008 u102 102) u117 117),(R (R Z5722 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R (R Z7043 u28 28) u74 74) u92 92),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u98 Z1848 98),Z3861,(R Z5352 u102 102)⟩,⟨(R u7 Z714 7),(R (R Z2504 u104 104) u110 110),Z4748,Z5494⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z2908,Z4925,Z5632⟩,⟨(R Z1365 u28 28),Z3446,Z5039,(R (R Z5741 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z7578 u28 28) u92 92),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z2023 71),Z4002,(R Z5384 u107 107)⟩,⟨Z800,(R (R (R Z2660 u113 113) u116 116) u123 123),(R Z4813 u93 93),(R (R (R Z5534 u93 93) u102 102) u109 109)⟩,⟨Z1114,(R u57 Z3032 57),(R Z4955 u102 102),(R Z5673 u107 107)⟩,⟨(R u126 Z1546 126),Z3564,(R Z5229 u93 93),(R Z5802 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5811 u107 107) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1559,Z3579,(R Z5247 u102 102)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z7593 u28 28) u92 92) u108 108),(R u1 Z392 1),(R u1 Z392 1)⟩,Z2194,Z4195,(R Z5394 u109 109)⟩,⟨(R Z805 u79 79),Z2668,Z4826,(R (R Z5539 u93 93) u102 102)⟩,⟨(R u7 Z1135 7),(R (R (R Z3094 u28 28) u58 58) u64 64),Z4963,(R (R Z5678 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5838,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1654 u92 92),Z3663,(R (R Z5266 u102 102) u124 124)⟩,⟨⟨Z553,(R (R (R Z7838 u101 101) u108 108) u116 116),Z553,Z553⟩,Z2310,(R Z4371 u93 93),Z5431⟩,⟨(R u84 Z892 84),(R u126 Z2809 126),(R Z4853 u102 102),(R Z5578 u93 93)⟩,⟨(R Z1205 u20 20),Z3320,Z4995,(R Z5698 u117 117)⟩⟩,⟨⟨⟨Z267,(R (R Z6783 u28 28) u92 92),Z267,Z267⟩,(R (R Z1815 u97 97) u107 107),Z3806,Z5320⟩,⟨Z653,Z2454,(R (R Z4546 u102 102) u124 124),(R Z5461 u102 102)⟩,⟨(R u84 Z947 84),(R (R Z2872 u117 117) u127 127),Z4883,(R (R Z5606 u102 102) u124 124)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3384,(R Z5023 u107 107),(R (R (R Z5728 u102 102) u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z7217 u28 28) u92 92),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u46 Z1926 46),Z3868,Z5358⟩,⟨(R u7 Z725 7),(R u57 Z2524 57),Z4787,(R Z5515 u93 93)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z2930 u104 104) u116 116),Z4931,Z5640⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z3500,(R Z5051 u117 117),(R (R (R Z5748 u102 102) u117 117) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5820 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u63 Z1569 63),Z3594,Z5252⟩,⟨⟨Z493,(R Z7641 u116 116),Z493,Z493⟩,(R Z2210 u41 41),(R Z4246 u124 124),Z5400⟩,⟨(R u1 Z814 1),Z2674,Z4833,(R (R Z5556 u93 93) u107 107)⟩,⟨(R u7 Z1145 7),(R u126 Z3208 126),(R (R Z4971 u93 93) u109 109),(R (R Z5683 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5844,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1658 u92 92),Z3716,(R Z5285 u109 109)⟩,⟨Z561,(R u62 (R u46 Z2362 46) 62),(R Z4411 u93 93),(R Z5445 u107 107)⟩,⟨(R u84 Z901 84),Z2826,(R (R Z4857 u102 102) u124 124),Z5591⟩,⟨(R u84 Z1219 84),Z3333,Z4999,(R (R Z5703 u117 117) u124 124)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R (R Z6846 u28 28) u92 92) u116 116),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1826,Z3833,(R Z5333 u93 93)⟩,⟨Z663,Z2459,(R Z4631 u109 109),(R Z5481 u109 109)⟩,⟨Z958,Z2878,(R Z4890 u117 117),(R (R Z5621 u107 107) u117 117)⟩,⟨(R (R (R (R Z1337 u74 74) u89 89) u92 92) u122 122),Z3415,(R Z5030 u109 109),(R Z5733 u102 102)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z7258,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1981 7),Z3882,(R Z5366 u102 102)⟩,⟨Z775,(R (R Z2582 u54 54) u58 58),Z4801,(R (R Z5524 u93 93) u109 109)⟩,⟨Z1077,(R u63 (R u57 Z3019 57) 63),Z4940,(R Z5656 u102 102)⟩,⟨(R (R Z1471 u30 30) u61 61),Z3519,Z5210,(R (R Z5793 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5825 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z1603 u79 79) u93 93) u127 127),Z3615,(R Z5256 u124 124)⟩,⟨⟨(R (R (R Z541 u73 73) u79 79) u107 107),(R (R (R Z7735 u28 28) u92 92) u101 101),(R (R (R Z541 u73 73) u79 79) u107 107),(R (R (R Z541 u73 73) u79 79) u107 107)⟩,Z2250,(R Z4269 u102 102),(R Z5415 u124 124)⟩,⟨(R u65 Z849 65),Z2683,(R Z4841 u109 109),(R (R Z5563 u93 93) u109 109)⟩,⟨(R u71 Z1167 71),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4980 u102 102),Z5688⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5855 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u98 Z1754 98),Z3763,Z5292⟩,⟨(R (R Z593 u74 74) u92 92),Z2401,(R Z4477 u107 107),(R Z5450 u117 117)⟩,⟨(R u84 Z905 84),(R u63 Z2830 63),(R (R Z4872 u107 107) u117 117),Z5595⟩,⟨(R u84 Z1226 84),Z3341,(R Z5005 u102 102),(R (R Z5719 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z6980 u116 116),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1837,Z3858,(R Z5344 u109 109)⟩,⟨(R (R (R Z703 u74 74) u77 77) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110),Z4739,Z5489⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R Z2899 u54 54) u64 64),Z4895,(R (R Z5628 u109 109) u117 117)⟩,⟨Z1358,Z3427,(R (R Z5034 u109 109) u124 124),(R Z5738 u102 102)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7510 u116 116),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1997 7),Z3886,(R Z5370 u102 102)⟩,⟨Z797,Z2619,Z4808,(R (R Z5528 u93 93) u117 117)⟩,⟨(R (R Z1100 u30 30) u54 54),(R u63 (R u57 Z3029 57) 63),Z4946,(R Z5660 u102 102)⟩,⟨(R u126 Z1542 126),Z3546,(R Z5223 u93 93),(R (R Z5798 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z5830 u109 109) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3644,(R Z5262 u102 102)⟩,⟨⟨Z547,(R (R (R Z7752 u28 28) u92 92) u116 116),Z547,Z547⟩,Z2261,Z4291,(R Z5425 u93 93)⟩,⟨Z882,(R (R Z2740 u54 54) u61 61),(R Z4847 u124 124),(R (R Z5568 u93 93) u117 117)⟩,⟨Z1182,(R (R Z3315 u124 124) u127 127),(R Z4987 u117 117),Z5693⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5866 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1773,Z3783,(R Z5299 u117 117)⟩,⟨(R (R (R Z598 u74 74) u92 92) u108 108),(R u63 Z2413 63),(R Z4506 u124 124),(R (R Z5456 u102 102) u109 109)⟩,⟨Z910,(R u63 Z2839 63),(R Z4878 u109 109),(R Z5601 u102 102)⟩,⟨(R u57 Z1239 57),Z3359,(R Z5009 u102 102),(R (R (R Z5723 u102 102) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R (R Z7072 u28 28) u74 74) u92 92),(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R Z1869 u104 104) u108 108) u116 116),Z3862,(R Z5354 u107 107)⟩,⟨(R u7 Z716 7),(R (R (R Z2506 u104 104) u108 108) u110 110),Z4772,Z5496⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z2913,(R Z4926 u102 102),Z5633⟩,⟨Z1384,Z3469,(R Z5040 u124 124),(R (R Z5743 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u71 Z365 71),(R (R Z7588 u28 28) u92 92),(R u71 Z365 71),(R u71 Z365 71)⟩,Z2042,Z4026,(R Z5385 u107 107)⟩,⟨Z801,(R (R (R Z2661 u113 113) u116 116) u123 123),(R Z4814 u93 93),(R (R Z5535 u93 93) u102 102)⟩,⟨Z1124,(R u57 Z3034 57),(R Z4958 u109 109),(R Z5674 u107 107)⟩,⟨(R Z1547 u93 93),Z3566,(R (R Z5231 u93 93) u117 117),(R (R Z5803 u107 107) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5817 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u63 Z1560 63),Z3589,(R Z5249 u107 107)⟩,⟨⟨(R u1 Z398 1),(R (R Z7594 u28 28) u92 92),(R u1 Z398 1),(R u1 Z398 1)⟩,Z2196,(R Z4199 u93 93),(R (R Z5395 u109 109) u124 124)⟩,⟨(R Z806 u79 79),Z2669,(R Z4829 u107 107),(R (R (R Z5540 u93 93) u102 102) u124 124)⟩,⟨(R u7 Z1137 7),(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z4967 u93 93),(R Z5680 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5839 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1655 u92 92),Z3689,(R (R Z5277 u107 107) u109 109)⟩,⟨Z555,(R u62 (R u46 Z2351 46) 62),(R Z4375 u93 93),Z5437⟩,⟨(R u84 Z894 84),(R u126 Z2813 126),(R Z4854 u102 102),(R Z5587 u102 102)⟩,⟨(R u84 Z1213 84),Z3322,Z4996,Z5699⟩⟩,⟨⟨⟨Z269,(R (R Z6808 u28 28) u92 92),Z269,Z269⟩,(R (R Z1817 u97 97) u107 107),Z3823,Z5324⟩,⟨(R u46 Z656 46),(R u46 Z2455 46),(R (R Z4547 u102 102) u124 124),(R (R Z5473 u107 107) u109 109)⟩,⟨(R u84 Z948 84),(R (R Z2873 u117 117) u127 127),(R Z4885 u117 117),(R Z5618 u107 107)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3385,(R (R Z5025 u107 107) u117 117),(R (R Z5729 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z7248 u28 28) u92 92),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1928,Z3875,Z5360⟩,⟨Z758,Z2560,(R Z4788 u102 102),(R Z5516 u93 93)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R u57 Z2939 57),(R Z4933 u117 117),(R Z5647 u117 117)⟩,⟨(R (R Z1393 u89 89) u123 123),Z3501,Z5196,(R (R Z5750 u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R Z5821 u109 109) u124 124),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z1584,Z3596,Z5253⟩,⟨⟨Z503,(R (R Z7643 u28 28) u92 92),Z503,Z503⟩,(R Z2212 u41 41),Z4263,Z5403⟩,⟨(R u1 Z817 1),Z2677,Z4835,(R (R Z5559 u93 93) u109 109)⟩,⟨(R u71 Z1158 71),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z4973 u93 93),(R Z5684 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5847 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u1 Z1672 1),Z3722,(R (R Z5288 u109 109) u117 117)⟩,⟨Z564,(R u62 (R u46 Z2364 46) 62),Z4422,(R Z5446 u109 109)⟩,⟨(R u84 Z902 84),(R u63 Z2827 63),(R (R Z4868 u107 107) u109 109),Z5592⟩,⟨(R u84 Z1221 84),Z3335,(R Z5000 u124 124),(R Z5705 u124 124)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R (R (R Z6891 u28 28) u74 74) u92 92),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,Z1827,Z3835,(R Z5335 u93 93)⟩,⟨(R u46 Z665 46),Z2461,(R (R Z4635 u109 109) u117 117),(R Z5482 u109 109)⟩,⟨Z961,Z2884,Z4891,(R Z5622 u107 107)⟩,⟨(R (R (R (R Z1338 u74 74) u89 89) u92 92) u122 122),Z3417,(R Z5031 u109 109),(R (R Z5734 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R (R Z7322 u28 28) u77 77) u92 92),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1984 7),Z3883,(R Z5367 u102 102)⟩,⟨Z777,(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z4802 u102 102),(R Z5525 u93 93)⟩,⟨Z1079,(R u57 Z3020 57),(R Z4941 u102 102),(R Z5657 u102 102)⟩,⟨(R (R Z1472 u30 30) u61 61),Z3522,(R Z5211 u102 102),(R (R (R Z5794 u107 107) u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5826 u109 109) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R Z1605 u79 79) u93 93) u127 127),Z3616,(R (R Z5259 u102 102) u107 107)⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R (R (R Z7737 u28 28) u92 92) u108 108),(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,Z2252,(R Z4271 u102 102),(R Z5419 u93 93)⟩,⟨(R (R Z859 u89 89) u113 113),Z2732,Z4842,(R (R (R Z5564 u93 93) u109 109) u124 124)⟩,⟨(R u71 Z1169 71),(R u126 Z3304 126),(R Z4982 u107 107),(R Z5689 u117 117)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5857 u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u106 (R u98 Z1758 98) 106),Z3775,Z5293⟩,⟨(R (R Z594 u74 74) u108 108),Z2402,(R Z4478 u107 107),Z5451⟩,⟨(R u84 Z906 84),(R u63 Z2833 63),(R Z4873 u107 107),(R Z5596 u124 124)⟩,⟨(R u84 Z1227 84),Z3351,(R Z5006 u102 102),(R (R Z5720 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z6990 u116 116),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1838,Z3859,Z5345⟩,⟨(R (R Z704 u74 74) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110),(R Z4742 u107 107),(R Z5490 u117 117)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z2900 u54 54) u64 64),(R Z4901 u124 124),(R Z5629 u109 109)⟩,⟨(R Z1363 u28 28),Z3437,Z5036,(R (R Z5739 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z7520 u116 116),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z2021 71),Z3982,(R (R Z5371 u102 102) u124 124)⟩,⟨Z798,Z2623,(R Z4809 u117 117),(R Z5529 u93 93)⟩,⟨(R (R Z1101 u30 30) u54 54),(R u63 (R u57 Z3030 57) 63),Z4949,(R (R Z5661 u102 102) u124 124)⟩,⟨(R u126 Z1544 126),Z3547,(R (R Z5224 u93 93) u102 102),(R Z5799 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z5832 u109 109) u117 117),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R (R Z1631 u28 28) u64 64),Z3647,(R Z5263 u102 102)⟩,⟨⟨Z548,(R (R Z7753 u28 28) u92 92),Z548,Z548⟩,Z2262,(R Z4306 u124 124),(R Z5426 u93 93)⟩,⟨Z884,(R (R Z2741 u54 54) u61 61),(R (R Z4850 u102 102) u107 107),(R Z5569 u93 93)⟩,⟨Z1196,Z3317,(R Z4991 u102 102),(R Z5694 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5869 u117 117) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1787,Z3789,Z5300⟩,⟨Z609,Z2423,(R Z4531 u102 102),(R Z5457 u102 102)⟩,⟨Z917,(R u63 Z2840 63),(R (R Z4879 u109 109) u117 117),(R Z5602 u102 102)⟩,⟨(R u57 Z1242 57),Z3373,(R (R Z5010 u102 102) u124 124),(R (R Z5725 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R (R Z7097 u28 28) u74 74) u92 92),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1879,Z3863,(R Z5355 u109 109)⟩,⟨(R u7 Z720 7),(R u57 Z2509 57),(R Z4773 u102 102),Z5500⟩,⟨Z1023,(R (R Z2925 u104 104) u116 116),(R Z4928 u107 107),Z5635⟩,⟨(R (R Z1388 u89 89) u92 92),Z3470,Z5042,(R Z5744 u102 102)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R (R Z7590 u28 28) u92 92),(R u71 Z366 71),(R u71 Z366 71)⟩,Z2052,Z4038,(R Z5390 u109 109)⟩,⟨Z802,(R (R (R Z2663 u113 113) u116 116) u123 123),(R (R Z4815 u93 93) u102 102),(R (R Z5536 u93 93) u102 102)⟩,⟨Z1128,Z3079,Z4959,(R Z5675 u107 107)⟩,⟨Z1553,Z3570,(R Z5236 u102 102),(R Z5804 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5818 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u63 Z1566 63),Z3591,(R Z5250 u109 109)⟩,⟨⟨Z452,(R (R (R Z7595 u28 28) u92 92) u116 116),Z452,Z452⟩,Z2198,(R Z4210 u102 102),Z5397⟩,⟨(R Z808 u79 79),Z2671,Z4831,(R (R Z5553 u93 93) u107 107)⟩,⟨(R u7 Z1139 7),(R u126 Z3201 126),(R (R Z4968 u93 93) u102 102),(R Z5681 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5840,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1656,Z3690,(R Z5279 u107 107)⟩,⟨Z557,(R u62 (R u46 Z2356 46) 62),(R Z4399 u93 93),Z5438⟩,⟨Z897,(R u126 Z2816 126),(R (R Z4855 u102 102) u117 117),(R Z5589 u107 107)⟩,⟨(R u84 Z1215 84),Z3323,Z4997,(R Z5700 u124 124)⟩⟩,⟨⟨⟨Z270,(R (R Z6841 u28 28) u92 92),Z270,Z270⟩,Z1818,Z3829,(R Z5328 u93 93)⟩,⟨Z657,(R u46 Z2456 46),(R Z4621 u109 109),(R (R Z5477 u107 107) u117 117)⟩,⟨(R u84 Z950 84),(R (R Z2875 u117 117) u127 127),Z4886,(R Z5619 u107 107)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3388,(R Z5026 u107 107),(R (R (R Z5730 u102 102) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R (R Z7253 u28 28) u92 92) u108 108),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u46 Z1933 46),Z3880,(R Z5361 u124 124)⟩,⟨Z770,Z2564,(R Z4791 u109 109),(R (R Z5521 u93 93) u102 102)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R u57 Z2946 57),Z4937,(R (R Z5654 u102 102) u107 107)⟩,⟨(R (R Z1469 u30 30) u61 61),Z3503,(R Z5197 u102 102),(R (R Z5790 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5823 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1600 u79 79) u93 93),Z3613,(R Z5254 u117 117)⟩,⟨⟨Z515,(R (R Z7676 u101 101) u116 116),Z515,Z515⟩,Z2248,Z4265,Z5405⟩,⟨(R u1 Z823 1),Z2678,(R Z4838 u102 102),(R (R Z5560 u93 93) u109 109)⟩,⟨(R u71 Z1163 71),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4976 u93 93),(R (R Z5685 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5853 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u106 (R u98 Z1752 98) 106),Z3742,(R Z5289 u109 109)⟩,⟨(R Z572 u28 28),(R u62 (R u46 Z2368 46) 62),Z4459,Z5447⟩,⟨(R u84 Z903 84),Z2828,(R Z4869 u107 107),Z5593⟩,⟨Z1223,Z3337,(R (R Z5003 u102 102) u107 107),(R (R (R Z5717 u102 102) u107 107) u109 109)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z6957 u116 116),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1828,Z3837,Z5340⟩,⟨(R (R (R Z700 u74 74) u77 77) u110 110),(R u46 Z2467 46),(R (R Z4643 u109 109) u124 124),(R (R Z5486 u109 109) u124 124)⟩,⟨(R u84 Z1002 84),Z2885,(R Z4892 u124 124),(R Z5625 u109 109)⟩,⟨(R (R (R Z1339 u74 74) u89 89) u122 122),Z3424,(R (R Z5032 u109 109) u117 117),(R Z5735 u102 102)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z7413 u28 28) u92 92),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1986 7),Z3884,(R Z5368 u102 102)⟩,⟨Z780,(R (R (R Z2586 u34 34) u54 54) u58 58),(R Z4805 u109 109),(R Z5526 u93 93)⟩,⟨Z1082,(R u57 Z3021 57),(R Z4944 u109 109),(R Z5658 u102 102)⟩,⟨(R u126 Z1539 126),Z3528,(R Z5218 u117 117),(R Z5796 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z5828 u109 109) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1606,Z3619,(R (R Z5260 u102 102) u109 109)⟩,⟨⟨(R (R (R Z545 u73 73) u79 79) u107 107),(R (R Z7738 u28 28) u92 92),(R (R (R Z545 u73 73) u79 79) u107 107),(R (R (R Z545 u73 73) u79 79) u107 107)⟩,Z2259,Z4285,(R (R Z5420 u93 93) u102 102)⟩,⟨Z864,Z2735,Z4843,(R Z5566 u93 93)⟩,⟨(R u71 Z1171 71),(R u126 Z3305 126),Z4984,Z5690⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5858 u117 117) u124 124),(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R u98 (R Z1761 u97 97) 98) u102 102),Z3776,Z5295⟩,⟨(R (R (R Z596 u74 74) u92 92) u108 108),(R u63 Z2404 63),(R Z4479 u107 107),(R Z5452 u124 124)⟩,⟨Z908,(R u63 Z2834 63),(R (R Z4874 u107 107) u124 124),(R (R Z5599 u102 102) u107 107)⟩,⟨Z1228,Z3352,(R Z5007 u102 102),(R (R (R Z5721 u102 102) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z6992 u28 28) u92 92),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1839 u34 34),Z3860,Z5347⟩,⟨(R u7 Z710 7),(R (R Z2503 u108 108) u110 110),Z4745,Z5491⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R Z2904 u54 54) u64 64),Z4924,(R (R Z5630 u109 109) u124 124)⟩,⟨(R Z1364 u28 28),Z3443,(R Z5038 u117 117),(R Z5740 u102 102)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z7568 u28 28) u92 92),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z2022 71),Z3986,(R Z5383 u107 107)⟩,⟨Z799,Z2634,Z4810,(R (R Z5530 u93 93) u124 124)⟩,⟨Z1105,(R u63 (R u57 Z3031 57) 63),Z4954,(R (R Z5672 u107 107) u109 109)⟩,⟨(R u126 Z1545 126),Z3563,(R (R Z5227 u93 93) u109 109),(R (R Z5800 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z5833 u109 109) u117 117) u124 124),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3656,(R (R Z5264 u102 102) u117 117)⟩,⟨⟨Z550,(R (R (R (R Z7764 u28 28) u92 92) u108 108) u116 116),Z550,Z550⟩,(R u46 Z2297 46),Z4319,(R (R Z5427 u93 93) u117 117)⟩,⟨(R Z887 u20 20),(R (R Z2743 u54 54) u61 61),(R (R Z4851 u102 102) u109 109),(R Z5572 u93 93)⟩,⟨Z1197,Z3318,(R Z4993 u107 107),Z5695⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z6738 u28 28) u74 74) u92 92),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1797,Z3803,Z5315⟩,⟨Z621,(R (R (R (R Z2450 u79 79) u107 107) u109 109) u127 127),(R Z4535 u102 102),(R Z5458 u102 102)⟩,⟨(R Z940 u20 20),Z2857,(R Z4880 u109 109),(R Z5603 u102 102)⟩,⟨(R u57 Z1248 57),Z3375,(R (R Z5021 u107 107) u109 109),(R (R Z5726 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R (R (R Z7133 u28 28) u74 74) u92 92) u108 108),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1893,Z3864,Z5356⟩,⟨(R u7 Z722 7),(R u57 Z2512 57),(R Z4775 u107 107),(R Z5509 u93 93)⟩,⟨Z1032,(R (R Z2927 u104 104) u116 116),(R Z4929 u109 109),Z5638⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z3471,Z5044,(R (R Z5745 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u71 Z368 71),(R (R (R Z7591 u28 28) u92 92) u101 101),(R u71 Z368 71),(R u71 Z368 71)⟩,Z2053,(R Z4042 u124 124),(R Z5391 u109 109)⟩,⟨Z803,(R (R Z2664 u116 116) u123 123),(R (R Z4818 u93 93) u109 109),(R (R Z5537 u93 93) u102 102)⟩,⟨Z1129,(R (R Z3092 u58 58) u64 64),Z4960,(R (R Z5676 u107 107) u117 117)⟩,⟨Z1554,Z3572,(R Z5239 u109 109),(R (R Z5807 u107 107) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14564 ok14564)
