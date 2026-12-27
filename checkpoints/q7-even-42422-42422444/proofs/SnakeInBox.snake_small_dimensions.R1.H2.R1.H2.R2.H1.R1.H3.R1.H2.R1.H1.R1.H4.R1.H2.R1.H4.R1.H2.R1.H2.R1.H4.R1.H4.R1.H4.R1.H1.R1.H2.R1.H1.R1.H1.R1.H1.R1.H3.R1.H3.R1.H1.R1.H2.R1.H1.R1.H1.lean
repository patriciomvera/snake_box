import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s41627 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441003) (lf 6272586616372495335436) (lf 90117)) (node (lf 10773132750418740527108) (lf 117657073123414) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 963883583311200390) (lf 100067638165556) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177901) (lf 1008918473428697164) (lf 16175177901) (lf 16175177901))) (node (node (lf 145136608681990) (lf 1116978478823964700) (lf 8560199059796312801302) (lf 145136608681990)) (node (lf 24741897609229) (lf 100066027552796) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1080962874132430900) (lf 14966972615) (lf 14966972615)) (node (lf 2007221) (lf 137997837049864) (lf 2007221) (lf 2007221))) (node (node (lf 14026940553) (lf 1035926879670681652) (lf 8781505956480817807402) (lf 14026940553)) (node (lf 1482805) (lf 864790095776448564) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 105559156588602) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 1130522263792844822) (lf 3178765) (lf 3178765))) (node (node (lf 32437539397651) (lf 105559156588555) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362592315) (lf 131952670539882) (lf 4362592315) (lf 4362592315)) (node (lf 1859683) (lf 8855401031261475225664) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 1130531062570352702) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335429) (lf 3539315) (lf 7969759128750899150860) (lf 1335429)) (node (lf 10846928735012479320070) (lf 123152013983755) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113263389532354) (lf 105565196386356) (lf 113263389532354) (lf 113263389532354)) (node (lf 16108085454) (lf 9150621005030519259220) (lf 16108085454) (lf 16108085454))) (node (node (lf 80999653353768227677749252) (lf 11275427940) (lf 8560054946807259938842) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 1080949679992553500) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085556881) (lf 105565330604086) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781943) (lf 1130488177992351752) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 954863185889493046) (lf 8781532989073698357310) (lf 14161240211)) (node (lf 4228309031) (lf 1376314) (lf 4228309031) (lf 4228309031)) (node (lf 136904298930391) (lf 112156226453562) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211543) (lf 1130525562596212762) (lf 3211543) (lf 3211543))) (node (node (lf 1279055281468424212) (lf 14228185172) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 35738356260913) (lf 864785690750566444) (lf 35738356260913) (lf 35738356260913)) (node (lf 57731273482311) (lf 1116998268758081600) (lf 57731273482311) (lf 57731273482311)) (node (lf 3293511) (lf 1130525566220091472) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 7010456383720266088468) (lf 2483101701)) (node (lf 97318121824393) (lf 774711505353801756) (lf 97318121824393) (lf 97318121824393)) (node (lf 121509793849485) (lf 12080414772) (lf 121509793849485) (lf 121509793849485)) (node (lf 1085498367919587504) (lf 9150621006130030886998) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 139275) (lf 11543863340) (lf 8560289133987883630618) (lf 139275)) (node (lf 62125695672337) (lf 136349911810076) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916739) (lf 12214681654) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 1130494775330652172) (lf 1941725) (lf 1941725))) (node (node (lf 12147925125) (lf 475147) (lf 8191327255104513048646) (lf 12147925125)) (node (lf 8120623157) (lf 14362673238) (lf 8120623157) (lf 8120623157)) (node (lf 15101305037) (lf 1117015860944044090) (lf 15101305037) (lf 15101305037)) (node (lf 3178789) (lf 1130514568285077542) (lf 3178789) (lf 3178789))) (node (node (lf 6375858207) (lf 15436177510) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 864785693569187884) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 14227947604) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391829) (lf 7010456377123196321800) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221666949) (lf 819740903416971292) (lf 6272640665065582018582) (lf 13221666949)) (node (lf 58827831894059) (lf 774704904928591900) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 8855392017465150701620) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 1117024657037197402) (lf 2023651) (lf 2023651))) (node (node (lf 1695883) (lf 819754097556504628) (lf 8560054953404329705510) (lf 1695883)) (node (lf 132504104607889) (lf 1080949679992897564) (lf 132504104607889) (lf 132504104607889)) (node (lf 9003002018649834291348) (lf 100062269751350) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260675) (lf 855765300913094676) (lf 3260675) (lf 3260675))) (node (node (lf 118209782145171) (lf 7114014731) (lf 118209782145171) (lf 118209782145171)) (node (lf 11584834534455804051498) (lf 1008923975550238806) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123710025162959) (lf 12885770304) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211569) (lf 1130534359763107882) (lf 3211569) (lf 3211569))) (node (node (lf 3422904355) (lf 963886874261880843) (lf 3422904355) (lf 3422904355)) (node (lf 116561924366530) (lf 8265105209906579554348) (lf 116561924366530) (lf 116561924366530)) (node (lf 136904835915945) (lf 15033204832) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408225) (lf 7305766411889671651336) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286727) (lf 3244399) (lf 8191048000041778364428) (lf 286727)) (node (lf 99517413531813) (lf 1080981567373705302) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 819754095341912116) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 8265105231896812109908) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1138699) (lf 98967321927732) (lf 8560289131788860375062) (lf 1138699)) (node (lf 11068316684945203691532) (lf 819740900799725596) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1712209) (lf 1116991671688314932) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 137999850315814) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 100059450884103) (lf 8191327239711350259754) (lf 1204243)) (node (lf 4094074901) (lf 1008905283852566580) (lf 4094074901) (lf 4094074901)) (node (lf 9076770979996205891734) (lf 1080969471201902650) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326221) (lf 1130493676758532122) (lf 3326221) (lf 3326221))) (node (node (lf 50031738740763) (lf 105559827677195) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148511) (lf 7084360466799689891884) (lf 34638576148511) (lf 34638576148511)) (node (lf 6913024067) (lf 1080969471202115648) (lf 6913024067) (lf 6913024067)) (node (lf 3211583) (lf 1130525565414785092) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1335431) (lf 3424633) (lf 7674638245168773726220) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 1117015861950873696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112163810721930) (lf 864790090541957172) (lf 112163810721930) (lf 112163810721930)) (node (lf 62129856913489) (lf 1035945568885227606) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 95118293082253) (lf 136350717116427) (lf 7453340374375221149722) (lf 95118293082253)) (node (lf 4228259887) (lf 7896071240443822080028) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322190992) (lf 8265006136212335362102) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147481) (lf 1130500272620437512) (lf 8121147481) (lf 8121147481))) (node (node (lf 46732801122323) (lf 1008906381418037302) (lf 8781587032269226901566) (lf 46732801122323)) (node (lf 34638307581975) (lf 123156577386554) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 1008922871206674490) (lf 15101272277) (lf 15101272277)) (node (lf 3326231) (lf 1130496975964553252) (lf 3326231) (lf 3326231))) (node (node (lf 10537361557) (lf 14362435670) (lf 10537361557) (lf 10537361557)) (node (lf 12953575601) (lf 963864884029112364) (lf 12953575601) (lf 12953575601)) (node (lf 61029808365639) (lf 13690945612) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260747) (lf 1103509466550960216) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 8560054943508725055508) (lf 4630618117)) (node (lf 128104984289445) (lf 11275567132) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912724033677) (lf 136351522422836) (lf 114912724033677) (lf 114912724033677)) (node (lf 958547) (lf 123152013983834) (lf 958547) (lf 958547))) (node (node (lf 647185) (lf 963864887586111532) (lf 8560081973902582349860) (lf 647185)) (node (lf 11216124826914795126800) (lf 8486457122796149047324) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1744981) (lf 918834385582129206) (lf 1744981) (lf 1744981)) (node (lf 7986733119) (lf 1130507969470382092) (lf 7986733119) (lf 7986733119))) (node (node (lf 117108525670533) (lf 116557292929082) (lf 8560262142076933308496) (lf 117108525670533)) (node (lf 1405189058732671028) (lf 15436415078) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 14832738461) (lf 1080990361923141690) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 1130531060959739942) (lf 3227943) (lf 3227943))) (node (node (lf 1843357) (lf 16107233392) (lf 1843357) (lf 1843357)) (node (lf 15235342531) (lf 117659287601196) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394278) (lf 123159664394326) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408215) (lf 8560027915313891016712) (lf 3408215) (lf 3408215)))) (node (node (node (lf 188423) (lf 10470121500) (lf 7453232285785140805654) (lf 188423)) (node (lf 90068884532267570048622602) (lf 7084360458003596869660) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 8486466143189543338036) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 8855473106447699329120) (lf 2056403) (lf 2056403))) (node (node (lf 1140957193) (lf 12080021511) (lf 7969849215037097885734) (lf 1140957193)) (node (lf 1080969475564830864) (lf 1116978477548781596) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 48934106488855) (lf 1116992771199811638) (lf 48934106488855) (lf 48934106488855)) (node (lf 3416479) (lf 1130517865612050452) (lf 3416479) (lf 3416479))) (node (node (lf 14563860629) (lf 136348770959418) (lf 14563860629) (lf 14563860629)) (node (lf 4362575931) (lf 1117010366607327318) (lf 4362575931) (lf 4362575931)) (node (lf 123160269340878) (lf 8486421113790339317824) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375413) (lf 1130517867491098672) (lf 3375413) (lf 3375413))) (node (node (lf 12013838499) (lf 1008922873824018516) (lf 12013838499) (lf 12013838499)) (node (lf 116561924366468) (lf 1035922479141044268) (lf 116561924366468) (lf 116561924366468)) (node (lf 136355080093864) (lf 136354475212896) (lf 136355080093864) (lf 136355080093864)) (node (lf 3375461) (lf 7453376393276635529224) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548875) (lf 3441009) (lf 7674584201973245181964) (lf 548875)) (node (lf 6641602578041397330052) (lf 126452897726554) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 58829979623499) (lf 954862082686664756) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584210991) (lf 1117009263874228308) (lf 7584210991) (lf 7584210991))) (node (node (lf 614411) (lf 1376263) (lf 6272640667264605274138) (lf 614411)) (node (lf 95119232770189) (lf 10469457948) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502292496) (lf 918834384642457654) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974903) (lf 138001997799494) (lf 974903) (lf 974903))) (node (node (lf 3422773267) (lf 864791188308672523) (lf 7969849220534656024624) (lf 3422773267)) (node (lf 99517816152213) (lf 1116991674909655092) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 14362001466) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260687) (lf 1130500273828397082) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897477251082) (lf 105562445267008) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96111964126363120197550110) (lf 8486313016404165951532) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731139264581) (lf 8855446067257749012544) (lf 57731139264581) (lf 57731139264581)) (node (lf 3547567) (lf 1130525565549002822) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3187075) (lf 8191210129628363997196) (lf 1597579)) (node (lf 819747502366670982) (lf 131948912345099) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535388921869) (lf 864790091615698996) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792662138960) (lf 1008923970986836054) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 112710479093893) (lf 94561892663303) (lf 8781505947684724785178) (lf 112710479093893)) (node (lf 7449468971) (lf 116558702215196) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 9150449851752004452406) (lf 1728595) (lf 1728595)) (node (lf 136905708437736) (lf 1130517864806744072) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10182836931262867980292) (lf 100064887128118) (lf 8781695118660283990078) (lf 10182836931262867980292)) (node (lf 105015642742935) (lf 131952670539834) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905995) (lf 117653784674362) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277083) (lf 1130514568150859812) (lf 3277083) (lf 3277083))) (node (node (lf 10537312397) (lf 15033171979) (lf 10537312397) (lf 10537312397)) (node (lf 5033730115) (lf 94565114003500) (lf 5033730115) (lf 5033730115)) (node (lf 65428391780391) (lf 13691076684) (lf 65428391780391) (lf 65428391780391)) (node (lf 3457357) (lf 1071984262515638376) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9463472261) (lf 105562444922887) (lf 8560145015501272629268) (lf 9463472261)) (node (lf 1044931881915957412) (lf 92369446535196) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707854109071898132676) (lf 918833286741590068) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 1117015860944044122) (lf 811091) (lf 811091))) (node (node (lf 647179) (lf 1008900883859898412) (lf 8781505953182282924068) (lf 647179)) (node (lf 106114751766697) (lf 963856088875843612) (lf 106114751766697) (lf 106114751766697)) (node (lf 12544308436063486623764) (lf 8265096208204882935862) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 210014640521278) (lf 1130522263121756172) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1237015) (lf 6040272907) (lf 8781650096957661364312) (lf 1237015)) (node (lf 34638710399027) (lf 1117004869049188428) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510338139) (lf 1117024657037197370) (lf 6510338139) (lf 6510338139)) (node (lf 3195179) (lf 1130507971483648042) (lf 3195179) (lf 3195179))) (node (node (lf 1843345) (lf 16643981323) (lf 1843345) (lf 1843345)) (node (lf 46734412128323) (lf 131952938975276) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076870067985174806694) (lf 131955757547606) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359067) (lf 7453232278088559411208) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1237127) (lf 85767946993675) (lf 7010528442413815775254) (lf 1237127)) (node (lf 11544125578) (lf 7896017197248293535772) (lf 11544125578) (lf 11544125578)) (node (lf 7449862223) (lf 98963160776756) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 9150666047623862812768) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 954862086109429812) (lf 7453376409769309945894) (lf 5435957257)) (node (lf 3959873587) (lf 11544100908) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 1035927976967716918) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3547567) (lf 1130493676490096662) (lf 3547567) (lf 3547567))) (node (node (lf 1220745) (lf 918839882200645639) (lf 1220745) (lf 1220745)) (node (lf 4362575925) (lf 123156577419360) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457315920) (lf 8265096213702441074752) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473719) (lf 1130534360165761072) (lf 3473719) (lf 3473719))) (node (node (lf 15235080355) (lf 1117009264881107028) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 94565114347564) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076801067) (lf 16643981412) (lf 61030076801067) (lf 61030076801067)) (node (lf 3506533) (lf 8191327221019652587528) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 7453232280287582666764) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 131948912263179) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99740291179273090748661770) (lf 98962757861428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110620845065368920025317422) (lf 9150593983432754987092) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1663115) (lf 116559507972180) (lf 8560036932408750424090) (lf 1663115)) (node (lf 130303739076749) (lf 1008892084880883740) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473473078755344) (lf 1035927976698921014) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16712130791) (lf 138004682154094) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 12214255627) (lf 8560262124484747264048) (lf 14161191059)) (node (lf 134152566636692) (lf 918834390816620598) (lf 134152566636692) (lf 134152566636692)) (node (lf 1549304248486510676) (lf 15435874362) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3195157) (lf 1130512368456482842) (lf 3195157) (lf 3195157))) (node (node (lf 85772310036618) (lf 13691314252) (lf 85772310036618) (lf 85772310036618)) (node (lf 12886466742) (lf 7084369473998944649260) (lf 12886466742) (lf 12886466742)) (node (lf 107598678058756990325784612) (lf 1035933474525855808) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162439) (lf 1130522267282505802) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 8191327223218675843084) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 131948912394247) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1495239061920104460) (lf 116560312827956) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192074417) (lf 9150593984532266614870) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7526974222789667537028) (lf 864785690750451723) (lf 8781559990880253329434) (lf 7526974222789667537028)) (node (lf 1450033) (lf 10469802012) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 12214550582) (lf 5839151171) (lf 5839151171)) (node (lf 958525) (lf 1130534357481406472) (lf 958525) (lf 958525))) (node (node (lf 99516339626131) (lf 105557411708935) (lf 8560262135479863541828) (lf 99516339626131)) (node (lf 1107986125593821334) (lf 1008911880922333248) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1558297154224275482) (lf 126450683035706) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3440925) (lf 1130496976098770982) (lf 3440925) (lf 3440925))) (node (node (lf 4228112411) (lf 819211) (lf 4228112411) (lf 4228112411)) (node (lf 5570650179) (lf 864785692495446060) (lf 5570650179) (lf 5570650179)) (node (lf 108203214755541699262988326) (lf 14227816532) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244369) (lf 6124994647185017716744) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000375941) (lf 774704907143184412) (lf 6125012669280108625942) (lf 10000375941)) (node (lf 1400875) (lf 6641602571436743295004) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 7896161325630509187124) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 1080990361923141722) (lf 2023669) (lf 2023669))) (node (node (lf 647215) (lf 1035922481624170540) (lf 8560289139485441769508) (lf 647215)) (node (lf 132503030833297) (lf 85769021243420) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834406084) (lf 8265105215404137693238) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195139) (lf 1130488178797658132) (lf 3195139) (lf 3195139))) (node (node (lf 10256777044239291965446) (lf 9328951354) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638576115755) (lf 116559507701844) (lf 34638576115755) (lf 34638576115755)) (node (lf 6376087631) (lf 12885639232) (lf 6376087631) (lf 6376087631)) (node (lf 3375405) (lf 1130522265135022122) (lf 3375405) (lf 3375405))) (node (node (lf 1335331) (lf 1008918473160097803) (lf 1335331) (lf 1335331)) (node (lf 11953868503918561476612) (lf 8486457131592242069548) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 66528037642343) (lf 15435874394) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490139) (lf 7010528434717234380808) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1188959098322862084) (lf 85771235917852) (lf 8191210135125922136086) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 8486313007608072929308) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 1008905279691817012) (lf 16040730831) (lf 16040730831)) (node (lf 958549) (lf 1080990361923174502) (lf 958549) (lf 958549))) (node (node (lf 11879456909) (lf 98962086723595) (lf 8560262118987189125158) (lf 11879456909)) (node (lf 12148170915) (lf 1008900885806055468) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 12885426234) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227913) (lf 1130507970141470742) (lf 3227913) (lf 3227913))) (node (node (lf 118757323341960) (lf 954868683447631936) (lf 118757323341960) (lf 118757323341960)) (node (lf 4094074909) (lf 1117015864165466208) (lf 4094074909) (lf 4094074909)) (node (lf 123710025179345) (lf 8265105220901695832128) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227961) (lf 1130514569895690302) (lf 3227961) (lf 3227961))) (node (node (lf 1351717) (lf 1008923973335646294) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 9150620983040286703660) (lf 118211393151171) (lf 118211393151171)) (node (lf 1630363545429098538) (lf 16107044970) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424615) (lf 5682272791614206427148) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 7010456379322219577356) (lf 155653)) (node (lf 95119098552483) (lf 1035945571099918422) (lf 95119098552483) (lf 95119098552483)) (node (lf 1035941177349128326) (lf 7896026217641687826484) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906480301) (lf 9150593979034708475980) (lf 15906480301) (lf 15906480301))) (node (node (lf 11342520453) (lf 94569274638343) (lf 8560226081394077073430) (lf 11342520453)) (node (lf 33538393350181) (lf 7822239228152575868956) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714439) (lf 1116991671688265780) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 137998105485324) (lf 2023543) (lf 2023543))) (node (node (lf 1450129) (lf 1080962875944468532) (lf 8781541985277836836906) (lf 1450129)) (node (lf 3557187621) (lf 12080971828) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061571270) (lf 1008911876090232890) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195149) (lf 1130525562327777302) (lf 3195149) (lf 3195149))) (node (node (lf 50029725442067) (lf 105562445135936) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362592311) (lf 136350717116522) (lf 4362592311) (lf 4362592311)) (node (lf 6913040483) (lf 9150548936441364922432) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 1130534361105285182) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597573) (lf 3252619) (lf 8191120057635816423436) (lf 1597573)) (node (lf 10847144907794593103878) (lf 123154631262304) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 927853687049044106) (lf 7527136372163099492404) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131957436235982) (lf 1117009263874359380) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 81000833945388945089052676) (lf 11275395178) (lf 8781415875692177211418) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 105563585773596) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178579089) (lf 7527136373262611120182) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577650871) (lf 1130493675550572552) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 963870384875814966) (lf 8191246185913173721150) (lf 7748434236364146507923)) (node (lf 4228309015) (lf 112161460944954) (lf 4228309015) (lf 4228309015)) (node (lf 15101272279) (lf 1035940071326974010) (lf 15101272279) (lf 15101272279)) (node (lf 3227927) (lf 1130531060154433562) (lf 3227927) (lf 3227927))) (node (node (lf 1279055281468424204) (lf 14227767307) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4362592305) (lf 11543199788) (lf 4362592305) (lf 4362592305)) (node (lf 61029942616135) (lf 9150666030031676768320) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 1130531063778312272) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 7969687075554907602964) (lf 4630585349)) (node (lf 128104984289447) (lf 810740302372831260) (lf 128104984289447) (lf 128104984289447)) (node (lf 130305886871693) (lf 126455917625396) (lf 130305886871693) (lf 130305886871693)) (node (lf 1085498367919390896) (lf 1080981565830152278) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 139271) (lf 954857688062918700) (lf 8560036937906308562980) (lf 139271)) (node (lf 62126769446929) (lf 7896161312436369653788) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295916691) (lf 131953610063926) (lf 14295916691) (lf 14295916691)) (node (lf 137455329968348) (lf 1130496974353940492) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 14295408773) (lf 1138746) (lf 8781650087062056714310) (lf 14295408773)) (node (lf 8120705079) (lf 1376346) (lf 8120705079) (lf 8120705079)) (node (lf 15101304989) (lf 7114358842) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 1130517866820010022) (lf 3195173) (lf 3195173))) (node (node (lf 10551960982613777399830) (lf 1106026) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15235326147) (lf 9150449846254446313516) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 131955623329876) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424597) (lf 7305604282303086018568) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221798021) (lf 864776894657298443) (lf 7010510428015306260502) (lf 13221798021)) (node (lf 58827831861283) (lf 9150359765465805717532) (lf 58827831861283) (lf 58827831861283)) (node (lf 6376005711) (lf 963869282344288308) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 1035951066443448416) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 98965375107124) (lf 8781415882289246978086) (lf 1695879)) (node (lf 864788446778294416) (lf 1116978477548732444) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1761367) (lf 1035927976699183158) (lf 1761367) (lf 1761367)) (node (lf 3285391) (lf 1130507970007253012) (lf 3285391) (lf 3285391))) (node (node (lf 963870385950048390) (lf 9329000506) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11584834534455804051482) (lf 117659019280470) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123160269340878) (lf 131954281152576) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244337) (lf 1130507971886301232) (lf 3244337) (lf 3244337))) (node (node (lf 6644129827) (lf 963886877818667092) (lf 6644129827) (lf 6644129827)) (node (lf 954875284410613892) (lf 963864885371519020) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136905372803241) (lf 126458870415456) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440993) (lf 7453340364479616499720) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548871) (lf 3285391) (lf 8781343810401557757964) (lf 548871)) (node (lf 95119098552453) (lf 1117010364392734806) (lf 95119098552453) (lf 95119098552453)) (node (lf 50033081294923) (lf 864790088797077556) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211051) (lf 8855401042256591503444) (lf 7584211051) (lf 7584211051))) (node (node (lf 106507) (lf 11275395130) (lf 8781650060673777647638) (lf 106507)) (node (lf 11068316686594672459788) (lf 8486322014807327686684) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 62128917192783) (lf 9150666023434607001652) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 138000118751274) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 100059450884107) (lf 8560262121186212380714) (lf 1543675923)) (node (lf 3557072917) (lf 98967321608244) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061472918) (lf 1116998268757737530) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162383) (lf 1130494776270176282) (lf 3162383) (lf 3162383))) (node (node (lf 50031738707987) (lf 105562445217856) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341815) (lf 98967589650476) (lf 4228341815) (lf 4228341815)) (node (lf 6913024035) (lf 1116998268757950528) (lf 6913024035) (lf 6913024035)) (node (lf 3277119) (lf 1130534361507938372) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597575) (lf 3449251) (lf 8560081960708442816524) (lf 1597575)) (node (lf 100616656707747) (lf 1117015860944044043) (lf 100616656707747) (lf 100616656707747)) (node (lf 113263322349706) (lf 8265006135112823734324) (lf 113263322349706) (lf 113263322349706)) (node (lf 62129856913457) (lf 117654858448982) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112710479126669) (lf 136350717272184) (lf 7969849208440028119066) (lf 112710479126669)) (node (lf 7449485359) (lf 8486367050803601473564) (lf 7449485359) (lf 7449485359)) (node (lf 1080978823360118928) (lf 864791190724673590) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121032793) (lf 1130507969201946632) (lf 8121032793) (lf 8121032793))) (node (node (lf 46731190509573) (lf 100064618643510) (lf 8191327250706466537534) (lf 46731190509573)) (node (lf 93696104730988573316399126) (lf 11275108410) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711885013) (lf 116554944118842) (lf 16711885013) (lf 16711885013)) (node (lf 3162395) (lf 1130500274499485732) (lf 3162395) (lf 3162395))) (node (node (lf 10537361549) (lf 737291) (lf 10537361549) (lf 10537361549)) (node (lf 12953567408) (lf 94564040261676) (lf 12953567408) (lf 12953567408)) (node (lf 61029808365607) (lf 123158993305676) (lf 61029808365607) (lf 61029808365607)) (node (lf 3293515) (lf 1130531064315183192) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483200005) (lf 3473791) (lf 7453340371076686266388) (lf 2483200005)) (node (lf 128104447385737) (lf 918826693429919772) (lf 128104447385737) (lf 128104447385737)) (node (lf 121510062301325) (lf 7822338320538517733428) (lf 121510062301325) (lf 121510062301325)) (node (lf 974947) (lf 1035951066443415642) (lf 974947) (lf 974947))) (node (node (lf 90119) (lf 94564040146951) (lf 7305766427282834440228) (lf 90119)) (node (lf 91882494649641645491191824) (lf 8855392004271011168284) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 46734814781461) (lf 8486421108292781178934) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449862207) (lf 1130512367516958732) (lf 7449862207) (lf 7449862207))) (node (node (lf 117110136348821) (lf 117656804573242) (lf 8781623070961850581072) (lf 117110136348821)) (node (lf 171531867439156) (lf 1376362) (lf 171531867439156) (lf 171531867439156)) (node (lf 1008927826794610844) (lf 1117019159478976570) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3260711) (lf 1130534359494672422) (lf 3260711) (lf 3260711))) (node (node (lf 12953297041) (lf 16107044875) (lf 12953297041) (lf 12953297041)) (node (lf 15235375299) (lf 123156845821996) (lf 15235375299) (lf 15235375299)) (node (lf 8781695141208057757862) (lf 14362116182) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424599) (lf 6272640657369000624136) (lf 3424599) (lf 3424599)))) (node (node (node (lf 319495) (lf 954848891969896476) (lf 7969741119849947774998) (lf 319495)) (node (lf 90068884532267569981440010) (lf 98966515908636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 8855401024664405458996) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 9150621011627589025888) (lf 2056371) (lf 2056371))) (node (node (lf 3288473613) (lf 12080701492) (lf 8191210143922015158310) (lf 3288473613)) (node (lf 1466419) (lf 810742502201393196) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 1008906379203444790) (lf 52232641470535) (lf 52232641470535)) (node (lf 3449251) (lf 1130525562193559572) (lf 3449251) (lf 3449251))) (node (node (lf 1237129) (lf 12886007872) (lf 1237129) (lf 1237129)) (node (lf 4094124085) (lf 126455112319066) (lf 4094124085) (lf 4094124085)) (node (lf 14967029966) (lf 8855355995265201438784) (lf 14967029966) (lf 14967029966)) (node (lf 3424565) (lf 1130522265537675312) (lf 3424565) (lf 3424565))) (node (node (lf 15235063971) (lf 1008922871206674443) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 94565114265644) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465768) (lf 15435874404) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3391845) (lf 8191246156226359771144) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286739) (lf 3457393) (lf 8560027917512914272268) (lf 286739)) (node (lf 810742502202319010) (lf 126453166162010) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 58829979639883) (lf 963869282075623476) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960551) (lf 1008922871475208276) (lf 7449960551) (lf 7449960551))) (node (node (lf 1155211) (lf 1376391) (lf 7010510430214329516058) (lf 1155211)) (node (lf 97318390243469) (lf 918820090991296540) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716465226540220432) (lf 963870381587251254) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7986798679) (lf 138002266234954) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570256915) (lf 864791193341919286) (lf 7969930285327948841008) (lf 5570256915)) (node (lf 134152566751396) (lf 100066832891958) (lf 134152566751396) (lf 134152566751396)) (node (lf 66526426882133) (lf 737338) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293455) (lf 855768599447978010) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957988797898440714) (lf 1080969471201902603) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12886466742) (lf 810742498040643628) (lf 12886466742) (lf 12886466742)) (node (lf 57731139018789) (lf 9150593972437638709312) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178821) (lf 1130531063107223622) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335443) (lf 3219847) (lf 7453376395475658784780) (lf 1335443)) (node (lf 1035920284480454790) (lf 136348770959460) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 42336231399437) (lf 8855301945472603127860) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792662138928) (lf 8486511197877514797142) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 112711552835717) (lf 94561892663307) (lf 7969885237237047148570) (lf 112711552835717)) (node (lf 4228243495) (lf 117658213859356) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 112162400469046) (lf 5839167571) (lf 5839167571)) (node (lf 136905708437720) (lf 1130525561388253192) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10182981046450943836164) (lf 1080963975456096310) (lf 7969930296323065118788) (lf 10182981046450943836164)) (node (lf 855784546461073558) (lf 12886278208) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232909840411) (lf 1080981565829988410) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326235) (lf 1130517866685792292) (lf 3326235) (lf 3326235))) (node (node (lf 14832345229) (lf 15033524320) (lf 14832345229) (lf 14832345229)) (node (lf 5570601027) (lf 1116987273641410604) (lf 5570601027) (lf 5570601027)) (node (lf 61029808136231) (lf 131955086458956) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490125) (lf 1130534363923857512) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000343173) (lf 92369446821916) (lf 8191327227616722354196) (lf 10000343173)) (node (lf 1044928033423917192) (lf 1035920283741765660) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8117504253868195217548) (lf 8486421107193269551156) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811059) (lf 7114358874) (lf 811059) (lf 811059))) (node (node (lf 253959) (lf 94567060504620) (lf 8191327236412815376420) (lf 253959)) (node (lf 132503030833321) (lf 8486466129995403804700) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308434414017740820) (lf 954863183272247350) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 210014103650366) (lf 1130525561656688652) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10256632915856606773254) (lf 9328869434) (lf 8781695132953935151192) (lf 10256632915856606773254)) (node (lf 34638710399019) (lf 963886879764824148) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510338135) (lf 112163071557696) (lf 6510338135) (lf 6510338135)) (node (lf 3244331) (lf 1130512369530224682) (lf 3244331) (lf 3244331))) (node (node (lf 1843393) (lf 16644137080) (lf 1843393) (lf 1843393)) (node (lf 55531042021443) (lf 136350985551916) (lf 55531042021443) (lf 55531042021443)) (node (lf 1908841) (lf 136353804124246) (lf 1908841) (lf 1908841)) (node (lf 3391835) (lf 7674593206973476683784) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1368199) (lf 85771235835932) (lf 8191120063133374562326) (lf 1368199)) (node (lf 94569476931722) (lf 810733700873879580) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448523) (lf 1116991671688183860) (lf 14027448523) (lf 14027448523)) (node (lf 9224480056518695862450) (lf 1117019159478976612) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436219409) (lf 954862086377865268) (lf 8560199068592405823526) (lf 5436219409)) (node (lf 3959840803) (lf 954857690277511212) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038939215151126) (lf 9150620988537844842550) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3383707) (lf 1130494776001740822) (lf 3383707) (lf 3383707))) (node (node (lf 1777813) (lf 918839882200645643) (lf 1777813) (lf 1777813)) (node (lf 4362575917) (lf 1035951070872649824) (lf 4362575917) (lf 4362575917)) (node (lf 193520556818520) (lf 954868680830386240) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522871) (lf 1130511271360757822) (lf 3522871) (lf 3522871))) (node (node (lf 12013887651) (lf 1117009263874179083) (lf 12013887651) (lf 12013887651)) (node (lf 12027736550504384708614) (lf 1116987273641754668) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61030076604459) (lf 15435907174) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539301) (lf 8560262102494514708488) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1106053) (lf 3391859) (lf 7010528436916257636364) (lf 1106053)) (node (lf 810742502202318980) (lf 131950724382810) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99740291233317385855918090) (lf 1035926877187293236) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192058063) (lf 116555346903124) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1155085) (lf 117659019599958) (lf 7010528444612839030810) (lf 1155085)) (node (lf 792728653582860428) (lf 85768618328092) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178595533) (lf 100062672142390) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712130775) (lf 1130480481410842632) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403111059) (lf 12214951990) (lf 8781623053369664536624) (lf 10403111059)) (node (lf 1499191) (lf 963870387090407478) (lf 1499191) (lf 1499191)) (node (lf 123709622509781) (lf 868410) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227925) (lf 1130514567479771162) (lf 3227925) (lf 3227925))) (node (node (lf 10403070090) (lf 13690830859) (lf 10403070090) (lf 10403070090)) (node (lf 1564854) (lf 100067101294636) (lf 1564854) (lf 1564854)) (node (lf 13134604253569890156580) (lf 8855473088855513284672) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3211591) (lf 1130525565817438282) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 3441021) (lf 8560262104693537964044) (lf 1089541)) (node (lf 97318121824421) (lf 131950724382826) (lf 97318121824421) (lf 97318121824421)) (node (lf 1495237412451287052) (lf 117659824472116) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507191877809) (lf 1080981565830103126) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7527046280383705464964) (lf 11543085063) (lf 8191327230915257237530) (lf 7527046280383705464964)) (node (lf 62126769446959) (lf 126454307012636) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839151123) (lf 123157516910646) (lf 5839151123) (lf 5839151123)) (node (lf 25502318652) (lf 1130485979237498892) (lf 25502318652) (lf 25502318652))) (node (node (lf 117110136283283) (lf 105557411708939) (lf 8781623064364780814404) (lf 117110136283283)) (node (lf 1107989974220062870) (lf 105564391424064) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1558297154224209946) (lf 7114276922) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3490077) (lf 1130500274633703462) (lf 3490077) (lf 3490077))) (node (node (lf 6375596059) (lf 1138788) (lf 6375596059) (lf 6375596059)) (node (lf 6644392003) (lf 8265006130714777223212) (lf 6644392003) (lf 6644392003)) (node (lf 131407277777095) (lf 123159530176596) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293521) (lf 7453160220494521352200) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11074117765) (lf 810733704162213916) (lf 7010456384819777716246) (lf 11074117765)) (node (lf 32438747504683) (lf 774704901707366428) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898083468) (lf 8265096207105371308084) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056437) (lf 1117019159478976602) (lf 2056437) (lf 2056437))) (node (node (lf 81605370723245044590002182) (lf 94567328989228) (lf 7010528451209908797478) (lf 81605370723245044590002182)) (node (lf 106114751733905) (lf 1008892085149630492) (lf 106114751733905) (lf 106114751733905)) (node (lf 9003002018649834406036) (lf 963870382929657910) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3219847) (lf 1130494775867523092) (lf 3219847) (lf 3219847))) (node (node (lf 84023517546408279781031942) (lf 126453166161978) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576115739) (lf 1080980470076670036) (lf 34638576115739) (lf 34638576115739)) (node (lf 6376087583) (lf 123158187999296) (lf 6376087583) (lf 6376087583)) (node (lf 3457325) (lf 1130525563669954602) (lf 3457325) (lf 3457325))) (node (node (lf 2617548835) (lf 112156897542155) (lf 2617548835) (lf 2617548835)) (node (lf 11953940561512599404548) (lf 8855392013067104190508) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642341) (lf 868442) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539291) (lf 7305676339897124077576) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1188959098322862084) (lf 85771235967004) (lf 8781505945485701529622) (lf 1188959098322862084)) (node (lf 33538393350187) (lf 810733701947621404) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893198023) (lf 8855446060660679245876) (lf 13893198023) (lf 13893198023)) (node (lf 958517) (lf 1117019159479009382) (lf 958517) (lf 958517))) (node (node (lf 14026940557) (lf 98965375369268) (lf 8560081977201117233194) (lf 14026940557)) (node (lf 12148170899) (lf 94569275146284) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 918839882200645690) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260681) (lf 1130512368188047382) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 963875882433953856) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 136350717116516) (lf 4094009373) (lf 4094009373)) (node (lf 15101321425) (lf 963875880085143616) (lf 15101321425) (lf 15101321425)) (node (lf 3277113) (lf 1130517868430622782) (lf 3277113) (lf 3277113))) (node (node (lf 55528894275619) (lf 1008923970718318603) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007486173379) (lf 1080958476085968940) (lf 127007486173379) (lf 127007486173379)) (node (lf 1630363545428901930) (lf 16643981418) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3457383) (lf 6124994649384040972300) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 286725) (lf 3506539) (lf 7453178237092054122508) (lf 286725)) (node (lf 99517145063587) (lf 1035945568885194763) (lf 99517145063587) (lf 99517145063587)) (node (lf 1035945575395639430) (lf 819754094268170292) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131957301805228) (lf 1117004865827799116) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 11342585993) (lf 94569274638347) (lf 8191327228716233981974) (lf 11342585993)) (node (lf 26941055082509) (lf 7896026204447548293148) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1035926877456089140) (lf 16040845519) (lf 16040845519)) (node (lf 991351) (lf 137999045009434) (lf 991351) (lf 991351))) (node (node (lf 1712273) (lf 1116991671687872523) (lf 7969903260431649685546) (lf 1712273)) (node (lf 3557187605) (lf 918833291304992820) (lf 3557187605) (lf 3557187605)) (node (lf 8191327264458147414166) (lf 105559827677242) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244301) (lf 1130531059885998102) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 1008911876090232843) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592287) (lf 6715425585324827770924) (lf 4362592287) (lf 4362592287)) (node (lf 7181475939) (lf 1035933474257322048) (lf 7181475939) (lf 7181475939)) (node (lf 3506491) (lf 1130512371275055172) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1138823) (lf 3375481) (lf 8560054939110678544396) (lf 1138823)) (node (lf 10847144912192639614982) (lf 123154631311456) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 927853687049044106) (lf 7822284277342989189172) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040902862) (lf 9150666041026793046100) (lf 16040902862) (lf 16040902862))) (node (node (lf 81000834017446539126980612) (lf 11275427946) (lf 7231979445490303877146) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 7527136358968959959068) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353681) (lf 7896071254737473241142) (lf 132506252353681) (lf 132506252353681)) (node (lf 2039929) (lf 1130494775062216712) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 100061598367755) (lf 7969903271426765963326) (lf 1220629)) (node (lf 3691307031) (lf 116559507521594) (lf 3691307031) (lf 3691307031)) (node (lf 16711885015) (lf 112157300195386) (lf 16711885015) (lf 16711885015)) (node (lf 3277079) (lf 1130534358689366042) (lf 3277079) (lf 3277079))) (node (node (lf 10478020865789331144716) (lf 14228217940) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575921) (lf 918828887084318764) (lf 4362575921) (lf 4362575921)) (node (lf 61029942616103) (lf 116561923440716) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 1130534362313244752) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 8781343814799604269076) (lf 1409392645)) (node (lf 128104447402121) (lf 92369446191132) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510062301381) (lf 12080463924) (lf 121510062301381) (lf 121510062301381)) (node (lf 1085498367650955440) (lf 1117010363385987158) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 253969) (lf 954857688331354156) (lf 7453250307880231714852) (lf 253969)) (node (lf 11215908654132681342992) (lf 8265096193911231774748) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134467) (lf 136351656640566) (lf 14430134467) (lf 14430134467)) (node (lf 7986864223) (lf 1130500272888872972) (lf 7986864223) (lf 7986864223))) (node (node (lf 14295670933) (lf 112155286781963) (lf 8781695123058330501190) (lf 14295670933)) (node (lf 8120705077) (lf 15033761888) (lf 8120705077) (lf 8120705077)) (node (lf 14832804045) (lf 136347495727162) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 1130522264866586662) (lf 3162407) (lf 3162407))) (node (node (lf 1286289) (lf 868363) (lf 1286289) (lf 1286289)) (node (lf 13624729795) (lf 112161729380396) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 136353669906516) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490133) (lf 7969687068957837836296) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7231862348606289805445) (lf 864776899690758172) (lf 7231871356900223533078) (lf 7231862348606289805445)) (node (lf 90067113590792198824411146) (lf 6715425576528734748700) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 8265105214304626065460) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 1080987063388242016) (lf 2023603) (lf 2023603))) (node (node (lf 113259362467974) (lf 864790088797028363) (lf 7305766428382346068006) (lf 113259362467974)) (node (lf 1080961228892078224) (lf 1035913683316555804) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232775721031) (lf 100062672404534) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 1130512368053829652) (lf 3318163) (lf 3318163))) (node (node (lf 1237141) (lf 131948912001035) (lf 1237141) (lf 1237141)) (node (lf 11584834534455803985946) (lf 117659019329622) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15034212566) (lf 136352327729216) (lf 15034212566) (lf 15034212566)) (node (lf 3309873) (lf 1130512369932877872) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 116554273030155) (lf 11208532131) (lf 11208532131)) (node (lf 112163408068740) (lf 9150548925446248644652) (lf 112163408068740) (lf 112163408068740)) (node (lf 136355549880550) (lf 15033253984) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490145) (lf 7969849198544423469064) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155659) (lf 3375473) (lf 6272631652368769122316) (lf 155659)) (node (lf 99517145063557) (lf 123151745499147) (lf 99517145063557) (lf 99517145063557)) (node (lf 58829174317131) (lf 12080070708) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584211047) (lf 9150548947436481200212) (lf 7584211047) (lf 7584211047))) (node (node (lf 221195) (lf 11275427898) (lf 8781695096670051434518) (lf 221195)) (node (lf 97318390292645) (lf 9150404801462079504412) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 864791188308705334) (lf 62128917192781) (lf 62128917192781)) (node (lf 974951) (lf 138000521404464) (lf 974951) (lf 974951))) (node (node (lf 1812111379) (lf 100064886734902) (lf 8781650071668893925418) (lf 1812111379)) (node (lf 33538661720085) (lf 98967321657396) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 13690830906) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211535) (lf 765696606900404250) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 1035933476740448320) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341807) (lf 810742496966901804) (lf 4228341807) (lf 4228341807)) (node (lf 15504007363) (lf 1008911876358930496) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 1130514570432561222) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3473785) (lf 7453340366678639755276) (lf 1204363)) (node (lf 127005875314855) (lf 7114358795) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 864790091213045812) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 1080981565830021206) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112711552868493) (lf 810742500255236140) (lf 8191210137324945391642) (lf 112711552868493)) (node (lf 3154468903) (lf 8855301932278463594524) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898670224) (lf 864791191127326774) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13872496543863466164312) (lf 1130512367248523272) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 46732801187861) (lf 100064887078966) (lf 8560262132181328658494) (lf 46732801187861)) (node (lf 105015642841255) (lf 126455112319034) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950553) (lf 1035944469373550650) (lf 16711950553) (lf 16711950553)) (node (lf 3195163) (lf 1130507971080994852) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 1138778) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 1008900880973905964) (lf 1597507) (lf 1597507)) (node (lf 56631493189671) (lf 13691027532) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342667) (lf 1130531064717836382) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630683653) (lf 3506559) (lf 7969849205141493235732) (lf 4630683653)) (node (lf 128104984289417) (lf 954855490448949276) (lf 128104984289417) (lf 128104984289417)) (node (lf 121509793800333) (lf 7896125296833490157620) (lf 121509793800333) (lf 121509793800333)) (node (lf 974931) (lf 123152416637018) (lf 974931) (lf 974931))) (node (node (lf 253963) (lf 94567060422700) (lf 7453340379872779288612) (lf 253963)) (node (lf 11216124835161333678096) (lf 9150539909450900865052) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48933972254741) (lf 918834386655871030) (lf 48933972254741) (lf 48933972254741)) (node (lf 210014640652382) (lf 1130514566540247052) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 117110136283269) (lf 117653516009483) (lf 8781695128555888640080) (lf 117110136283269)) (node (lf 171531867521078) (lf 16107503728) (lf 171531867521078) (lf 171531867521078)) (node (lf 1826911) (lf 131948912394298) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 1130500274902138922) (lf 3309863) (lf 3309863))) (node (node (lf 15101075613) (lf 16107266160) (lf 15101075613) (lf 15101075613)) (node (lf 8338874188302428700867) (lf 11543543852) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 126458199326806) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490135) (lf 7010510420318724866056) (lf 3490135) (lf 3490135)))) (node (node (node (lf 581639) (lf 954848892238331932) (lf 8191102048734865047574) (lf 581639)) (node (lf 11544125602) (lf 7527082315773431414812) (lf 11544125602) (lf 11544125602)) (node (lf 6375989319) (lf 9150548929844295155764) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 1080987063388291168) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 12080021515) (lf 8781505954281794551846) (lf 5435957261)) (node (lf 3691421747) (lf 94569274753068) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 9150593966940080570422) (lf 47834326425623) (lf 47834326425623)) (node (lf 3482023) (lf 1130534358286712852) (lf 3482023) (lf 3482023))) (node (node (lf 1777815) (lf 12885426187) (lf 1777815) (lf 1777815)) (node (lf 4094124077) (lf 11275157594) (lf 4094124077) (lf 4094124077)) (node (lf 1843297) (lf 9150503900445091135552) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 1130525564072607792) (lf 3522869) (lf 3522869))) (node (node (lf 11476983971) (lf 1008922874092453972) (lf 11476983971) (lf 11476983971)) (node (lf 56630687883331) (lf 1116987273641672748) (lf 56630687883331) (lf 56630687883331)) (node (lf 136355549880488) (lf 868452) (lf 136355549880488) (lf 136355549880488)) (node (lf 3424613) (lf 8781541966586139164680) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 6272640659568023879692) (lf 548883)) (node (lf 774711505958748292) (lf 7114276871) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 58829979607107) (lf 98962086772788) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449960527) (lf 8486511196778003169364) (lf 7449960527) (lf 7449960527))) (node (node (lf 1269899) (lf 1376395) (lf 7969741122048971030554) (lf 1269899)) (node (lf 130304007577765) (lf 954848888547131420) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901350691461298487312) (lf 100061598400566) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986798647) (lf 138002668888144) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 12214255623) (lf 8560226095687728234544) (lf 10134659219)) (node (lf 134152566751380) (lf 864791195288076342) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769431) (lf 15033172026) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326223) (lf 1130507970409906202) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897410068490) (lf 1116998268757737483) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12886466742) (lf 9150395803058917769260) (lf 12886466742) (lf 12886466742)) (node (lf 13134604255219359170628) (lf 105560230625344) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3195205) (lf 1130534361642156102) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 3375485) (lf 8781559983183671934988) (lf 1597587)) (node (lf 8486322021408760414342) (lf 126450951569415) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388872717) (lf 9150449850652492824628) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792259289136) (lf 1008923971389489238) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 112711552966797) (lf 94567328596012) (lf 8781541976481743814682) (lf 112711552966797)) (node (lf 7449468967) (lf 10469720092) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 116560447045686) (lf 6107603027) (lf 6107603027)) (node (lf 1121531563521933528) (lf 1103509461182251016) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12147925139) (lf 1116992771199516683) (lf 8560226106682844512324) (lf 12147925139)) (node (lf 1107989974220161190) (lf 918839888374759488) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 50033349713947) (lf 1117010363385823290) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375389) (lf 1130525563267301412) (lf 3375389) (lf 3375389))) (node (node (lf 990878240020267148) (lf 819207) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033746499) (lf 105564659515436) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798918) (lf 136353133035596) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178833) (lf 6124949611188743929864) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074084997) (lf 92369446854684) (lf 8560262109091584475156) (lf 11074084997)) (node (lf 1044931881915957384) (lf 1080956280015552540) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8707800064226900869260) (lf 8855355988668131672116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 136347495727194) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 94564711235595) (lf 8560262117887677497380) (lf 385055)) (node (lf 106114751766673) (lf 963856089278496796) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308436063486509076) (lf 954863183674900534) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3162371) (lf 1130534357749841932) (lf 3162371) (lf 3162371))) (node (node (lf 10256777031044682629126) (lf 123154631229498) (lf 8781695136252470034526) (lf 10256777031044682629126)) (node (lf 34638710399003) (lf 1008922876038611028) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510338079) (lf 116561118134336) (lf 6510338079) (lf 6510338079)) (node (lf 3260715) (lf 1130514568553513002) (lf 3260715) (lf 3260715))) (node (node (lf 15101075601) (lf 112156226453515) (lf 15101075601) (lf 15101075601)) (node (lf 55531042086981) (lf 8265096202707324796972) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 15033172058) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440987) (lf 8191102041038283653128) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1630343) (lf 1008892087766876188) (lf 7453340372176197894166) (lf 1630343)) (node (lf 11476942986) (lf 8264952078723155656732) (lf 11476942986) (lf 11476942986)) (node (lf 14027448519) (lf 1008905279289163828) (lf 14027448519) (lf 14027448519)) (node (lf 991349) (lf 136347495776356) (lf 991349) (lf 991349))) (node (node (lf 9731940489) (lf 963869285364187188) (lf 8781559997477323096102) (lf 9731940489)) (node (lf 3959840787) (lf 963864889532268588) (lf 3959840787) (lf 3959840787)) (node (lf 103367511405016791359471638) (lf 1080963973644107830) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178761) (lf 1130496975025029142) (lf 3178761) (lf 3178761))) (node (node (lf 14563844233) (lf 918839886428602432) (lf 14563844233) (lf 14563844233)) (node (lf 4362575901) (lf 123156577468512) (lf 4362575901) (lf 4362575901)) (node (lf 193520556818512) (lf 8486457142587358347328) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178809) (lf 1130512370872401982) (lf 3178809) (lf 3178809))) (node (node (lf 15235113123) (lf 1117009265149542484) (lf 15235113123) (lf 15235113123)) (node (lf 12027736550504854511622) (lf 1035922479409578028) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 58830516477995) (lf 131956831289446) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359079) (lf 8781623031379431981064) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 7305676342096147333132) (lf 1138821)) (node (lf 1368103) (lf 136347495645195) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 98963160514612) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436235982) (lf 1117009263874310228) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 24740152582149) (lf 11275427930) (lf 7453250302382673575962) (lf 24740152582149)) (node (lf 1062946280693907620) (lf 1035913683047759900) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353743) (lf 1080963973643714614) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130743) (lf 1130484879457419272) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 918834388870463542) (lf 7969876249829001691198) (lf 12013723795)) (node (lf 3691405351) (lf 100066833154102) (lf 3691405351) (lf 3691405351)) (node (lf 136903762043093) (lf 16107044922) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277077) (lf 1130517866014703642) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 13691347020) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 819749697295401004) (lf 1581121) (lf 1581121)) (node (lf 13134604255219358924836) (lf 9150620994035402981440) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3227975) (lf 1130531063375659082) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 3473789) (lf 8560289126291302236172) (lf 872488965)) (node (lf 92919941079177) (lf 136348770959466) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082829) (lf 12080332852) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789224625) (lf 1117010363385938006) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7527046286980976582794) (lf 11543830572) (lf 8560262112390119358490) (lf 7527046286980976582794)) (node (lf 35737416605713) (lf 10469851164) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107586579) (lf 12214632502) (lf 6107586579) (lf 6107586579)) (node (lf 2056429) (lf 1130488178260787212) (lf 2056429) (lf 2056429))) (node (node (lf 12147990677) (lf 105562444922938) (lf 8560199086184591867974) (lf 12147990677)) (node (lf 9076653868811560468630) (lf 13691584588) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558295504352788506) (lf 131948912263226) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522845) (lf 1130507971215212582) (lf 3522845) (lf 3522845))) (node (node (lf 4228112407) (lf 15436144742) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 864785693166534700) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777063) (lf 14227898452) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342673) (lf 8191029983444245594120) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221601413) (lf 819740903148535836) (lf 8191048005539336503318) (lf 13221601413)) (node (lf 58827831877675) (lf 7084324429206577840156) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 954862083760619572) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 131948912394330) (lf 2007219) (lf 2007219))) (node (node (lf 1187979) (lf 1080958477897957420) (lf 7305676356389798494246) (lf 1187979)) (node (lf 132504104607913) (lf 8486511165991677591580) (lf 132504104607913) (lf 132504104607913)) (node (lf 9002984002601856041108) (lf 9150548930943806783542) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227907) (lf 1130496974890811412) (lf 3227907) (lf 3227907))) (node (node (lf 12282159251) (lf 7114014727) (lf 12282159251) (lf 12282159251)) (node (lf 34638576050203) (lf 1117009267095699540) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376054863) (lf 12885721152) (lf 6376054863) (lf 6376054863)) (node (lf 3522861) (lf 1130531061228175402) (lf 3522861) (lf 3522861))) (node (node (lf 2885984291) (lf 1117004867103031372) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 9150539918246993887276) (lf 117111747289283) (lf 117111747289283)) (node (lf 136905372803303) (lf 16107044954) (lf 136905372803303) (lf 136905372803303)) (node (lf 3318163) (lf 8560054936911655288840) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188959098322862084) (lf 1080949681536499740) (lf 7674728322658879438870) (lf 1188959098322862084)) (node (lf 26941055131661) (lf 8855247889082935050268) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 9150593965840568942644) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 9150666050922397696102) (lf 2040053) (lf 2040053))) (node (node (lf 1187977) (lf 1008905281906409524) (lf 7305766430581369323562) (lf 1187977)) (node (lf 12282388643) (lf 1080958479844114476) (lf 12282388643) (lf 12282388643)) (node (lf 119311441649815) (lf 954868679756480570) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293449) (lf 1130514567211335702) (lf 3293449) (lf 3293449))) (node (node (lf 32437673631771) (lf 963875879145439243) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 126455112351846) (lf 1564735) (lf 1564735)) (node (lf 15101272273) (lf 8486466149786613104704) (lf 15101272273) (lf 15101272273)) (node (lf 3309881) (lf 1130522266477199422) (lf 3309881) (lf 3309881))) (node (node (lf 55528894341157) (lf 1008923973604081750) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 819754092120686644) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630361895557480490) (lf 136355548954736) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359083) (lf 6272568601973985820684) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 548869) (lf 3162479) (lf 7969687071156861091852) (lf 548869)) (node (lf 99517413499043) (lf 117657073172566) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575865442438) (lf 8264961099116549947444) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1957999) (lf 963886874530332756) (lf 1957999) (lf 1957999))) (node (node (lf 756683911430455428) (lf 94569275416620) (lf 8560262110191096102934) (lf 756683911430455428)) (node (lf 11068316686594672508964) (lf 8264961085922410414108) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8781650092566125297862) (lf 9150620987438333214772) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147495) (lf 137999716098084) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 1116991672963498036) (lf 8560226092389193351210) (lf 14027202705)) (node (lf 4094074917) (lf 954862088324022324) (lf 4094074917) (lf 4094074917)) (node (lf 9076798002144061571222) (lf 105560230330426) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293453) (lf 1130534358420930582) (lf 3293453) (lf 3293453))) (node (node (lf 50029859659795) (lf 1008911878976176192) (lf 50029859659795) (lf 50029859659795)) (node (lf 34638576148527) (lf 810742494819418156) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181492323) (lf 105560230543424) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 1130517868833275972) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204359) (lf 3408249) (lf 8781415867995595816972) (lf 1204359)) (node (lf 10847144912193109417990) (lf 1080987063388209163) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 113263389532298) (lf 7896071253637961613364) (lf 113263389532298) (lf 113263389532298)) (node (lf 1974385) (lf 117654455795798) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017453136398098442) (lf 131952670761072) (lf 7305766421785276301338) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 7822284264148849655836) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898670284) (lf 864791190053584950) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121147497) (lf 1130496974085505032) (lf 8121147497) (lf 8121147497))) (node (node (lf 46731190509587) (lf 100064886997046) (lf 8560226103384309628990) (lf 46731190509587)) (node (lf 34638307680295) (lf 11275026490) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930389) (lf 1117004865827602490) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293463) (lf 1130494776941264932) (lf 3293463) (lf 3293463))) (node (node (lf 1279055281468375052) (lf 14362402902) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1441187619047702576) (lf 954857684640153644) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 57731273252903) (lf 117661435084876) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244363) (lf 1130525566756962392) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 7453250299084138692628) (lf 2483134469)) (node (lf 97318121808009) (lf 864783497901375516) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323589) (lf 131953475846196) (lf 130306155323589) (lf 130306155323589)) (node (lf 1085497268139327664) (lf 9150666042126304673878) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 385041) (lf 963864887317676076) (lf 8560054952304818077732) (lf 385041)) (node (lf 11216124835161333678124) (lf 954848889621086236) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430134419) (lf 7896125297933001785398) (lf 14430134419) (lf 14430134419)) (node (lf 7986864191) (lf 855760902866583564) (lf 7986864191) (lf 7986864191))) (node (node (lf 99516339626117) (lf 112159514787898) (lf 8781695125257353756746) (lf 99516339626117)) (node (lf 171528109342772) (lf 1376356) (lf 171528109342772) (lf 171528109342772)) (node (lf 14832803997) (lf 126450951569466) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 1130525563401519142) (lf 3211559) (lf 3211559))) (node (node (lf 1581213) (lf 1138794) (lf 1581213) (lf 1581213)) (node (lf 14161600707) (lf 116559775957036) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 14362034262) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359063) (lf 8781343808202534502408) (lf 3359063) (lf 3359063)))) (node (node (node (lf 73735) (lf 10470088732) (lf 7305658333195195957270) (lf 73735)) (node (lf 90068884478223274941366282) (lf 810733698726395932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 963869283015376948) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 1117015860944076896) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 864790093830291508) (lf 7453340380972290916390) (lf 1187857)) (node (lf 1080969475564863632) (lf 8855473069064303984668) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232775720983) (lf 1080963973643976758) (lf 52232775720983) (lf 52232775720983)) (node (lf 3350935) (lf 1130514567077117972) (lf 3350935) (lf 3350935))) (node (node (lf 10134659209) (lf 136347495383051) (lf 10134659209) (lf 10134659209)) (node (lf 11584825526706189451290) (lf 1080981569588297814) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15034212558) (lf 7896125303430559924288) (lf 15034212558) (lf 15034212558)) (node (lf 3326257) (lf 1130514568956166192) (lf 3326257) (lf 3326257))) (node (node (lf 11476967587) (lf 116557561413716) (lf 11476967587) (lf 11476967587)) (node (lf 116561454579844) (lf 1008900880974168108) (lf 116561454579844) (lf 116561454579844)) (node (lf 131957033582760) (lf 131956428636256) (lf 131957033582760) (lf 131957033582760)) (node (lf 3514795) (lf 8781505937789120135176) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3408241) (lf 7453223273088327909388) (lf 286731)) (node (lf 99517413499013) (lf 123154631229530) (lf 99517413499013) (lf 99517413499013)) (node (lf 50032947060803) (lf 918833285130829876) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856897071) (lf 1008922871206723668) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 352267) (lf 105564391694400) (lf 6272631660065350516762) (lf 352267)) (node (lf 97318390292621) (lf 864776894657544220) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192721) (lf 12214288438) (lf 62128917192721) (lf 62128917192721)) (node (lf 974935) (lf 138001460928574) (lf 974935) (lf 974935))) (node (node (lf 1812127763) (lf 864791193073483830) (lf 8781695107665167712298) (lf 1812127763)) (node (lf 93091568025196665124454420) (lf 1080962877890625588) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 14227767354) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 1130496975293464602) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 105560230330375) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341791) (lf 810742497637990444) (lf 4228341791) (lf 4228341791)) (node (lf 15504007331) (lf 1008911876761583680) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 1130517868967493702) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 3506553) (lf 7969849200743446724620) (lf 1335435)) (node (lf 127005875298467) (lf 9329000548) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 8486367063997741006900) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454063665) (lf 1117010363385856086) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 95118293049477) (lf 819749699509993516) (lf 8560145018799807512602) (lf 95118293049477)) (node (lf 4228243499) (lf 9150449837458353291292) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898653840) (lf 8855301946572114755638) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 136905775456473) (lf 1130514566271811592) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 46732801122309) (lf 1035927979182309430) (lf 8781650082664010203198) (lf 46732801122309)) (node (lf 100617327796375) (lf 11275157562) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454570708) (lf 1117009263874179130) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244315) (lf 1130512369127571492) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230797) (lf 15033491552) (lf 121506572230797) (lf 121506572230797)) (node (lf 4765294659) (lf 94564711350316) (lf 4765294659) (lf 4765294659)) (node (lf 65428391780423) (lf 126457528238156) (lf 65428391780423) (lf 65428391780423)) (node (lf 3375437) (lf 1130534363252768862) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630814725) (lf 3539327) (lf 8191210134026410508308) (lf 4630814725)) (node (lf 792726454291169416) (lf 1008898685977493532) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130305886822541) (lf 8265060178308352278580) (lf 130305886822541) (lf 130305886822541)) (node (lf 974899) (lf 1080987063388209242) (lf 974899) (lf 974899))) (node (node (lf 385035) (lf 94567328858156) (lf 7969849213937586257956) (lf 385035)) (node (lf 11216124835161333661712) (lf 8265105201110486532124) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12544308436063486623812) (lf 9150503894947532996662) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 210014640652350) (lf 1130517865075179532) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 7822230220957683957892) (lf 9060433978) (lf 8560289168072744091736) (lf 7822230220957683957892)) (node (lf 171531867521076) (lf 16644374648) (lf 171531867521076) (lf 171531867521076)) (node (lf 53332690034775) (lf 136347495776314) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162411) (lf 855777395541000234) (lf 3162411) (lf 3162411))) (node (node (lf 1581201) (lf 16644104312) (lf 1581201) (lf 1581201)) (node (lf 1613893) (lf 126455380754476) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 14362165334) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277145) (lf 7305658325498614562824) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1122439) (lf 963856091224653852) (lf 8781397859094644441110) (lf 1122439)) (node (lf 94569476931722) (lf 7822230220953321111580) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731143) (lf 1008905279020679220) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 1117015860944126048) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 12080734260) (lf 7674728331454972461094) (lf 3288473609)) (node (lf 3959857203) (lf 864785697729937452) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 100062672486454) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 1130488178931875862) (lf 3514795) (lf 3514795))) (node (node (lf 14563860617) (lf 12886040640) (lf 14563860617) (lf 14563860617)) (node (lf 4094124061) (lf 131952670539866) (lf 4094124061) (lf 4094124061)) (node (lf 53332690018385) (lf 7896161332227578953792) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424567) (lf 1130531061630828592) (lf 3424567) (lf 3424567))) (node (node (lf 12013854883) (lf 116557561495636) (lf 12013854883) (lf 12013854883)) (node (lf 12027664488512300269574) (lf 1008900881645305900) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61030076801099) (lf 16107044964) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457381) (lf 7969930263337716285448) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548899) (lf 3506545) (lf 7010510422517748121612) (lf 548899)) (node (lf 810740302977712260) (lf 9329000538) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 99739700883462732043010058) (lf 1008905279020417076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927759) (lf 8855446078252865290324) (lf 7449927759) (lf 7449927759))) (node (node (lf 1400971) (lf 116559507939412) (lf 8191102050933888303130) (lf 1400971)) (node (lf 130304007577741) (lf 963856087936090140) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716473473078771728) (lf 100062269489206) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986667575) (lf 138003608412254) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 12214919222) (lf 8191327243009885143088) (lf 10403094675)) (node (lf 1098977826827436180) (lf 12215189558) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769429) (lf 819258) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178773) (lf 1130511268944838682) (lf 3178773) (lf 3178773))) (node (node (lf 10470252682) (lf 1116998270033264704) (lf 10470252682) (lf 10470252682)) (node (lf 1573055) (lf 819749694074175532) (lf 1573055) (lf 1573055)) (node (lf 13134604255219359170596) (lf 1116998268758032448) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3293509) (lf 1130517869235929162) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597603) (lf 3391869) (lf 8560226075896518934540) (lf 1597603)) (node (lf 1035927981128999046) (lf 126453166194790) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1495239061920104516) (lf 112162266251316) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192074449) (lf 8855446079352376918102) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6346382602072256233604) (lf 864785690750451719) (lf 7969903251635556663322) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 123155772080156) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 117659958689846) (lf 6107619411) (lf 6107619411)) (node (lf 136905574121688) (lf 1130531058946473992) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 14295408787) (lf 1116992772475125814) (lf 8191327254005001420868) (lf 14295408787)) (node (lf 1107989974220161174) (lf 954868685393788992) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1558297154224275530) (lf 123151745499194) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391773) (lf 1130534359360454692) (lf 3391773) (lf 3391773))) (node (node (lf 2080595991) (lf 1106020) (lf 2080595991) (lf 2080595991)) (node (lf 5570617411) (lf 7896071249239915102252) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798886) (lf 117661971955796) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211601) (lf 6272523563778688778248) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221568645) (lf 774704900767711243) (lf 8560289130689348747284) (lf 13221568645)) (node (lf 1044931881915941000) (lf 1116985077034582044) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8707854109071898132620) (lf 9150503893848021368884) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13651122103079349665842) (lf 126450951569498) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 647199) (lf 94567328940076) (lf 8781623046772594769956) (lf 647199)) (node (lf 132504104607917) (lf 9150548916650155622428) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307530437) (lf 963870381855916086) (lf 119311307530437) (lf 119311307530437)) (node (lf 3187075) (lf 1130485979774369812) (lf 3187075) (lf 3187075))) (node (node (lf 10256777044238822162438) (lf 6711361547) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 33539064422427) (lf 116559507652692) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376087639) (lf 117660629778496) (lf 6376087639) (lf 6376087639)) (node (lf 3309867) (lf 1130517867088445482) (lf 3309867) (lf 3309867))) (node (node (lf 123158188490896) (lf 112159514902604) (lf 123158188490896) (lf 123158188490896)) (node (lf 55531042021381) (lf 954857685714108460) (lf 55531042021381) (lf 55531042021381)) (node (lf 66527500755045) (lf 819290) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473755) (lf 8781397851398063046664) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122313) (lf 85768618082315) (lf 7969849206241004863510) (lf 1122313)) (node (lf 1417261) (lf 810733701544968220) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 8486511179185817124916) (lf 14966989007) (lf 14966989007)) (node (lf 958565) (lf 1117024657037197412) (lf 958565) (lf 958565))) (node (node (lf 1187981) (lf 963869285632622644) (lf 8191327237512327004198) (lf 1187981)) (node (lf 12282405043) (lf 94569275015212) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 1116992771199942710) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211529) (lf 1130500273559961622) (lf 3211529) (lf 3211529))) (node (node (lf 1777801) (lf 954868679756480523) (lf 1777801) (lf 1777801)) (node (lf 4094074925) (lf 1080987067146436704) (lf 4094074925) (lf 4094074925)) (node (lf 193520556769360) (lf 8855392024062220468288) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211577) (lf 909831586185822270) (lf 3211577) (lf 3211577))) (node (node (lf 8338730055520019054755) (lf 117656804606038) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 8855473077860397006892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098570) (lf 136354877866086) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408231) (lf 6272559594774731063308) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204357) (lf 3473779) (lf 7453250294686092181516) (lf 1204357)) (node (lf 56628540203047) (lf 136348770959450) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813212455107) (lf 1080962874132086836) (lf 113813212455107) (lf 113813212455107)) (node (lf 16108085478) (lf 8855473099850629562452) (lf 16108085478) (lf 16108085478))) (node (node (lf 42334217805837) (lf 123156577738848) (lf 7969759136447480545306) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 85769020981276) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132506252353741) (lf 1116992771199549494) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577781975) (lf 1130485978969063432) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 954863185621057590) (lf 8560172060188781084734) (lf 12013756563)) (node (lf 3691405335) (lf 100066833285174) (lf 3691405335) (lf 3691405335)) (node (lf 14564384981) (lf 16643981370) (lf 14564384981) (lf 14564384981)) (node (lf 3162391) (lf 1130522264061280282) (lf 3162391) (lf 3162391))) (node (node (lf 15944730714125) (lf 14227767303) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592317) (lf 8855256905078282829868) (lf 4362592317) (lf 4362592317)) (node (lf 1892455) (lf 1080969471202246720) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 1130534361910591562) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 3506557) (lf 8559964871516177481748) (lf 1409359877)) (node (lf 128104447402149) (lf 1117024658312331376) (lf 128104447402149) (lf 128104447402149)) (node (lf 112713566560397) (lf 123157382692916) (lf 112713566560397) (lf 112713566560397)) (node (lf 1085498367919587536) (lf 8855473100950141190230) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7527046286980775231620) (lf 11543085067) (lf 8781623041275036631066) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 131951865233436) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430150867) (lf 126456051843126) (lf 14430150867) (lf 14430150867)) (node (lf 2056413) (lf 1130493675819008012) (lf 2056413) (lf 2056413))) (node (node (lf 14295474325) (lf 1105978) (lf 8781560015069509140550) (lf 14295474325)) (node (lf 4362526773) (lf 14228455508) (lf 4362526773) (lf 4362526773)) (node (lf 15101305045) (lf 136347495645242) (lf 15101305045) (lf 15101305045)) (node (lf 3522847) (lf 1130512369261789222) (lf 3522847) (lf 3522847))) (node (node (lf 6375596055) (lf 15435874315) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 8486367059599694495788) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 126458065109076) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375445) (lf 6125012661583527231496) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074183301) (lf 819740897712504843) (lf 8559982887014198624278) (lf 11074183301)) (node (lf 32438747488291) (lf 94568469331996) (lf 32438747488291) (lf 32438747488291)) (node (lf 5436465227) (lf 8486457135990288580660) (lf 5436465227) (lf 5436465227)) (node (lf 2056439) (lf 136347495776346) (lf 2056439) (lf 2056439))) (node (node (lf 1695889) (lf 1116987274916986924) (lf 7969759143044550311974) (lf 1695889)) (node (lf 132503030800529) (lf 9150593952646429409308) (lf 132503030800529) (lf 132503030800529)) (node (lf 9003002017000365523092) (lf 1008906378532306998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 1130500273425743892) (lf 3252619) (lf 3252619))) (node (node (lf 14429905047) (lf 9060565050) (lf 14429905047) (lf 14429905047)) (node (lf 32439015923739) (lf 117659019198550) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376054815) (lf 126456722931776) (lf 6376054815) (lf 6376054815)) (node (lf 3178801) (lf 1071950177655177258) (lf 3178801) (lf 3178801))) (node (node (lf 2886000675) (lf 963886877550231636) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 963864884297777196) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789404841) (lf 16643981402) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375457) (lf 7969786148149640167432) (lf 3375457) (lf 3375457)))) (node (node (node (lf 145136138895364) (lf 1116978477548142603) (lf 8560172038198548529174) (lf 145136138895364)) (node (lf 33538124898341) (lf 9150395794262824747036) (lf 33538124898341) (lf 33538124898341)) (node (lf 16040714443) (lf 98963160858676) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 1117024657037197418) (lf 2007253) (lf 2007253))) (node (node (lf 11879456905) (lf 98965375451188) (lf 7453340383171314171946) (lf 11879456905)) (node (lf 12282388627) (lf 98967321264180) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 963875879145439290) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326217) (lf 1130517865746268182) (lf 3326217) (lf 3326217))) (node (node (lf 50029859676187) (lf 963875882702389312) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738356244535) (lf 1080990365681320038) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013431976714764496) (lf 963875880487796800) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359035) (lf 1130525565012131902) (lf 3359035) (lf 3359035))) (node (node (lf 55528894275589) (lf 117656804687958) (lf 55528894275589) (lf 55528894275589)) (node (lf 127008023109831) (lf 7084369478396991160372) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177933) (lf 963882476483821644) (lf 16175177933) (lf 16175177933)) (node (lf 3391851) (lf 8559964867118130970636) (lf 3391851) (lf 3391851)))))))
set_option maxRecDepth 524288 in
private def p41627 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b540d88eed021a10b41528093011e1af49148fa50c86117c005921d1f5e46dc3d486e30e62064c12e8e5d038e0afc6c351b7811e105c1da8f95039246da005c18f0e5a1cc436d86e30e1a1ea406d800b082d48a6216918308923ebc7c5920f037648f2061d2411ee203cc7d291831f5e030c9148f06a4830ea41cb40c38a9a0314061821b245a3d8404786690cbe0544441923f02a61c8436d872d031a063c12e85331f3e46fc7ca850d09de2b540e485511c6948fe18d839aa47b0ec40c784170e62202c3d4523b80a2021a91cc095032d48de335865f00e201cc91ac339073548ce035922b82a608845efc72510161d2a466c0ef1197054c03c826d8e3e20c437a421b872e086c916922b1ec1086e783839d245a3d841368bab17d6098446688cf1196086c04786690cbe0ea47b892131f4a460c0828faf01ca11d47ca850d09de2f7a136d22d04da3d82918c845103148b604b827084db0e5c136922b873a0e6c18d83311e9601ac0ef82ad04421d1436b875f07523dc416292299ee203bc0b58eb8a40710f4213426d84da0e5a441c109021e480a379d1831f4909b61ce86f31f5e3c1c441821b179a19ac32f839b06360ce4039822b04da3d849148f25021e48bc91683ad24563e7c8d5c099235548ae20a88db245548b639086db0db21c7c36b8701021e023c034922d007600640ee8f3700be016c11e8eed1daa3ae4074819f014148be0348152a45b0e74034871f0e421b5c36d87750db248bc10c8347245a3cdc0fd8018a45f0e741808346a45b08641a381ff1e6d48ae7928415076a2ec47ca8185090229840e580e4a45301a4335865b012a066c00f8109022e3bb418a821902a63cdc38f830b0dae1dd41a346f39e0e01a410d866b0cb6155c37985331e4a02540cd8271003e00cc08481171ec23bb41cd831b02b60c5438f82190dae3cdc3a081dd244f0c2c0258200a3fb1b943a646f38aa2155c2a68bcd1d3219a432f8f9f013246fc138850d1ec22f845d48be30b0a17dc3fe86f3106a47f47928197244b07341cb51fd86ae1aea441c883072d2bde42387ff90721ffa441caf715f62bb444382711ec209844414af7910e2bb457b8a41032e47f2911c74d01b61b9438948858392159a441c883110a2bdc10d839d075207347b88af9242615447d2921fa3063eba10dc3970752487c7b842138426008410d411b812a046a90fc397073a0e6c18d80d5019a0314162875f0ec21b5c36d87450f321c0c90f80e104e248747b08faf08ee11f47d28f9f01a63d2c1988f07036e3c940cb81a903563bb476a8431008a0292069c0d501a648860ef8220a43f0c6c06b80d501a6487c79281b703763c1c7d783310ad63d2c271850104423e5400b83eea43f025490f921d0ace3eba90fc1cd032d48760df81bb1e0e3c9408dc11b0335486e162921981b6485e3af921590621c2a909c0f3058a1d7c36b870b01b6117c230920ca423016405b520f88da11a4906cf95237e3e7a57ac6690cbe2bdc2ab855115ea2be42918506a41701cc904c1e50461481e03981e50465204e31986ed8dda204a902c6850d9e45ae8b586aca4073c94900c095033547fe240856aa3fb061479251fb877a1afc8c48403090215fa8fcc66b0cbe0ce28fbc6bd05ba190432384790c491dce351815f05fa0cda378c6f10ee547d633f851d0d6507c60f781f10ce547ce29591ce8ddf1bbc41751f18cfe1b0a8f7c15f067147b60c281a0a3d71a1436851e98d5a19d43748826a3cf04f441bc681106d479637991e3906a1aea8ebd1dd0ae120de17b83148aeb1aec2ba91d7106d478634e91cea3bf15cc8eec7e10dd31ba441b86baa3b347642b941e983d200e28edc6910da147663e091d790721f828eac67f097e147c2a3813f09b5474e25a84d0a3a31a6c29291cf8cfa1aca40ec81d0cad1f0e41587c2a39b11dc8e5c10501c9472633e85dd0d321ac23e8c7d90fce1e123e3c8450fa11dae42287c68dd720ac3b544bd85c203921d9c6bb106a20ec37986eb0fa21fd43f685370b2a165c32683b3009e16dc0ed84b5097a471e1ec80190f2620c436a51c58d9a18c48e1c843108a20328e0c571095f20a441587e2894f129c06f84ae84df025c0f3826e88470f1421151bf813211ec1e2842aa37b1a0418951bb859246e63a288310ebd46de24085010ac546d64058724a36703840718038a36319dc2ce91af8d761fb4415883a83d307a40f58672a35b01d423d8400a35711f421551a98d3615928d3c63f234b121407251a38a82115a8d0c6610cda141a8cfc6990d69467622f8494a337460c8c551998a82116a8cbc6030d851ade33e86b6a32b01bc07f8247010d464e037824b010d464608182e6a31f0fbc248918d8f32142e41887b48847026423d84228a0b142c3318504a3173abc2998eb2a31311d48c3c075077a100a8c2c06f0202021a8c1c57b08ee159a8c0c475080145fe2a486c2a2fb10448bdc53722f31aec3e89177908a20d28bac8270fd720e43f551738d761d6c40a883ca2e31504361516f8ce2198c1168338a2db104429e516b904a45a64228842a2cf459c70b85131c6d459e28a85171c15459626084c30071458e15f8634a2c30bc41bf836906c1448e89791230b6643aa8afc1ed047145762a7915b896e14da8accd570a2a356a8abccb70a2a32ea356c6750d59) (ReplayFast.packedGroup 6 0xe6c18d83311dea4a5c94f92a125474a2493952a180d2233294fc46508e23d5c94ed1831eb54a5e084810f24023c3a57ecf19237e3c6a390c72100160ac40478123245248b403986bd072e0e6c18d833115fa3aec94b82791d7e4a743218ecf0c5a2e0412e8b30a53b460c7698471037e4a6c74d805523094a6e03480ef01b61c2c38786d70dbe1bd4391929980f2000c0a9529780d20e74158808f252649f47678105110e2bec07285f308e63b3294ac055232549f6079846524f90b2e16580daa52706dc9448ebca52301540434afd84fa023c075807325120e7435e888715f6182c30a8afd0012190c8e69278a51f03ac02380a1058a4a3638188330ec11c86005812300e63b141cb839b06360cc43908ef700d20ac404791831ed203b423292891e2249d4945c10f11991c8677b82b1011e3db423887211e224a260e392388e4306fc034810f25121c8c39086df033e1c3c76f80db01d205c47545289837e48ba390c7210e461b6c36f872d0e1e063c06d853301ce03b47b38f69250f026423980e4973f32745cf825d19e94a1694080da919b233406d4d9b9b3e184c6cd528380e6021a940c72324ff208c38748cd8e221b8e8da8152824703dc091805b0126496c039800b072e0e6c072839d0662493c46682770dc549f606d862d05971c4c16588078dca1d92371c45d0d7a1b8c06280d524e649d4162875f0dae201c93c9183090211f4321927d036e3bfc77e862d0be635340c48e5ca4fb3c7478d8f190c5a17cc5c08619047e168c7915279a4ee3c840df8eeea4ef06dc0dd8f028dc7117418d86bd24ee3c447a68ef7021e1b8c8df847509023d9c3218f691eda17cc2998e5d16da18a411f8f6e8dc701a47b29279047a08fc7548f6f0b46054c38f87250dae1b8c37a879f00fe49ee00383f0a4f301a40f281530e3e1b5c3ba83470602085a93bd26908ba079403986670cbe002407980ef24ee3a9c7ab823d232611d42e38232a4ef03cc93b91bf08ea12047cb925d1e3a3e842f9823d0a662db293bc0ef0d7a49dc11e823f045a3a84756925d0c823adc239919b0c56168c72c527781de01cc0438ea124ba11cc8cd8eaf24e317cc5b6400985560b1490d875f001201a403686d71dea3bec3a791bf04ce17cc77e5269811a023c787525d81e603bc75848cd83ca016c335865b24220c5410c41238126496c039800b0d7a19ac32d829d24ba0e5c1cd839d06360cc418980f701ca493c90888cd24d249dc185866b0cd2048c76f8ed71db20aac0db9270a4ef2bac5c9822d0c262e42938c08d08ba01a4087921b01e603bc93680930cd2199c74e8ee900a211cc23a80bb236611241e652699e1249c493448cd919a49c4939827924eb3c440db8ef6a4e73c3c0db8ef4a4e33bc40db8f08919b1af414e9211073a49bc4668f0924d30234934526f9e223cac77b8edf021e49b2908c09303624842936c06906160d1c0a992670ee9233604982791e1e3bd4034810f038e02dc01d8051119a3a9a934c45d0d7a0a74049866b0cd23cac7788f091e5201a40879269017602dc21681b1024646cc1d6841f02a63cc439085f30db649ae3d28418a4d301a401d8051119a3a8a933c8310e3d499603c926381b6485690a86f4a4c313bc0ad525f81ee071c05b525d80421af4049925b053a03dc05b924b838e0e5a921c07301c9002e35e800b2486024c925888324820a7492dc1ed04e9220e9258f371e96076c035800b04ee220c06280d524823dc41cd839724b30c6c1ce9246a4af46e41624883910649047b8522585a2021a441d24b1e6e3d2c0ed92430126002c13b86bd05720a9c14e827500664804792808d244a495407788831d714896921809304ea00a4912845d01c94956153806b01b6486c387839d0dbe0e543a4925186360882915d221073a0c6c1ca5213a426486c7d2920f243d220e035816b1e0e220c19281b72455492e921924f1e4a0e6c18d924b1d72019c00582931ee20a447b082a524a21b5c38f874524423d2c1988f071106494e0db8152a4a3490c00582931ee2492c75c80ef05223d8415282770ebe0b141ce8396a49f06ac91c524d807e01e2925c39b249619ac32f816b0671492e921805b00de4894924c23d010d491e16291b9044149164188744a487002c91ed24124531af414f82a30187025c061522580161af406e839705aa03dc14f821b8546030e0f38274801748b47b0821b24823dc413e8ed501ee48b47b092411ee2086c13e8ed5012609e479b805b016e06ac792819d043648b47b092411ee209f476a809304f23cdc02d80b703623bb405d82a5011e0434061800b1e0e01a40db923f02a61c8439186db0dbe1cb4387818f01b6463c9078f9f243b3ebc8dbc45f0de5002e061821b245a3d849208f7104fa3b5404982791e6e016c05b80bb085a0a94047800b231e3e7c2998faf23063e948db84e3243a14047ca521d88be0ed403683ef0f321b5c37a87b5092618bc0408fb323263ae28dbd2250ac9463e21691bf087e10f47ca8f8b1f4a01b423083af03263ebc23e85670ad615b4271918e8f5320c43cc419388c201b40dd80db0e161c3c36b86df0f6a1e74248854f07dd002e7b8827d1daa06c4776810d054a023c0058f9f237e10f47ca8fa500da11840c98faf0376063c06d872d0e6320cc386419388fa2212005cf7104fa)) (q (ReplayFast.packedGroup 6 0x47e47a18f0b1e4e03ec23a853300b612b44048d868aab024c38780db037615542ad8f091e3a39346c3805b01f620260e680b68893023c7698f351e8e3e84049805b00d603ec05d91f9085a11243a38f890db60ec49354619a566046c15592af08d617cc30c88090dbe1d2451a8f4700d647e251ac6bd147219042ef8a3525b6395a51cca391cba4b6e8fc92c38a663c2a957c27d04f209dc04792b3237e046c1558ecd1e363d047988f9b00d647e402d847103761d1c3a486db0dbe1cb4387880901b61864079825d255e3e5a959c48124dd4abe04991bf02363c6c07d8475016e49bc0ce8f9b0376063408692111dcd39e600486670cbe17449618e791be6097468c4e798d7a4b0c04780092562197c33385d10016048c15592b30c8639e43168f4303be47e43a386db0ea2182c1334e79855639e472c8d4902d6185492e92aea5674b0c959808f00124ac432f86670ba2002c09182ab24064b6c7a081df23f21d1c36d875104ce182c0b592d8a5b717cc6f952d99e823abc8fc80ef23754ace091800b25b24acc232847108de3e3c8c18f90a5b303bc075816b1d354ace91492c30012197c33385d10236048c00592b32562046c1559183259209f45e752c9811e3b0475e8ed3259247e2961c0092562002c09182ab02d64b0479c8f531d4e11bc07792c3259e3b0a96bc70b10621c02961c16b25854b5602e80baa583025c13892c124514b4e0498051016d4b463058d4695cf39646a4818515cd4b3e01e86e500fa088c37a80170dae1e641f8520388e6480a966c46b08de3e32965c7a301b61b9c38a46e58e8a1d3436b86e50dea1e8493d52c380124b0404992b10cbe199c2e8811b0016048c1558f391ea63a9c23780ef258603ec08d8f0f24d201c41cd80e5063611dc1138f5b25931d240dd92c78dbe4b1638780daa5871af432192bea583024c1388291049d4afe92e82ab24d23c3c7a98f571d4e11bc3168e591a92062495ec0db0e161c3c36b86df0dea1e7493dd27b00f94aee06d83f10e1e4ae6411879ca55f046c1cb839b073a0c6c166875f0dae1c2c3a280db044e4aba95bc29104e13d767ae86ab1eb14ad63a687dd0f414ace04792b10cbe199c2e882ab0d7a190c95492b323f21d143a486d70dbe1d7c38792b50c5a3e3c78e8fa108de06ec06d52b59cf2352412e82c8a567023c1558f431e163d1c232862d037639e46a480db04ba1c4c40382c8a56301ac0368f3ea553023c15592a908ca18b473c8e591a920974164875f0dae1c2c3a280db23f24abe0c48f0aa5533d0c7c791f908de1d3437287a107e20fd41da84e31f2e11f42b552a383b209d28fcc1df0445048e004800b02464a8c954816b23f14a961da83f0a3f33cec9528f4d03be046c78880e701820ad40358ea901e23da48c1824f1eda016c8fc86db0e8e088c2d98f65237e3d9c2f992ad8a66376a8fcc093251e1d443d291f924063d9c2f9853304ce106c13b842d0175480e0499202a5571b8c3a552a980123cec0058123254a3d340ef8ef72546031415a806b064a493c1108f110e96043c37152a7876a13bc1fb52a380123cec0058123254a3d340ef809325464a3c15a806b0cd6199c32f839b063648dc07b83390442039408d87491e221b7c38780db03763db4240847d0ba23d947b385b30be6351c0c48e56a54b024c335865f04e20a441cd833902d6093a951c08d011e3c447a6929fa40200cc13a529380d6088491081d904ea3d32091c123073549be280856a97ef05ac77b41238012002c0918f691e7648a49168f4d03be0ad4035831b04421d2436f870f0cd6197c5fb926f06714a3e235846f24fb3d9c8df8f64a4df3b1404591831eda11c406d80e902d63aa28fcc47108e611d47b38f650be60ed4299841c97ef47e408d8f11037607568c18f6c82473cec914922d1e9a077c15a806b063608843a486df0e1e3b1404580ed08ca036c8fc811b1e2206ec7b6808b08ca1d3437287a10e8e1b6c3d2812308fa12047b38f650be610c41da841882471194035856b09c614047b285b307e90026005812324521c8494f8009072e0e6c198822d03aa4a2493a41d5873a0314158808f00e6075413e92a3058a1d7c3b086d70db61d3c3818bf72306041493c80e5247206a4239819d0142001402282670be63b9a5fbc6bd0c862fdc316862b1dfe3e8c0db823f1e3a3ccc91c819d251d2fde5fb861317f507569498eba8013002c94f82b1011e1c840919229245a01cc1cb839b073a0c6c198822d24de002475d81d504f23afc11e8e9b253611942388ecf23063b4a0eacebb00d20ac404786690cbe4a8c93e8ecf2306041476980e508e611d47668ecb0a1a17cc2778be280130e7413e800908ba119423892a301ca04140ea85671f414a8e46d861311b149be158808f0d7a3b1477b806924de460c3218f6901da119406d92a30e1a3aa436d823d048a1d447958f6f0502077431482670c262fda937cef70562023c7b6847125463aa411e926f1e56480491c81a9021249b476f52a380d200f40749264a4df08f40b8926e8013023c13e80eb00114a868df8f90a53f1c840919229245a002c7a68ec3254203ac04582ab253e0e5c1cd839d06360cc477a800925360a14753823d1e514a860919229245a0e5c1cd833125451c860919229245a002c3908f4d1d860aac04580eb072e) (q (ReplayFast.packedGroup 6 0x3c6a8c5d18b1d4149760c4855b1e411eee0648af08f571af48c184850c8e1882064c39b245a4a5c15c8123246e19ac32f831b06720e5c1ce80c9090618942dd816b04a9032608d9269260a4ac43dd80e7019203ac07993092616038423f8479090a49747a18ecf1e3a3e847cb8f8f2442014405d83b50a661d3421687dd0f56105a985c6670cbe189431085df0b994c267618f5701264c1e23c80e4a60b0a941538f388f77046c0b582c50ec6208c3a486f9256249a415c82550f7648841108ea72607001403e47bb858a1d943ee87bb25623c2c79f93030c4e188422e8485243606ec7a35303a6063d0c082863708f22374072530388c21bfc24b81bb0ada3d1c977c4850acd4a5e15c8123072e0e741cd831b045a0cc430f86250c4e47dc31b8483090a08fc122925d25de0b3c3b188230dba1c8c93082a5260549860348f5b1ea64a5c0df9260a60701a43128485090611fc04782cb24f206fc9008f911d663cd47cd810903ba0104980c3b500314bbe92e8ef5054a0b1c77d87631de23a7c036882300821be403e52db88da11a496d51bb822e4802165c61f0c4a189c22e82ca8dc70a9c03581df24aa117431286210b3e189c8dd91f88c2f1b8c03587110e96036c30b8228a593099c06d87310ea128569778a151d851b7e7aa91bf1ea51b5e03582ab01b61c3c36f87490e161b5c3af91f92592488297fc09704e209d413b81d924a94bf60ef85b304514bee0359221044e16cc7a952f981b64bde2aa9220a5eb208c3a452f382a63bd2978c0ef01d63a6a977c28504fa3ca2976c8230df14bae035924ca5d317cc7a052dd88d611bc96dcf41237e3cfa956c06901b64a040ad527f89c613bc2b58f46a45703cc06d52198c160b327c9c8450efd394e2d285b31f25366e1928cf0887b02648df84271d9610f47c74c719b3218346cd46db83be01ac133874f0ea21b5c36d875f0e8e48ac1624a1584f23afa30cccf50c1a33c2091c123001213f6335865f2469048e0048a1502450b067a085b31f19048e160811b00160024934927f09fa1b9c30c8f410c26048a5f5c8330e051bfe90c82c8824700240918beb001646fc79f85a31e92183437f4beb81e603ac7a192031d811bfe0058009237e3cfc23792b102460aac35e86ff05921d7c36b92dd17d6397491492030c851bfe35e827d1d82480c3218df88c33002c004811b058213f4373927f24d2048c155806b0b4a1bfc8df92b30c323e747cd827908e206ec798824b1d5e03bc06d870f0f5b1b7c3a4923f24411bfe00585b303be01ac09182ab1f1a1bfc3d682670e9e1d4436b86db0ebe1d1c910831b072a0e7416382c50c5a03ac7c792031d951eb6309800a8dff002c2d985a51f26048c15586bd04f209f47978ecb0496480c3218f8f24ba1194316861303be01ac72e8d4d25d2062436b80db0ebe1c3c16686df073a1d241ca831b24411b9e7858f1b0b6646fc78c44fda4fe046c93482c10b3e048c004800b0d7e1af423585f318e23c2c03585a50b663c8c78c92b31e42394c13b827904fa3c2475e824b00b63a84077860d0dce190c72e85570aa2390c73684fd0afd1b9e049807101f611d48c4840301763c5c1d6842d008610643d6807d0dce1bfa729c1df00d64b6a638c00b24fe0b04091800906fa31c408d92690be64ab47a392b31e7e16bc2d485a325623d2474485f308d60aac35e8e5325ce09ec1ab92dd17621b5c14e82090c1a1d7c60e8371058d394e35e8e5303f209e414e8beaa5bb1c2c3a7826704d207740c48f2701b6092c0778ea498e3002c93f811b24d20b04091837d0b6216cc63892dd04f64b9c74892b31d2d45de32b86bb22ee2062974c70b0e9e036c0c4826aa5cf397c36852e58cea47ac72fc6bb22ee210a729c6bd0c1a397432085e31cbe394c33a859723d64b8e8b487e8a5c33e3c9598fa0a5bf3b2c9598ed2a5bb077c03585f325b70aac133874f0ea21b5c36d875f0e8e488418d8395073a183416352318b2e195c91887e898e30b0400585a50b5649fc0ef806b0be6046c934812305561af42998d3b0c1a0d5c72e86410bc6397c729867525b62fac133829d04121d4463886db06821d1c11052db84f24b0e8d78596907720ec35d527f823649a4160800b02460aac0048f391e1e01ac2d98f53237e4acc93f8f551eb611ac0dd853301b61c2c386870f0dae1b6c36f875f0f4a1d24961822125930c6c1ca839d0c1a0b32961c5b31ea646fc7aa846b002e184c20e52c181f639e602d80b68583046c00581230556002473c91bf25660b0450a8f391eb63c3c7aa8471255f4acc7ad81bb012201ac51c80db24ff03bc935c16b1d4d28e6035870f0dbe1d2491f8226942b05ac96042c19cf24acc08d800b02460aac00482c10c3217cc51a8f0b142a3d1a51ac08f00d6077c8fc82670e8e20cc3a84a15801600240918e79058218642f9846b04b2023c15586bd0cce197c0dd8533142a395c5f585c90bc20a741048e5f049631c451a8345243528d650b807101ce4974404c47501c9186604792b3237e046c78d8f411f3606ec0ef847124aa03bc224c16b1d5d0b0604792b3237e046c155827704f209f430c86270c5a0afc16084491e363d047cd81bb00d647e423892228aab49fc3a4444988d617cc224855500d64b0c50a455588d617cc224808f2592024c2aa86df0e92) (ReplayFast.packedGroup 6 0x57c5b24b9f9dde46ec76b4b938f9a1f9c42647c190721f023bfc36b05de0d8a0abc337163d03260ab825b01922e4c3bf4b9d8d7a0394310862501f6177c3234b93973e335467a811b0336493c019811704ea196c335865f0d7a0a7c5e08337062a2e7419f8b9299eb3d8c1ce819b032e493c0198117033a3b24771808b01d60114050870310661d8416282a519df09d47a84cd5823633bc66a866b0cbe0cda677c66b0cbe0cdc4aec39d12ba4c6266ac3ab17e132163168d4c98e32ec41c08bc08eff032412d815718e21dfc7854c719e2a2e7c92d8c71045a32145d8838107562f02642cf111e2a196c32f86bd053a08fc1d586b11e460e8c6ca8c851b3131c67888f1507560e8c5f8c95d1a0d1dfe12d80c9043a0eac3bf4b9f8d7a025c049829f11b51dfe12d8f1101923c545cf80c91e2a19ac32f833512b91b6e035922104424a8c78740c9872e096c0ab931f1e221dfc78582a700d60324914809302460e7491b80f70736039418d847f08f23c6c78e809101e61b6c1628f0f0ec609d441181d90e9208823bfc0c92452024c92d929684b7055c920825b0efe3c541c0825b0efe3c545f882d112ba0b4c335865f18e231fe116833498e3187c6388f2497e31dfc78a825b0cd6197c1c0838b17822e7416e8bfb066a090c1168f2317ea17545f8495d87160e04656477f82360254925866b0cbe0cdc12d877f05a62e745e0838112ba3be23bfc66b0cbe0cdc12d865b0efe32b46cf838b1df20c9479e82430d623e046d085db1b291dfe12d83810cd6197c19b825b0cb63be44ae877f04921ac47c08cef19ee176c67a477f99ca3a3c1b4865b0cd6197c1898f2d18120c2c181834506c633dc3bf86b30a5621142878cd50f7e474a4aec65b0cd6197c192833f06863cf411d824306264cda12dc65b0cd6197c5d882d11a0e0e5c12d811b066e326c1c18ef9064a0cfc79e8c1d04760c4a12dd25f1e29055e335865f02ae096c63f895d02360e6c1cb833905ba08b46a68d470c3e4c6a4aecc7f04ee48b412d815712c225747878d431e160ab40ef826b07361d4c18d8823247f1d249104d438cb619ac11d8f090626350c60e4c7f84b6055c91f8c7ea6330e0c64d4c7f9e2a258c13b865b0cd6497c68382711e1e31fc9978f0906260a0460e93311d7931fe13b896304e23c3c335865f193631fc11d8334a4bf196c335865f0706326c19a823b04860c4c3588c1d068a353a91fc65b0cd6197c08d8337193648fc68383831df20cfc1a18325183a353c79e8313047e1ac291fc9632495096e0ab825b24be48fa6a1c1fd1a85497e13b9327023619ac32f83ab066e341c64d83831ec64cac7a8523f82ae096c78a8f1107562e7e1d18d06906b0b34313861c85eb189c30f425b84ee48b412d8f0f1e2209e413e8f091d7a016c1cb896324bd096e4b1931c82af09dc335865f02ae48b412d811b07364c5c19c8397045a490409193191e9a187c14091f7047e3caa12dc2f50efe211441a836d04b51c6634785530da1096e74286ba82af2e7c78a9201173e1c6478a811b1df201a413b93271ea2096c91f8f3d24421d343ee872705ea1e1c3c8884f0212054c0ab81bf0d1e1b4291fc277264e3d4408d866b0cbe0cdc91f8f63265709f4995523f8cb619ac11d8f2d062630240fe8cee8e332e7c18d923f02360e6c77c933b265a1c6299dc31b0736046c1928ef8a6733de42358f82a64f0254138471982360c6c1cd8ef900d2025413b865b0cbe3cf499c8f2d047a079411f823b1d5609cc3588f63264a3d44077827d00f23b2437b932310663b8c38c810b264e0cfc1a08da0a6734804335865b03f20c4c18d839b012a09dc32f8033022e09cc7718f51061609e46188f630686090c99bc6b119114cb618d839b012a09dc19283ab1e7a08ec92782711e5a3b241408f50a657493c764523f973e48fc78a4b9f87162e7c1be866b0cbe0e04996809502364caa99ac1d904e50bd61b682f506fa2e7c1b382f105de4cb408d80950cb619ac32f833718120c5408b819aa65b09dc9168f0e973f0df4996838b07022e7a999c04300f92e7e63f82770cb619ac32f8b9f075632b419a8d95045a08fc6cc86b11e4632162eb8da0973f196c335865f0476092419a86b11e4632b467b82dd173e176c6774c7f84ee196c335865f1e1209e41408f111d7a0c4c9998335045a090c3588f23266231fc64285d719114cc613b9330a6673024998c30b26263b62997c37d075608ec1908f0aa65b0e2c1be838102360254335865f26570cdc656924b838e065a17ac36d06c60d9417a82f105de096c925532182360cda925d32126564c7c75080fd04ee4904788827d1d7a492c969532b84ee3c5475593291d9203d40d592d2a6530a0413e8f2d048e3d8a990d3211e2a493c76480e9264a019c03c86f50dee20c441987450e32488479e93271d920a0413e8f2d04763d8a993c09526463b8c098819d032d4c8e04a9322a64b025401e803f1d923b8c991c117035a0662990d31f072e0ea413b8f1104fa09e475e8f0900b6024c92f531f812a4c769258196a63718340055319a49e3b1298bc11b0cd6197c15c812307360e5c19c822d0c3e493c8fb823f14294c56178838b06c54c4e07b9210a6231e1c3c887db0a714c3e1b191e5a3ca1dfa986c4790c6e1882421c845108647aa984cf0f0be6)))) (q (q (ReplayFast.packedGroup 6 0x188431291bf0c4e18ec2cf8f411ece504e07782a726e54f0e03894050a66062404686bf0d7a4f0c9ff94039f2e118ca0c53c384be01c4a0285330312504c9e18463281a3e5a12fc071280a14cc0c581850312023403383eb08da500ca0e848908f2507c9c68f7901d200f404c8427085610b41d680a30e0a1c0c41188330dba1c3400c825f01b5507e23c86670cbe4c341cd862506621732a0ec1890a6601c4a0283eb08da500c35e808d031214cc2369419013211fc21386bf08560efc22d807127f5506e0c2819304c22af2a0cc0671ef23e5c078839b06360cc47a092f9855a4be2a01c0712806504aa0bc099084e1884a0ac4a301c9504e03886bf0d7a4ffc0468f551ef23e5c04b9255a4b609c407882751e8209dc0ec9255281749047b354058a66062404686bd06ba50149e1809724b609c413a81d903ce50347c6940b08ea504631080e50c76503e07d82a2a81b025c13a803708fe10aaa05c0671f1a3e5c7a0848301e2118c15994098c4a501e2cf9222a80b0d74299818907d65004a01c10508f24fe47aa809901c950062368533011a1afc35e93f727ff026423f842708564ff61df845b27f703dc07253f780ce3d547cb809724b603c49fb53f988f2199c32f809724b6188431286370b99064e04680f103254fde13a8f4103ce0acc9facf3127e7036c0208b1ea7e3138c0aa53efa6564f629f6c62126a63d9431d8f8ea7d73ebc2778f06a7d33b4c9018fa0a7cf3b549018fa4a7af4f5c7cf538d9efe3dec764853327194f967ad8ec31eae14cc9018f54a7c73d3431d8f56a7c30d740ca53df800e01ea9eecef91dfa4f6e9cc93a8a6a31b2c9a853d9a7763d429ebc6cb1f354ec61ae85f30a6614d4134826b1d2e1b1c1bd93b0a7ab3c0c2998efca7a73ebc299920ca7a33e543658f90a79f3c1c2358efca79b4cac7a99353278d4f2e9e582af05623dd49a98f82a7974cac7a88f5326a64d329e4c8230db94f1e36f846b1ec14efe9a693bea78b3dd47bf91bf0a663de29e1c6df0a663d6a9e0c00300f54efe7a882b11f054d3e215934f077e3dca9dec4ef02a933d693493bd032a043c67a53bda6760d749d253bba74a3d829dcc42d084d4ede2168490a76b019c0aa4391846e0b8c18d839d07214ece033803b00f94ec60f181e122ed4ebe2778efca75b03249848f24a7573b3476a8533275317cc20e53a78d963e7a9d2c6cb1eb54d36157934ca69f1c2c41886f5269d4e8e9998f16a743138c9cfc10f02a94e762158f54a47b019c277923d02a94e6e1bd9176a7330abc1ae8015002e065420a826aa72f1b2c7b652bd80ce4af29cad1bf1f351b16362835f22ed4e4e27792aca59b4b347ca84671f3d4e4619b8230a71f1c2c06d538da4063de29c5c06701014e269aa82a91ea1485e90b80daa70f49a4787938583be488a57ec46908da2bf290bd21705994e0e7b785bb1ec94e06234846d1ef24dfe8df8f74a6fb4df415a82b71e794df67a582b31f054a869508f9aa6f71b2c7a8537786ae0d7c3629376864f0c9c8bb53798be634ea911d22304454dde1dc83bb22ed4dce9b98226a6eb17cc7a85373a3720b329b8c8391037206c32b536f89fa3dfa9b6c0ef11951c1e05087070e994dae0ef835d04ee09929a4c38326914da6653838b1a014d9e033935ca6cb0d741c85363a5da1d8a9b0d26301014d7e271856d0ac94d760208078a6b7167c31253599ec20a3479b535780ce01ea9aac2af054a3d8a9a9c5c30c494d462f98f9aa64700f401f8ec126463b6a9a7c06726654d3615b8f60a6970c8c7bc52ab86463d42465c06725321f743a6822100260014465529980ce1bf43939298a41f4aac910447188e2483a2aac555044d4d261c08c94a68f1b2c7b05345871624ea9a1cf6306523bda9a0c95d1a0d1cc600c80db0e621b623abc71304ca1f743ab533f8c72187a795cf2b01863d3299dd33b1e490a360f3828ca67b1e741f7533b86ba3d8299bc78d0f450a3e049828f04e14cc696b80daa65f036c24b850b0e154cb67a6835d1ec54cae04b925a851b025c1468272a63f4bb4382531d821e054a98dc4b70a9e14e298cc61b0cce197c35e85c708ea18fa94bc6bd04ea0a8292fc8470f0320e43c0524b81fe021a91ec72510161e7c1fa52158f3a0fc28e9c66b0cbe0cd2384c78d0e111c1e3ee87069cf300f40208ebd1e1203e414982e29b3f024c07c82931cf136569208f109a87196c335831499eb3c0c3658f069783197c334850d02da140a58fd21500f5228e31d86208fa7181c2e846ef8dde1f12108d2410cb619ac8dd9201249e0c54019801f24520842390c539032f211c0abc8390fa5032632d866b019222940ab8b3b0e42066c08b8197163e0cfc18a8b0c832f065c0a8866b0cbe0cdc0ab83968e430324597815716760e041cb8f1482af055c5e08f150736055c5e08f150192490432f866b032e054419c872116da228c45281d3039e2dd40728551090a3c825e0c0c9114a492a0abc19702a20324597866b0cbe0df41c58156905320ac41441978192065c586866b0cb60c540928bc099ab1c4c06d4bc182ca2e7a5b2cf1502363be20cbc30101922cbc4528b651dde493c0cd81970066007c08b8ed706163bc410881c716760e0491e8ef896cb046c06486bf0cb6197c334816d02ca1acc78f84db17062d641a08513163e) (q (ReplayFast.packedGroup 6 0x9d47a08029006e076415a92230b3e100c16052f987360c6c9fa92f91e814fd60339220a5ab0c847a0418b81c200942998f9f08e206ec046806724b609d47a081e7056a4fd2012c18b004a02648df847f084e10ac7c8842d075a02a47d08f89813211fc215802b282d02a623080f10c421894313859f092646340bf4025815211e40c58f9b004a023403b86210c7618dc7b6936f1eb63e240dc92771efe01c41cd81050662039412a888c9f130a9407786250b3e019c0c38f9126a63d1c0ef91f924461d2420988230ea609aa0c3c0ef08ce4af2054c18b1f363e8422f80f100ce061c310862701523d6c7c480d5037249dc7bf839b072e490418d8331073a3db47a391b9859a46e49104f898c4a167c0c58f9b08be03c404680671f123dfc1cd93fd254a3e449a98f47055a4e12952c45f00ce4a927c4c6250b3e117c078808d00ce0abc06d870d0e1e20cc411872d0ea21e743a4939902fe3e449a991f91e8d05fe03383f081531884313862503163e840788025011a019c35e809724b609c413a8f4704ee00a40f380e505b23db432382a3054e1bfc2ef80a902fe29120c3c18b1f363e8422f80f100ce038406f84831f220ed496a8f7f07360e5c18d839d030e3d6c7c480d524ee0cc47a392411eda500691087450dca4ffe418859f0ebe02b430f4f89872e0e6c0c58f9b076a117c0788025011a019c9fe83f10b3e187c3138f89054a3db416e8b209f13117c06d870b0e1a20c441987b50ea23e229fec31b1f36117c078808d00ce1e743cf882310161c3c39280db055a3d1c97cc331263a4f520c3c39b06363e84078808d00ce496c13a8f4703b2079c79a804100fa1bd441886d50032061c97c52d58316120c7c883b501be038422f80f1004a023403381b924663d6c15780db0e161c3438788311066208c3da87510f3a0fc42cf861f0c4e3e26249842d082210bc21882691f123b4c92ac27725a948ce033925b04ea3d1c0f382b327e63cd290ac0ef01d23b123b2c0672429097e13d917683271ed4249418b8a6606ec04680670316064c23c86210c4a189c31d859f26de48f47bc8f551ece0e5c07782a5073a0b343b1876510461f743a4871323f2036c7a0846d26a63e320c9c6bf0d7a49540c9809904bd064e92a86250c42062c0c98533037602347bc940327aa043c920839b06361af43238f670b7a0a947a081df246549560c581930a6606ec046845d090611fc7c68f7928063e5c1cd93d501e20c6c08784ef255a0a94a0541938a6606ec04686bd24aa188431293fd0132109ca06842b085a3d5c7a886df00560eb41cb84bd0326191c7a685bd26094ff67bc8f971eaa0e5c0788463012e496c1388f4105ae4bfc7b35255811a038422e847f1ef23e5c92a8f54831714cc012818b091211e431086250c76167c9b793fd247a222e23c86210c764dbc08293ff01ca01cc03a930b11154ffe7b386bd281d4ff629981bb011a1b7c9f293e308da03a415492bca6df025c13a802927fd062e35f86bd0316026423f825f884e10ac01593fc8317062c157936f0a6606ec012808d00ce4f547cb810f01e2118c06d870b0e1a1c3c418883310461bd43da872d0ea21e743a4818d04be188431286270b3e4e747c693531e820ca40ef822884bf3e5c07880e101be4c0c12f8264831714cc0dd808d0156062c04c847f005610aa9b7c533004a1af4038936f08f2188431d93ff28023d547b3810501ca503e0498ecd053e09f445a54018132505421353ff8d7a025c138827501ca079ca07536f80e2009435f86bd03160abc9ff8533037602340338f9701e2118c06d870b0e1e20c441187b50f3a1d249b786210c4a189c2cf939d1f1a4d4c8fc8f40a73b118c0788067092e153c1fa536f811a14cc7cb80f10376019c23180db0e1a20cc3a8872d0e1620c43da86f501c2037c981826504be4f040c6530380ce4c0a12fc19d0d7e1af413b825f016e02f402e845084bf3e5c2318ecd013e1544248418b8a6606ec04680ab281a500436f40ab9f2e118c9fb40258312062c12f80ab1e0602340128f7f07360e5c18d839d26de49049958f6d1eb603bc152929925361f7422e87650c4202b631382cc804b0d749808f5b0052009413a40ab815611e431080ad247b0264213842b09462e7601580e4815b02ac23c86250b3e188431d939d0a66097c0c4808d1ef23d9c07784fd26564d4c7aa8f8d054a11b495e40ab8d7a504404c847f084e1afc21583bf08b60eb4011802b006e10b4a0691bf273a14cc12f818b03121894072859f015a03e40558b9d042a48f4a0c941b1e663deca098f68a8334f147978f65282709e43dd523d8dbe3bd4236923ca8234e74299825f031202349ea8f791f2e0e6c231831b09fa49049958f671eaa5016152929aa73b14cc1ae94050052009401580e304ea4e7212fc18b0312019c038825f26023dfc1cd839706360cc41ce8f47282211e431086250c4e18ec2cf94131ed950461cd831b00ce1afc35e8fa101e24be49ff8f9aa5f33e84046845f28224be47ad54119f42117c04692ff278749047b65301811a1af41ae8f5b012e496c138940d04ea3d1c7cd81d903ce0acc79a804126023e8423c9410a603019c078845f2446036c2cf870d0c4a20cc24186d926023e4212fc07100ce14cca02825f278a0e6c1cb831b06620e749e18479283e) (ReplayFast.packedGroup 6 0x1c3c24b80db05524f8a9d8c48503722b949e193b127d24acc9458f391dea232e19488caa7d34f947c68f5308be4fe47c753e587d6119c2308f5527f23e5a9e1c2a905663cea9d8cae5090a06e4046806701b61c3c411879d0e92463c9c6935ba6b649ea9c6c4850ad6138c0dc808d25664a2c79c83271de94a2e35e86210c4a16ec9b78646a4f7019c79f8f53012e09d40ec8222a31f12142b584e300ce2cb41da83ee965b0fac7aa93f927ed2b96242856b09c606e404686670cbe0ae431086250c72173403a92b30206039404b8f551e724f8c77a82b308be0c9e087818b86524ab2012c6670cbe00940c58faf064e46fc7c88ae5231e2b9c7bf927b0312490400481231e8e17442d98b2ca4f73ebc158846f011a019c06d870f10461c8c93d8f4707360c6c198931d1e0549ee158846f011a019c0ef925d8b66488a573d18f011a06e41ae8ae6a31f03a407893e895cf3ebc15891bf1f2211bc04c806701b61c2c418870115ce3db495e8b2f1f42480c23994131da52cbe35e84890c5a190c3098d4c95cf46fc7d78f9108de0ac403380db0e1620c437a870f10461e7457380730e1a20cc3a887b5258e3e84597817f0b3e168c7d6824304660764309826a965f0ac404c83ad002e10a4135842d0c16124a573cfaf1f2211bc0338f470b6649ea572c02503163ebc19391bf1f2211bc0468f5b15ce0e847bf81b915c92b9e9f2832695cb02649194327804a062c7d78f9b064e03bc0748f6d1da649047bf828f1eb61d962f9835d1a351b5e7a38faf0cce197c7c885b18ba210fe2d98d46864f00940c58faf1f3611ac046817b00ce0c9c7bf83a11eb60ac42f9843f1e8e0e6c18d833124f24a2c9ea443f804a062c7d783a11eb602340bd92411eda048c36b925d165d0e86033809724b648b47a3827507360e5c13b82b503b20c6c1ce82210e8a20c43af82c527850c9e012818b1f5e11ac046806703720adc06d870d10661cb43a8832726563d6c2f9835d276209ac009818c864f00940c58faf08d602340dc8067056e036c38688330ea23d1c1938f5b0be60d740ef826a864f062c7a380251f5e11ac04681b900ce0adc06d8535087e3db4193862d07423e822d5c5ef22ed0e8604b806704ea4dbc0ec8475244616cc7c84327812e0adc06d870f10461d2438588310ebe3a5c16686ff074209dc13981d9244608842d885ab064d10fe04b870d10661b6438588310e02062c0468067051e09c413a8ed304ee076401e840fa81e02842078183830600620c5c02503162b9421f8765231e03a40788ae72719463e5728025031610fc3b28f830562026423881bb011a019c06d870b0e1e20c441187010f6a1e74a0d80091ec64f148c78f7b28324e32a09c27d2825506e0128471011a06ec572818b087e1d947c182b100ce036c38788230e461e7438588310f6a4b1ca0f8f7b07360c6c198931d1dfd48f604c8067276e182491e53b78132019c9db523d892e124c2a7842d07de0eb42144765837602343b282af247a1b2ca0d53b782fe0fd41d6854f276e10a2a0dc471055e019c06d870f10461e7438588310f6a1c048df8f951ee2463c04c93e71f4a506613e847328274ee4a07523d8d964b1c238806701b61c3c411879d0e1620c43da91bf1f2a463c7d2476581d203c436593e6887f062c21f876501de03a4078938d2482504a3b2cae5004a10fc7c182b1031646fc23881bb011a019c06d870b0e1e20c441187b5283650843a4879d013215448c7941908e648f4213842b00560eb407287650942184c3068e6ca8433e0c7ba8f3f0dae3d92a0dc02508e202340dd8ae5087e3e0c158806701b61c3c41187490f3a1c2c41887b5031646fc963941b283f46fc8c7941da4823dd2a0dd4191f1d4b1e04c92c6a8330ac40338f431ef6077c2d9839b063608a221fc02503162b940dd808d06ba1b2c21f523d88e648f2a05c3bf01f2116a21fc43f01d203c49f3443f9e96077c157809908e2019c06d870b0e1a1c3c418883310461bd43da87510f3a0994a058f71282209f41df8ed5087e10a2a05d1bf1f2a0264238918f1f4a4b1e2398107173b2e74215518f80ce02642ab855107de12441d6842d08512b96012918f15ca4cac7a88ae7a4820022572d2c7004a463c7c1818b27ca2b949be82ab056a490479d4ae5813209d401b8429085a10ac239827104ee197c8df86670ba211c40dd808d00ce1af406d870b10621c043da940f28160a3c05a86430aa22b9457384951e8616cc7c74ae58c161834968818515c93e0e0058f82a58f463c0c591bf004a11c40dd808d00ce3d8479c8f51056a4f9496394158e920ad41cd831b25f5504e90a92031ed1504603393331f15463e0c5802527ca463c9959346a7cb026407380ef01d203c49f28275005203942398f69051e3b3a8c7c02506fa4df40c584710376023403380db0e1620c438086cb231d503e01e80a4a8173b0476593fd8b664af28c7c099011a3d84138827504ee00dc0f384291e6e10b48c78041014a3b5297cc0ef2815062e01285331f3e062c7aa82b108e206ec046806725f2036c0778f672482503a97cc0250a663e7c0c58f55056206ec033870f10461c8c3a493a725f23de20c5c0250a663e7c23881bb011a50440c593fca82303bc0748f67051e3b32a07c6cb1ef1500e2d885ab22ed4ff6033809724b6))) (q (ReplayFast.packedGroup 6 0x3da4767828f0eca3d5a250c5f31a350ece1f586670cbe16c47a141e3804a3cbc157835d03c610248df847d0ace12844af83b308164f7c24cc6bd091211949d0920c87670264012847d08560efc8df8f851d22159c2b683ad0056109c21684090a9a023479f94070c0e45ec7b293df03be010c033807d0dea1bdc37c88311066208c3a2874f0f2a1ee4111826b04ca0f6c24c858704f617541d95407a37e1024906846527bd257e250802503c611f42b38f2f0d7a11bc230895f1f0e102c7c493a1a86a18827c3c09908fa10ac1df9183055e019c7a18f87008601f437a88310e8a50ca4afc6f30049128601281e308fa159c2b6856b09c6026421583bf075a109c21691bf1e5e0abc0dc808d00ce036c385870f1062208c38087b50f3a509c7c2804308163d94248843d04fa0292205c09908560efc01584270d7a4b1c07280f92331078e79781b9004a078c22e839108163e3495984a126a63e7c232942489433bf415788cb1e81102e0128f2f03c60e4422e856706ba11ac22f840b082634944af8963280e4e847d284a101c94e869f682b92741501e22e856706fa19ac32f93df25660cf44ae81d31a0d4f7e8c18f8ea7431af43108625093e3e3c2dd8646a2f7199c32f86210c4a506ca16439186ba0fac2338461259a222c7cb41e39e5e0abc0dc8025011a019c06d870d0e1e20cc411872d0ea21e94391839122f6078c7c692b309024e8477e517b87223cbc157808d0372019c06d870f10461c8c38588310f6a009420c856b09c63a0c8ce93fb22f60c9c7c692b31df946762b3856d0c4a4674981c5bd0f553a0e20c856b09c6019c9cf8e82a33b0ae49f686210c4e125a8bdc0250832159c2b6856b09c63cbc157808d0372019c06d870f10461c8c38688330ea21c2c41887b506ba15349fd81df04d610441938e831d0e1874313919d1d12127c6864e89a5c23bfa743c067280d3a0e7ca92b31e0d0c9e0dc808d064d1e2e0339408883312042428f9487233cbc157808d0372019c06d870f10461e7438688330f4a1d44396835d004a1534a1081e31d260e442b584e307de1d44396808d002a005c1db818d04ca0dec8bd43919e5e0abc04681b900ce036c38688330e5a1d443d2942103c63a4c74486070e1e208c3ce870b10621ed437a835d004a153423b8f97260609ac132827707223d9c597827b0c5a0fc424983b722f90e4606f8073011a06e403380db0e22202c3c5870f10461e7438588310dea09a40bf859f0b460e441218f9c84d3019c9ef41e386ba0abc0dc808d0a6a4e642f9841904d6258c134842d002607740f181e104ee1b1c0c6819d06f6027c8bb8e831d0e016c05f4e89a8420fac79782af011a06e403380db0e1a20cc3a8872d1d123d04a1bc2c127093a26303865f07d6199c2e8835d055e06e404685350be609ac6a382690026077c0f181e10b5e0634744939aa86b18942de8646a8670c8491054219e5e0abc04681b900ce036c38588310f6a0d7401294211f3e1214310888b0ace189c7cb94318ada125aa10cf2f055e02340dc806701b61c3c411879d0e1a20cc3a8872d0e1620c43da86f506ba00949cc9421236e0fbc21684110862138c9d9896304d215ac13b80df090a02ec76a542f8c421894a16c6390b995086033942126bf11dc2428fa4a36f019c1f7935f09213cbe0dc8025011a3cbc04c847d085600dc8db8275285150ae98f80a4a853102436f846f08c23d847c48f56a36f11f404c842b006e09d48db542780ce0fba8dbc47d0ace15b404c842b075a109c216840900ce1b7ca1187990f3a20c441187b50e1e124406d8f571f124d32797c025236e3cbc232846b284b460c7cb4f2fa36e0adc0dc8025011a019c06d870b0e1e20c441187b50f3a1c8c797932b1eaa500c7a992b309024e8477a5403876a500ca11c0672841500e1da932b00ce11dc7ab93f7a54a0fbc27185650ada183424b4f2fa36e0adc04681b900ce036c38788230e460094a0c818328464fec7978f8d256612049fb8efc9e5f00940dc82b7011a019c06d870f10461c8c9fd85351e5d4fee0338f3f2566120477993a1a74215aa797c2b700ce3cbc06d415980ce4d0c0ac8ef69e5f025c35e827104ea09dc01481d903ce0a8c797848127f53cbe38788230e921c2c418875f0e820adc0338e911eca3cbc020820104460b1411082ed06e2500aa11c2b70372103e046806701b6103ca0f54218ad6138c1f7541f812e1c2c41886f500ce09d40f3935d1e4d103e04b80670b6609d40ec92228307025c046806701b60094146828f04e209d413b802903b2060ca0d840f1f19506e2408ebf82060392207c70d10661b6438588310e0202340338f2f1d9601042074183811a019c06d870d10661b6438588310e023afc020925d1e823b041da8182a4bb019c92e4ebf8e1a20cc36c870b10621c0404680671e623afc1da803d0307060c0505419856e02340dc806701b61c3c411879d1eaa3ce4a0c8f53256612049fb8ef4a833019c1da85b307ee4a942718f5708ee15aa8dbc025231e3e7c8db8f61012e496c1be937d0372023403380db0e1620c437a92b6a7ef15ac087832909c64ab295bc09700ce01f401e80411daa4adc79b53b18e1620c437a936726b1463e0dc808d00ce12142b3856d27624cac9a986211ea64fa4313918f0f321e7441888230f6a) (q (ReplayFast.packedGroup 6 0x13bc2728ef302da3d123d1c70908fe06e40718461004a019c385870d0e1e20c441988230dea1ed4396879d030605fc2cf861f0c4e125c03d80031a26154c980470988fe06e40708461011a019c21080db055e0acc5968f39076a0a3c13883ef1d8209dc3d184310e12503a210c0670e1a1c3c41988230e5a1e740c183ee83c7078c2d38f4709de3bca0f1cfad09de3c120c1c1b9004a023400a83b5032a0d745964025804a078c0c180ef01e21c549209406830700940c1842126064cbc95f8008a6074c0c01281e30b5d10862108025030615ac335865f23de0e6a210d42d0c0e10840f18f75284e46fc99c542da6061084012818303c63e0c2d7932f23063d0c7b482a726c14cbe01281e30e2a4c0e21080250306159c2b581e3265e50b47c18465286200247b182ab260550c692081e3030600942b5856708424cbca168f8308ca4f2c981542d8cbe19a49a98f7507360cc49b9c5230a114cbe2448421004a060c2b3856d0ad6138c0f186bd26e63e0c23294272482190c692812317024acca16862d265e0624598532f8c5a11940468067265d50be3da8496a85b02340bd8f3b24ea3bdc087832525592e0624486bd0c86199c32f8b811ec9509e9be9302a84b3dd49598ef9021e06dc9c1c0db250205529b9c4890842060c0f180250d7a1d9c9b986210c4a191c2e985bb27060a9c79f5373804a078c0c18767091210849b08f75260646fc22f8f78a6c3019c35e839707361884312839d0636189c323859f0ba616ec9c193731e7d4c0e210802503c602340338f7525663be40db93608ecf122435f86bd0e9e01d48df941b0126490476484571ef21846218899c884300940c181e30c2210843b3930300121c52a11c07b000e0fba981c025257f4c0c3124767884218440c181e3004a023403387671f0611bc9548d250f3a208c38780db0312460c32f83eb0cce174435e8f430c8616cc6a447678306184421080250ad6138c0f183eb231a019c333865f0c421894313859f0b9a18dc7bd8f69165e0e5c1f9839d0ecd4636333865f0c4218942e686371e860a9c7b447678f460b343c68766965f0eb41da93e71f2d1c568c18f7a8843184401281830ace15b42b584e303c60234033846108424caca0e8f8300123d447b182b10c5a125c3dc87bd10461e343ce871507ea036c0c48b2e8843118430880250306159c2b6856b09c6078c046806728463e0c692918d0312036ca048420a31b197c1f586670ba24afc8c6542380ce5072308c02503c618442d753f786620e6a2bcd32b0ace15ac32f86691eae3d442bc839b06621422308c0250306159c20581e327ee078c0338183004a15ac27185670ada50747c18461011a0ed41f787990f3a20c441187b50e1e125c24884110c22036c0c48d1aa83b118431086250c4e2df62cf8b7c8b5f460c2d752a988de0fac2b584e300ce4aa41d683b527ce0b041fa53e7813210aa91bd23701c94aa62379422a31b11bc9688b7d87ea463424b442188de0fac385870f1062208c3da879d09220fbc1fa842d075a1084160418383c60094333865f0d7a11dc24084851f06060c7ba85b116fa3d94321800902462e0631685d116ff2dfc3098b8096fb078c0128481283a060e0f18025090a3e0c24084770cce197c35e81831ef64aa4321800902463d0c2e885b316fa182c5bf52a983c6009423b81830b5f49047bd418383c600942428f8308fa11dc22e854d011a019c35e818305624f9c32192a900123de47478f630be618b46a6818906ae036c38788230f3a4a942d792e6a553009424284770d7a4f9c32181e31f06060c158847d09021174046817b00ce199c32f85d1255217cca0480db031235243068d4ca553019c7b382c12551502638788230f3a1c2c41887b500ce0ed495283ef0b66138c79d85650c5a50c29f3c1e3004a11f49fb93e703c600942428f830942060a9f3c02508fa078c9f393f7a4823de29f3c45d011a078c01284851f06060c15880670312036c38788230f3a1c2c41887b5076a4fda0c1c025090a078c0c193e7265600247a853e7804a121423b86bd0306190c0f18f83090211740bd86670cbe1744691840f0312352495fc5b3165e3cea6a4d2d11a91103e2078d2585560ad479d4d2380ce01dc7a68f390b664afa0c1c1e303064cac9f3418383c600942428f8308fa120423b80e10cce197c2e881831a461edca0481e324823b223dbc6bf0d7a026c21884570f6d348e7aa82c11ef209c4968839705ae35223dbcd250c26348a0c1c1e3004a11740468189030a1edc1d9818328130a3c9f3d2411ea1060e0f18025090a3e0c23e845d1d86060c76047b783c600942428f8308fa11747aa8f4103070ad40c143b3807a0ed421880a30e0a1c0c41188330f3a1edc8db41e3804a078c07380ef01d203c4a038f2f06ba502404983b30b62490c21e918327cd508619485f319354f9e2d8837d0a9a19ac32f8f8f1f2e4b847448f4300ea0cf4194917b193617cc7d245b188ee12047c743b3804a078c07480f12812024c07794071e5e0d7407386670cbe0fac2d892430e9e0ecc9f385d124063d0c2d98d188b63009423e85b0a813460c76743b387d61d3c8c18f971f4a17cc1d95407a3063da2797d18312bf3b3c1478f568ecb3d841478ed48e9f199c32f942e8b63078c07880e901de009423b935f1f2e) (ReplayFast.packedGroup 6 0xed42d992ba8b5b09a4012866b0cbe16b422e863b15ca1b149ef91bf25660cf49e786f325ba0ca430a8ce48d8b0fac23792cd258e3e9231dc63b08e23ebc237846b272a4f4231dc45d0e9e18848df863b1f4211a47cb45ad837209a4012808d00ce16b43628ae526fa036c38788230f3a1c8c59692a927f616b413486c503720234033802515ca4df406d870f10461e743918b2d255215ac271854d064e460c7444b2d8ad6138c0338b2d1d051b1601286670cbe038423b8481090a11f49af85b11e863e5c2e885b31cae34e42f983810c1650646c28e5905ae09c22d6c1b904d202343628fa3260606e4046806704d21b147d1937d01b600942d683eb237e3a64951835d26a234ea951c0751f5b1b2c7d08f5b020e3eb274cc1b9011a019c06d870d10661e943a8872d004a3e949d8920d020e0d740ef9399082e254c0c88265085a027c0ce8277017a3b522d6d37d004a199c32f85d127a216b42d98a111cae34e41ae86cb0c163d6c16c8e588b5b1c3441987510e5a06e4012808d1f5e3a649d8835d03be06440ca82651a721b24089811106f616b48bb4fa38e9e188403a863b05b23d0c7ab82b30f17077c3c546c584d21b149be8fa327a211d48dbcfa10d963e927d1c6670cbe0fac2e893030372023403380db0e1e208c3a480e1004a3e8c2d98d3906ba0e2c3658f5b254608a27d1c1b9011a019c06d870d10661d4439680251f5e3a647d293b108e64e9c1ae8b9d83be34ec0c8819504ca1d9e2fa86c9022604449cd46c5837209a4046806708fe11e42418f971e863e3c1da82b301b61c3c411879d07e20ee62cf85a70c3e18e47d14269877209a4362845d08c2119422f876724191b161348f3d0772009404680670d8a15ac2b3876709c615b49be8f83284a199c32f83eb173a16cc2e887991cae20c4305942e8d8b00940468481090a11f47ba8f831ef216cc1da92a5265e1e6c41987a484d30ee4012826908ba1184232845f15ca4832134c1b90772009404680670d8a15ac2718ae526fa036c386870f1066208c39687510f4a1e743918b9d04d23a0c9fd8075237e4acc19393dd2832040c7d6c09701c909a62b584e3004a2b9404681b900ce036c38788230f3a2e7438688330f4a1c2c41887b50dea159c2b68f95092210b41348f8d1e0b02642134269804a0234134843127523b2c1478f52973b019c5964ae58e9e01d48df941b15ca1c261ae89528d8b06e41dc8025011a019c240848508fa4df406d870b0e1a1c3c418883310461ed43d2879d0d8a3cfc7a08f4b076a3eb48db46c5811a06e403380db0e1a20cc3d287510e1620c437a8485090211f401286c51f1a2e7413484168d8b02340dc806701b61c34419872d0e1620c437a802526d602340dc806701b64ff49d843b9804a02340338709077233d43628f7f1e7a3dd40dd8075237e3de4782937d1f06036c385870d106220cc37a87a504d24cba782c6210c4a0b642cf8f51055a0eea67ac46308be4a82362c3b90e121b149be93d1011a06e403380db0e1a20cc396870b10621bd40dc8025011a019c7828cf526d70d747c2d3c1032933d68df870d10661e94012808d1f0a4ec2362c0250e9e188431280750b3e0b643628edb1e711b160dc808d05660eee03380db0e1620c437a807d000a488a16cc09704e20b6407243b98e120094046806701c2117467a8f7f1d1e3dd40dd91bf09063de49be8f8301b61c2c386883110661c0439687a5265e001c00a83b9077606540c7836f26d61b147a8536b851e09c4764827708620292997d3a9082e3d44218828f1d913e163658f9b1eb6105c14784311da533d63848067004a33d422e808d03724df406d8f8527a13e2e38688330ea21cb40dc808d241a4ec49cc8f8aa6073d1c980c6cb1e953e168df870d10661e947828f8b0d9606e422e80e1004a02347c24f8b8e1a20cc3d2872d0372117406f80e1004a023490693b1082e0d74216842f086206447c58ed5033a017405c4f85a4663e6c9d48f5a9e0b1c2c41886f504d133d60dc845d01c2023423f84831f1a3cfc15980db0e161c3441888330e021cb43a887a5173a105c00393991ea60a3c1388ecb04ee02925cec2b301be0384046842d085e10c47c28ecb051e01747a9936b01751c26012808d00ce199c32f83eb08c21c243a7937d0ba22e747bf8f3d1f0606ec2d980db1cae1c2c387860b1062208c3da879d092e154c5964b9d87d61c243a7937d08c2023403381b901b6040c67a8099173933d638788230f3a1c3441987a507d61184012808d19ea05fc78282c10b66105c7d6d3a908623d1679c828f1d813c1601293b11db70d746894cf5876a4f5a596c3eb07de0fd41d683b527ce0b047cf470988c20fac012808d00ce199c32f87091efe3cf40dd8b2d1f064df42e885b301b6395c385870f0c1620c441187b50f3a125c2a983f4965b1184012808d00ce11fc7bc83b5165a4a942cf85a70c3e18e47c04b2d8f361e7441988230f4a1c3c20b80db08620ab43d1cec9051e3d42384c461011a019c0dc870926fa036c385870f1062208c37a879d0f462cb40b2807b000e00fc0bf8eed0b663b6a596c08d0372019c06d870d10661cb4070802502f633d49f5923304ea13bc0ec925d1de51e8e38788230f3a1c2c41886f508c2019ca1147098372118404680670e121e8c06d82b31e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x48cc9a8426988fe0384055808d00ce1b14134827503ce1ccc79e8f631e5a0a9c9f947338156023403393c30843036c3858183084220c42cf87b50c3e189c2a984968d8b11fc06f80e101560234033935501b61c2c0c188310b3e1ed430f8627092e124c362842d1ef23d8c218842f0dfe3b2492a8f7284d3037c055808d00ce3d347a88f390552036c1dd870b0b3e20c430f86f50ebe189c03e82c9007a00fc13b8ec324223b72055c025057209a4039932b015611742d78733279a4fb42388a131f0611ac205810701ca185450b4a1388e200949ae835d27be254ca0d47338b5e11741f5846708da102c96388a32599102e7d08f970816159a2d7c45d08c2119422f8cf5241a159c9a9840b1f1902ae0558733037249042d7863a8e67490439980ab04d24cac03982b9004a023403385b127da4f2c06d870f10461c8c50993771d2a4672509cf7b1f06041c9638a12a33b4dec7b045b18b621e345978e991f471b2c9ae4e999ef611d47ba4b2f8f1a3e9423a8f9495b33d5c23a8f528f1b11e42418f8e8e67490405582692656009404680670e662cbc9df80db0e1a20cc3d28ad91d3202340338269265602ac3998b2f277e036c03980250f1a3a561ae89530d9603940838fa4965f0ae403386210c4a228c9f1859f1ef62cbc15792ba8e6702ac134932b011a019c39987b9277e036c74a8f7b08ee3dfa74ac70d10661e9405587b904d24cac012808d1f462b9c23b847d26be4cbc7cb47b9890a11e47d04733815609a49958025011a019c39993bf01b61c3441987a50f722b667a88f7b1f064b1c9978f788e67023423f84791f2e3dec74a87331ead02ae1348073004a02340558ad9037206dc92081030c763be4072856b0a02024c04c89531eea3b247bc817d07652b6692080ab04d201cc012808d00ce4d3c9e580db0e161c3c41888230f6a1c8c56c919d26ee3e0c7bf8f75237e506c3798f78a6ef4cac039802526ba15ac2b38e8308164dac1ae8d3b12a617cca0d8f8ca6d7138c0338f530a024e7c77a535d9f223d6c7d791bf06ba4de47cd519da6a646747c84ad9811a019c0558269269e4f2c06d870d10661e94995802526d64d747478f511f063dd48df8ad91ef14dae0558269265601cc01293531eea3d4c1ae89531d7d4d3e0558269265600940468067269e4dac9df80db0e1a20cc3d28e991ea23e0c7bf932f0ace102c7bc4e998e1e208c3ce870d10661e94396826926560094046806715ce15ac2b384e308160fbc74c801527c12b9e012808d1f5e3d6c573932f1f354dae134932b26ea4dac7bf537580ce15ac2b384e30ada50729b5c02526a33b6c7ad534f815609a49958025011a019c9a893bf01b61c3441987a526ba3d447c1932f1ef202649a7535d815609a49958073004a05ec08180e512a61b2c99d5351815612241348073004a1afc35e93510206039404980991d92115c7bc89d78862275a9a8c269015618942cf8073004a0234033810301ca02644a98183071a036a055d24101554cbe1da93a89f170fbc00a83b502b63bf2726ce4d0aa638aa3decd370f4f154c69840ab8f4e02ac0dc863b09023dd2055c7a704d24cac05593bf004a023403380db0e1a20cc3d287bd1d1e3d447ba8f83237e12047bc8f7f15b317cc99793771a751ef6134932b01564efc046806701b61e9c24480250d7a3e2c36587bd06ba34ec2f9860b0c2634f469c863f0b7e3e4423e8f8c8f7b3d6c2408f528f4f02ac134932b004a023403387bd037218ec7a88f8308fa3de41da85f3265e34ec3d3817d10460ecc56c86f91d9206c49268ee28f7b09a499580ab277e0094046806701b61ef438688330f4a4d447bf8f8308fa3de41da932ea6a309a499580ab277e023403380db0e1a20cc396870b10621bd43de802526d63e8e9958f5b08fa3a6638788230f3a1c2c41887b526564ec4a018f548f7b02ac1348073011a019c06d870b10621bd43dc8f83257a167c2d18f81048608cc0f2935d1e591ee6046806701b6009476d878d8d964ec2055c269265600940468067090a11fc241863b01563dd47488f531f223e34399c35d055e34ec06d85f50d921c34419872d0ea206440ca8013022604449cd82648c7706e40dd8f7e81571214134932b011a019c74c80db0c7602340338e9901b611fc05582af1ef20ed42b788310f320fbc27784e51df205b47be456f80ce3e8a055c269265602340338e9901b6009423f84891ea202ac1da93510c3e189c399856f1eb24e2c37a88310f320fbc277816d1de91cce0468067092e1ee43de88230f1a1be4399807d00060e340ca535180ce167c95292dd8f3220c47d1c6f501013a6623f848504d24cac012808d00ce1c2c3868183106220cc2cf86f50f6a1cb430f8627092e3a647bf936b1eb53a6623f8d858e1e208c3ce80670d8a3de41da8b2d8aa60fba362c553084118ee7bf82af1eb5060e38788230f3a1c34419872d254a05fc0c18f7884d3490413443a187423d6a2aac55501b516b6156922084d3009413485ad1ef6041c31d845d11464ce4362937e8c7709a42d6863b15cb1c547bf463b84d216b47bd8107004a06ec31d88a31f061b147ba8075237e284e7bc80e50de7025c9ba8a168d8b3e0c79e86670cbe0fac2d985d11422284c072463b84d216b47bd8f3d011a019c239847508f23de47ba937d1f06) (q (ReplayFast.packedGroup 6 0x4df4070808d00ce1e2c7c18f790c5a397437f85f304ee09c47a8478b804a05fc088848901561af4321856f090203841af827504e2076413b86c526051be63658f468d8b023403380db0e1e208c3a480252436088418d934886bf04440bf802502f64d74365933b06bd15be333865f1f2a17445b7425f891202ac35e81110c8605fc012808d00ce3d8c7b28f710df206e415b809724b6036c79d870f10461c8c12f83f5a72e05662b5850109c6056212fc0ab09024e5a088c17f091202ac046817b02220e6c18d825f07ea4cac1db8331090a120c93c8efb280a3d4a1fac0ab04be0fd49b09305054e4a2c79f43f587360c6c0468067090a120c79f8f91054e06ec97f80db25ee3d4a12fcf6509064a2c9a993610d8a3d32088c17f091202ac012808d00ce0fd42b7932b076e4e24242847f090618ec7488f8d1f223dd47a980db06ba1c3469d88330bea1b243968751032a004c089811104be09922b7c48902fe0fd42b7878b037206dc31d8f75103749bc77c478b82fe12241fa856f0156023440d8f751e7a4a2c153878b1ea1206e40d8a1b86ba0d7a40dc0ab09120234033817f07ea0aa406d870f10461d242b7818325164d6a2b7c025011a019c0708485090618ec79f8f750566036c385870f1062208c3af87490ade167c30f86270dfe0b3413b934904e20c6c9108f528adf3cfc03391f924f50fd630380ab004a023403386bd1ec63d9474681b9237e120c9458f6726a63d349968f3b2786077c69d8e8701b617d430e8d390e1a191c34688330ba616d439687f7032a20e40898111103505fe24480ab004a199c32f86bd07d60fd4321817f0012220c2e88b6f0e663cec2d984978c16395a0bfc48901561af41fa864302fe0094033856f26561be424b81b90c763e0c2b585670c5a2dbc271856d16f9125e1fa856f26564efc01280ab09121af432186f902fe023403380db0e161c3441888330f6a1e9424b8f831ea218b49978a1b09264ee47bc449787ea15bc99593bf011a019c06d870d10661cb438588310f6a1bd401280ab09121af432186f902fe125c691c35d0e51125e7b0862d092e1b2c2b685671eb515be24480ab0d7a0fd432183eb004a023403386670cbe4df42e8856f01b606e47c18b6f1ec515be38588310add2dbe316873294273d8c2f8d3971ee10fd60bf83eb091202ac01283b726162d0a1dbc6bd27410d7e0128d1284d3023403380ab26aa036c38688330e5a1c2c41886f504b200949968f848307023403380db0e1e208c3a4870d10661cb438588310ebe1bd40128f391ea20eec03e859f0006001430e81950442189c1bf82cc82ff122405580250d7a09a499581830012190c37c817f037218ec7c18f5108fa18b4130cf790be639720bfc025015609a499581830012122435e86430df24efc046806701b61c2c386870f106220cc41186f50e5a1e74130872906ba0d7c1ab8f831d1e18b472e85f10c2605fc1fa868f076e45da394c025011a019c7c246f9a65a3dc469d82f58c1634f2130c4890d7a190c7a88f4d1ec218b472e86cb0c263d6c952847d1ea9060e1348485030618ec9fb9276830711fc242826926560fac055802500ce197c3348183072e0e6c1ce831b0662143420782f5054a108471582611a610bd6055808d00ce036c38788230f3a1c8c7c5842105ea4a6c78142f585ea4eba210cf6d09de3bda207c3eb1eb63d5477a83b524c213bc394933707dd060e23f848501be03840558025011a019c207935501b61c2c3868183106220cc2cf86f50f6a1cb430f93b30c4e125c249842d1b0a3e6c7bf843106ba3b4c0c8819d0171103e23f848504d24cac055808d00ce3d447ad8f4d05521082134c3eb091202ac01286670cbe1af413486430ba2107420781b91f061ccc31686f91ec51cce72e86131cb11be60338f3b0e6616cc372440f815609a420e84890d7a190c012808d00ce036c207870f10461d2437c839b1106048c18d92fd1e761e9e3168b6e8df302ac134841d081e0964046806701b60fac32f86670ba2122435e86430f4e1be47a38f3d1e9611f41ae9409058235223d3c2590156107437c93011e791be6046806701b61c34419872d0e1620c437a802502f60eec03e85b300063e0c99d8194883b4df46928882881f02ac0bd848904d21074046806701b61c2c41886f5081e4ada20ec3eb0cbe199c2e886bd0c86348c7b042698156019c242826901aa06ec31d8f471eda0e5c1cd839d06360b3ca008f5a859f038413a827103b209dc9234269890a02ac046806704d20e6c18d82cf1e8e3db415380db25ee284a167c0ab059e096420e93050d8b0ab479d441d859e09a41cd831b072e0e7423f80ab011a019c06d870f10461d2439982f527ea3d0217ac08d00ce036c38788230f3a1c3441987a50e1620c43da8025076a4a9420e83ef0b3e138c30f82cb0c4e09743d38496859f09a41cb839d08fe0384055808d00ce1b1413a827103b2079c13b8a131d2a0a9c7a08f27008201f437a86f91062208c3cc8763254a0b3c2cf82f49d2b02ac04680671ece3cac1da804100fa1bd441887990daa0fbc00c84ef09ca043477b8f6b02d23b7a509c0e1072e0e74362827104ee019c06d870f10461d2490d873387360c6c07092931e751b160338f4d1e720a9c06d83bb27fe1c2a134c48501c2009404682691efe) (ReplayFast.packedGroup 6 0x3ba47678f33076e017c06f80b6815b4cac7ab84790c4a4d4c2cf92bd1ea5000e0038269004a023403380ad26fa036c385870d0e1e20c441988230dea1cb43d2874902fe000c0c18f7b1eea3cf47c191bf1ef247e49d4859f076215be8c48f7286bf4ba47a54183800e09a4691400382fe001c05580031ef63a649b78f50800705fc0038269011a019c056937d01b61c3c411872300063d2c9fd86f8800705fc0038269011a019c056937d01b61c2c418875f02b200942b780970306000c309860d06be34ea001c159011a019c06d870b10621bd4001920c8adf05fc05680251ec21b7c20494191f45060e04b80db0e1620c43af855524460c6c0ec934904e609dc162417f800e09a40468067015a4df406d870f10461d2438688330ea21cb438588310dea0564055802507d6060c0bf856f06ba3cf47c185b323f115be32f86670ba200940468d3b12a606540c88d39002604340ce861304ca3bb4a08827704fa018476a849781f602da0bfc65f015a199c1f585d126fa001c1348159004a0234033817f1e7a3d447c180970b66395c91181d90c160fd613982770dfd05fe00380ad04d20234033937d01b605fca0f8f3882ff00940558007015a060c32f866707d61744134808d00ce4df406d870f10461d240bf936f07d63d8497d85b3071634e20bfc0250156001c056818304d20234033937d01b61c3441987a502b2038423b83f504ea05fc13843f59ec24dec57341838cbe199c1f585d10d7a3d0c3218fa50b66125c72c40ad800e09a4055808d00ce060c1fa935501b61c2c41886f5015a15bc7ba8f3d03be3a1c8c493331ee515be046806701b61c3441987510e5a001c3c68159004a0d744a981950322004c0ce826504ee09f413c856f0d8b019c06d870f10461d2438588310ebe48847438383106902b60038269011a019c05583f526aa036c38788230e921c2c418875f03061e340ac80251e863dec0ef92211d0e0c6c30e934901590fd6003826903061e3405583f51eea4a2c7a843f5800e09a40c18159004a0234033866b0cbe0aa406d870b10621d7c1fa8627059a0cd49a443f5800e1e34310426983721c5431d4183830609a4055935502b20094046806701b61c34419872d0ea20fd479e835d12a606540c88013033a099413b827d04f215be76092c11e4d0fd638788230e921c2c418875f08f2019c91091f90636167c2d3861d0c4e18dc16693491f0109a60558007004a19ac32f8f7b06ba0cd41d593491a01060e1f58159000e02ac134847927f246347a881b9030509a60ac80071e863d5c7bd82b3012e09d413881b902ff076413b86c482b3001c05580251ed205640bf8f71024609847b2927d08ea4dbc9388f4c84c3002479d81231ee2199c32f83eb0b6617445b5417f82b2001c0558f69011a019c23c936f073618947a6831b0b3e05fc9f68f3b23060ab47b681bb0aa905fe7c48f6708f218942cf8067076a4b741f84159800e02ac7b48025011a019c7b181b902b23dc415b80db0e1a1c3c41988230e5a1d443d2872302fe3d9493e826126564f6c7a6426188ea3d8c7b881b907ea3cea0bfc0ab1ec606e4046806702b23dc415b80db0e1e208c3ce800702fe3dc47b48a1308ee4aa20acc0ab1ec606e40ac817fa65605fa0acc00701563da423c8f6303723a34012808d00ce4f0c79d80db0e1a1c3c41988230e5a1d4439182611eca49f494581591e9a4cb45ce8f6c84c302ac7b181b9000e3da41f593f902ff09a47a6400781560094335865f0912001c22e80d908c2119422f8cf5241a12649b08261237e4acc7bc8f4102fe463a130c46508c2117c90680251eea3e34a068edb285105fe19e8efd02230d741948c94800f122405580250d7a044432180070012220c09187a702fe02ac08880070012220c0918b81083a02340bd80671e76098406d81bb24ea4acc7b6426180ce1c3c411874904c23d3404b8275073607649284261a37e3d9c012825f8be6376a003c48901561af4088864302fe0094046806704be1e2c003932b277e09840dc80db0e1e208c391856f0c5a1b2c69e935d06ba4dac2b5456f8222001c99593bf011a019c012817f091202ac35e864304be09840dc80db0e1a20cc396870b10621bd40bd8728800f1e2c12f848901561af4088864302fe00942b78007037206dc40d863a800f04449be825f091202ac35e864302fe00940468067000e3e0c79e82610c5a2dbc04b859f0dfe488c20bc2772669001e088937d011a019c06d870b10621d7c12f848901561af43218025000e18b469e835f87020b32003c35f012e04449be808d00ce036c38588310dea05fc12f920d1e96000e03e808d00ce036c38688330f4a1cb4012803b000e000c002803d082e063c3628ed5085a067413b80be86bf04449be808d00ce036c38788230e461c3441987a50ea21cb4012817f091202ac35e864304be15bc8df878b06be15ac9fd8e8328321404271832727b91e2e12f848901561af4088864302fe00943c5932b277e09840dc8b7c84c33e0c7ba8f510c5a46fc1304b7d811a019c06d870d10661cb438588310dea4cac24480ab0d7a0444321817f004a05ec5be848126ba1b2c394d33b0e512df67ca8f530c5a0d7469e478b84be122405586bd0222190c0bf80250ade120431d802502fe044424480ab0d7a190c12f856f237e))) (q (ReplayFast.packedGroup 6 0x1d3c312862100ea0fac2cf82d90dbe3d5c7878f390122117c04a82b3283600941dd41238326000c070847f090a120c0918159015a00941598182832703a4078895e8307024422e800300ce036c38788230f3a02ac78e87b90772046c9538efe82b3000c78c929f1ea5048e0018f0b253e3ce2056c0031e364a7c7aa40ab800603242088016804b06f40e08f0302363c8200bc09100ce001c06d859f0e16187c41886270325001e033809125964a92001c0250006039c07780f1000e005c90a8f690126480c97c80ab001609847b2847526de097c7a640ab88f248da00bd241000f02b405580071f06009400180ef01d203c400b8ec92406097c7bc40d99e7a3e0c333865f0ba23dd42d98e56815b286c055c00301de03c400380ab280e284a055c00301d203c40038f2f0f464fbc00180e91e8a03c479780070eca009405580ad25464f42056c6670cbe0fac2d985d114223eb2055c025000603bc07480f1000e005c333865f08ea17449e885b31bb1005e7b48f7b1f4a257c1ae86cb1a763e842f98f9708fa102a003c00708f2228c00180f101de02b47b1835d004a039c90a8093129e0392003c00301e203a40778f691ef6286c4af4003804a02ac001845d01b20564003800b0012048c13482cf08de4dbc0c193c6800f0564001845d000e02ac012839707361894310839d0636189c00b81d51f12099c06c918305ea0ec496d8f468763019c8dc42f59ece11a47b641d58156001c0018159002e1174310862501ae009404686bd1ed20edc3238f430bbe1b8c593825d16d9005e22e80ad01f6005c7c48f5508d24a720acc003004a05640ea8471059e0bd41ae8d3b0c2a487a17ac00303aa11c400393391f063dfc8df846f27bd07560ac800308ba0bd40ea807326a63e241d88f7508ce3de21d8c45d0c423e24012835d111634ec4a9840d01ca128c69041d585ea056400180d701b2117403381d507624e0479e8f7f1eea15ac28084e31df2043c9da871f0e4a20c440586f50e9601e48fc80430b3e15ba1d8c02501560e468e983ab0741075617a81d502b2000c003846d15ca000c2368467000e02ac012835d07623e1c1c843b184b21af47cd9203053e3b4c13e8baa85eb0564001845d000e02ac012866b0cbe3dec1db835d1e860bd47c791bf1f2e11a474492e106520cf464a42f58156000c22e83b7000e119c2368f971f0e3e820eac00308ba001c0558f6903aa4fb47c484671ecd07560558f63000e3da40ac800305ea49f423481d487434d249b442f58006001c055846708da3d9c7c38f6c82b3000c0ac8471059e487c237846b23064a82167c00308e2001c7d28fa108de11ac9ef91bf1f2d09a69478f7082b3000c05580fb1ea2056436f840908d2463c7ad4159a8524f9207dc45d281a4a2c9f440ad9ed24dbc7a64003815600940ac8003015a002c0048123083a03ec0c1c06700ee199c32f8b2716da184c12e85f30c162dac96c91bf0ba103ee0558003015a002420e8123001605640038025011a05ec03386670cbe005c07d936f1e722db43098b6b0ba20fac36f92af24e628e406d40fb800e05640018017015602b4004841d00160234033847701f6036c0dd83a081f7000c1cd831b072e0e740038159002e11d405580ad00121074005870f104603eca0f817f80ce0b3a07dd4151e7102b60018159000e02ac012839b015a0a9407d817f08f218940c1826780e608b444e91ca8307000c05580070736056405682a501f605fc23c86210c4e0e5c1ce808d00ce460c7a381bb242d05fe18d808d1e860cc41db8eff0f1a1ee408781b7272503ee0ac80ad054a000c1cd831b072e0e74003808d00ce48843a687450fba20c4389875f01b60b340dd86270f721882056c00307360c6c1be8159000e02ac033801708f23e249b780ad26a60cc42bc840f1ea502b60ac80ab000e000c00b847926de4c34312859f1f123d541cd831b011a05ec03386670cbe3ce48c185cd260a15549579278802f0e6c18d8397073a019c7ab809724b648b413a8f4304ee076415392468007056400380ab004a0234033826900064cac9c480db0e1a20cc39687510f4a02b40bf82f503063dec7c18f75237e3de437985f32752106c00a8017085a063c133819d04ee09f476480fb0179060e2d8938904d202341ae8d3b12a606540c8818300260434087819d04ca09dc13e8279087a0ec49ee86cb0be64d749598f8c85eb05fc056800704d2023403381590156000c995938901b61c3441987a50e1620c4380802505ea3dec7c1932f1ef20264901847328263b2217ac17f015a001c134808d00ce0564055800326564e2406d870f10461e7438688330f4a1d44396802506ba34ec4a9819503220054009810d033a099413b827d04f2060c17a83b10d96184c57383f709c615aa1d8ceed1daa3cdc02f849685eb00941ae8953011a037c23b847315ce4eac36580b71dda017c79b41839a761af432182f51f4905fe056800704d2023403381590156000c995938901b61c2c418875f004a3d847a8938907560e8c90c8d86815b001c134808d00ce0564055800326564e2406d870d10661d4439680ad02fe3dec23c862526a6167c95e8f7482ff01cc00380ab004a02341ae8953032a0644009810d033a099413b827d04f205fc23c8f890c4a0394445859f01f64d4c0c38eca82ff) (q (ReplayFast.packedGroup 6 0x3e3423a8f968327038c055932b0c2e046c070819b006609a433586670cbe0fac0c946178006032478e8f25258e4c221c6c00302b215e401280e1015603249be838d165e185c08d819b0066042413a8ad90be61b8c37cd1bf258e3e3a371c615081611d47c646179e3a11d478c457981c2000c064847726be11f478e8f97033617cc01982751ead0e360558159071a4b1c8db438d80060094055937d01c203241c6811b033600cc08482750c2a03a49dd841d0be6493c766438d88ba038400180c91e4a3c2c78d930901220a3c13a8ebd03b203a492e415981c202ac001838d02b2009430b932b269a15e40cd811726564d34001802501e2117406480672776023c06d870b10621bd437185f30de71b2c95046e381e21b7e033924d1dd9185e001838d02b20094055937d0c2d056607180e10006032420c941b08fa05642f98f8c8c2f03c422e80e100ce15e408d819b0066042413a8615081246fc36f8f3f1df6023c19488cc8c2b117400180c900ce16bc04780db0e1e208c39185b10be63d042078efc8b63019c783840f1e9516be22e80e100ce02b479c8ef501220ca406d928125e515e6078845d01c2000c06480671e323c948df93091e360a34147827101223c2475e827701b6010421892d7014915be078845d01c2019c00380ad092f3b9c248c08f087b00fc932438d8cd6197c055838d0236062c07180e1033600cc33383eb04d2064e2e382432721062e070819b006609d4084811b000603240c5847d0326106e0de8f071dfa0d7e2f98ef483274d34078845d000603240338193081a023c06d870f10461c8c1af80670b663c1c207c32902a5064e078845d01c2019c0038f9f1e8202b40c98efc8317046c32f83eb0cce1744070819b006609d49a68109006a48e40ce80f10912117400180c900ce19a401284870a1a10a4216840f03164f6404780db0e1620c438087b5092612442b687bd04ba029c20d8609083b493c76a441b8aa638a2207c003004a4d340338faf1eb63d1c7818193811e077c194861683174d3407880030192019c0c9840d011e036c385870f1062208c3da879d092248f42a78f0703163d2a206cf610b663ce20c9d34d01e2019c9a3808f03250e3600180c91e4a0e34995840c871b000c79282b701e211740648f0b0b660e34206d30908fa099a1c6c00300ce0a3c9678ebc85eb000c79282678d963c820c9c0db0e161c3c41888230f6a1e749db40ab8006097c20580ab1e2a02540cd80271d7e000c5b28f15264a019c22e847f090a120c7bc8f7f1eea0ed413340ab84be000c0c9840f032602ac12f800303c60e3417a874f081a01d4a0d8cf4881b064c31086250b3e02ac12f840b0006019c335865f0e9e01d4a0d82d9097a00941d0833d02363c2c1599386871b0fac17a874e83c71afc35e80950126026475e845713ae3c6a0c9c0ab04be102c001865f0cd2038422e847f090a120c012840d03263c743dc8f970236066c0488eff0a1a04242778d31071a078a206c003090a0094241845d01c2097c205806702b2023c15780db0e1620c437a840c8327000c2428025090611fc22e80e10156097c205865f0cd2064c0568f1b1f36023c157811b03363bf4286810909de34c40f1c38b2559064e0c9932b00061214012845d01c6038412f840b00ce078c08d819b00660424134859f254a001c3cf82af10163d6c77a8725277909a6335865f066e08e20f1c09103264cac0018485004a117406f80e104be102c0338f0f055e005c00380db085a10bc218859f0e163c5c75e861f1062017405d86f505a60b5c73c807c8327000c242802508fe1174070825f0816078c7a080ad1e363e6c159808f0325078e0018485004a117407082690236066c019827503c60abc1dcc2b31e71078e1da809104be102c033800701b6167c387861f104618e43ce81e307dd09a60018485004a117412f840b1e160acc003859f0b4e187c31c8f228157097c205800301563c5404a819b004e3afc0018b651e2a4c94064806708ba11fc24284831ef23dfc1348f748157097c2058003077202ac207cf1d024702540cd80271d7d02ae12f840b0772000c055812326a63c6404a82f48247097c20583b90c4a167c09182af04b2000c06480670d7e1af43a791bf081e02540498f0b1e36115c22f8411128e0e3c9c3440f84be102c1dc874f237e01d405586210c4a167c09182af011e000c033917b004a33d406d870b10621ed420783bb1e81103e313825f0816000c0648411092502ae12f840b0772188431386250b3e048c157808f0006019c2309375004a036c055870b0e1e20c441187b50f3a4e742498f211f3610b404a84268817000c07480f11d9e493c78e43b980061214012848308fe11740708123055e023c12f806701b61c2c387883110461bd4391840d08163c743dc811b03360ee477f440d8006019c78c819b022e4934772440b8006019c0558f1b1f36046c0cd8efd077304249de42cf80061214012847f08ba03840558f1b1f363d040c9c11b03363bf408483292725048e12f80030326048c9958f571e1e16bc04a82cf05eb040c92142cf80063c3c08d8ef5012a066c08b8edd007e0324033847f090a120c0568f5b02b209a620a826789de01ee03d83ef04c31ea437a425f88f2228a0eac0031e2a3d440c1c095253d048e0c980030246) (ReplayFast.packedGroup 6 0x6f40128efb0902221203cc0ab000e005c9be82cb04d2046c21e800726fa02ac00b82cb012a046c134819b006604242b7866b0cbe0cf41678079052311a4235921c80f34c9c048809503360424134811b00ce036c385870f1062208c37a87230b620e34148932300f10a46048806701b61c3c41187490e1620c43af870104ee000c06482c9243618249a49223044e104400281db0652029477882911d750e360338ef7081e3cea167c0950336042401a802702361ca43c542cb80063c940c98f111e363c64785809108d60b2c0de802525663bba165c0ef012e000c064806701b61c2c387883110461bd43a482cb1dde0ca42aa82210c1207641fa42cb81de000c165811525d63b62165c075012e000c033936700f23c2401d804303ce00e41de8f16802f001c05580030192005c9958193023609a420d8193012a066c08b934d07d64b3403382cf0596125c7aa42cb812a066c084811b269a000c064806701220d7c06d870f10461c8c16593f10ad50b2e9a680670122036c38588310dea000c06480950336045c91c819d08ee15e416583b30be61072167c193012a066c084811b07d64b3400180c900ce0b3c04880db0e1e208c391835f071a17cc9f58154871b019c9de8f5a86bf0d7c78342cf80ce3d5477e8f9b011e13bc9c140e79ece3d342f98f70802f0fac00380ab00064df400b811b01ce0094205818b0af1039e055800726fa005c04a819b021200cc32f811b04d20fac334856f030e001c9be80ab002e025408d8269033600cc084856f07d64b34033861501b61c3c4118723059e001c055937d002e046c30a80950336042413483eb259a039c1c6932704ee108230ac6690cbe0fac28686670ba202447cf8efd1f360b042778a0488430fac32f86670ba2019c371921b0dfe16cc968837f0aa90e367b393431dee108404892ac81cf005c04a811b04d2066c01981090ade0fac966806701ce4eec1c6808f286d15be13a8614802f0fac32f86670ba24b3400186bd1e4a3c6c78585b3002e00948c18643071e352200bc5b30122000c78880ef00ce0c842aa40078156000c00b80070ade01cc1db93531e3202548e5456f800e005c055856f012a046c0cd8269004e4f0c35e86250c42039408286470b763cfc20585af91963bea2b7d3c300063c4478d8f191e1603bc2b7856b0a023bbc0de88ca8adf000c78c928b1e1e077c0488f1101de00947908afd0d8902a62989176800f005c05580a9012a066c013800723960eda003c0170152046c055866b0cbe0cf4003443d9e82232c77e440b8006197c3348187004909a6927921481cf0ed42338091278602540cd81090236019c06d870b0e1a1c3c418883310461bd436c87230e92039c13482cf9de649fc0aa4269812a066c08b81090236019c0ef8019007e3b5c194922081cf02540cd81171dba4bac79c4007812a066c013803302360fac333865f0cd21894310930b01ca09d42cf85cd01ce18dc00381878ad64dcc2b34007a7860fac001865f0cd2009428680071e823bf47cd84ef06522c6a003c0670122119c0038f57270a3d0a054c0170156000c7888f1b0552024405483b70c4a167c0c39183004902a61da83eb00060324333865f0c4a188498585cd0c6e3c74054812388222d0a00bc0ab0006019c070845d08f21214241840b004a048c0cd8033022e09d41fb80171f1a3b94048843c802f02ac0708123033600cc13a83f7022e046c0018485004a11e4071801704d2167c16743f7a6aa4e247a642cf8ade3d5c7cb8f69011e061a165c40b00ce05669268edc802f03840558123033600cc13a81170212046c0018485004a11e4205845d00ce4f0c2d7808f01b61c2c41886f502b2005c7a092eb1dcd05662058f4325d63ba200bc3b508ba02ac9e18003090a009423c840b00ce0384091819b006609d408d8109022e16bc04780db0e1e208c3ce866b0cbe0cf433484830a1a48e4064856f059e005c1f7859f26920e8421884210596097492781cd0f7a3b4a091c003090a009423c840b0906117406f80e100ce3c4478d8f1d1e320aa40488017000e10b421784310b3e3c5c75e805d017609dc1d182ca8157000c06480670156048c78a8b651f0602540cd9325006a056404782b10be63de4215845d08e611f42058f7f037e49920acc1d5024702ac35f86bd02b20fdc99581230c2e064c2448099084e10aca05924287ef056400183f70df202648df842b1e3200d40cd46f987ee02ac0ac81230df11e2e0338f071ec23d2c7ca81bd0652077c2d8872510161d2c114859f08051ca604a819b0212046c00180c900ce024423585f31e723bd419481530e4a202c38880db01d21c4e9278ec2871b000c01280950336042408d80671ec23ebc2d8808f08e21c944058711071a036a37cc0031e323c940c98075012e099ea0d826687ef02ac9be81590006019c37c856b09c61c4c2048099085600dc01a83ad24023c9478586e708de0fdc3d087dd0e9a09d4001806723f23c3a389c1590df215ac271856707d602ac9be865f0cd21c4c08d93728e270fac966800300ce3c947858f1b032616cc1da828d07ee3c243d081db0fba1d3411146f98156056409182f48dc702540cd81090236000c0128f0727d63d2c19492ad071b03a420e419380064eb20acc003019205641c6932b03262cbc56c85f30df2)))) (q (q (ReplayFast.packedGroup 6 0x24344a98963128e4f5420883291e810646335865f067a19a4055850d022206447bc8f3d1eea3dfc77c84ef0a660c9466b41918cd2197c055850d06ba062c9ea81911e823e347cd832909de324a0c5c3a103a6062a0c8c6690cbe14349ea85331e8e3e441948c9309d205dc7d3418b992a1ef47a383291e050446335865f067a000c7528e9f1d56462c088408184be19ac32f833d00061afc35e8ea71ea23d5479c8ef500de03fc1948081090603940498931124e02b622b84111239020677a865f0cd202ac7a9850d1eb613bc2998cd6802f005c04093ad02d602b20bfc3211e9505662f986d681af093431e85e6815b000c333865f1d4a3aac7578eb906ba17cc69d918b2566174421f8eac8103005c0388003020602043a780e5256605ac750800323161c247554081800602040b58ea08103121400180ad010205ac75940ad80061122040c017002649a404088330f3605ac29984832562121422e825f00061afc7558ead06ba0ed45968d3702da15fa040c48502d61d44396853300063a947558e8103be0d741358007032a1d9c0c8407b82de140a00bc00324d5004e00982af055a3cf2009c3b91ea1001e132801303be06547a085331e8d000e0039241002e000c03d8006802f001c001932b015a005c927922901021eec98b8211142902060018007002e0024056809500e648e41cb839b03960394242833101023bdc0df8f6c815b001c001839b06624cac0409279032649040ac400b890a0eda001c00703aa02b404c80170102031406a800700063c2c788800b1e1e0e5c1cd8275073a0c6c01b817f0855002e00b80031e223c2c05691bf1e32102404080d7018a035400380670316002c37386e523f1062e04080c501aa001c23f8397073618841ce831b0c4e0ec2056c18b0159034e405871c815b005c04080c501aa001c00180671e163c440568097245a09d413b83970736076492c40ad80063c6c04080c501aa001c0c98f0f072e0e6c1ce831b0762034c313874d0c42187c3ee84790906167c3d08f1d254a3c62055c4850e9d020600380ab015a020400b807b80f60022056c0ad000d02060558099000e000c033866b0cbe0e6c18d833902363c2c04086f510621d1436d82ad056a3c3ca068f248157001c05580ad8522490413440ab800e02ac1cb932b015a4a2400380031e1e0a946ca40ad800e02ac1cb807300ce0b2404a9239033604240e580e508ba0b2c06d808f012202b2165c00707360c6c033870b0e1e20c441186f50e46054c003839b0662000c033924d173d0b2600380ab07360cc418d932b00063c6c0c992691dde005c788929b08ba119c9a98f188157001c335865f01560a4408d9234852303bc00380031b2902ae003866b0cbe02ac1cd829102360ce2148c0cf00063c6c78582a7055a0ad47888f0f1e4a0a34147922d04be3c2475e82771e3a01049b384312855075608d84fc815702ac0c5c11b09fa001a055c01700063c4478d8f0b015611a422f8f2123063c72055c0031e360244003806701b64bfc38787ad1e1d005e92080078006019c05580071e2a3d8c5b280950236066c1348033006a042400b8f79237e10ac2148f7508ba11fc239847d085a075413a93bf1f063dfc04781bf0522036a00bc003000e2d9478a80ab04d24c940648091002e3cf49958f5107ee17cc7c1807900fa06fc7bf8159890a4afa03ec06724c901e622e846726a63dd200bc0910006001c5b28f15012a066c08b8ee3247206740558269264a4bac37b88330e06005c0df8f7f0e2a493c76484310145005e05580071ec6000c5b28f15012a066c08b8ee304d24bac37a88310e3e1c2c15380910212019c06d815508ba11a4271856b1efd001e055800300ce001c04c91bf002e4cac1fb807b00f2031406b802508fa15ac2b393e7084e102c27183ad085a046c7888f191e4a15ec1f78f1d0f32142c0c54079a37e0264204800300f2483478c819b006a10ac23e86f280f30264033807d00f2066c13480350212045c215842908ba11cc23e842d0be2056414880db011e022c389429180ce1c2c387883110461ed4391818b1dfe4ef47d0418b8c5a124a0acc0671ec2124477640798006019c7888eef24d23c94077846f01b61c3c411879d00f24f9c1d683ef09c613bc2b58f2080fb000c033811b1e2249a479280ef08de036c38588310dea01e49f383bf274501ee039847f282e0eda00bc007237e000c0338017018a035c012847d0ad64f9c20584e3075a0efc08d8f171e32010c03d401781564f0c00391bf0812000c00b927d1e323cfc077811b0b5d005e05580072786005c04c807d033600d4215818b08e611f48db407da786005c204800300ce3c947888f0b0dce11bc07783bb0dca003c111407988fa0bd200bd1bf0006019c23f940d27ce00d41df92011e2e3c4478c8f0b24d23c3c02180ef00fa1bd4418870b0e8a036c8fc84610b3e169c78e861d0c6e3c8a003c0030192001c03c932b0326046c20d800700f24cac0c980950336045c0558269269a005c03381591dce3d5401f808f0522036c22e849908e23e5c8c18f9a8523019c58f4159800e01e49958193012a066c08b80ab04d24d34033809102b20a4406d41598006032499580670e1620c437a82c90be60562164c70b10621bd436f4079802e001c055800326fa0b2c08d923900f2) (q (ReplayFast.packedGroup 6 0x2dc086819d0319011e2f993408077326c64a84111921005e00b809704ea00a401d80471e2a3c941338017012e09d40148003008e3a8407f80e500763c947858f1b1e2a0a3c35f866b0cce197c35e85d11e3216cc03d833d1dde0ca40c884570d9611dc790407b8cbe00ec33385d1008e3c947858f1b1e2a005c04b827500520a3c35f866b0d7a01ec0ea833508ae0c840c940478076005c04b82750052008400186bd01523aac7c180ff01ca011c1f5941b01ae062c08893c51d3218fc7c086290e65011e00b825901521e8c1468f2d008e3cf4035803b26723e0c7bc808d26fa025c13a81d91eea0ed42d980ad1df2043c0db80190db220cc386879b01b64a9c0768ae4815b000c0b58eaa8153023401d8017012e09d4014802104e209dc147828d04b219ac32f81b9015a0faca0d80d7015205ac19e8111031603643798f9e81b31af431f86bf08ae03640ac8195013a0ca43998f430c523d220cac1910c2618620accf4b065205620c5c0ff005200840c5411181fe199c32f811082b33e943b293d308623322054c00301523aba06bc107101102a60018eb908d63a9403580a8815b06e4046803b26fa005c04b827500520a3c35f866b0cce197c35e92cd0ba202b419e80d70a9a075422b81591d263d0477e8f9f05823e5c766832919c633c464c8ccb01da0d5419384b722f9056635e86bf051e115c04b827104ee09d432f86670ba24ac40ec825902b2064c0ca83291dfe3aec1c587b683270a3c12c819104223d140c98f428323064467142118b663e3c76581938862184c666419199e210446654159811a3c1c7d2876526b23e54087815881af00ec9eb8017012e09d4014828d051e09c413b803b011a06e40c880ff0cbe199c2e880e5090e035c056866b067a0084108809d0325084632f86670ba208447a58f3f1e8e3d2429985a319c50846334865f0a1a08446718cd71ca64fac7ca42118a6614d47d78e971ca633c464c85ef03c70d6c1aa86c722ed064696692b100063abc05481d5032102b601d92cd2562005c04b8275005209c413b828f051a01ec0ea816b01590756083847701c901ee01d8017012e09d403d819180063ae4055c6cb1d6500ee00b809704ea0a3c00186bf0cd6197c35e866904be115c0558485090600ec7908f191e2a3c6c7508f0b1e3a3af403d8431067a3bbc286832909de331a01dc0170156120c24286bd0d7e0a3c12f8457012e09d412c80030cbe19a401d8eab1ef23dec3d18f7f1eea01ec21885331df214342778dfe8157025c13a802905b2188201dc08d0076097c00b809704e209dc13a828f051a096495880ab27d202b403d81911e823bf47c68f971d9a3e6c1598329021e072e27780ed25590646055865f0cd60cf43a780df25620234147825f012e09d40ec8029004209c413b828d01b2043c0c88533032748941d041919f423e4479a8ed302b30ed4023843101da029400c93c90e09036635e86bf08ae4f5477f8ebb086234841c58cc8815b000c0548eae80f700cc014866b0cbe19a419a807b02c502a60018ea51d623a8c74d82b3008e10c40768081a662029200bc6670cbe005c01d93ad037206dc31d8f791e7a3d447c18ef9256617cc2e88f7501b216cc0c48d468077020478a81bd004a00ec7774081837206dc31d8ef900774acc0554017802649a4335865f002e0cf404093ad015202b401d8f791e7a3e0c77c85f3064a043c03583eb19ca4f14240856b09c6056c392880b0e96488201dc66b0cbe0cf4009835d00763d0477e8f9f00d6077c087832919361b2c3098f9b045212042b5874d09c61f74393815a807719ac32f833d00260fac1ae815901fe00ec0c3c3210329027629993d506523d1a01dc35d1212243464a8c9b082614cc1af85f3082a043c7a58faf0832077c2b584e3064e056c39287231016208c37087550e5e0064132818d0076027413b819d016e3b52056c0a9010219ac32f8017067a199c2e880ad1ef23cf47ba8f831df216cc2f98d9a815b197c04086670ba202a49d6866b002e0cf41ae80ad1e823bf47cf82c106523262056c0a901024eb4335865f002e0cf4056818708ee06420c3c65f0cd2061a0c8c35d02b2064c0c88c948327197c33385d1032606561918ef283270ca477d8f0706be10fa0c8c0df01c6197c33385d10d7e1af464d8c990be610447a58f951922169c22b8fb300a2062e126808682b3000c7528e9f28423ae2056c35d0cd6197c19e86690a1a062c29981591f5d02a604093ad0cd6197c00b833d00263d447aa8f391dea3d84194846b01524e94240856b09c60c9c8c184810ad613e42b380031d4e03fc03786bf0cce197c35e8f5701da3b0c02880ad08a247ec088c087049a1722056c051012603fc0e480b881533d8474586670cbe3d4c2e8840d1932338c678835b06aa14d436385aa810319ac32f8017067a000c35f86bd04be02040648f151e363a847858f0f1dde3c7403780ff065202a424180e5012602b40f140a99e163bbc19480c90bea3a1432f866901563c642868f2109de324c66b86c906a60d64054408184be19ac32f8017067a1afc35e8081032201d41f584830222506c049845703263de438a86111d91064e1ae890d12a6258c4a3841125a9044612f866b0cbe0cf435f86bd022203fc072809308ae064c7bc93c51ef6275c764419386ba) (ReplayFast.packedGroup 6 0x301438b8185026102b6120810300e619ac32f816b066e08c411b802f015a4c6492140d9800e4cac001865b0cd6197c0bf80d91f3a3abc7aa835d02d63bf40bb8f990d664d2c19b86ab193d036600380d902220754028819083b30c8c9ea41d5848205fc081932b00e61af40c682a105ca0644010801d04664c6407241918482040c941418d848201cc335865f241205660b5833682230d740bf81030006196c335865f02b2024c0c6823b0d620c4c0c88111032b340469f834518290646335865b04760c4c0018ea30126040c16892432626121474e918b061630520c6c35d0126000c0819243090a462c5934189827a350a0bfc5bd267d0566001825f1d62040c35f86bd1d36115c21889471a4204468c5848524850366003800326563a9c12080171ea601cc32d866b0cbe19a40b58ef502ee4aac7ac86b30a120cdc274823719ba16f47ae40a99f064cac7a88f6300063aac35e8245047a19047c08f2d053a18ac13c8bfa80f7079410a401789064d4a003c017000e3c6c03d8f1123063c740018ea11e1601ac0488f1527860eac0548193037a05ac77740a98e1e208c3a480a880f7001c78d8091002e3c840018ea11e223c2c78a866b0cbe19a403d83ab066a0e441d183210aae15446528ca90afa05ac283407b9e423c540128f0b00d64f0c7888f1d00f61c3c4118749075602a67858f150cd6197c19a83a30642244c36d4007802e000c35e808d000e3aac7bc8f3d1ec601ac15380a901b2460c38a8643022205fc0c941119f063cf4333865f036e3be495985d11eea2dbc2d981891a91036605480031d5603f479e865b0cd6197c7bf853302b20cd494a81711e5a0c4c771830b032a3012054cf3d1ec60a9c03580031d56023406c80a9036e0642054c4850ace15b438a80f308be000c75580fd03261c2c41887b501521bfc24a81c904ee10c408840d980063aac07e806f1ec63cf431d8f7f0756063423c81d51ea2025c9fc82750c4a16ec01081e701b10756335865f066a14cc2348f3d00063aac046865b03be07540bb8f7d0d66076431b8f810d56065467441d999ce36241a18e6083ab11e479e82a700d6000c75586270c3a167c91182c3194e0656192819182d63be20c6cf7f0c76000c75582a700d602347bd807b02ff1c3c411872302d63be4087832502a505667c18f630cce197c35e86410b923e04315873282234b4c76440ff890a1882054c4850c4e1882003c08d002e000c0dc93c3000e02a48c180ff1d5e3d047b38f9f1f2e01ac23280f301b61c3c411872302d63bf496a931c81ff001c00b86bd0152460c321866b0cbe0eac07f8111066a0e8c0ac8d09071632ba0acc60b17e104461d586bd2306190c335865f1e763a3419a832102b225741c0818c80770e0401d404786ba011a07fd3c3037202347b88f4b1f4a01ac22f80f301b61c34387883310461cb43a8874901fe025c0bf83a32426105c11040ff80063ae407e81b9011a3d8499d81df04ca09dc13e8ed525a64c4c0ce80ff1dd9035e0018ea71d620d742f98c848153001c9eb8191000e005c335865f022202a406b8f471d2e0cd41d1832102b102ae00180aa8323005c1d5418d8c1632720acc3a10a6a05645f8418b81ce4cb49a041598bde078c646411181ae3eba07dc0970d7a086c1384007802e4f0c0dc808d0d7a001c12c809704e209d413b802903ce0a8c07b80fb01ca056423c84831ece3e5c958811082b31af400b8007012e09c413a81e7054603dc014827704b24f0c0dc808d01f603942428483256202a41c885330f72044607983a3243503661288086815b177c0434007802e19ac32f80071ece3d541ae833507564b5404ec3a3191901ee079846301b5001e00b807b230602b40ac80d903160e440ac835d020a460c9e181b90a66001c41987890746460c0dc936502d60272003c08d0e5a1d4408880068317460c00b800323160e4206cc35d002e4f0c0dc808d0d7a0a7c06c827d01d62eac4588bb10a66104c7a380db03be1d5a0acd183015102b68c180ac8153035c7b6407b802e4f0c0dc808d00f602a47a18f391e76117c079835d02b212142b3818b032209dc1d583a31272486a0c5cf3b1e723d0c35f86bd053e115c760843104fa2e920acc0d71e8d02a600b807b00d602a4242856702b2062c0c681908327117c915419181fa0724969418d83be0d7403593c3011a09dc132875310460c8491f418b890a15ac27193c3037202347a68f5701e6062a0acc4850ad6138c2a6806b27861afc35e829f08ae06341ae81591ed23b3c13e8bb1175610445d2415980d606e4046845f03223b1407980db064e1c3c75d882302b24b7a0c8c45f06ba03b42188327174a09f45fb418d890a15ac27193c3037202347a68ec31eae03ac0c5c45f01b64e343878f53104605661da933c815301ac9e181b9015202b41ae81df01ae3e8422f80fd011a3db407980db0e1a20cc396875104ca044613b92d32626067477580ff821a0632056c0d71eb502a635f86bd053e115c054835d01b202b47b48fa104fa14cc5d540d99da6035e2998390815b10c45d28d2104fa14cc7b640a98cd6197c7618f5b1eae14cc2188d2107160cd4664407ba78606e404680031d4a3ac47538ea900d603cc22f835d03be036c38688330e5a1d44132827704fa09e474d8ea30126016c98980f71d3a))) (q (ReplayFast.packedGroup 6 0xa9c0358325241d00ee0dc806b06524c72012c57d0959005e190832320d1004e920800680171c04418872a800f000c335865f0d7a001c0bd811b00260eac19b80c900163abc7bc8f671dfa4d2c03783a3191a005c9958f5504ba027414f829d00a203d492440178cd6197c003811b066e004c1d5800b1dfa4d2c7b38f790746323403482a902f603247a0924f1d9a03ac00b80fb1ea9005e910825d24ad002e003817b0cd6197c08d83370192004c04a80030122493c91c819b033a06a4019802700162d947558f631d923b8c03480fd01d60114012932b1ea217cc13e8f830142005c03c870501ca08e47ba8823090a167c3ce92a71efd0096003924f00163b2491c81a91dc601140bd8b6500d2004c7b18095033600cc0ce80911e7a0c9467782a701d6488413e87068017001c91c81a9249e05ec335865f02360cdc064801307561af404383a108261044005932b07ee0a7c012803b009608f450a8323013b2e641c08b968097001c08d80130756493c91c81a902f619ac32f833701920e84209841100164cac1fb8025010e02540cd801f013a0c8c025403b800e046c00983ab249e48e40d4817b0cd6197c19b80c90742104c208800b26560fdc012808701fa02540cd80270d7e1af407383230096039423c8456804b1af4995829f01223bdc76b8ebb1dea0e8c02280eb04fa00ec5d0838f0101002e003817b0cd6197c08d83370192004c1d583a10826021c04a819b021248e492780910d7e196c35e86690016061c9e1804b08ae460c0bb80250d66141c0e480ad02a61c94405871101b6035c07580ab1da1035e7b68f6b09ce455c66e40ad8cbe196c3598ef71e0202ae1d191571ac9027635f86bd230a115a043c091247206a40ce924f0236000c7548e9f25e23a6c74e82a900d206f4022808701421c0c419870d0326036c758846923063aca043c00304ee09f49938ea680774cac036898f1df6005c1af4013800e046c0bd8095000619ac32f8013265600ec12d823b04820cdc7558eaf1d3e3a9c75181bd055e17cc191924f02063ae491c819b015606a4084839d24da3a7201dc01300e6001c08d80950cd6197c0cd80332721004e003811b02f60254001865b0cd6197c19e924f2472066c0d4803304ea004c043803b16ca3aac79e8ec91dc63d441239329062a3cb494b832501ad00ee04a819b006609d408492390352040c927817b0192046c35f865b0d7a19a401d8187251202ac056918302ee136c06c8459013a4f5a06cc035003e0f9a056c1870159035e1858b84810f001c927817b023619ac32f833d01921afc35e808716ca3de479e8ec91ea217cc7c1825f064a3dec22b84311631021e04a819b003e009c91c8103249e05ec064811b010e00ea056c00b0d7e1af422b809d1eaa3e7c77e8f971d9a023c0de815308ca03b494240ab812a066c084802702f6032408d86bf0d7a097c072845708ba1214241802500963d5477e8f971d9a3e6c7c6808f0395012e02583a08077071c1d080030d7e1af47528eaf1d3e3a9c19484110be600ec75c825f08ad02a60378086813b0e841af841100760ca479c85f31e95012e208803b8076328a023c0552329002e034806b1de5001e001865b0cd6197c35e80072656002c0648e851e2a3c6c7508f0f275a17d40238f110096091411e87ab0d620eac784829d06263c841d18279013a2e24364853117420bbc1b5917680973c440018ea11e2a19ac32f83ab02d60e8c777833706462c52023c00b000e4cac9d680031d42196c335865f048205fc791818d1e1205dc0b88f1f0d660c4c76c86ab06162c42005c0072656000c32d866b0cbe1af40058eab1ef23d440238f630096091411e86b107563cb414e831304f202742998f7f0f563e0c2f980a8813b2e345f683451771012e0058007008e3d8c9958f511ef2000c755866b0cbe1af40b5833700963e0c2f9809d1e5a0a7413c8afa813b000c75580fd00e64a42025cf6326563d4403986bd046208dc0f285bd1e5a0a743d5827915ea3dfa023c0031d560634120807301fa1af499580ad24760a82005c0072656196c335865f0d7a012c06c835d013a002c122823d0d620eac14e80d70156460c32387ab02b205ac19b8047022105667b780e71ee2501c3148d4c81af3d9c0ac8f30815719ac32d831306ba035c0558f3502b30e8c13c8ba081af3db4055c5330329027606c835d0096001c995866b0cbe002c055816b066e035c0c58111008e027477e41119e0e0e8c1918c8c81af01cc335865f066e0e8411b85bd0f56035a04ed34b0139035e0ec8b128157012c1d5400b81b20d7402580072656000c75480ab0756002c1d18d008017000c8c5919b001502ae0018ea91d5e1af475c80ab2306190c06b40d9800e4cac02583f7037249a4001865b0cd6197c35e8ea71e9a3d5406c8245047a1ac41d5829d1e520c4c1d1811126263b741858c3502ee3d72088cec3142a03ac6388bb9116e104c90d40d98006001c9958ea700963d34335865f07560e8c0b58ef5066e4aac58a404b800e01cc06c932b0372012c0888241031a1af405682a100a2492a056c241020601cc335865f05ca02b40108159046104461ae80031d5e000c2508eb88097001c99580030cb619ac32f8ea7031a3ca40b58ef502e201a408792ab263a0c4c19b8edd0e3e012c185883117fa) (q (ReplayFast.packedGroup 6 0x1cfe39f8a8f06e6296c1048a448e7f0dd467c473d952a0dd467e43518cca46f40a281250d360d441bd836f0e7a1cfc3a4873717511d4e8ec87428e931a6c38f81450cca46f41a8837b06de1cf439f81f90d3a08243a4875187360eaa3a4c2b905ae04940b986b70ba61d243a68b2a8e9f0c8c835474d8b0610123a4c7f10fd60d6440787431a661d1630686328e8712cc288840e8e7f2e9c1048b248e7b19948de835106de0dec39e81d317591cf610481d316511cee2c1860d080a16dc18987e88e4712cc3914351828a199438e871f024a1a6c0e981730d6e174c1a88a97152a2a6439bc4b30a22154c8ec840e86a319948de81f9028a1c7434e869b06a22b0c5418ac507161c6456388470b061c963f5840486a319948de81f90e3a1a7434d868306a22a141c58ad10b0610143f491690d9e184c56a4351896607e439b8a870e662a241a887248e6f12cc0fc838b05e21ccc56d87258d72160c918471f8d3a1a6c34c86650e3e0da41b787250e3a05145458aab15a62b241c581d315ba1cce288872d8aa61c64395c5730e530e34426472586d60dbc1b48c2f038e29e2391c5110e32103c3e188488e3f1a6468c471d827a0642358c5470d611c6e0a281908e2f19940c847158a7e065208bc11702fd1c4e30586ce86cb0da41b24711877620021f4c6790e1a105a1f0c3e100460fa2387c6ed0c691c361ac82908e171a6c8e74319863210e2384c5510ae51c1e3e087eb080e1944206470589661f04206436587020d92381c15f0e031a8c28646ff85ee1b7237cc6a3066d1bce16e86408dcf12fc0cc46e5a2e60a22371c28f067a17f2370c4bf03a91b7e17b82368dbb1a8c0af83368db71a0436145fb8c1617ea36cc6a302be147c28346d78aa214ea36ac7c3081d1b2610484f88d8f05240c946c5862a478a35dc517081a0f3c22d84890aed1ad632c86c28d67052c11b46b1827e075232dc3910511195e1af853c8c770b5c321461d85de0d9a30cc091011618422f8c091011e17c230bc14b0319185616883aa8c23123421c41a3811a022c1ba81a28b2f1f842b940178b2e005c19290e68be316142fe45b1829607522d7c4b50a7911ae048846b076109ce2db832704e516b602e80b883833c149f383bf233106e60dc81b70b5906e60dc905b037e42b20dcc1bd0372070482e44dd820a13722d6c1bb037241e22d5c0f101d203bc81443b5876a0fc413093568b3b42a4825819f2059166e81a85b32065166602880b88b2f005c83a45958c0611622bec0df0c4115ee191922e886b047c0bf40a58426085417c8190809303b40248435014915e62a291f08adf151c361455587920f1c339403b865200ec5ef806a8a6311d40e5450b8906072a27cc2f72379139e0d986c289c301c407244df81d200f49ab44dd8af6075a26dc5450d85136630082a089ab0ebc1f744d3807e4d5a268c0550151133e1e083e6894347941b04499864a097c5ef822688bf117c1324497859e1d2a24ac2ef06c1028e21a80a2892715140ea449188ea12a2238c03707c9119633e86c288bf1d2c1678346889346bc110411d806604740c88218887f03d4054443d877a0f921e1c3bd07cd0f061e183c10ce50a6614c86c284db4d5c136825e886f112c36144319cbe1b32215c38d0ae110a68fe86fd26ad109e08284a8884b0d54148433b82d60cce19986650675020604580808843022ca07441d855a28d203fc06700fd106e33b8598844319dc2cd406b80d60882052c08b0149063e046818e87e701b41f943f180da0fc2050c08b01410fbe03683ee844b01ac112422980d608a2111c06b0445089e035822682b701a40ad415580d20552051c08b0145029e04580a68833123421b430f8cf60c3a20bc67909a9105633c84d2881f19e4268440d8cf2133a205c6770b39101e33b8594880b19dc2cb440390562072200c82b0ff10fde41587ca87eb20ac3b743bb90561fb21dcc8390e6d09ae411826a876f208c3bc43b390461c6a1d8c831271d099e418826683871e440e143ad8f221e1a1d0c7910ed90e463c8875c871f1e4439e438d8fce1f921afc7e70fb10d6e3f387cc86b31f9c3e243558fce1eca1a9c7e70e750cf640a8802864f20543fd4319902a1ec218bc8150fdd09c64228270862b21143fe4313908a1fd217ac7dd0ef90b6640587ce859f202c3bd4269906609a2165c8330f290b2641987428583210435d4291907e1aea147c83d0d7509d6410865684e7207c32b42719032195a0e1c73f03850066370801884d71b7400c42698db20062133c6d50031099603585ac84bf043c034925284b71a6c8fa424d8cfa467a120c063232508e603a9180817f024c05f40bb812602ea11bc681062d08c60398230846b02642124233813210a210dc07304710846039823483c701cc11941d9812e09ca0eac67f09b5072e03a840282c701c40b140b9812602e205bc093016d02f604980bc833719fc27041998cfe13720cac67f09b1064e33f84de83231a0418a418d8d020c620c5c67d0d61061e33e86b482ff02540cc415980ea10120a9c075080d044603a8400802710240094109812e09d207dc3c52359039e039915e8007000c75940db80063aba06cc0031d51035e0018ea68193000c74d40ad80063a82055c0031d5502760018eb6810f20543ad40798c060a72025c10f036e) (ReplayFast.packedGroup 6 0xe2c4304353815a1e744a1835308661b0433a8093012e170c42c829f05a221522e1c86105e21ef22cece5f0d9d156e3608093012e0b5c14f44a186da1282219c35312860e6c219446b830a285a219c16508660dbc33a838705820eb41b18185124e0d0447d443386de19d41d58165031a0e1c0fc843304120b5c1478317114211ac2c288a488d71014234c5db114d10ce0fc82b906de19d400e802f042a0b74124828f05820c5c04383ad06c610cc46d88dd11ae16142ed840488670dbc219828b147628bc0cf85db20a110ce33a84a087eb0824150435392860d4c3ce88610f420dbc33a82c1075a05940c882eb06c606143d843538f3a1eb41c980ad0f3a250c3d8836f05e202640498095030a400c85483630f061f0c1a181d70a7e15041a9897912ea049425a84330829075e06e81d6815b05b4056438785d60bc4177819111c102b63ce894302ca02b443987b1073600b40b189270dc20e2c049838703a61eac826819f205d0e1e04a90ab03a61eaa056c02d02c60594370879d128602b41c9891b06a70e2c0a887ad030a0dbc34582f10132024c0448097012a16741b190412136400c3c18785008a0fd41af8343065625e4428816b055a12d47e0853901d24d5c234855b24c502b60e980ac83430eb498a40ad873a00b40b181650dc21e744a18093012a05ac3e28185015a24843d29043200e3f14096812b01d20d1c9ab82f50df902b601681630dc21f140c2836f015a27b43dc818d070e06340fc86750d56288c14891b106a613340d04387812e025484f889f0412234412e8a24815b0bc40c2836f0cea4c3c04a802d02d602b40b186e1070e0e24235851706fa007404a834106421aac47988990d0206341d586c3052a09243c6909888d702640498089005e025482190b7200e3f14190804500ce03a49ab90950dea086c23583b1217e119c2e190b28f8b025c04a886110ea21b428b87c506fa0d04190885b10aa06341d5823b212a0d7486f47c585e219d41a0885b10aa063410488590f7b0db4250887a8f730d0447e47b7875a0d8a3dac185261d1ece25684568f63249c1a189828f5b0d0c43247a78682246a3d1c03d26ae4c7c210479d928600b40b1816d0f3a1e9c3d181c707251eae4f38517141d1e8e0e387a28f4f024c04a86c102ca06d23d1c099000e475404b80950f421a0436181c90a921eac1a187a312ea260c3d389908f57026404b8095124224a448e89271262145c3d3c411220a44941ae90b68f4b248428b89288f4725e428b89868f431e84489834511c11e861a1834111cd1e76016816d02c647544a181c702ca1c2c49b89f5132e19e41bf836905e20cfc48388ab031a082446f84a114791e6e377840e8f33100c42446d58daa20ea386c70d08191e561e791b08f2307b40f145938b262d1a3c6c23b00f51e2e02e80ba8f13057c25f81950a0e142424091868f0f184c37488470edd128612e84a083eb07cc0fa86728b2f055c2cb477d83ca08fc0f1477b821e1d223bcc14103191dbe34686ce8edb120c0a947678bb637d23afc5d90bae37ba3abc843104916c62a1851b097e16c23aac5850441028698f80a0823f047c900474980d24e0a39fc06300711c7e2c686a10ce51ae623785a307e10b3631682cc8cb30d7c42687d7067a182c2fb864b0d9916a612e860b22010d463328351032216a41b7836b0cb21ae40e981c714e91ae61b5836f06d219940c8873f14d1196634e83510cca06442d4836906de0dac1b6869b0d321a0c32c865f0e3e30bc6138a6917fe2e242a9838b0e32211c42687c102ae0e3435c86c30c02180c6198c230eaa30b235cc5470a92309461186b918511c7e1b7836b038e29aa2d4c71f06f216a40e38a908e3f0d443328191181916a634c83511a3219940c8869d0d361a0c32c865f0b520dcc1ba8371170e299c6098bfd07061c7c60b85530e32211c42687c102ae0e343a486c30a8e15246088c0f0d7230523a4c6010c06307c607875518311c7e3328351032216a41b883750392299a2d4c66506a20644605871f0b52340a38fc37717420de4547869b19fe1a6468c86830cb2197c2a987490d9a211c42687c102ae0e3438f86c30c02180c6848cfb1a0a1d562ea87548e93184c683471f8a8e152467e8cfb1a021ae62598511081a457421785708b5319941a881910b52302a1a8c69b0d06049438f87490ebe0d443ab837906e22a3c67f8d09027e183467e87670d72340a3b3c7430aa61efc3b2d1690d991ae63a4875f0eae0dc42d4c37903922a3a1a8c3510e921d7c092869d0d36196432f85a918262ff4605838306e60dd45c38a670c0204fc3618c110a861c8c60b45a98e921d7c38f81250d3a1a6c35c86830cb2197c1bc837706e22a3c5d08c8d19fe04fc30082ed19fa1b0c25985431a02340c2a787430a221efc8b4876b04e21b342d484f08ebf071c3a487570ebb0de4548475b8a5a1ada3abc3510e9230323aac60d0ead1d261a8871f0d3a1a6c35c868306de0dac3a48755027e29c4532838b05e2074c53a8719108e29cc25b93710b0629da3abc48d23891d561a8874906d60dbc092869d0d361d545388a6514de0e2c39181d314e91d561a881c70e930dac1b78369024a1a7434d8bff14d2309c1c5813f184a1c8c39fc1c918550d46332871d237a0d4439f836906de0db452e8209148d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3540628429044d229e01f8727236a47f437d8227018e4d5a451c67106710fce11d920a84530ebc1f941df83be08a244fc05f029d1cf639e836906de2a9a44ec36906de2aa244cc3d50ea913d628984b309e9222e29f81d4910b18343058df2910731046de812d1571220609687228a031a8c280833890f70f5459e475f8baa176c6fb45999be21d7c6f540a1807a028227fc4ff23fd01ae0ed82b300d503d607a859883cf079c10a48738b1e00e2436c68522d61b32432c51723d116ee2dd850a814303a4050935682430484900486188fa159a174ca4114a207f452142e385c61804174485b83ca086a0f8c1f103c506ee02e80b680db023403684e503764b2c26a4833906627a428a89de9067145c28989f8856b16cc15a472f8a8a064a1d9d1dd0aed04ce038807510661412022c045033e04ca026c3b30e5d002e026800a90b3076c035485584ba4582428c60d0b691e7e30683830edd1bbe37786ac8f1319c4332850c8ec31a8c3c440db85921d82009c01301b500363cf92b9236a4b140068154908b19b433085088b9f1a048bf45cb8b9e19842e548438a8a1b82420c6850d9920f630180b508b520e61c091ea8ef706dc3bd481783fa102a385c70b1072143c4d788410fe2205c44985e10bc620f44e4483990721c2c071807300e2207c1cc891712d60e0c29285690fb921061c6857290731c2c2958838907f160c203483d936e189c2e9807300de26f42f3874d03f2093c15c874490731c2c28781c7135e26844338679127e0dbc8ef48358d36062a411c4b308191c2e449870b239e01c403a850501c61a6435b85e30c46269c41189c90c1a26f2419c0e30acd20c603a8071097e1422415c07500e201bc7f88fbd09d23faa411c07500e245448a184e921151c2e071870b0ad120863b287de88571b44215884c903f1a740c540a380e601c417b8338801703b40dd819f0a66028c005818e856b0ad4111481da366072a40dc5bf0ef915ee06f8624831f04340cf818e855b07c4118415b836e043c0ad41bd837a042c2bd4229855a08a240cc681232d2056291857e90170a3c19e85f690131a1c3564803897e1a8c33947fd89820f9232cc585080d10962a884250ca219342fb8af70d9910962a8865908491fee34286ac8ff319442658220884b154429b4419884a10623fac6090b0e17da3f7c603016a0a7a3f6c3ab0fcb0ae431947d78bce062a3dbc3bb1021170e049809705a2082414d45a982e206321c4c3891285156e83d832120dd0e2648d83890ab61f5c2d4852d239e236c03380e10d322364312839b0c260e2c83d832521d916a63eb81cd00ce025c2e1887b04ba0e6c1c585a88b871f5c290806701c202542e18185073615ac3db87e504ba155c50347e5812e025484883212135170e2e187e50fcf097450b47e58fae019c04b839b0b53436c19290708ab70e240e6891b0ab6038404b88df11021f9428c8a3f073618842d48a3c8fcb019c049809513ba027c50f81851ff20c8c1cd90028f8b19e417887c48713156c4e9838923a226a23ecc5830cee45da1c4c1c707111f5e017821b0fae158e34c818a8713138c48d806701c200bc2b183890d32086c1cd87d907161f7683c832521d50e268e7852b07111ede82e8325212d0e26033891b0f6e062c3eb84e301c2158c1c487d98aa6155c507438980ce0e241928323073643aa1c4c097012a4174839825d07111f5e01782310bc2086a3dbc4e301c2158c178809511a2216446288cf06de061425a854f0a72417419187b70fb51f3e24691d68f9b14b48e745218a421c2a28cc5410a311f2e8b486ce8b530e2c2d447c5871612823dec3d5080d1ee60fc91b08f630d64206455b838e156c43446fd8a92115a2adc91b118219d41b682c1075a06742ad83892629156e1b682f104ba128437e855a8f5b181c36747ab85ba1d423d2c1850343068416045198bfe14623d0c093012e0b5c219479d8a7e146c37045198132024c24f845688d71614202438988d621ea1c3c4110a6d0b6625a840e80cf0e244a1879d00ce0e1c1cd802d02c6474444087ab02ca02541ce802d02c6138c820816d02d642ac7e08093012a400c074804526ae1bec16782d9069e04b428c4389870e019c3ce8943005a058c1c9838923a222043d0888106de0bc43d283ad06c61eae0c28a1e8f4b0dbc16047a18126025433c867b1d8e3c4c4fa8907033e05147704389805a058c8e88936870f019c4a1802d02c60e2429283868713250c016816300ce0e223c1c28f0dda18c22adc097012a0d9c78691e48867180414f441390260a3a1c4c70b070f0e2c49b4353851e0c5c203406780ce250c3ce835308660dbc0b283870dfa0e2c33a88af05820eb41b3825d0f4102b619e85f880cf0d4c056894300ce156c040c38b0702244a033c0ad12861e741a9843306de19d407086210f06170c3d087a500ce0204148835f0d9614ea040c5f305220b041af83ad06ce1954365853880cf024c3608097053e0ae413b836f0cea026404a90b90826104414786ed00ce05948224067812e025485182af0126402c022816b1f8e019c07486ab010218cc1c489328f4b0dbc04a87ab0f4a05b485f47ab813202540b690b68f4b19d42f982c1075a0d9c178891a8f430e2c498478392861e741a984330dfb06142e1c38b124d0ed623383b48867) (ReplayFast.packedGroup 6 0x1fe48bb4b1b86822e6a58cc1fd146921de287887695a315045684a8395061fc258ac2dd0c892c4e2a986cc96230bb434a827095fb0b741d54afb8a2e2ada57ac6a106712b9e34d81868e1b19e43864ae586fa4b9a56ec6a302be141a56cc2dd0c852b5634e8a9895a70dec5c54ad1893e15fa563c49f0c7d2abe16f80e4955b016c05f4aa78cca062a54cc5e303152a562c386130bed2a3e1bd8375171122661dd88988dcb027c3724a8b80b602e2544c33f19d92a1e1a28b78950b0d1462243a785720e9a541c359082d29fe1a28b3a94fb0df41d54a7b8a26373a53bc4b30da929ce1ea882294cf154c8ef4a6588fe189252dc33f19d128fe2598e269477144c5674a398aa24b9a51ac5852585202e2c2880a9463400c80586cb201128be32182d30bd128b61b78a6a9457061455c4a258bb6311a510c68f0aae4b9a473c8e71b4112be2b984af0d59286e2a98e26942f176c6fd4a13942630341b48c208d8f15141ef86c6900320041dd8658942b19d433b8c8294270dc41b58cf8942335741a18cbc940f0dac6844a058046085a4fcc341194d27d6262803893d7105c206830b0ff127a634883830d9d263e4c78c2a90ff0d0c60246bb8a92209c41787c1071a1aea29ec87f0a7920562a0849f1029279e3e885ae93bf0d643f849db94f20dd461749d78bb220224e5c5171bcd271630685d9240926a61a28d7493370414256498f8686301a4c4c37906e22aba4c3c5db0c6525e653f8375186925d623f862092db160c2ea835292bf1a3430686cc92bb1a642e3494f86f20dc455649478c16184c6fa49398aa2154c70349298a2a36da490c4c70ce524768b487189213155c7194907868a37c247dc5570fb9239e1a28b828fbf1f1c3ef486d8c16176c43648e18aa615ca46ec359105e1fea442c8851bf1236e305920491af16149b848d58cf604b436a461d868a1872468cda1067e33da466c3451af5232e1a28d7e918b29f41ba8c32917f18343b748b79cde0d146c748b1868a3632457c36b06f22a62455c5a710d921fe1b58379153d21de37488270ff5215e53e836f183d1c46388840490a32b0441ec5db157d201628b8ac09007145c6f8477d904e1ab23b3c76706f20dc4553476794de0dd461247618a22355a39dc51118751bd616b83aa8dc7145c2888dd28d8b27c41a0891e8d730dac1bc8a948cb71614371461d868232b230ccc1906de29da2fdc37506d2299a2f8c517189114f660e836f14f5047660083431891045608a811c89eb175439d406d88da01b223dc68d10a10b3607982cc8567147c3b0403b856600ea21fc2a726d910e634484f4884b0dbc8f64045821a0112210c60b08490fc633f880286ab175c3b343198f3a04ca15ac5491079091e2ea874c846b0e0c8ed411781d21082068c08d01223c6c8df8f19011e3c3c9958f0b281a3c94333865f0d89014e1b5861880a3014421f400f80b60862000c355139617ec000808b011e024480f860111da003c137900e801f1804402400191da0d54455842d0a7a181447683550a7a17ec0608011001e0004068808b011e014c916811708e611fc23d9027203a08d480682471f6e4d5c37a87a9248a0fc435c82b50b3e40943be9014846b022c047808d20020c2c0d48ff6822f17ec047808b11da22ac21683550a7a48b411a80370046215a029c8ed06aa14f421c88ed115619ec048808b0c3a014c244831880a723b42fd85f10116023c81188ab085a045c011823508f6407432d8fb700aa014c806830b1fed045e2fd808b011e23b41aa85f10a7a02348009023115610b443b847f08f6407432d8fb7048e403418581171fed091e109824b048e191232dc0c10002196c9ab48778116023c4768235006e215e10c900d100b26e40fe88be8cb70044068808b011e1bd43d483ef09de13947fe816d204118761aa853d245917ee47683550bf603dc29e88ab085a02f40468091011e215c0d5909c8bf723b41aa88ab085a17ec06f8f048bf722ac216853d0bf602ea30cc08d011e18722fdc023046517c64e288ed06aa186433d808b011e201443b85f103f20b0432d85fa8be3023c04890c50116407c33d88ab0be210b445780bf00b221fa457c091011e023484e808b203e06b443fc30b208d21de47683550cf618642f8922c90af10b405d802103b1201647688ab085a11f478246c58b6617444df45f18c0228c436285f08c330ddc2fdc8bf0a7b18044e5435586aa23b229dc48d0ae10d561aa89c4887714a42bf443986f20ddc42b428983fa0a221aac8ab0d820234048808b0bf60de41b888af10022014414835506be186421d8439079e122429d887707aa25b443f89eb11620654258853d141922c628788b7118a28aa43fc6c10afe073428788b110fe23162ed87fa8a7717ec1b888af100a0d7c04680910a9a231429d8980918b153445585fb06f20234048808b100a0cf41aa835f1096186421d853b0c1626c42a686cd10821a4450e88b723c2073442f487790ee26240e68a208bf7024404785fb0cf61b1245bc9b11163149c4dc83d513450c6618c828e915722ac33d89db0c0617fc46a8a31145a0ddc36288af8122023c2fd48ab915622fc301899a915719ec045808f03fa0ddc37248a78bc2158a214c80f0c65089e019801f042d08460f28210821719bc2e640c5864a042c01f88a7245e)) (q (ReplayFast.packedGroup 6 0x10fe192843e8b2b02d42ca4a5d8a8e33c252cca5d14b1285633d8a1488ab1a743e640698cee477a006c0690019114e22a86c108a501ae190806a9db71d2c37d8223a6ae001411141e980aa07a276cc6770dd10b5616a80e49daf08248de4ed582c60bec0c84ed3820a4c1a767c52911153b2e1b786e88eaf1d5c3fd4ec98aa2476a22cc093013211620b0c1610a123a842834e959d1e3a52763c15d06712f7e350822d177d263e5ef898e9d8b30841a08ca09d8319bc33083369d7b0e5c19a4c898d0a322275bc6a10b9939468678eb721ad08ce11980069c5f151c09f8c2e970f2e1c7178e509d7713141e64cad8d4632b274cce9916650a1e0f28a8881b3097414340d79aaa144c6ab40c981b2035c06449218d3e24823ddc7bb22393ac604c8eb09d730e041b14eb78d96434a3ddd1370d9644ea06bd22d0f7609f406b4eb386da47a2758c3bf00713abe68a85171a1d3ab616b82a29d570fe41e6449586d61252754c68523d13a9e9f380069d4b19c40c84c898d1e3222751c1e315113a8624081ca8ef713bc3bd45318a1e1414371450b8a62142c3224e9f967e1c8c5a24e9d996a32ec28b8cc48953191c25486409963327c6584e9b8702323a74cc345160517e618a85f89d2f0ef4749492992522c1a74ac6a3124104e609c80389d270be417d80389d1f0bf47474e9180e636a2254c47909513a3e17f80389cc311dc2544d0b8c4a1912658cd0b071632c2717c5531c5d24e649c8e60950f2a1c584473b8e7630e2746c5f1068a39e2745d20103692b760af8add0a0a13140e54e5b8da61dbc72d85511cd51bf605a86fc9d13057c1994e87827a0632742c67106693a0e381852e9d030d1419f8cc49cf335946aa85171ab5398670485571c1d327e1c18381193d2ce63428d8a8b2b15242ca4a87950e2ce272ec381117d36a6038839706652ffe5ff8da89cb32ed41a28b8a9caf0d146234a85950a35820e0d1a30382107c8d54a7b94f63702729cdb90a26371a720c5d30d6d38ce1a285db1ac517f612c85fc9c5b198c0ca45438a861b0a644c68d1c8117f620485fc91cf239c6444e2b8cca473a713c5850bed381e2e985d7177e2d226ffc5db169930c63428d3098130d1461e461d8c3a0d0c1a28c088c3b18746184db398e646f26d8c3d51b69366e30286c2900309644004d958c36190a652cca523c536363478d430d99362e347869119b936261c18d879cbe22fa13dc5d50c1209ea6c2c551194d09fe13f87fa9aff19b42608bbe9af71a7c33988738b1a21ca6a6c3dd0325352603183e51a8f00dc10a4d43972613ca69fc515179134f632a85389a6704946994d398e5647aa69bc2a901e6486a699c3cf033531ce102820d00712a2635191ee8e3f131438f48b1916231d252dc34118cd27e65448c7c90ff27e41a2887e93f327e461448d191a2322251aca5b18e509fe593882684f719dc13d86e923c628d440783150c6609e4677427b84f6203c3f587ff08d609fc6774801900233ba66dc34119b5226633b88989a631ab48ba846a9a4b1dac4124d2387aa36ca690c3d51b551f2e3e5880c8e431a3c25b85570e421b42684c5570469341e39586d09a074b8c2354d018a2229ca5cec54917391c461bb8bb4850708fc0c5427b8b0a18cc13d82830e2233ba67dc3cf04412086410857299eb15442a98e2c99db19dc6764cf1827e14ac0ea4cef8b0a17e23b0c3710ec133b68d7865899c70e443f940ad851e16140564ccd987607f45e44899913220ea58cc6771631332e33b8a34999315348d04cc7824a143c2074caf8a0e14242408566995b13143394ca38f86328a654c409079e1142653c37323bd328e651840e994b1f1c29c4ca3824a064264ec55312bd326e2468dc299331a346e64c95857e18ca3c9c31310190f6e133879307b52e560da80f701752e365c68c3506e62e522f8cc3f0be230e2494c345166d1ece049809901ba03843d946e3992a1b8c4948dc4992b36ec6f485131b91324608885ca991b01c40378178974b151c09f852b174a0752642c48d186d07160e2878b0369320e28a8c3a8b0f161c30485f898ff2e2c1b98c2098e31a2c8f44c638aa615446314b0196020dcc5754c2f812a024c0da4c2d8d121a2c66c4c1da3c61f1c8b64c0b8c162102210c4110841301e29586b6973f151c5cf4c058ba6158a5ffc48d1bb92ff63508c7e97ef1a74295818697e318342ec863097bf2a241a0834519512efe2e685c91773120c0884bab84f218ca5cfc52b173d2ea62f0824c974f07f41bb91b093af160c12387e9062e45a4189882d12be11ec27289d6974b198c8f94765a3c61a3430685530ec91f5627883f70fa92e866fc85db1bd92e7e09f819a973b17fc2324b998a2a373a5cbc377177d286e2a88a1a972307f457c46eb8dd6194c1874b8d86e20ddc5e14b898d42163c3394a899512364a5c3c5570aa238e252dca5b1b152df6336866316f92e16617837317212e0e2a3813f03252e068ba86ac96fb08bc2e84b6f8a1e47a257bc5571c612a563098a9515ee1dba31dc6010c752db68e087fa951f0b4c15147b18f621fc2534c4b5096638ba52cca8f14b20dcc5344a5d86e20de41bb8a5c96d70f546d845918b2245da5b2c68510c92cee1ea870c965f184c34686cc965b12d43864b2787aa1c1a58cc37716312c7e41d83bb060a) (q (ReplayFast.packedGroup 6 0x17e43ac45a7845a0952219c093012e10ca03ec895126201f44e944678d2228e203ec9d70ba61cc447d85d30ac6174c4eb8077003a00bc10d825504a606a403e42afa14e169c849407d93ae174c39882af07322434070862300fa24cc19f8902855f1f9c480407d8132024c0448097012a183485190b1216a402c85c82af070a119c074807c921b174c398890d12dd23ee49e839701c200bc033891303160e2c34c869b043615ac4bf88fb1305243647785d3103e174c398839701c2026404b802f03161a6434d821b0c4a15ac3f385a31e2e243419f91230a66249a3f3c33f125d1cc640f839b1e99060634e818682fb05f40c087308b4b1f9c4a945a3943e16942d190dc943f440c2d390e2926324c450f89d29ea70e241c9410b8cca042a50fc5d302ee1ada4b1c6b702ea1c5e38b818a85c71914171863e926324c44adc5d3103e274a498cf531262287a486c35d127a0e0c4864931805e086c1cd895b126228dc4b185a707163f324adc067005e086c07080970c4a3d547ab8f590b4e24bc1c5895a9eb33f2c2f98fd69eaf3f642f98fe69eab00bc10d80991fc63eec7e88f17065224ba7a9cc0513a53d3630a83889e2308b42e6866f0669287e50f8c051e9a3c447a8c1d3072d3d3604a8fc3012e3f6c7f0835d12d1287e4e08f4d13a527764ee8411143d3c460708567012a3f0c04c8f11143d3d362e9818b01c200bc34e862504363fb42d28fce99f712c43288cfb1e513d2e1048e869e9318042324f47970219622ecc6750bb2104a7a2d17305153d0e1ea865899c70a2c67182209e8346bc1234f3f848e16dc0fc821d049d3bae1be8eea9e7b17442f24f3b8f420e22681d175048d2e465c88b7084c3098403f43538b060d4a505c345187520ce4198a0a900737844018dbc90a736f42ed8dc283bb077431f436785de09741b347f59a061c4a304c60910a61fd2186c2b9061915be33f856e9e731744156832d0ce503661b680d89d7f1c1c3be4471804211c274ace95007107762428ebe80fb00f403e40db81de0a940ee804104f20b1406d82009e1f3c3c9b34f37897e3cd6351815f0a11350e3478d430da13cce259868f0e32154c2888d429e631b0414f4f2f9d4e0efc00346d9897e1b62796c79d0a7e146c030c06103290d861c582f106c10e1e25b83869e57057c0bc4f298a8e064a793c5d50c1a1a348e24e858cc63a12792c25d1a1a10446894f2381d24d5a790c47502a53c7e11682509e3b178c35b4f1b820a15fa78cc6790dd116ce78b90f3227a16cc8a34f179e2e43c42d190f49e2f169c2d2913e9e2b00c40724f13899a36fa0aac03107c9043e08781549e233fac2998fe883eb07d40ec4f0fa6c60b12786c68b0d1232da785c6010bfe2f4c04f8db49dff007c77f4f0985e20d8a781c08f011a400277fc03507c93bee1908ffa9df3436c2f990ec9def07b41184ef5842601ec779c2f700be06422dcc5d70b713b9e300829c9dc3153c2b94269897609a2751c97b1d1e2a226d4c063043128a630d85c893ef3a4c01c81350321275e2e9881e92f716341fe85cc91bb12cc28988dd081d252e17b8287850e3a8a487c5db11eb19dc8f4864b258522ae0a5883690bb07e427c47998f321b423f6c6710cca141a3dbc60d0e9a0ee43f5837d101e1fb224bc6310f6e101a1a4c32100d6125c1a4449989321c4a429c42f0c6120ae30682470e4f1edc4c3470b845a0cca2b4c5d913ad13b61be821d0669136e193884a89330df451443b9917e4b8c123430d8b0a0c5c19e8ee1080909b60318eb084bf1f8442385710c521b32056c6770159077e3f587c10dd2102c186841483530b4c10c40e386de47a2063c5ff09b500164d38ef7000a3bbc4758073068a0d040638da9121d031e4d78341122e154c287807500e601c41998ee706fa1d5c2e985cd1e1500a677f89ae800b01c4037817901c615a44d78027003600140a780290aa620ac38589f100e2421403990f7064a06a40d890bb207203a401e826c8053009c00d8005029e26bc77788f5018e00a477c40c78e16282c014c345038e25ea002cef50e16001447a8a0b13ee049403980710682248c199813f06fa252c43791eb084a0ee442340059dea1c2c0718569139e20ac34789af00ea01cc03880270a2a450487b9085115613b47798029033a05fc85d825f0e4e47f424c8225018e001413640298d1e26bc28a807321ee01c48428075228213b477988ab1056009c014813f10ba05fc85d81b704be1c9c8fe81df221210fc0ec8da910a60b4488b4ef9a39e3be2777cefb1dde25ac1a288ea9ddf3bbc78188eb1df60d0448b86a11e120df43ab85d31e1701cc03789bd1126271412a82dd13913bbe4d78efb1dde14544d34f0980e601c41994f07830a4c6a781ceef1de93c0625984f0915716cc4554ef39de647ac1928d429dff154c3854ef59dea26ba77ec3a904a93bee7778ef69df3154c5054ef7939e26bc3858ef58aa615444fb4ef380e601c4778c323064241b2777c69b139e23ac3518341122d028e35180a29ddb1c0c775c54d0ead3ba630392049dcf01cc0388ee58cde198419c4ee385de09c23cdc79b0d593b8667781f904b20a7276fc60105ae190276ec0b9054528a615c83aa93e3138c41989f10a2228a2678c1f50211262641b821692f326244bc44f58d1a13d2166c2ab0599) (ReplayFast.packedGroup 6 0x15140ca451d811e4b2213ac275065513ae10e873e865705cc35b427595e227b45c5851d17360bb44ee85d30bc617845e88bcd179e160c34a832b0ee21bc4193884f23a22f24306847b0d9a13ac13a432b8a3a2e6c57885e1179e2f342f18bd10ba627b45c589f90b060bb44ee833f176a18343db830706560c846c3432b8d2a0cac2db837d08020eac40887e493f314745cd8af10bc22f3c34a8bcd0b06178c5e885d306460c944fac60d117e136c2db451d93da1472293c2ef06d60c3a28ed1e10a1e2e2c4fa851d0a4e2f2c5d1836b1792154c4ee91de93eb04945e3845523a22f2c39b8bc893db47444f649ef8436093a4f6c145178e2f24259812513ba278c2878ba31d0e297c1b786d493c738ac8de49dd8cee2f324ebc583108e21243f584011e7d050641b84f9028201ea4e3c2850b9127066378c4f082231e24cbcd231b851b4e319880d22d21b4a4c7c2d30c8126362c1869304e9262e8f58363908e1e040ab8d3d06c5262603a8e9693071554088487b968e21ec59f497f8bc2207a4b4c0f70179256e02f805b0369161e12e8586823304644fa495982be1a8c49e916f03a632ba4a9c53f028a075433884c1098631cc11b405981ee016405c493d845a24de1cb8e889267263c4fc48218aa220823efc5730fbe14da2cbc5510b2e14e2498cb490baa2d1a497cd65198a0cfc624492d806e0762493c033003e0852489c48d0c6124362ff9170920718041058a8e920312fc2608bde91ff180416b864691f70f7c39748e39de613e246fc2f7028208da46cc05f00aa05e2460c039026a2622456c2f71511104e33a84129143180c151478d85ee13e441b83ab066a017c3c64281813211f40724279850240ac80982792049223671485531c95222667a8e4e8ef7198c3388336892f17542c1849686cf01cc3bd428985de0de40fe836704ba0a240cf830e90f3147c37046e586f61b92405c51314e51e9e332871c8ebf0dcc76c46fd807245941ee8f288b33180c37e42858cde198419a413382660012140c28521f60a048644285850a09f486343558b320d543af8dfc8ef707941e046378a2a145c6b744799dea0fca0e5c07501ca00c40e54025820a18dc23c8024895712ac2a084ac820f041c98345c588da1dea2e0c5c10b8a19ca3d1c2fd16fa2e22006c00d07dd1cfe15c825089c3040c27045bb8b76120c78a43c187821cfa3a4c37106d633f239cc6cf0d0a396a398cd73070234aa27dc4fb19560e2c68244fb87060e0464b44f789f613dc33945b98b0616e237cce8f0df1141e35185068e230dc438845a58a9211422d1c0e90f4514d659f8517168900ee0ed803a80af015c0544425877e0f9a00ac749001a00541f743f59de21f721c9c3831d350e261ba836915210dfe3478c98862b0dcc1ba8a5e84c714b42928564812b0d14444403d872623044d6803d084a0e4c33a8099003a025c017809504c60c040fe837704320c544528585111a0bbc12e90c5211e14d43539176862b0c544b7801d005e0e4c1318301043200f439885d305ba0e2478f87a684c70c5439885d304c60e244b788ef0b4a0dfc16e822d02e20952131c315111e098c4444315912a0c541da803c862b00f41c984250cea038401885d3071223044a1836d138e478c12e8f93062a33bc8b0860712360bdc11686a123de32421c9c7310b460e4c44a83f511dd17e60a5880a8b471cc43d0896e884b00f421288ff0b460d144c545a39142109447f8731007a007401785d30f420b7410c83891e3e17e2131c01d005e098c2d1837e884b25644d6803d115a16941bf8125028a04f417b81d313de21e45118425096a145c6518738915b26b401e898b115a256417b91e710f206144c58959072e1b741c08721140122b61a1892c88d311a4471836d1159233e3558b2c916b04b420a480b8a8e30ba3f3c13d185d0ed61a288ee87130e244dd41a9876a06a421947598eb2144c28b89fc8eb3278c28a89ec8e6300f44e685db137517e61a0892c8b8712342bb45b38966144c20745a5906e0dfa2d1c21509f10fd604980970c020fd226cc093012e0fd2234c36b06ee22d21dac093012e13620d4c01d005e06a410b4393868a00f21c4c03d0bae2702131c7a10b86098a1bfc389055e1e84131c8a108d200f64e9803d006200b400e802f180a2072040c677101501f6301917e80ef0e042ce403d92b6250c44a807d055e098c4988077007a265c040898c855f170c1c4403d84c601f444a893100ee0e7401e89d301030e4c017821b01c2026404b80950ba6094c0408209055e062c34d856b0c4a16cc2d191230a661694467403d80fa0e741c98263005e086c44a893100ee174c497837f04a600f410488d904ba28da131c5d30ac6098a01ec093012e00f2131c59f00fa225449880770126025c2e989690bf224dc13183611dae0e2446f8f53132e0dfc51e825d007b406c01e80e90132025c87f83b521f90d86332866f0b8d098e2e9893100ee225403e85f9126e25a42cf83010132024c04b860706c209dc2e18209132e0e4c1508a3306d20dfc3018a3d0eb21cc413180ac8eb3026404989dd20591cc6074803d1e461bdc164820121960ed48664361926e25a41c488df132e0db43038a3d04ba0d8492f89e88bf325a417b822d1dae172c75b825504a6237c3038581057207e451e80d904ba)))) (q (q (ReplayFast.packedGroup 6 0x18a6314862f223533ae995829c99cf318c48385db18df0d046614c6398822e861a08cbc942f2e8473a8a171cfd30566318c1518dd3396292824c81b30e4406c462b969e37fc5a345338c562f4a11ece711396385a00ac23d15c10046299887e801b0054008800c99c3022c0489004908b1a8c28488450cd219c46554cdf8cd60cda66dc6770cf23872656d165032532ae6568e948b8b02342e24ca58d42328e17b8336801741fc8418fff20be40fc844800b2101327e289851716c1040e08183a905cd326634e91f2954b32641b8837915493266611837514d9324e6498d62992f12943214c939cae37f2648d1671ce2391c2888e2498db39942a98e3a985b08240c64c17812e469252dc55714b530562ab8c648bef10bc2fb462b8a2e2f2a025c04b21791356198821a8097421c88c910b009643e213ed107206e09f488a42a5a29618ac8894261811e0a94962404389aa010c1304c13811e022c80e4c038a82127c323845701f206ea5dcc6710982130c63986b295070f5454187bc88a3199433785c88377115c0dd84509307260c2e84b358c0e2c4a597c6771d951f463e886d6963b12fc43c851f12f604dc1de8194962b0e044c54b058c861792570c0fd09a1055600e8154954315444c54a7581260a6a52dc185096a4c44784498b830a262a1e1c06307852706101820b007124ce25f87148c9f0e048f192e71f26193c4514907944a312246bc60d1225234659a8345160922be7358b2f1cdd1cae24f8646846b1cac11a486da6560a6a418ceef1061215e6ae890718810d6e332865d06b51f5641e8ae08f33215c368c36b06f22a822f7c5db1a2e0dbc55c439986f20dbc609435b8cd619c467841f3915e29d4457836f182d07be337866507d6143c294851f02b2013417c81ef05fa2efc2e981f3073230b41ad85ef19be08e469287fa8bdf143c294851f009a0be417e866f0cca05640f78bbf0ba607cc1cc835b185a0fac3fd88250ed608e41a08c6e847312dc11c43998cde19940ac8bbf0a1e174c0ac83eb0bde1a241cc86ad104a45a4368879919c2154c58e886d0bbe339a3ccc799068230523ccd16907161c62368ce4d19ca34ec2fac38b23b517be34285ef0cea1ab441385f51926300c30ec36b0dd117d63388a5b0d5a209c33a8f47079e2e0c1a08c131d9629c22f7ccdb18890e6634484b70a9e1ab469284f083e7147c0888481177201340f982fd05f214ac28782eb07d60e6450a85ef1bf6374c66286970be917be2958dde873314a42958de886b733641a08c648473155c278404d809a14a428f852b00ea044407081370732187411c850f0da20bac1f584b70d1219d42ab84f10f920d6c0ab9371109a21042f7915a8473143c3688dc902b22ee411c850f0aa21e646e8886d1b951e665a085df1629031e33f80c68da3373c1f587d51bc918766fd850f05d60fac6e984b70c3a2e1c34784f10f92399c33b88d68c3b044407084811ba62ee4287868f07d6153c1c3867100ea187433b8a151c0a23ec749461d85d60fac08485f48733044424080e117720bac33883eb00ea0e6447d8e8f1d26042450a861d11a21b446c18c6d170e2ce464f837125cd1b4628784b7167217d46a08b871b26399c1c085850f31187630e86d11416355a368ca150a1e1a2449985f5896e153c27887c902ae4dc48ae85ef0bea44321ccc50f05d60fac1cc86d10cea27046488689096e153c27887c906b6055c9b8884d22ba17bc4204c918a1e15446ab8d39070234424e0c3eb1b9e1f5634484b70a9e13c41fb87e31dc11b466e98dfb0a9e12dc347838709e235b41ad884d0da20e0469343998a1e0fac1cc8e6f1c722e1c701868f070d0e6628783eb073238d46c785570d0a12dc27887c902ae456c1a1834513820bdc6754399873235e41a28c6505ee0d0c66c43998cea143c17583eb0d1212dc1cc855709e21f249b885851c010e66344850f07d60e621c3c4b7070d0e6625b8557070f1f541c3404d992201d428f811101c204dc0ac8bb9047214ac287867f1bbe325c02685df168501363228b430cde19942e4866b0ce22f7c16e83990099325e6ee8ddb10da375a022d04f215a01148184c918a3e324209bc137028600e2648c52910fd136e2ea84da931f178c4c74b138d1e2c4a2dcc6870b7131e623084d4985f15146a640c9a45203220f5c1eb1b51301616b8ee692f7147c79b469f8d3e25ea5c4c6011d5901660d8805896fb022c7814a35897e3cb20f4c06f03d1045600f811491470da475c404d855a0fcc57e818d00990f1e1de83c7032521fe6e385531ba916b607b85ac831f06340c8806300ce19944c48502809b21fc51a4045831e0134022410f836e043a35dc663114516961ea85171d7d14de2b88537091210242d2460f89661aea15dc2bb0c1e18ca596c2b9091218d24efc5831a0217544ef87bc8857154c215456f8c0215ba1edc5830b160f6a586cf931e112a3e76f8ed311fd29fe2a9838b25cd28f6306873e946f19e436a4a33830a3292409c3a31025288e1d188be8f6b0bc43da4a1f8d32473a500c37b107527f63508f1093f307f43a648e791ce29fc58649ed93da39f43098e7e93db182c3068e7a93bb1a7c284481186f6027c7a247e58cee19e46de47718b1e042226dc58312be136c23d473f8f9618c224bc60d092d07760ee86468de3) (q (ReplayFast.packedGroup 6 0x1bc1ed89af02f2143c297889304aa174c1ab89170d1612bc2a6850303220d04475435780e601c41998eeb06ad0c6628f8387063115de0a586b30ce207522bac9f11065140e03a80710f1113461b78a328953071c10843db83a608421e2c46107dd0e4605a88a0801b13bc0064387828a20c21aec5910e190d5e03a807300e21aec380432982963a94794429386ea0a3633c8a7684233a441084289934e144c4d04211842225ac4e78343122d09b62e986ee84233a44108826d0bc6224a136c9170422174c4b5806f0d2227244db826d13d2212c37686330572224c2f089d7137909b630589c2842325ac48b83830d6e062c34d89a70a5614b44d08733135d07a650f85e6832716241ed40e38b06175420340678cee25b2026c7e90fe63e4c1c883a1051100ae0088c8d03a6147c00240118cfe1c6c0c6802b0096019c41b8c2d0ce219ac332866f05f607e428785290a56147c0088c7303d207bc0e389af139e01cc02681930f56038a0c9c28d0d5a01cc0c982110fa609b2146c6890d16248a136c827105a1fac376840b12260f3c397899881c7282443e868901c508460c9821110121ab43448a028423209c3f5874d1379064e49588d313fe1a5c759404d8ba609542e682dd06a90046025851f0a52143c015871b0ce220dc61781c7002208440268675032617bc2ed8dad1bc20a4411cc48d071a15da0c9c7d506de19d46618de71ba2063e34b8a7e809b20dc025852b185a071c015804d032619dc025851f0a5633146e98697031d084641b87aa8327012c2958df08023012c28f852b106e00446c58df1009614ac28f8837198a374c33b802b185a012c29581c7009a063e025852b0a5200ac02dca7f1bd101361b6836f14c50046025851f106e3c3461681c70096143c0158d2323d1002e005871b0ce205140c6801101fe064a008c0110016012c28f850f028a1c6c3388ecf005619948f982fb0cde20dc677818d0cfe151c0bf82150046016c026818f0422159459c823904da2d3c7038b4684db47a45c390c1207a415c0cf8a5684730db41b78a4081ff018c0524011828a0044022c837073500462e9804b0a3e143c0a2871b0ce23b3c015866523e60bec41b8cef031a0eac1188011081209b47948d9f02fe05b459c8045071632ec07f85510fbe12bc25b8cdc81ff2ce46748cd7018b154c25740458aca143c0628cbb008a154407f90ac808b06e4264887f008903fe2a881850eae2a32062c7dd01fe21fc2ab8551030a2b3a008ccef028a20dc38d866523e60eac11885d30cde00442f685e90c721742008c04b0a3e143c0a2871b0ce23b3c015866523e60bec41b8cef07d607bc61781c702fe1594118816d018a005c1c580ff00221f7207fd093064a416a062cb39018a2e1c66e8ccf19d20e1c67b40c58ff632e4417838d104a1dac384823919b1002e033871b0cca47cc17d867119de05140c6820f185a00e461780ff078e151c06286f50bda002a062c18d2482073c545835b1e61002e0a2871b05f6019c677818d041e00e407f83c70a8e05fc1e289890ce230bc616804b0a3e143c767802b0cca47cc41b8301073a1bd41d5862b094e159414682310526011c0b6800b05aa120c1fd832906ae438488790491fba03143068b7e8653426485790a10652117a1abc35706ba3aa416dc9ed226103fe0a2818d0cfe1c6c338866b0cca19bc8f9804b00ce30b407f84a91dbe0bec677820f007230bc41b818f0a3e3b3c0fc862b0a1e0b6c5a744a9828a20dc616867f0e3619c433586650cde47cc03380ff073619fc0c786f50c3d0b6e3fd8685105e0e3416d8b6116ee2dc42b48b7285b712bc2bb855117fd063e33786650cd619c415685cc81ff17b42f486f5039e33f479c4067828a20dc15788948097051441b818d191a012c06e82af00ce13440bc404b828a063438d86710332018c4c481d50a8a1b0435882fb02fe3b3c015866523e620dc67780ff031e012c16d8c2d09510b6e03183cf03f219bc33280a505b60eac12483f3156e17341b78de106aa46c216dc2eb06fa19d46f284a11795012e0c688370ce2199417d86c100c626240c784a70cea09b41e7866f05d612a461681d90a060b6c0258487847e3cf2025c37d0cea171c1aa821b1dfa011c0b5850900950b6e0fc83ab05b609242e380e506aa121c2a68d23236215d46d6848d1bdd348e1b6836f14bd140e33786650ea209241f985cd0c3d012e02585151732140c5e48dcd04f63742281cded09422f32254c62b079e07e45a391b106de29220c7c063031e0854120c39b0de9063e16e81cf095209040bc81630a0639848d28ad881ff2d3c41b87ab185a19940c681f905f6018c4c483cf0cde19c441b8d230ba60d541b085cd002a05e407f818f02c5348e6f88d2314c60db48d84d2386de46c2015c1d30e3619948f98d1f028a2c84616871b0ce200ac0cc851f0a1e3ca468a86751a262a446888ba30a9e0dec8ef4d0d9a1a123468e402b828a00ac680cc2d164100ae68b871b0cca47cc68f8145031a018c4a1871b079e07e417d8cef1a0200ac5d181c715220dec35591b09a0324fc01c402b828a063441b871b1286018c4c481f90056323c5d1868b038e2a441bd890f23d234742e985d71a32073c1b08cfd8c360392677c2f90e352e462a3819a8bef17dc318462f97222c22174c2e91ca1) (ReplayFast.packedGroup 6 0x3a741a18b4e81a70e4c1ca803f0c5617b47c0854f0d021f94896852301a620c45a7868113ee280c03e8cb50c9a330a069cf81027226dc4d3807d07c2129c3ee911f224e0da46868d20807f0e4c3f2803f1392034c0988691047a377c9738551039237a211ec8530a2e072411e85db1bc104c61ec8cbc81a700fc4e486b301a6043641889ff07b1034e3f28dc51be233146ef82f10d2212d41ae403f87261f9401f89bd03923a742338a031d3900fe2a78393072a1f9401f8a09225900fe0ce8393072a0c042f2859f145a00a4826818d032208fc125824921d23f9488882a7023e00fc0778edb2156034c0868130945b153c1c987e5141326f40148c2d0a4627dc66284679bbe119c6f449f7940627dc65c4a0386861a2c6aa88651ab527de6508cbb1b0a2e6a4decf4b0271269e68783691aa9153e1c9854f0bda18ac4de8389134e25b44fb8a09162d27de5198cc4934f153c2f6862b134e26f61c98395140644b40e486e28a9f0e4c3f2854f071227dc35989bd12da28b40c291e3161a2842516ce531bbd27de52b89f70a9e0e241c98395145a44b252bc54f07120e4c2e98a2d134d28ce6e28d1f1bbe296c6e94a2d8fca28445048ddf1442374a508ccb9144232da4b6c96d156128261a180d6934f0e241c989a693ef153c28783890726269c4dec6b310620f641c382f1068627da4d3c7e5134e478c3749169104e26f46ef8d651a12374a4d3ccc5197232dc2ab87568a9f0e4c1ca87e5027a3d2c743871d10620bec0e485650dc614bc895854f134e2e1c1258343070e44b24e4c6b3136e0da41c34393872627246504a03839214ba4ffc343070d153e6508cbb0a9e329c5cd49f78fca37146f88a690d220d724e4c393071633e238dc9c90e3630324f8c341188d275e8ab91e880230514008800a90872d1c0a28010883330246ef44118cee0a441af81451ab23c1c6ab88430dce354c1e78419082235822a7ccb70a9e32e236fc1450dbd1f4e0a2883687130e243e98cf8925f2a8c7658cf8823b047449749cf8a8e07542618e8a8dfb1bf4581405d8a8e07540cd84c3098201724e4c36b06ee2e8a4e1cb2d05691bf60fe8af0823b047476246c78d8e1bf24e0cbcf03fa310a4decf0d0d5926de68b83691ab926be6418c3e80bb0f9402e8e8a934f058c0bc4999933231224d0cde30a2a373209cc13919f20dcc5d146b38d66347a480c66d1201260e3368671130526660fe8bd29313175c5a4496d9582144c559496b86f22b4a002c0051959254e0028c16908b00144224949800a32aa005c005001524fe0028b1c925700145dc4923800a270209bc005026d077600281dc923f00145474917800a2aba478c00512a5230600288c0850300141404119800a0462439c00510e523ae0028d7a91a7001475145bb800a16ea463c005250d0f0600283c0820f001408346fd800a1bf237cc0050df10b5600282d49187001476948bd800a27da450c0051d61225e0028e92912b00147474893800a31ca43ec005239921be00291a4897b001425e486b800a469a072c00501c900e6002803890cf00148b2411d868a04722fdc3710bf520ce1b88c3e8247048c5a54831942237c218ac31515460dec5da47f39aca0dc462447df9cae358a3e9c36906de2a8a36ac3431ac509fe2ed827e8c9b176c41d83bb121e47a40fc864b0c9a1ef436a87d319651f766a98d651cf20e1c2d28d5a842308446a947b18ca21ef22d2c3d50b4a192c32687b1080d0f6e1ed8cf88efb2c9c3be47d3824a1b7a3dbc74d16911e260388c8e8383070407b81bb016e008c8d540a38146357238dc36d06d62e2a380c36b1459036606c846a8d8b478466388368d67345c2ed8d1c8b230d1461c45758c0602d4150430d8dda0c34319450386fa3a22254c22d11590f6e1a18c8e87b3330c2ed8cc4870f358c2ed8d6486af0d1462140d981b21fca18cc341187109b664d8dba84230d1461b413986da0da45da41339b8a36c46f840a3868a310203ac0051b6501ce1ea8d5480e30d04606406f87ba1bc2025c005028e04e2014c0291aca32841a0813d184100a6014813d023900a61808345125d009e2ea87b6800b00148e889a707b600a4002401b875e0f62002c89307b601c44e7806f0ba6006c12480750952001401380a2800b08441ed80710a1e15d40258004804f1fec4138675004e01cc4354075803601bc124821105a20f6c03889cf0ba612a44d785170ff6209c3e0882900ea0494051c18d000901d633a8743118e280443740739d962522038c3db063226bc4e7806f0ba6006c1088073112e0b4412488c300e223c413683570d8901c618c807500e212a405191bd10d6247c338866506f61a2c5b7850880e7273c03785d3135e145c25486850d5a209c33a88671d9624fa037c9cf042201cc09984a900960f6c4d7826d00dd04ce09980738952143c037c01b042201cc037889310ce0b741688253139222f40fc837b121e26da144c4b306de28da099c3db026509b628b89a080572e04205401b87b609b400d889300560842136c01b0632006c013c1450009006e4e78387024a006c1ed89af051201cc03788931342269c12a868904da1d0a00dc3db139e0e1c039806f135e006c44989a104aa093c05185170ba607e44db89170d1634c44e1401b8422009c00d81c7029d0e1e4e7807300e2))) (q (ReplayFast.packedGroup 6 0x174c0a88dc30aee1f543e9890706f2153c35945778d4a479c0e38c928a9f154c3508ecb25ce211c1be854f162514ce1cb8ea682a312cc2a985150d4213c4337828506720df40a88f3289e31a143508eb70b920fac30384f1172621020dfc6a5037e0d5212fc1d101c906fe0df825f0d4a18ac2918958827704ec01c41bf837e074c12f41bf9b9606fc55c8d5d1bae155c68b8375162910e62ab84b7066a0ce41be81511a850bfe17f8ec6837f06fc0e6825e837f479c051401989661a1c2d0858b0b1210e42788019037e46d4917425f84be479c299454f8c0e271a299c0a3038e097a281c8cd18cd097e352862b1572119c1168def0d4e1a9433a8de11bda17bc359825f0dd2372c42385030e25119e352835484bf1a9c355867504bd113e2a98d0684bf154c765825e886b083446f441196660d0c58b43db8bf62a8c1bc8c2087b31c4463f43c186ea3c621c3c3411d390d8e26288ea85e32aec1bd8bce84db09b46d2418595760de4621411d8052331468f805d023a2b040e98de91bbe05fe1b7838b1d9215440c28362823b071c02e40639bf61f145e9405d805201746f48d651be219dc68f8cc506d20e2c3488a391bbd017608e80291aca347c1b48cc513a62d3c1ae82f11bbd00a60bf838700c6017401483c107b20e2c3d58b4505d62d0a1ecc7ab14910f063d58b20870f018c02e8029191e2a040bf8cbb162e0b7465c8a7d05d5068625a81850b2d05fe0e9806380ba0e4c031817f068633e45518d5b05d635620bfc06300ba0e4c6478a8119760bac65c406380ba0e240bf834319f219d403181a082ff047448d8b1702fe0d7629488f082ff01745408c8f106204741c48393072a00a465a835d0a1e1aac65c81851316153456883e119660f548d890a503f205fc21a8135046d0d7665a8cb9096a262c2ab8b3b0a9a32dc40a8cb2863317fc395430d8a3624ca175c36f154108f657d8ab080c72a8c0c28d5880bb071c08e871d05d60e4c33a805d068633e45998f4b176a12846b0405d823a1c7417583930cea323c58b8f4b17361284660405b90fe15442ab8dc8807f17fc2e7402980ba37c46628d1f0cee00a4560836f0f4a377a014c1c7047a18ac01f805d1a3e018c6f88677198a1a444e9811d005224ac8ea8ecf00b6374a11ec1c7023a00fc0a5805d1a3e018c6f88329031a01c61e787b880c70da41b58d650022312202ec23d00ba018c33a80710f120c341a08a6b0f4a30f2186c78918c6330c54081d319762cbc4238cb90aa2302c660423d80ba339c01f805d00c601c43c4830d07160d048ea81d3187630fc4d7823c861b1a140e691d513ad08f62a9875680e3047402ec03f002208f42a7803f002208f402e807100c600fc18688310daa0514287831906862a8c2088d5a863319fc29f888b0336198c334867109860d0c11b896f166608141e0430d847a1a2c02e86ad104e19d41a1892e847b01740388063007e00441c98145150219d465c898b0aa228443ce8cba80bb00fc11e830d00ba0d0c008838680bb0c3401f814b0a8e018c638850f03aa2e4402e89cf0cd2113c36d430d807e018c11e83d91d52052c2a3850f0dc207248ab423d908620c2038c03f00220f6a031c06300e21c043ae8c0c80e3018c1c48011007d018e11e803f00c61c6c038836b1882311c483830d0a1e04fc052430d8716119a038c06300e208f2052c05d016a273a031c03f0a8e08f40a585f9061a0c641b4835d0a1e15dc5c8805d03aa273c031892b016a02921aec35d0022358a1aec38b0bb61fec3ab88db104a45a46ed8ec90aae37942d88dce863300fc11e86b306ba143c18c8d1286bb17e40a5854703aa24ac5904319863200441c943198ff620948b487571d92155c68a85b11a210c3642189b6847b00fc647836906d632840088c00807f00fc1868dfd1a3e31241b58cc50fca08f2178c2f10d2237c46e287e50fb90c3601f8319007e14cc631864d13e200fc299830d06ba318c3f2864d0d0a269a326c68507b2219465d81d302390c6618c8cb486bb00fc32687b506ba0d04483435d807e14cc3268ea906820d7408e464d8f6a00fc29983d91d52193408e47b5807e318a299c03f14260c34380836b1882311c600890707160d74233c8db18890d760e685f0861b00fc3c4423d87161a44086d1e322d20432098c60b0619034e2998bc6807f1ed401f8cc51a3e2b041c5836f047900fe3da803f0fca201406986b30262214c34282f108ce176c6ee84b513920d72069c8050f6a00fc3f28ea9137a034c4e48db90f4a2ac24e4c685134e074c4e549a78716478c8b48f930e263c246ed81851579119e23381a081a700fc40280d31d5120163da88050d6617bc1b78abe900b1ed401f89a7137a0dbc558880503a62ada4dec1d31d5d269e3da89a7137a0e2c1b79205157e182c55e49bd8f6a269c34586ad104e1f0441487e51a1e2a446898a0105b22e8c0928d00934f323c1b78a808fbb12d48f182710b0a37ea3dac1c7007d19360e68e9c821b1c4c6fd40d383a63a7201fc393007e0e2411e810d01a5153e4ff883088cf28ac6eb40d3807e0e4c1c4823d0fca034c41886a908ce0d0c67c8d590f6a2a8a233c3931986119c42387131981119e6478b2f1501034e1c9803f0712034c11ec7e5198a347c6ef87b51581034e1c48ea8807f00fc06981c91cf2) (q (ReplayFast.packedGroup 6 0x2f601e85d3123d0066251849b01c9002e0058019033e041405e803d06ba028a005c00b017a04140cf80190bae00f41ae809f86ae357a00cc3b3017e0ecc2138dbd013e372c28984b3136a26e40058685017a35740cf810502160c6c35286750ba62ae41ba885705ee1b245e683c71b5a0f0451b870d23c61f2442381250256049c1e882370032345c0fc827110720bcc37288110abe157413582bd04c1027e1d9809f017f479c21c409f817a0ecc6ae810b033e041401e843903ba1aac3648bcd157236b404f82f70d020dd40af84350dfe22b429180bf06fa08ac76892e51992252221cc0bd0145109e00583b31bd5077629181dc8767042c0cf8105017a002c2e985d71abe0ecc6e68427068a10e2213cdbf0a2612cc55d8375068a2cec6218daf0d920f1a1d9c00b0bae109c1d98439a3ce310a213c00b0bae36fc05e8d5f0216067c55d83750a4607746d783d5119e37621e3c4670bfe299460143b3801602f42eb83451abd0cd65de836d1a090cc61b88b8483e30de446a419f833e37840cf80bd1a2e35741c083451882479c55c82eb1bad06fe1a28c68833f002c2eb8de31a32175c00580bd1abe0e041a28c4323ce2aec1758dd8817b074c05e40c78d0a167205ec0bd021600f42e980c70022067c1be891f037e1c6c19a41bf8db2073c43741a18ef607c2063c6a50216002c05e80c7066220dc09e86e3037e2ae468b8de11b7a06846eb4331906e04d417b84f911c61a0401e85d30d4622b44a5822b23ee073c449811910de1554381425f86fa0cd2063c03d0ba6042c00580c7123e1c6c16e80bd0c0e1a9433a83ab06fa1ba44238738817b067c2e9810502160b7401e8645076620dc0b88255066202f443e800b1dbe1a9409e801104be14c469181bf1a2d0ece0cf810b0ba6041437986c106fa3b7c005871b04be0acc19a433795ee392219ac6850cea0b8602d92e684bf042c2e9810505ba191401e887d038e02f4244800b0d4a097c371815f0a61097e33a81bf076637820dfc5d7157634646f18dbf034237620cfc10b07560b74082c00b018f26245a3400b84be074c063803d1186097c0df810b0ba63b7c063800b017a172c77a84f90d42171c336837d020a1c0c17041058a9a067a05ec03d08ea02f2005c10b018e00f4005842709460392005c1bf0216174c350800b018e1a9423b849b08ea14d41f085c70cda3a0c43d87ba8017031c01e88c3018e00f400580bd820a0392005c10b04be174c76f81bf018e02f41be800b08ee1b64170c05b033f057497240bd818e042c05e842709461a2a05ec1bf04be042c37a800b038e19fc2e986a1018e00f406f93190c3611dc24d84750db202f42e387a30b1a3b0409b816d033d031e085825f0ba60cdc063415d8c9a0ddc1b58aec818f097c0e9825f0216031c1d582e1007a057407240c784be074c063415d84be174c08588ff037e1a8419a8213038e1a9401e861b0c7e17fc4b4853507c20f1c21c85c71d8205940ae4439890210e20aecec102ba05ac2be43c78d4205b42978ec10d4d031e2e9810b04be031c19bc3370c360ea43224337807a07be0e780e4818f097c08586a1007a174c1d584bd0c3617bc11780c702ca04dc19b83fb06c1031e350803d04be042c2e983ab097a186c31f86c105c223fc0e39319018e02f40df800b10f207bc2cb81d50b8e13fc0cfd23900b61aac0cf42e9973237920cfc21305d240e4829819f217507be350816d066e0d841e381ee866b0bdc27c8ef506691a9e30d83ff0b8d1a2e01e80e48c9b2bfc1b68aea8bf70dd454b45ef8d42271a2e7c705108d16c60b6833889e32d4c28a8b5489c30da460842e38ce20cbc286425f837e097c27891e716662c845a28a4916860e04175414d8d423af209dc14d0275097e171825f02150b8e278810b05ee06fc35085d305c613822d0c5450b4207540ca83dd026d16862a284c110ce04dc1ef819a8b2f163c336858d026e0752171c0df093a0b8a270c03d0ba60e5c0728337094a138432245939b96144c6de458b9682144c59f457d80ca21ca278c1bf1d31097e30d825e88cf17fc56344398f76164c7284419946a10e2030c06103a9097e01e825e83bb00f42e981dc837f042c20c81be83bb17fc24f81dd15a110e61f28932883308b474484f1072d06fe2be810b09e206fc0a88c3b0832143c28984671871106608584f102a2174c2be8c3b045a10e461485d3021615f4278815118761a941168439083115f608584f1037e0d142be850f08ce035a2bec10b09e20d146ab822d0ba610e46ac4467845a1a8417f803d0ba6119a278c5d305ba169c78f8055045a1a8401e82ff010a13c20dfc57d021606fc0a8837d187630fc2a985151a7116261ba91de8afb0c0408581bf06fa0d146ad8d570aa6284c9724577827e1b1a278c0e510e628a20dfc22d0d4200f42e983351e22114424180e5122e02142d34151845a1a840df410b8d4a0d54352862b02a208b401e85d31512114408583ff0afa03920dfc2f71d7905460df85db02a2374221cc4b70d4210e42ab866f09e105460a881bf0bb61a9433a86b31bba153e25b855709a1119e4808ecf0e2a050c4398bdf077a3ada0a8c46702a206fc35281cd10a1119e0df86a50a9e479c23389068a9f20f40df44679c6606fa0a8c467037e176c3428de70d4a18ac1168dd10cea) (ReplayFast.packedGroup 6 0x1e605c8041808213e40c6817313c60472020c605004a37ec077803b073a0c040128605069e0edc3b1824903a611d403c8a1f0c3e010416640ef807609240e9823f0a5e0eac2d5839a80933b540bc403b81de009418081e9009213e48de818d05f217b450b803a855f29ec6fd404981de07a40128a170bda01220f4c1e90d6d08c66a383e68447016c1fa40ef81de1a940e9852e81df00946fd8dcf1b8214b46f2850f0e6e346c347844f024a0e2c41b8cc081ab20dc17b8ef502d20ce202ac45b1e09009601280d501de16a4019c2f30d4a0e741808055002a074c371852f15c2082411182af006600d487c826f02c6117c1929086844700541ce8301063609bc22f41b784962b8206ac02501aa036e27c802880770e740e981732376059437190bd210e3fcc86a81b70076446406d843f22163bdc87c403b875208c4896803b21f103be302802481ab009417986a5073a0c0430281cf03a61b8c29780490c6e08341028209016e0fcc37d82cf068e0c6c1578033006a058c8438325043643e2024c1d30a5e1b8c7f9839d0602012406a892701de058c46c908700f6079c1ae40ef873a0c0418d88e31dea079c22f40d5a23203bc1ce830104ee081c06a823121f20a9c162876325da0edc269834720aa0c940b29086822f03bc15382c50ec64bb497a822281ab03bc1ce8301063620dc1a38165076e0bd4843876325320354162404983a6073c6cf82e50dc614bc81d8ff304ee01241f0842d0b450126371903b1fe611cc89c86f717d6012408b9149085a129a302c6a50bca18dc2f643c3a10e0d7687c832508bd00961e181d30c0a009410486c706b918160128b4e89bf37f46e28df71be21eec6da44738dc614bc1f9d03b09be3fca1e1c4f9004a04721aec6e302eb374c5608bd306ba37a2012c025017103ee5708174804b0094078c18d02e6278a012c4730d32473c0fc85d301e21a040e9873f057205cc0c888370ce219ac33783f3004a03ec30383c3101e18cc2a5cde70f8a2afa1e1c7eb02ae11ac6eb8ab91b9637847838d1681f7367c34c85d101f60f0c229854b0d860a54302473f88e61a6439f91ce889b0f8440c844d1e6111ce07885e681db3ed47e980ed08e5171674f8b408b57478417b869d0b6111ce7dc8fbf1f9e17147ea44459fae0adc7e6432b84360952078c8150173062c332832b032101e64538f2103a615f43ee84a71336473c07084730cc6197c3308033088a0f32020c39d060215f40e7834f059e1bec26f807f2716010407880b900f202da078c0f10b56092480848158fba278c12491e10ea1201606483aa8ffb092c0bac9e302ea06323eec73f049205cc0c6473f875605cc02242cd9fde3f7c1668ff48c5b182c39f413b87ba04ea152c2a522a6446431691488aaf33d42ab47d58cde0f323e4ccbf0baa32f2232cd2b04ba2f5a223c25d17b91116223844508c9155e71b855711111f1668e8cc302fe3772391c01123a2074c23acdcf1b8214446f242ad9b9e37043918de4804b00944cd8475055a17423ddc5d50b062a0a3dcc9cb1b851ed63f587ff0cb232a471347b18d0e1a246be47a38d121e8a3d2c68b0d591e8e28a91e88f3b0e8c319478b891a458a345c8290d151e2620386510829077e3d881de8a27144c3be42a1812e024c15041c18bfe0702388c3cf0e211de628f84bf0de107062918541093e0704568475d9876144c61c47398d4a25b229ac53518b2145462d472b8ffa2e42388c1f90de51c166b38b271add04ee09d81908c2f0ad4450859881ff185c0a580ff06511bce4e18390827719c409d46e58cf63b8a171c66505c5169628b85a488f30b5c23c46db8c02263a36ac08d19c11b1e33a8cda8d67130461741df8cf6077a0bec08d02f91a9e46082168d1719dc41d464d8d46234a322c677131911e612484788c7f03bc78745fd8cf62c422bac5750bfa165231bc0290d420bdc116883702ca0ce2093c1270a2e145456146298c520dec1b68a9e8c532ec41b78a608bf722742fd889d19fd17be331898280f33b5c10482d106b601e22ebc1090ae902c605880648b97332c53d45c9895a114a2e3c1451d4a3b3a09dc2f9027623ec44b445fa216117c87c44998c16203c42384990c6500ce44b80328b1b2c041bb837115dd0a9631482a486630cc45cb8b848aff15fc5038c328aff0da41b88c1e80eb0fac7804033917a00cc03a457d841a1de22bcc12d0b6514d628b851318c913fe5bb851516cd0ece4ed837906e22aaa19bca1b066d02be0578902804300841018edc820b18040828c04866b0ecc19a44f19a56334c70d8bd710aa35ca25ec88d0aa224221e0c3c1148e0dcc52044a389460de41bb8a408947290c1bd8aea89370b7412b885b04a911de5c8878b139d012e0a3820d040a012a0a3d1bd031a051c44b435786ae30641b68b8e8097225c02581908877041414e443997a20dec55f44358c0615e2213c51f097e1514037813710f10f461a08b16878f25ac52f837714d50f061bd837515dd0ece1b48373175d0d761bd8a6686af0dac1bb8bae865f21cc2e442f3801600a63528028857b12f41d5410b898e042a138c867033d09ae0b9857e84c3059c35d4237993e13c20eec32f02f1067e09b8ece82c314fc242843a825718dc6bc85131ae1049e51d8ac482171a8c0b0410595160a7a05fcae102f1))))) (q (q (q (ReplayFast.packedGroup 6 0x86c30f8209036e00340f4421b827630b408a8173175106de29689e2832317941aa82da827704ec0c881150a5a3c720c8c13b0b8e00340c881b70a5a278c35b81f904de174c18a8395043613ec1078315051e0cf46f58ded1a2e2f342c38dee84370e4c03dcccb00f506de0068029062a1b1c0db42059a8a39dc6cb8e5d1ce507d666591b116d637020dbc9ed1962478c8b4876f036d06460c88ba902290646006813b0a5a017209dc00d062a0e5409d811503ea178c78e8a99106a143c3328683032246f4092826f040a13ec107883b05821f0c1d684f1146e0b6451f4205862a19dc1c982e083eb04ec0068115062a08145d4821b022a00341028ba90c3e0c541ca8677051e1bb41c9803303ea07e403d8e41199507d67c18681031a46f413a90d10ce219940fa81870a9644042e98baa843713ec3f28deb0f0e37b2107c6791e9e119470d4205822a0034453861f03d314941ca85650726016c019912e83cf229c08a41b9801a0e4a0dbc02913da36744f48cf282eb176c2d24063998a37140318d1e827705140c8866523e60456006805c81f719dc25040f18cee4b0a077c46b048e39ea076ca69146d03a673f8ccb1ced03663468a3c8193107c1e6402599e20a6a006c02501da479c006407b9bda37cc1dc8df880f334846dd400d83a60032009c51b061a0ef420c400d801a474407680790cd606440068013019201ec16b87a1002e48a402c80f70bd2036407283ff178101ee064866b237a064402f807a802701e400980b880ab1afc35e80071e5e0152009c0ed00f219ac0c891bd0d924c4c40286670476004c12491bf013a3adc1aa40c98cd606448de820926260b740648afc817317b405c4079801a474403c40d580620f9c0744079801a047427c88e301aa1b2410380790f42005c07785e880f3047427c80d5040e01e430186c9001a1a8c17b88e30d02004426780e901de252a074c09301d21eca077c2f70d021c7c35340d5801a047417b88e3106e13e4340807b01e20b7457e817302ca0df407780d481e3047400686a305ee238c41b84f900f21a041028011099e057c07880930132037407085c881e31a8c08c8173195d03a604c80dd01c212ac229407b80f622b206cc5ff25de460c3214079801a474400680ed09f201e407480d881df274c4a1886913660bac4d640e985ee003435186810aaa238c27c86c9040a03bc40e8ea1005a131c08a80e90a0d01e607684f9001a01e406cc94b001a03b417b88e3106e13e4340871f002222b409a81e5007200f44e9894310d226cc4d2836f16c901e60768837024a003447184f901b2129c34086c9040a2ab407785e506aa004437f88ad02be0df40ec823b00f2143c069884504fa27344ce848d136501e61aa84df00f21a1c8f489c5087103be254800c81db04748e8800c81d31a0427b83c91179036600691d1001a036416b811d0d460ea43c640d9801a1a040e7811d09f220dc47182f7115a057c0b980d901aa03842198ef5045a08fc68540d98922398428240d58d460ce40f288450232206c2aa85c10a1502e6315809c80f30bc4754406d92420d8c01c40498bf2052c09d40458aa62d12020cdfd1b6a12346f4403b8a8e15241f0400d838e00440064033928e2212006c00d004b16a40238171008a0eaa006c00d004a13e48de866503160472012c025001a00cc188803b1dae074c16e820502e61adc36386e300820cac05c82f302e9010616e85a70f5500ce0c88665031600ca01dc025001a05cc35b81d302ca017c0928301002e09bc371839d00f60f0c1798b7916ba1cdc5b440178f42247a006c00d036e16a2006c025001a074c16e85df0bc614bc01d801709f246f417c89ee802f003410481f9004a178c3638afd06fa074c37185df0ba604940ba82ad0d0a34c490286131bd5003600b84f9001a047200bc00d03a614bc00b803b906e012200bc01703a60eac1be81250b89005e0068017006720dc0e9852f0091005e0b2802505ae11e400685d303a60ea40b986e3066603546628b9b150232ec65b837b0f45003607881d3001a1c8c00b80250bba00cc03c40178c52373c3f28a671bc900360128041001a0eac28791e10735003628791cf0cca064402f812523c2482c0fc85dd03a6174c15c82d70c7218f46cf83a9042a08c40f381651e760af401b91bb02b200ec00683210b89003622e80d9002e11f40dc83f5001a1114076400d801a0c8c77d90590ab6419483380e9056e01b2006d0db21da0ac400640d99df20c8c2ad85f320c101060fc802503a601048f091cf241619940c8812500f2059406c83ab06fa171206cc5d305720ea401d80d581aa0c94190907681ab1d3c8744079a3c20902020c0250bba1abc01980d50ea200942ee80330d5e035490581f903a6174c15c924102da010401d400da02e418c87280e900190106131822280772e6c65e80d9191d00ce01282d70f42081c1078601039e05cc45e81910ce219ac337835b1e920414226829f0896110431d876d0799009601d85a9004a00ec0208079006637ea03cc03b00f2092c2d44079807616a4570803a808303ec3fe89628077074c020803b004a11d403c80ef09f246f40c6825305f2049410d863715d2391471182891a9d03be012847500f214bc01d8041142e047405cc209073a0c0418d8837068e0b3c37d931307e5) (q (ReplayFast.packedGroup 6 0xab407787fb105a1bb4413800704f503be16e83010296001c0e98afd06fa1d5c11e8601171206dc02c80ef182908f600383c682eb07f447a414b829605d40ef800b1741077e0038c4082eb052c0e986a51006052c0ba82831d5105d60a582fb03a6001c63a8c8118a231740ba87fa82970bcc0a581d303be08f40e981df029619d4147829106820d6418686ed062e074c17d81df02960c8c28786a50f721b8c74e826d134a057c5f881cf1b7e03948b783ff13b90c8e28b83d50f7a2adc32888b4862307f4408430d9b4a145c6d541df8296074c17d8ea906d60de455b87fb152620bc1c6882703be170c565414b85f6001c512814a85f70bcc17d830d0506074c352830d10060c02186c1d305e60bec1868311047b0de411e431183a61a94371850f05e60c44178815f1d5e0c8c5c480f500b205e2191c6a50cea034c160828f03fa0e8418b91b10e9a3c4c293431183a61a941c3430d83a60bcc17d830106d60de455b86b90b4a2a4a180c2f31d510bee0038c410297074c00386a50be2052c3fd42b1800e002c34282fa829719d441382b102950bee33a86ad104e052c59382ac85f31a2c3fd42f592be139423d42f185ba177c78f42eb85061862085c3c71d5100d601a810a85c3001c4a5406f898201ba16dc4870bd90b361b4864e820b0b5c08242bd91a22d4215bc68f08550ac633a8827055a16940f9868a84fb09f462a42ad94da3b2c607429f86f20dac522429b8bda09e2144c3cf0009077e3f581de85070de41b58a9a84f71fac62286590b0a1ffc13d8c4684fb31ec2d28c6084f7182c2fb427598a60f5462f41df87aa077a137c3db23d1098e8ac8345135d025604a888e84bb14fc159424191963112118c94f118906fe3448687037e1ec2111c6a51d19083e0af852302f1078e744877303c505265cc8b74803f151c00f81491d1501b603680390ce20ff4286420d897e147c351815f195d082619d824e818f19d4063420598c2316464e8c5a836f16b41514175905e0e3428b85c282a30e64538414b94de3b2c60841398e02303207ec0d7068a1d7202bc0fd00ad03fe90080e881f30ce40b4883681df147c37340ed8a5e17ac88c40e992b62e5205bcb31164a2cac59481751645028600380fe80c73fcc050903a80bb29445278a4d0b4a292a024c4bb238d00ee1ea8352800f00ec0068151000d00ee01d8007036e207c0318223007708c400381b9041e00ec00680070d920c5407c8209036e04940a5820d0d8e0124371883b23c61f0c3e3824100ba098a024c5ff00910176076825c8077003400386c9062a03e430f89ed245a00ec09c814b03f220ec8f183bb22d208141aa80e88077001c36482f700ba48b407c89ed0c3e003418a83550bca3ecc88783f10076160405b405d829607e407c89ed0c3e003400386c9062a0d542f28fb113da017441d83bb04de322403b40e981de03a2137cd4b1a8a091c6a84263959a2b5c3a18ade84bb38347088f071c3109066978d350e863502104c2090463479c0034209800e082434e81b70462052a104c0f9000e1b24006820f02661b1c0a581f9062a08246f841398cf204e47af42318506088e34e82f7067205a48f0421b8cee1122107c145036d00ee01d8e74841346bc08ac2210eaa160c73d405d9b46365c02e8d9c81f304543648006816f21740784063847e13e2024c541016e012416f8062816f02dc07c8062822b001c3e98007022a06e600683970dfd045600391e7001a001c005814b03f20c540dc811483d30ce40b3825283cf0e5c14241d982da0cca0eac3b909da13d20dcc5cb0b2506de41b800683231a943714153a322093a0a5c4f9000d04f62c185b682773ba42e84115801a0c54003808180163aa203dc4890f69018e2bd8c9680c314fc38a8061087901766d0827b1785012e0ea86e10cc635fa024c49f233210940dd403f8a563c7201dcd4504ba2fca003c007039204ea003c13b001a001c025801d007e1f9c360802909b21524717802f07c6018c10d88a7072600ea003c00d0276001c10d805c800f00fc09d800703ce06e4006839500520644553871c800f001c09d8037010224b40f3800d072a06e408a804900f504e671184471a5d045609d83290372001c01b8081125a079c006839500f7083c03d833503d101ee00681b9000e04ec01b808103ce174c09c811503f201ea08ace870275020610485d6800f079c00383bd02760ca40068037007e06e47a5803b83b20202003c13b001a0e5408a8007027a1a0401d413d822a04ec09e871c807700ec1f0814b185a366a09ec6710fa902061ca820f094e00cc04081392252448488081b703d22dac2178f25178902061c987e50101045609d8f4b007e0f2c08a813d02760efc1948409006e00341ca81d90372083c040c395027200cc0db81e901022dac890413d8bc2257201fc03f022a120c45391d102a500fe0068395027604f41118007007e08c211dc28f07d21c3418b87f884630454453861e844704f409d8975022a2e7432f8a98827b04ec08a813d04371e9c54c413d822a04f409d857d0e3a19c433782f905f629741f083cd2366188209ec13b022a04f438b811502761c743328a9908fe1784311420f8cee083a0f4cdeb1bde32f46c48d5c836f1f946df8dc31aaa362465a413b8276082408a89e302763b5c33281151532) (ReplayFast.packedGroup 6 0x1e642ab92e687f7180c0e9800b0d4a179457e87a106fa006456c83f38c0e04ec09386e32409049e3018545086a0cf4093413b847e4cac60241278cd619a427e85b102ca124a088c1df03a6002c352805903f20444371812711e9044602c823f0d4a080c1f185e50d420bfc16881d3001619fc20486bd0d820eac0e7837d027600c407081550222188416d85ef0cde16c40ca413b80b2082c0038873124603941fd83f3027510260e980070016101602c81f907e60fd647a81310a790fce02c81f9135e0ba466581f306f2145455943e385a218040e781090875077e003800b03be0be607e827e850b209c33b83db0dd108c600380fd001601640fc821104620a1213fc3db05f1035600e80d484631d9c13f8230850b03f447a41df800e077c35085df045a07bc1f1852900de067c0708621072e044414285d0833f14a40378397033d0fc60418894833f08b45fe8e8505fa067a1f1c00b04c60f361ed8ea883df08b4003800b079a14fc29483e302aa0e5c0f743e380b2082c10181f9000e002c4338195079e0f6c8d843cd87b609be02c81f904c623d20efc6a50bca18040ef826f093e0c340b08624879702cc0a183df00c909be0038263037e002c13741df800e002c02c81f907b6077c1a28ccb1889077e33b81de879323f428b88f286530ca41a28c7b18d6183c63043299b2235dc3078d8084fb20b437688270fd635d413e8d7685eb1fdc42382f4818f183406383a5073e261c8e188be818f183406342ad98c2317c13ec74d0e2220fa12fc1bf001604ac356882f071a20948b488270f8209f4194825f0efa313464e8c5284bf09f42e18c4a80d7001c0df800b02561ab44129169104e1f041a2870500d60ab42d9830904bd01ae6ba8d7700d635c21e1c30710750efe183837a876731dc4708c688733002c35688270fd61d3476c8a7906de306a1bdc7c10fd61d342028ed90ca20de4184840f1591031e2ec83a3018d01ae64e806a85071d341d988f4824f001c005812705621ae4184837a824f07cc0938515073109ee003805903f2002c13d805903f22a943b3823107660ab414183b884f709ec07891b10b0609d41ea89a8825704ac1a28534877b025c53a41f78cc619840ca81f7079e20021d4c6ad105212bc0f9883a85070e7c141438789c230921bdc6850ff647a43cd8827060e1944392436390761bac078407b8c161c4c316807b108d01ae3fd882d0dda0c9c41387eb0d0a160c3a6883f17e2271430685b70b6a01ac95a8c7886bb006c16288070f2d041e08389750b310cf632f86b4866b0f54696432b806e2812194cc6518b6202c62743239a06202211ec23d0fb104c634287fb23d220b40988798861b127c5178466809b0134235430188e236a217dc5df002d07b62a98b6c81b723745ab405981b601641a281ed18810bce1158a8880b301646ae81ed805213e40f642ad8d12144a141cc2706f22aa20f6c05907b6036c0f6427b837e097c1a28c5318aa183406383a30825097e33a897312e2308c6b38d691ad618342b480c708621e0c20981fd0aba157c69b41ed80b207b4108423d860603c20f6c02909f207b4014800b00b208f41318ea8847b097c0f6802900b20d14005823d12f61b641f5854d160619d497286e906fa0e043fb8e89043a08b42dc8c1a84bf07b4014800b00b23aa412f826284db30ac3d18c2684bf00a402c825f0db21534972837d1d123a644bd83eb0cea1ba43fb821d0b7208b46af425f80b207b4014800b047b088c75442398b2e177c2e6890100c107be742871483db036c33a802903de016400981df068a07b20f7c02900b2002c33a883b077607bc35289291e86239a0f7c0590052002c75481ef045a24dc07e41ef80520164077c00b1d52143c07e815f01de074433887ed1e6a15840e541ed981a30f4535854f1875004e009897a83bf2a8c67c8d570a9e35620a5cd5f184227e472c40ef872e1b7202cc059168e00a40778059053e13e4521836f15fd02de5848379149d017602e836f016d03be02c8b3d00b2074c01480ef001616943d18b3f041a2d02077c1d3168a016617980ef00b20a0c0ef40ef83a601640a580071d52378428a8c411b960d041068cbc80b303bc35581d301de052c0f6851500b200a41068da680b303bc0f6851500b2052c0e98029041a37446e38421173107b60f782d1047207b40e98ab706f21a1402c80ef029619d48f191691bce00a4116820906fa083438982e8847307bc35280590bca03d6168825704a203d443641ed83a60164077814b000e19d411c81ed101e04e437441ef800e0f1c077823d0a2a07bc0a581d30cea00a413d81fd01e219441068ab31b8e016c2688d10847b074c55b814b0cea00a46ea820d1a2a153c6e441ef80b203bc0a58007078e08e40e986750dd2203c0f6c007188e32144d788ef00522fc44bd8c4307fe07ba02cc0ef0a1e08f45c480f5180a0b7437a8017049e01642ef81ed09aa05e211ec007078e08f4077826d0a2a097c0a581d3163609ee1068bc884db074c5e5825f8cea074c147831705820e84077850f029608f416e81fd102e03c41e78653061e0494373825f075508f611c8685000e19d457e837d147230f211cc1d3000e30fa077c2f301dd06de3fd8239105d03be0e9830101de0de455b87fb105e0e343848ab481df1fec41380070cea))) (q (ReplayFast.packedGroup 6 0x9420b9c2d1025616840fc820b0816219c1e781730e5d07be0e3820d0d0a005c005805903f206a40f786ad104e1fac3a68df483df01640fc89af1342160c36880f0835301640fc868505a2002c0d486ad104e1fac123805903f2061448741a9934213d41dc821d06fa0cec12a412b8456080c128405780ae05e2077c64d045e24fa057c597177e08bc2d0406b9d3201ac004822d015e0b4c128820b01de06a432640ef801201ac116812b006203ba095c06b015e1804169800900161a8411682ff04a207e410582550256191c24e81e7810a0392095c6a504c61fec41388250fd645a42358241188a0d1445b8991166a0cba057c06b045a24dc05740eb924603aa057c4130392104c035800b05f202bc11680090a5201bc077c1e717bd02be0f78230813f21bc56e406b80d60724035809f04ba0f6c077409f9d3201ac004809f05a61804323849d0c4a190204fc06b03923a6403580af0c06150409580930132116422b83cf09121f7c24b809e825702bc0df8009001604ac07e87fb104e20b43f583270dda07540fc81f38fbe027c306813d09d6261a0eac7df048e027a095c12b032b082c107412b801201ac294806f0a8209c4115820304a2094c15c812b079e05563ef809f00661c9c071412b8de209840cd40af80d601640fc8203041609ec294853f015e05540ca86630ce21f7c0ea809e815f01640fc806b001619dc294853f10ce06541e7840b07760f6c41d406b9d3202bc035812b02630e5c03e86dc825701ac05791d5049101f6335865d00f903ae54483f104a502be057800b079902be035820d044501ce2a282b280d7002c0df8073005e025c00e802d012602540578e2f035204ac03586ad0c06185c3f7882d0652122415c870e815f02bc0d48072815f06fc0988073037e002c13186ad104e1fac05386030a8a1eca039c0731d31029e0f9805880e7002400580af0422085c03982d3016a10b40ce812b04ee1a941cb852f223240ec89680eb07460aa4162928d014d01ce057812b0012002c35287fb104e14bc1f080732271085e10880af025606fc00586ad104e20b43f586ed00d6180c05a8329042e1c1c1e782b50de612240fc8635121e091c1d28d311b31085e41686ed104e1fac13e8345055901ae035825e842302bc095800b04fd04c6095800b050a1ab2057c1bf0016085c09f854704220b4c05782630d5a209c3f58a85026219641158288842306fc00582630d5a209c41687eb0ffe1bb4542858508d619640fc83cf0aea027c3ef86090421085e005826304fd083e04183ca83e707e4141406d871247a2004c00900da07cc7a886fe80db07cc00681f309f207e441b8145024a479c036800b01ae04163428d310dde041206bc6a501ae0abc2c280f106ea1ce2082c10516b107ce00481d300da3a62093d2070671002600482f7024e1b740068396824f00248f38837028a0bdc8de86a5001a1b8c0fc800b071223d2082c2d90b662d7a03dc15f0656236444a8286801301b40f982170c02002403d820f1d320b5c0e780191b2a039203dc06d03e6002c03d81c700b2030c082400980da07cc107823f1d320b5c37a8127086a16f4004423f847e01640e38e98847f180474c82d7039e030c0e3843a842f1e8404a420f8d4a01b42f44105839e04120f9c06d0d4a17b20efc2370cee3aa41838151182a1a241d4405d83f2002c11b805d11e9075e017801d042d04ee39e88dd0bf501ee35282bd150e1694494406d80f601b409d82d30bbe18043528523006a07440e4825d036e016414e830d12a62b420dbc601000e082c11f824b1512083c0ef814e827701b40e986a50bca24f403d406d80f6075c03687a10c02057c0e7802100322b642dd92ef0e0604ec35d4021839e071c30082d100420f8a036c1d700f61a942f2822d05a21a8c0af8a8905fe45bc772866b0cba0bf410681b70c0603540368cf1053901b62f2820b124601b41fe92ef05b506de35285e505a208340af916f0d46001c0058281077a07e465781c70a1e23d40f9879905620de41b581b715250a0635285e5041a0f840e3822d15120bf432e866b02be3b9435182ff00b2082c491806d07fa073c1408eba87bb073c20c850883af01ec0eb83dd05a61084301829d26560d6e1ad8a88884308fc49b43dd80f6057c00383dd0446075c00586a50bca08b457a866b0cba01f41e6441987fe03921eec1d70c0601ec2a2877912f61b6415983dd07be16fc28085df0f6622520ebc00703ae09260058211000e088c342877d23d209241838c388493001c50988f483af075c8ea807a83af01ec003800b0d4a01640fc82030492092c0eb83db044623d20ebc15f0a3e25ec36c817925de13740eb8137127e0ff43608b0480f701ec0e3807b0392104a039c0fd04222c9c03944138016001c13187fb104e19dc207ca130dd101ce2c88072881304fc0bb80a487f719ac104c39717f9077e335865d0a8504c60038263027e06fc0058a851a623d1c0fc83cf049e2e0c5c8816f0d7504463cc88db0a7901ee0ef81d302220fec17d807b02620b441168603049e0a741ad816b15e904c635286e3041101ee0ef811107f608b435082ff05f601ec1fd82fb0c06001c00581310a7a3aa2104c603000e002c0fc83f480f7074c30185450f660b44003800b0cee143c35482e900de248c104837d00f6) (q (ReplayFast.packedGroup 6 0xac00a406380161a942f281bf03e500ae09f86b300720f7c44a8208802b0024005802b00c6479c003805903f20c5400a40638056017e005800901fa01761ec8ea88057002401585290a7e017400386df028a35240cd405d805600240e480590a7e14a418087150336130409b81e500970e5c742402b8fa600ac02581bf04c6002400583d90f49012e13180090016012c0fc83d911e9012e02c8e990087151c09f85df045a094c0bb804a807308b4350805c80570024005802b0072010c74c822d00be093c031816d02060cca031c6b102063a1202fc1770d6205ac8b7405d827e2e0c5c886710b61010e00580090072151c09f86a1042608b417f80fe80732964137402b8d4a002400581bf0bca098c35688270fd6029c01581f91d3204fc01c808302ee1cac3584039a322095a015c6ad104e1fac0ea40098056003401580090b8e0e5c37f868523ce13e40fc800b01ae01b200ac87b23610026015800d005620dc0a291e709f207e40928007001600241cb86ff0276332c45240098056001c41b81450016002427c8207002a08dc0fc81250209005609a805f05ee1a0417088ad023223ac00a809c805701ac0e9806b038e018c0358009008600ac02c8603054200e402e86dd1d120b541ff8361090a0b8a02ec059248200e630182a105460a74059932b0c9900ae015800900c6010c01c815f044e227c05f850f03f2002c47a829f027100e601c80590c061de42a282a107be03ba01cc97b07fa147c0af822703ae236401c822f0c99010e015800900161a94021823700ba14bc86a800b03bd01760158043046e01ac004801703f20174301806b0012005c00583f48087018c015806b0012005c352804300b2180c15080470a8a19fc36181770171011e03780ae808719fc004800b015a180c2a28043008e027436140af8a8a1a8405740ad80d6002400b800b00860a542024043801201ac0fc800b0086143c47a850f002e0eac005837d0221010e035802b0012002c1d585650086453c754829f1829010e0fc800900d6005c02184fe80f719fc0cd81dd06cd010e005837d0085018e03581c700f6018c015805903c64904301829d0f220d6a03dc063015a00ac03581f900f6143c0e381ca80c701ac0e380ad0d4a1b8c004800b00c600ac0358017073a016430186850d5a209c3e080d5057202dc06440d58dc614bc86a827701da0a8c14e80510f223fcc87c82a70c7d01ee0eb807a819329545878b670af22d6a05bc00b0d0a08dc356882d0dda261c3068685046e1ab4417838d104e20a40ce40ad805602b48ea897b0db201cc750832b00b102b603581c700c600ac0358009002e002c02c80ad05722d3434280b70d5a20b437689870c1a2d2205bc6850cee143c4d789a10c1a20ac2c189870606203c9b887eb0962038c1e786f0815b01ac0158009002e2d340058277001201ac1ce80630056016430182a300a20a743c88685015a1ab441387eb0192002c34286ad104a45a45a48081060e02dc64e8150819343247e490c30e9a045a056c259135e26840a4829f0c2602b2031c06b038e00ac064800b00d6002434280630d0a1ab4417838d104e1fac0fc874d002e083a031c1f900160c8c1cc806311e9032601581f9001626bc4d08583053e03c2031c37914a500ae004806b002e002c168812b00561a841168f1f05fe07e4105806301921a7c54491b30c421142064c59f04ee1a94371852f21f204248858c310839018e03582d1001200ac2d3822d06760df478f81f9002e002c10681c700c61a143cc80c90d5a34c44128e43123a39b2064cccb05d1018e0218111121d010e35487f505d100ae004806b05a204ac03180f500560ef412b808302ee05e2015c173002e1ee400581f90056180c06a8df5041607e40af82d10256002c2c18809104e20b43f5832708360f3c075809d04aa010c10e86f90ef63b042dc81cf07d6032407240eb82be1a8c042801501ca0bfc35d8ee501d6107c755404386fa1a1c271800b04aa087419685b9027a0fac23780431d6a25243368eec82f3057c0f7402b8f721a144cb802a81eb01ac031815f001205cc168812b002e03d430180d502f2095c041817703df1a8c01a8caf098a00e20bcc0f500d6018c004817305a204ac0fc8179039604243f741cb8d0a07ba07ac06b00c600240b981cb038e03d20e5c00b0d0a19dc0fc81790d5a209c3f58247081609d46d7861d066905e60af850f006a073c0d4801502f2071c44f41a982be2a2435d87ed1e6a3a841fc81ca80c7002403581730d4a005c168839d04ee002c33b831b0d0a1b8c29786ad223220b44178829064e0e3403181a904a2435410e820f027a0aac1638763076e0f0c1a341a980c600240358173002e002c0fc86a50d0a1b8c356882f071a209c3f5874d041d018e004806b0352180c0b986a500161a1437186ad105e0e344168327104e20a429782d11f563ea403181f904a20a8c1c8821d033a04f430384370549067633b883b077e0eca031c00900d606a4352800b0d0a05cc37186ad104e1fac297827708160f3c0f7819d016a165415a8063010a231a0f7c00b0d5a209c1bd8398835305cc35286e3001614bc00b83e12272265c0e381a882e7005c0f786030a8a1ecc005868505a204ac2d0850f0d5a209c3f58172841f39a44708e3e82e70b44301817319d6) (ReplayFast.packedGroup 6 0x37da02fc5d303f2332c0398c4480b3397c62281fd015a2fea002c3550009010e2938d1e807314ac5d4402f86aa003a016c677051e0c5c3a68073190d003e6fb8677051e0c5c4cc874c800b19dc016835317f1000e0e3800f000a000a00ac13f0a560292002c13f0a8e02d40da8603067a01f41cb93208007003c00182030416219c358850f027e29740fc91d5002a151c00283cf001204543f487f122d20e345c38573115d00ae25385e506aa27b430f80412299005609f85470416080c0028eff0cfe0fec14c8e8a80072e9400791d5001215945c38003002a1804169829d027e0294995824f072e00e200ac5e506aa27b430f9154800747545c38565027e151c33f86a1045a102417f8003049e1b0c14b8e8a801f071c00780090056005402c85d317ee001c5c691d5170e010c01740598ba62fdc6f4404383f204fc35985d317ee475433b828f1db2478c18b87e10f8e33ec0218b831722240428783550bfe14da021c1f9000e0f3c0f58bdf02290056015800f0ba62fdc0048007171a475402c8b871bd201ac00a86b0805f174c5fb8dde8057003c2e98bf70012001c5c6813f0cee00bc01581f9051e478c18b8cfb0012001c02185d317ee475400f8df70b06312468f837f0dc9010e09f83011e5100be8ea802e8057003c2e98bf70012001c5c6802b0ba6012c433808304a608b42e9808304ae0ae433b828f010e04fc003835505be017c032809b00860a2a02fc13f09ae11da015d1d5000e1ac452e8b8d170e37a400ac50f00d1003e00a800f0012017c5e9400f8012005401580810ce2198c00383d9027e01c45c8800f045616c200fc6710411003e007801f10cd020600383d903f204fc3ca872e80570164015806b8096219a02cc13f01060f7c058402ba3aa00ac035805f000e2e3409f872f079e00b2015c05f23aa001c015805880bf14ac52e805d8b42012e115804a80b315945c385e521b2010e0fe8c48807305bc199402d8cee2e9c1a98c86802b04fc8ea8547000e002433b802d002a00bc2958b9f14ba2ea41e784b1038a05ec1ec867723c60d4c3e38be9097a14e2017cbc3171a2fb45f28a2107022eca016d1d5000e19dc0fc802f171a2e1c07891b10c96160c1e78b83005a37da017c00706022e7a016c67115ca2ff200ac13f0a8e001c0048677005a143c0cd83cf002a2b545c6802e802b00245d291d50aca001c5c68b871db200544078c8b18fa30d43c58c56805b475400380090cee00b456a8b8d170e00e48ef8c7c807319dc0038ad5171a0a3c18b81fd0e9a010c6fb402f86a62e9c0218c86805b2e948ea80070aca2e345c38ed90fc200546458c7d0a76315a00acba703fa0f3c86c80390bc9002600a80dd0126007404b802f0012002c352802d042a017427c8095110e073402c851905ca0a6a02ec009002a0074017802d042a002c27c805d08d23aa404e83c880bb017401681c7041a002400a801d005e085427c800b113611a433b80af1d5101760048015003a00bc0168215012a1b7c1cb86ff00bd00b601681d3014d00b60538009002a007401780070432038406e8099012600c4016809700161a9402e80810a1e1d640e3814f00b23cac06983e708a612b416e82f104f209140d44081802a0024040405d802a002400380a708d200740178219001619dc0e380590a8a0834040850f015e23dc02e88c8815f14544aa8a0f0a9e21d2040c00708d20202053c015000e0ed44b7405d83fa2e9c6998072802b0054006801503a602dc02e80af0012002c35280a7078e17c404ec09d0616332c8d884cd16b102de35280af014e17c4053850f001201740578191016604941e3800b0d4a01cc0fe80d28167018c0af86a31e56020c0f7916f195d02be004804700ba029c33b80b3015e26ba059cd3f156e2f9c5d6854f17c102be0058b1905d1029e004805d014d02b65fa8bef193a2f8a053c00b021502760ae80730c5e07f428b8af280e719dc1b1405d838e005600a800900ba22b4036c0070281017674c807300120054005867700da296402e893d03820a3c04e8317029502761a28c47018e310a039ce99001200540af800b00c601b452c805903f2086447a850f11b101b60e4805d802a011c111800900160172031c2fd05e5011e0238073084e0bf41178a88808f004c1064015802a001c023858b0012005400391e70782020202fc68523ce001c11b800b0012001c1e091e8808f1f4c00ac05f1d3201b403180150012011c042c5ff0a8a19fc294849f00de2b440e881bb08fa14cc4864047808e06fc00582630139011e036800900c6296400a800b0cee177c43b804680db3a6400480150d4a01b429485a10456067c2f2808503f202b400a852903f20d1462380af079e029a057c6f11d0a0df41dc8c42814f002405340ad9aae1f7c2b48d5e814f0d146238e59057e0552042c25104a60214173409d8d5a209c004806314b23b62036c2630012018c52c800b00da02740ba800b04d902765db87a3177501b6131800914b2002c8f486891415018e74c801500c60724004800b00d601b413181bf0d5a209c3f5814a80db072413181bf0d5a209c3af8e5880d704fc35986a1045a177c4808bdf05fe163c2bb40639d3207241318009001601ac0df86ad104e1fac03188f50e9a0cc2031c1f9001601ac0df86ad105a1bb4193806280d7)))) (q (q (ReplayFast.packedGroup 6 0x4b4160838f0742069c04d82a303f2010a04ec009000a2b54025893d1bee1a340438583000e00246248677051e0c5c11083030fb212d46ef4097800a2b54025893d010e001c00486771bee160c6248bd30d1a07f416083a1008619dc58f40958bbe169a043c00300120014042cad51b89012e0028ad5009501e633b8a66800b0014038c0071425001603891d1000901665e8802b83fa03c2002c05900560014001800700f20214039806b00cf378c6e48c3f09661a4c03340738cee01cc14791e30baa01f43769169005e355a042c42d1b7e01266db89a31872267c02440798cee01e40018dc28103091c03e8ccc80e701cc6e6407d8cee1d9203dc55309b501e66e88de700e71444533407180b20192033c583047901262ea85830d2603c402781fb06061f6425c804880cb002433b8dfd06aa35946fb80618d1a183414788130b390176306878280b325fc49e804b8006002433b86e31bd2299c6e9402b80c24744015800300c2001c025897f00b201742c185d501c61fc43f5835900ca019c17a882280cf35e41b88c6480cb038c3f88359000e01943b0873a80cb208c20b830918750176003805c805701848e8806100ca25fc015807100ce378a038c67700ce0a441ac807109663732038c40d0a223732015c00300c225fc019401f800e019c038802b0a1e270400f407180ce27048d8406b8baa378a032c00300ca01ac6e1406f8fd21fac8b4880f005f1834017406b80ce36fa032c97f00c3002403080070fe50186004806100ca019c6fb4065800600246e28003000e002433b828f10760c5c3e1806513d63122032c93d0dc501860048dfc808319dc1f4830b047500160018007000a01044cb897f1426003c2ea867700f20a3c8f186ed22d21d1403083d51446354a030c8d71b49017e33b8da51b6e154c3e74041800a001c020897f0096474402e85d501c61fa43f59169101e017c4198d5a80bf1d141d28c9d1aad01766af8371188501663a483868097001c2bf4041800a000c4bf91d1006f00cc01b91b10056143c00f4037800e19dc147883b00ce0c5c3e180370056143c6df89eb188500de33b883b0f860a3c18b8067080e19440208dbf082a0c2c01b4041880e19442068dbe8067001c33b828f10760c5c3e18df5107e00ac2878032805f1e7445f4005800e284c001800902660f8425380410cee012c01780050a1e08ec6e2404b8bca0d5489a40058012000c09983e1094e010433b91e31f26001413b831b0b3e08b401790ef0a1e14bc0ed84e302be3a24112907d06fa1d1c3a582c9236a0b3c913810f06960fa43bf8d2e802719dc147883b062e1f0c02580e30025012e64589eb1c49004e71089eb190d0016004800300260012015c5d303020d52002c02f000a1a8c8e7802a800b001c33b8005132e003c2c185d507b201e414780f10dda1d140258bc9178e277c5e2404b83fa0afc6104005800e0f6402581810009012e8f085e4806f1cec63b402f894e0f8449e8ba9004b04cc37180412265004e0018013045a002400380250a4a00ba012c52f004a207a019cdc313d6311a012c22d0a1e001c33b85d3004a003c2c183d901e220ec8f187c322d200cc0fe8205007630da019cbc9178e29cc5e2402587b219dc1a98bcf174e310a00fc677051e0c5c11d82210b0636fa009c1770006004c49b881f0a5d004e0048003000e174c009824f03f2007c2f08025001e1d3418b867707b20a3a012c3d92361007e0998b8d2361004e2e98003126e14bc2f08003126e0ae400386770026265c20780330851004e1ec867703ea33b402c400f9b5e0f546df40038006074c0018529003e072400785a10456021416982030096093c0b88ece801f000c00f85290a7e004c007860105a600dc24e81610c85003e001801f039214a422a853f000e002433b80250456003c02e86630cd2130c2608867026e020c03d8257057231246da8ac106222f4a02ec0090006007c0078025045a14a40e4853f08aa001c4bc8ecf0e2a0f3c180817108aa001c12b82b905be245c24e826b10d631245608bd31bee3c2c0fe858319c5003e012822d001d00de2b58f1b01c900962948007004a05c402e8715006e0c04129405d82ca1aea01bc037001f072400385d308aa25e400740378a5214fc3508238804b115400381c912f214a429f8ecf0336130418083e50106094c2e985df001d007e001800900ba007c0ca852900de22542d080630456080c22a853f033e187c4f683550bca05648a2915304a6012c767807102ce07dc84684e91c89007e004800300ba007c22a85290a7e001c33b81c906aa17944bc805f028600dc43380250e2900de01b820308e238b4038405f8a5214fc33b819b004b0f3c032401f88aa14a429f867f000e1a841168597039225e402f801f0e2a01841e785ad1d6e05342e9866b236207e4012405f88aa001c0e489790a7e14a42cb822d0d4219dc15c801f051e1c5403083170dda0f3c75b85d10ba6181c32c86331cfd0176004800300ba1154003802f971a00ba02ec05d08aa04940038b8d232205c402f405d8a523b3c02e84550a5214fc0cd83cf000e2e340028ecf098214a429f819b045a001c1f283010106054a001c00900063264106806a80bf08b400385a700be093a038c143026e225411581e880d719dc6e98ac11bbe153c68f406586a6) (q (ReplayFast.packedGroup 6 0xc60c99370805b19e433d8c38803b15c4394895e80134744001800919323784001803b1b7a372c0178d5c8013071c8f0869d000600741ab91f3007647442878009005a0df4018402da392229c01640099c2631d456d80091c6100c637488470e32372a00ec1c700621a748f9800323c2474456a816d003a0df401e401d95aa1a7466f801c806300c4001881f00b6090c02e837d23c21a748f9803b06ae478c8b4804323a2143c026405d83b2478202dc00323c21a741ab91f30076474428783ab06fa01668f19169008601365338dca8087399445f8e62807b2c2c5288b7116c622045ab403b8cf219ec62e401f860e478a004c12d0519000e00f800900062d3a00fc4550d3a007c01d91cf106e003409287d323ce1a74287852502d2328c1be803d1ab62adc1498dc8807b19dc7048d71158a383c1ba8a2080671a748e491cf02d200ca01dc69d239e007c41b81250d3a05a4651837d0a4a143c00687d323ce00ec33b803d0e6e2acc02d8588807b19dc49c8589156100ee3968d56806f00cc0b485e7030d00ce17b8126805f1444017401f80062d1434e8033239e143c8e88c99003e000c33b80370076000c5838b3716a60dc403c40378d3a473c28791d100061bd41be872d168100ce8e88c99000600cc5a28003006e00f4020c511168100f633b803b968200bc599403780062cfa019cc990066379c40f85d3187e19dc6e48d150d1e187424c8de4806747842878032806b299c18487368067000c59f867716821cdc5338309160500c634e87d6805f299c1cf8732803f007c34e91cf05ee1a7403680f8803f007c001869d23a2473c5a2850f0b1a19dc5338b40803f071c00f401da392007200fd1e1000600348e8850f103e174c251801e805b073c17283aa803f2c0c01b8b29149e2be40168b74803b1a7433e81a10665003e3a6813d06160d22002c80f108e00ba001c003003e01c4001c00503a6000c002803d01c2037404c8093006200740198ad523a21a748f984ad07ce114c00782d1077a07e40fa4005800a1154019400580664744001803315aa002400289cd006a26cc03989a4806b3264019c0030012274a002c97f13a5000e00281d30012001c00284550fe600140e98002805b07f40264003805a01641698601000a010c22a80090006174c3238641093a129430380330a46027a019c6771aca347c1bf807680070164021802d000a11540018009007600d40998032806b148c01a806305a6180418c8109036e0a72019c0050012000c021803308aa001c020403b8012000c002802d0086016401984550c02001c33b8d651892347c6fb8dd306fe0e041778583007612cc6da9371061a211c3d640598086001422a8064809318342ce40418cee0d4c0208c86808700b4021860105a6177c32080950c36079a021c009000a115449e86771aca347c6e98dfd07021a3c08640418cee46c441d830b07761f0c3c4403388aa3712016c00508aa001c0048c490012001422a8d1f0012001422a8d6517a60e046fd82ef01f5004e3e58c94800b0014009801f803e2b540168007006618540e3837d0f3204e4183836b06f20ee454e4033800e1c6a00fc009003d00b600488a7003f001c68f836b1891004e00480050006001c0098ad5038e007c0af8063005a021401981cf017a005c30086771bd237dc01d868d1b6a006456c92ef1bbe181c2dd8531104100ce33b82c10742312468f8bd3158207f40968526805b0b7400382fb05e202540418218803f0024001801315aa00146e286e306360e741a6877524ce00ca009c009063600141ce834d0eea1ea40018007003e138c8e8815f00c601042f283551b8a010c009850f0be202cc092802d03f207f406982d104ae020c0f740138cee478c189835500260f4c6fb805d0b060f1423d40438012010a020c005003e00248e8815f0d46138c18d839d069a0b3c37d8775248a499c3d48003000e19dc2cf822d0e162bd48b7837d07ba143c6e291e31f26312468f80410efe125411483d702b6099403f90671f720ff41f84043a3a237f200fc009063600141ce834d0eea499c001800700b247840e3850f003e00dc55b8dc9187e12cc0f8403780b601a200fc003000a007c004831b073a0d343ba92670086016430a837d23c2143c40f85d3000e00dc216805f0cee36fc024835280bf387c7058e170d26113a01bc003000a002418d839d069a1dd4933804300b24784287805f006d01663718dc5006719dc019401f80120c6c002839d069a1dd49338003000e010c0438097103e47842e9850f00ce19dc02c91e3107645a43b583bb01023734259828d0d1e154c00f871880b337d42c18059188d025e6f48df71bfa01f46e94087800e371440f85d30cee021c62f8c5b18c21d9462c40879b7636fc2c1808700fa36da043c02b17b5010e001800500120c6c1ce834d0eea499c33b88a70dc63714019d1e3107645a43b587c31bd2374c38c87430966154c347801f837a13ca007c04300120094453801f0cee265c1ea800f1a421d946d3401f803e00ca021c009004a4784287800700be010c61c405f932e017c6dd40438012009440f85d3114e19dc1a98ba717b1009625383e10a5e0092002c009000e010c0028ad50fe5012e2e78b1280870014025808715aa000c00380090cee025c30082d31892027409981311582) (ReplayFast.packedGroup 6 0xe4406187ee80370e0c58b401980061042009cb33067e2c5a007cb170046003c590838b073602aa007c0510152037c080839b00a90016002800980060472002c0050012003c00688a71605003e00280090026008400680031802310c34a85d30d4a0e74620860d004a1fa440680e3048e013c8e8834f003a1ddc16581d3187e244c64e807b0036212439b8401001e1cca004c00923a20072004c009114e287c287852d0a562d1459f867b00690026010801f000a004c00c867b001a009c0048dbf174a06140c78d18801315b433d8008804f004c00f856d000a008400c867b0ba6009c0168dbd00131444004402d804219ec5d28ab906f21d92013c39d0b061a5c176867b0aa63274306802500f600bc79388490fd22034259848d091e100407182470c6604f40fe81ff043e0d7200fc005003e074c6f1401f8042001400980190d2e183400280130ba6008433d80270d9e0df41d582b90c66007c40740278cf6211c00fc6e906f2074c0e38ab68033174c0018915123232fc00f80191979007e64e81d31975006630685830d2619ec423884910961fac20086ed048e11ec2db8633060607ec0ff83ed00164dc41348746802700140c5869b003a1a0c35b850f0ac600340018021180e1d6c01680131802310c61c8c3f0c1a12cc2a98c9d1b1a211c18f93710b063102009c005001a301c016875b03161a6c00e86b70a1e158c01080131b7a36fc6dd8027060e299a009c00d180e00b43ad818b0d36007435b850f0ac6002600480351bc100262598003006a32ec0358de305da160c017400580420024009801f003200146ae8835003a284c00f875b1ab62ccc2a980371aaa144403440378eb6356c01c807d1abd00160098003067e32f40018013067e007c00c875b19760dc433d8037197e1f2476c8004803f000c740800319420d046b240198ba6004c33d80030032328459985e11aba357c01287e9003e091a012c60d0d2245a41898025117d00be3068691080609cc4248321117d0096190813c8033174c33d800306e20cfc58b85e100c232fa009c003184223a44768c0106862c0c62483830d22310400c802f0ba61784621860d0f3e160c1dc80d900de20fc00988491096213c012804f08021bb418e832503b6087c100847b0c66100c3a083af08c20b0c3d483b104ce0fbc2af8113038500be0018c0116060d0c62483830eb630fc01d852b0a4a00bc61c403b849a2b9c621801d0c1a160c2ea83b90aa61b4c01281f909d500260018009000e2c5a017c02f003900de1268ce50a1e299c00e40098006001c2088b4f00122d1429687cd007a1ada004c037000e00ec5a480210f3e212c37688490802211c3c087eb0c1a0e0c34a889100062d1c00489310b0620fc0fc80d9027a18cc15d847b075e013c743848b01e60c740ed8b21149205f4451403b800e000c2088037169e1a648e780070a56149459f801d0cf200ba01bc0071665008600180371986311c010800d1ac500de01b8dfd000631ba01bc03b0086379c8e8801d0e32211c6f78677006e358c0068c470c3a3472021c03703a6358a01ec6990bcd00ee0018cc30716347201bc00319860086010833f188d00860038b4c803b008400e8c3a8043000c08e8cb7067e355c688838b16820dac010837f1b9a19ec01980491ba100ce78e85e302ee126a018c5e3002d008600e8c3b1682000c65b8341114e374a00ec0071681006633b867b188100565a7800307a1002e153885880132d1c5a68b1716662d241c183b88007002400189ba801300240dc8009000e00840a28125002a000c0054015802a002401086a1239e000c22a814502d232941be8dbd1b961ccc6f040158012001c0018015003220dc092800b96f6002c00e4021906e002200ecb6301b62dea00cc7d3001100560048015000e20dc01984f8802b002434e8007106e00dc27c40098012000c5a340098032002400a8521003900660e98015802a000c05181c7002a000c00586a50012083440182eb1d5100560018df123a20026001801515aa215c0e980310006005456a800900ba002c02d86890a2a0312004c0150012008400a80090dea0df400b803115aa002c00c83f30c7500c600a8ad50085009634689f4803b000c42b40158062000c01d801d002a399473b8c9100161a1463684ae802b007401d801500061b8c012800b1b96378401e81ec803b000c6f780031b96000c6f0804b038e00ec00a801d0bc22ea42878046803b154c0018015007a00ec6f58dbd0a220072025c03b0099011e34780030aa600f415b857106fa1f8c4fe83f700ea1cc201ec48d1b5900ee01d8c990006071c42b403b993200f2018c0030061005600180150063074c22a8856802b000c6f78003008e071c42b80031b96000c6f08009008e00544bf842d000600ec3478c41137226d46f58dbd0c1a327428884b30e6e012c4238129025e0c1401840478006011c02c885680bb140c71e405b9162399a02ccc99009b000c6f08dcb1b7a220c39b40478012011c01eca15000601340058dcb0d0a378428a803c809b38f45718d450a9e3952023c0030d3a47cc8f088a70c2a00ec287837d05d60162004c003008e028c0e98008808f002422a8042801300240018de08013000c0048c410d0a2f341bb800b10ca36f402387a31b9500260048043800637c201ec337095d))) (q (ReplayFast.packedGroup 6 0xcfc56a801f0c26330200fc00915aa0cfc34686cd003e1d6c65d401f8012154c41a801c801b00640038b8b0ebe1f84407801f00420054006401f800e002478e91d10a5a143c00e88e1187d006600c800f003e0012011c0150025007e004859f15aa00ca00cc009176a00d433b858300320f6461082c123c6004c0fe800f0742005410d8ad519420bb42fe830f099600fc6aa401b8b061834346801b09b616d42318026803711842368f26802f002400b91c900410066003800e80171a3430685d50b060c5c1938247001616da000ccd5000600a4000400d8c1a3252000c0010032006c0128a0d001a26144e8808d1a2a0e04390825b13f5006e00684c900790006000800d0046218c438801f0035008e006802306de0dd449d402380460234048802b03461cd43e386d711f20cfc001892480570034046809111ca260433d91790dad008e006808d0122022c01189810dae1f6c1c781a5024a20dc488817f1275008e00681a300761cd2000c001005600040118905000e22a2011c00d00020cfc4ca4001801a0724000401f8706023404886d7032e3b22000c0030002007c0488395004600b4459890b06e60e0c7bb8091011e255c32d8960805b007c0008023072a02441c08f77011a023c1b283ad06d20b02011c08d012222e449d898512220db498a878506be1b5c4c04001804600b4000808b011e000c1ca81ab203500b60178003005900be1c19344805b24441c0890a8047007c9164001803e48b45be801f01a219f404481b301ee06c42738001088602ec0748022803f00b400f808b0122023c80f81830da9007e017802d00860104045808f1d8602241cb901b006e2e7400f4037811e022c5be811b1ffa408c2118039182613bc01b4041872e00b40178040808750341cb8183005e00b4046808b146100be0168861235219f4048808b1d9a1b5408f81210ce6159c0458091011e407c24284810ee200bc4df40418116023c81390230d96406a01bc97d07022532017c59b006e4062016c02f005a03442b7803d00761efc020898112a227941b4867923c5010604680910dae15443ed835f075a2134020893b12ee014c2fa84b511ca1b144884041811a024436b87db075a023c1b28940807b0234048808f130a283468a802513ce0d92017c0b504ee030406580cd019e0234048808f008200f44c289d9141a34541b2802f0f0a192432b403d811a0244045808f00761ebc308803d12e501060208a26807b251401e89d480830234048808f1326259450c803d8fa20d9201dc08d011e3e4c01d898106ca254201dc7c7011a024436b40398236108c34d81210a1900de00180e6805b06b40d7867d005a1b0c14c818d000100b6045808f01a200b40c18ec2805b493c06840238046051a006c00d00332744008c52d003100364d8802d12ce024404689b1005a287400889f30b5e1f6c1d68053001900464d8802d0022241450e808d01221b5c3ed83ad00a6259a016c9ab23a20064295802d02ae1f842878708805b023404885af22ba2782015c0031269003600689048037000c42f401386ee004a00cc6b7000a178c00740158baa0082009c5830055003e00a800f174a004a007c019168a003c5818b2106d600b400e867b167e010453340198392004a007c005003600340098b21003222ac01b8395001d00660068b3306d200d400d8b3d003207e401c8b3e806f15bc050400f801e08ca00dc0150036004a00cc013002a005c0108019003706245ce4019967a2d2c00a80170042003459984f90036048c54a91c91691005e31380048027004c0018b16802700dc00c8b45002e2ccc0098015008a08d419f850f13c62c0a01bc01d005b474400a4019802e2ccc00a8455162e006419f8b0280330054296801313c5005e00a80170a5a005c00a80190a4a007200ccb45149200345818019167e04b400b850f008a1d4a00cc0170a56005200bc1d3002a287c5a486b7000a00d42c185d323a200748f08b170d2200345818a4906f219ec02292e701e20df437a86fc802700140098003006d004e0018015167e096c00e80130bba2d2400c8227006a2924581837903f22c5c1768017061e04940b1802c802f160c3b485fd096e2d0a009c01904260054581818b002e1a740094037962e00645818a4903f20de409682ed061e0e8400a91c923a22d2400e84b30c8a00d200cc003162e00340028a4916660dd40fc8035003619dc3488037003217fc59e803991322d2a01bc00d166600545248375167e096c00e8a21168500660068b330cee0dd42ce86e91076181c3c783bb00320e9c3204019802a174c2ee87b6802b00640068015160500d601b8035188100de0038b46806b000c65e8005067e0d046ae8df100762d1a017c36905820eb416688a306ca156432a81e1183a1472016d1f30a56015c3318198804f1e4c318401980322d3a012cb55006a00dc6b888a7004a2f5401880271c250096001802506da34a2012ccd1005e316c01c867b007a385c012802d1c2500d670c800319a20d0401a403d806e35c45aa800718b6000c66880390077229c01940398682386201bc00319a20cfc01acc5b005f001c5aa40279c2a385c017802717a900be33b8b55000e316c1bb802d83fa3d02013ce1516aa183433b868d000e185462d837d0b3a0dac694402596aa229c70a401f820e) (q (ReplayFast.packedGroup 2 0x3c54c91d106a234640c7801c8003001400480350cee1a34000800f000e00c436d8ad50c0e0e4c509859c8003003c01a80131176003400c839d000e0f6433b80090dd20a3c4078847067e2e6c56a8021002a006c3068633117e0aec161800b070a47f40004013806a003400c80090ebe004c01188470ba6) (ReplayFast.packedGroup 0 0x480110006005c01a86770002378c65f8009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41627 : (runProg 6 (evenMask 217) (s41627,get4 s41627 0) p41627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h54 h63 h64 h76 h79 h80 h87 h93 h94 h100 h109 h114 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41627 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,Z6920,(R u1 Z4 1)⟩,⟨(R Z885 u20 20),(R Z4600 u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1813 u100 100),(R (R Z5315 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 Z2813 126),(R Z5732 u114 114),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4116,Z7281,(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1082,(R (R Z4954 u36 36) u100 100),Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z5405 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z5874,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4296,Z7659,(R u71 Z367 71)⟩,⟨Z1288,(R Z5075 u20 20),Z1288,Z1288⟩,⟨Z2233,(R (R Z5513 u93 93) u109 109),Z2233,Z2233⟩,⟨Z3372,Z6220,Z3372,Z3372⟩⟩,⟨⟨Z605,(R Z4439 u109 109),Z605,Z605⟩,⟨(R u63 Z1557 63),(R (R Z5187 u20 20) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2507,Z5622,Z2507,Z2507⟩,⟨Z3591,Z6596,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3841,Z6978,(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R Z4651 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R Z5340 u36 36) u100 100),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z5781,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z268,(R (R Z4168 u20 20) u114 114),Z7341,Z268⟩,⟨(R Z1127 u94 94),(R Z4976 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2071,(R (R Z5431 u36 36) u100 100),Z2071,Z2071⟩,⟨(R u121 Z3059 121),Z5968,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4332,Z7775,(R u65 Z431 65)⟩,⟨(R u28 Z1346 28),(R (R (R (R Z5103 u20 20) u36 36) u93 93) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2274,(R (R Z5534 u93 93) u109 109),Z2274,Z2274⟩,⟨Z3424,Z6284,Z3424,Z3424⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z4474 u36 36) u100 100),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1608,(R Z5222 u93 93),Z1608,Z1608⟩,⟨Z2616,(R Z5648 u117 117),Z2616,Z2616⟩,⟨Z3649,Z6680,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,Z7059,(R u1 Z38 1)⟩,⟨Z1002,(R Z4904 u20 20),Z1002,Z1002⟩,⟨Z1959,(R (R (R Z5357 u36 36) u100 100) u114 114),Z1959,Z1959⟩,⟨(R Z2926 u128 128),Z5809,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4208 u36 36) u100 100),Z7395,(R u7 Z302 7)⟩,⟨Z1198,(R (R Z5000 u36 36) u100 100),Z1198,Z1198⟩,⟨(R u121 Z2117 121),(R (R (R Z5450 u36 36) u100 100) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),Z6052,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z480 76),(R (R (R Z4375 u36 36) u93 93) u100 100),Z7827,(R u76 Z480 76)⟩,⟨(R u28 Z1398 28),(R (R (R Z5129 u20 20) u36 36) u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2388 126),(R Z5570 u93 93),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3488,Z6428,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4496 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z5243 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,(R (R (R Z5668 u36 36) u100 100) u117 117),Z2655,Z2655⟩,⟨Z3708,Z6770,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4064,Z7215,(R u65 Z70 65)⟩,⟨Z1038,(R Z4933 u117 117),Z1038,Z1038⟩,⟨(R u7 Z1984 7),Z5379,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),(R Z5835 u109 109),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4256,Z7576,(R u71 Z326 71)⟩,⟨Z1228,(R Z5044 u114 114),Z1228,Z1228⟩,⟨Z2188,(R (R Z5482 u109 109) u114 114),Z2188,Z2188⟩,⟨Z3323,Z6133,Z3323,Z3323⟩⟩,⟨⟨Z535,(R (R Z4407 u93 93) u117 117),Z535,Z535⟩,⟨(R Z1469 u61 61),(R Z5158 u20 20),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2432,(R (R (R Z5594 u36 36) u100 100) u117 117),Z2432,Z2432⟩,⟨Z3546,Z6492,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z828 1),Z4555,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5278,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2701,(R (R (R Z5687 u36 36) u100 100) u114 114),Z2701,Z2701⟩,⟨Z3759,Z6849,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3821,Z6929,(R u1 Z10 1)⟩,⟨Z901,Z4610,Z901,Z901⟩,⟨Z1871,(R Z5323 u117 117),Z1871,Z1871⟩,⟨Z2826,Z5754,Z2826,Z2826⟩⟩,⟨⟨Z194,(R Z4128 u20 20),Z7290,Z194⟩,⟨(R Z1101 u54 54),(R Z4960 u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2030,(R Z5413 u117 117),Z2030,Z2030⟩,⟨(R u57 Z3021 57),Z5902,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,(R Z4313 u93 93),Z7682,Z387⟩,⟨(R u28 Z1300 28),(R Z5081 u20 20),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2239,(R Z5518 u93 93),Z2239,Z2239⟩,⟨Z3380,Z6240,Z3380,Z3380⟩⟩,⟨⟨Z615,(R Z4447 u114 114),Z615,Z615⟩,⟨Z1565,Z5195,Z1565,Z1565⟩,⟨(R u57 Z2521 57),(R Z5629 u109 109),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3608,Z6620,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3860,Z6987,(R u65 Z26 65)⟩,⟨Z943,Z4666,Z943,Z943⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5344 u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2884,(R Z5791 u109 109),Z2884,Z2884⟩⟩,⟨⟨Z287,(R Z4183 u20 20),Z7364,Z287⟩,⟨(R u7 Z1137 7),Z4982,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2078 u100 100),Z5436,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u28 Z3081 28),Z5988,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z450,Z4344,Z7790,Z450⟩,⟨Z1358,(R (R Z5108 u20 20) u93 93),Z1358,Z1358⟩,⟨(R u76 Z2281 76),(R Z5544 u93 93),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3430,Z6356,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4480 u36 36) u100 100),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1640 80),(R Z5226 u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2625,(R (R (R Z5655 u36 36) u100 100) u109 109),Z2625,Z2625⟩,⟨Z3666,Z6694,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,Z7116,(R u1 Z42 1)⟩,⟨Z1009,(R (R (R Z4909 u20 20) u36 36) u100 100),Z1009,Z1009⟩,⟨Z1963,(R (R Z5361 u36 36) u100 100),Z1963,Z1963⟩,⟨(R u57 Z2936 57),(R (R Z5817 u109 109) u114 114),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4220,Z7520,(R u7 Z306 7)⟩,⟨(R Z1205 u20 20),Z5016,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2136,(R Z5456 u109 109),Z2136,Z2136⟩,⟨(R u63 Z3230 63),Z6068,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z484,(R Z4382 u93 93),Z7844,Z484⟩,⟨(R u28 (R Z1416 u20 20) 28),(R (R (R Z5133 u20 20) u36 36) u100 100),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨(R u126 Z2394 126),(R Z5578 u93 93),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,Z6444,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z4502 u36 36) u100 100),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u65 Z1701 65),(R (R Z5249 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2661,(R (R Z5673 u36 36) u100 100),Z2661,Z2661⟩,⟨Z3718,Z6804,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4076 u36 36) u100 100),Z7221,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,Z4939,Z1047,Z1047⟩,⟨(R u7 Z1992 7),Z5385,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),Z5844,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4265 u36 36) u100 100),Z7601,(R u7 Z335 7)⟩,⟨(R Z1233 u87 87),(R Z5052 u117 117),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2198,(R Z5486 u109 109),Z2198,Z2198⟩,⟨Z3331,Z6152,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z576 76),(R Z4416 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 Z1504 62),(R Z5163 u20 20),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5603,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3563,Z6516,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z845 65),Z4562,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5287 u109 109),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2716 u100 100) u114 114),(R (R Z5691 u36 36) u100 100),(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3775,Z6863,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3828,Z6954,(R u1 Z14 1)⟩,⟨Z911,(R Z4630 u109 109),Z911,Z911⟩,⟨Z1879,(R Z5330 u93 93),Z1879,Z1879⟩,⟨(R u63 Z2834 63),(R Z5766 u109 109),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4141 u20 20) u36 36) u100 100),Z7320,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R (R Z4967 u36 36) u93 93) u100 100),Z1108,Z1108⟩,⟨(R Z2052 u36 36),(R Z5420 u93 93),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z5926,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z404 1),Z4319,Z7701,(R u1 Z404 1)⟩,⟨Z1322,(R Z5086 u20 20),Z1322,Z1322⟩,⟨Z2243,(R (R (R Z5523 u36 36) u93 93) u100 100),Z2243,Z2243⟩,⟨Z3386,Z6252,Z3386,Z3386⟩⟩,⟨⟨Z623,(R Z4456 u117 117),Z623,Z623⟩,⟨Z1574,Z5203,Z1574,Z1574⟩,⟨Z2563,Z5635,Z2563,Z2563⟩,⟨Z3620,Z6644,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,Z7006,(R u65 Z30 65)⟩,⟨(R Z964 u87 87),(R Z4683 u114 114),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1928,(R Z5348 u117 117),Z1928,Z1928⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z5796 u114 114),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z291,(R Z4197 u93 93),Z7369,Z291⟩,⟨(R u7 Z1145 7),(R (R Z4992 u36 36) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z5441,Z2083,Z2083⟩,⟨(R (R Z3119 u92 92) u128 128),Z6012,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4356 u117 117),Z7796,(R Z461 u12 12)⟩,⟨Z1384,(R (R Z5112 u20 20) u93 93),Z1384,Z1384⟩,⟨Z2306,(R (R Z5551 u93 93) u109 109),Z2306,Z2306⟩,⟨Z3446,Z6380,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4487 u36 36) u100 100),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1666 1),(R (R Z5231 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2631,(R (R (R Z5659 u36 36) u100 100) u117 117),Z2631,Z2631⟩,⟨Z3675,Z6709,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3922,Z7143,(R u65 Z62 65)⟩,⟨(R Z1018 u92 92),(R (R Z4915 u20 20) u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1971,(R Z5367 u114 114),Z1971,Z1971⟩,⟨(R u57 Z2945 57),(R Z5821 u109 109),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4228,Z7538,(R u7 Z310 7)⟩,⟨Z1219,(R Z5023 u114 114),Z1219,Z1219⟩,⟨(R Z2159 u46 46),Z5466,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6088,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4391 u93 93) u109 109),Z7850,Z493⟩,⟨Z1448,(R Z5146 u20 20),Z1448,Z1448⟩,⟨(R u63 Z2404 63),(R Z5584 u93 93),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3519,Z6460,Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z4507 u36 36) u100 100),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1717,(R (R Z5255 u36 36) u100 100),Z1717,Z1717⟩,⟨Z2665,(R (R Z5677 u36 36) u100 100),Z2665,Z2665⟩,⟨Z3733,Z6812,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4091 u109 109),Z7229,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z4943,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1997 7),(R (R Z5393 u109 109) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z5850,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4274,Z7612,(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5061 u20 20) u36 36) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,(R Z5499 u117 117),Z2210,Z2210⟩,⟨Z3339,Z6180,Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4425,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u62 Z1513 62),(R (R Z5172 u20 20) u114 114),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5610,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3577,Z6532,Z3577,Z3577⟩⟩,⟨⟨(R u65 Z853 65),Z4582,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1788 u36 36),(R (R Z5299 u114 114) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2732,(R (R (R Z5696 u36 36) u100 100) u114 114),Z2732,Z2732⟩,⟨Z3782,Z6878,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,Z6965,(R u1 Z18 1)⟩,⟨(R Z915 u114 114),(R Z4639 u109 109),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1894,(R (R Z5334 u93 93) u114 114),Z1894,Z1894⟩,⟨Z2848,Z5772,Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4152 u20 20),Z7330,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,(R Z4972 u93 93),Z1121,Z1121⟩,⟨(R Z2056 u36 36),(R Z5426 u93 93),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 Z3046 121),Z5950,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4323 u36 36) u100 100),Z7728,(R u65 Z422 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5091 u20 20),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R (R Z5527 u36 36) u93 93) u100 100),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3413,Z6268,Z3413,Z3413⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4470 u36 36) u100 100),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5209,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2584,(R Z5643 u117 117),Z2584,Z2584⟩,⟨Z3642,Z6660,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,Z7031,(R u65 Z34 65)⟩,⟨(R Z969 u87 87),(R Z4709 u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5353 u36 36) u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2911,Z5800,Z2911,Z2911⟩⟩,⟨⟨Z295,Z4203,Z7387,Z295⟩,⟨Z1182,(R (R (R Z4996 u36 36) u100 100) u114 114),Z1182,Z1182⟩,⟨(R u57 Z2097 57),(R (R (R Z5446 u36 36) u100 100) u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 Z3190 62),Z6028,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z472,(R Z4369 u93 93),Z7813,Z472⟩,⟨(R Z1391 u92 92),(R Z5120 u20 20),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5561 u93 93) u109 109),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3454,Z6404,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4491 u36 36) u100 100) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1677 1),(R Z5239 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2637,(R (R (R Z5664 u36 36) u100 100) u109 109),Z2637,Z2637⟩,⟨Z3691,Z6751,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4056,Z7175,(R u65 Z66 65)⟩,⟨Z1023,Z4921,Z1023,Z1023⟩,⟨Z1975,Z5373,Z1975,Z1975⟩,⟨(R u121 Z2949 121),(R Z5829 u109 109),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4236,Z7564,(R u7 Z316 7)⟩,⟨Z1224,(R (R Z5032 u109 109) u117 117),Z1224,Z1224⟩,⟨Z2183,Z5474,Z2183,Z2183⟩,⟨Z3319,Z6108,Z3319,Z3319⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4400 u93 93) u114 114),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1458,(R (R Z5153 u20 20) u117 117),Z1458,Z1458⟩,⟨(R u63 Z2415 63),(R (R (R Z5590 u36 36) u100 100) u109 109),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3527,Z6480,Z3527,Z3527⟩⟩,⟨⟨Z811,Z4527,Z811,Z811⟩,⟨(R Z1734 u36 36),Z5272,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2671,(R (R (R Z5682 u36 36) u100 100) u109 109),Z2671,Z2671⟩,⟨Z3739,Z6820,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4100 u114 114),Z7262,(R (R Z162 u12 12) u20 20)⟩,⟨Z1077,Z4947,Z1077,Z1077⟩,⟨(R u71 Z2013 71),(R Z5399 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z5863 u117 117),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4283 u109 109),Z7628,(R u71 Z363 71)⟩,⟨(R u121 Z1270 121),(R Z5066 u20 20),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,(R (R (R Z5509 u36 36) u93 93) u100 100),Z2220,Z2220⟩,⟨Z3353,Z6200,Z3353,Z3353⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4432,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u62 Z1519 62),(R Z5176 u20 20),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2485,Z5618,Z2485,Z2485⟩,⟨Z3583,Z6580,Z3583,Z3583⟩⟩,⟨⟨Z864,Z4594,Z864,Z864⟩,⟨Z1802,Z5305,Z1802,Z1802⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R (R Z5702 u36 36) u100 100) u117 117),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3787,Z6901,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,Z6923,(R u1 Z5 1)⟩,⟨Z891,Z4602,Z891,Z891⟩,⟨(R Z1814 u100 100),Z5318,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2818 126),Z5736,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z181 76),(R Z4121 u20 20),Z7285,(R u76 Z181 76)⟩,⟨Z1087,Z4956,Z1087,Z1087⟩,⟨(R u71 Z2022 71),(R Z5406 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3018,Z5878,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4304,Z7672,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u28 Z1290 28),(R (R (R Z5076 u20 20) u36 36) u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2236,(R Z5514 u93 93),Z2236,Z2236⟩,⟨Z3373,Z6224,Z3373,Z3373⟩⟩,⟨⟨Z606,(R Z4440 u109 109),Z606,Z606⟩,⟨(R u63 Z1560 63),(R (R Z5188 u20 20) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2509 57),Z5623,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,Z6600,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3854,Z6979,(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R Z4652 u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1919 u109 109),Z5341,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z5784 u117 117),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z269,(R (R Z4174 u20 20) u117 117),Z7342,Z269⟩,⟨(R Z1128 u94 94),(R (R Z4979 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2072,Z5432,Z2072,Z2072⟩,⟨(R u121 Z3060 121),Z5976,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z436,Z4334,Z7779,Z436⟩,⟨(R u28 Z1347 28),(R (R Z5104 u20 20) u93 93),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u76 Z2275 76),(R Z5537 u93 93),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3425,Z6288,Z3425,Z3425⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R Z4475 u36 36) u100 100),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u28 Z1611 28),(R (R (R Z5223 u36 36) u93 93) u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2619,Z5650,Z2619,Z2619⟩,⟨Z3651,Z6684,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,Z7064,(R u1 Z39 1)⟩,⟨Z1003,(R Z4905 u20 20),Z1003,Z1003⟩,⟨Z1960,(R (R Z5358 u36 36) u100 100),Z1960,Z1960⟩,⟨(R Z2928 u128 128),(R Z5811 u117 117),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z303 7),Z4214,Z7499,(R u7 Z303 7)⟩,⟨Z1202,Z5012,Z1202,Z1202⟩,⟨(R u121 Z2119 121),(R (R Z5451 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6056,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z4376 u36 36) u93 93) u100 100),Z7831,(R u76 Z481 76)⟩,⟨(R u28 Z1401 28),(R (R (R (R Z5130 u20 20) u36 36) u100 100) u109 109),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u126 Z2390 126),(R (R (R Z5573 u93 93) u114 114) u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3489,Z6432,Z3489,Z3489⟩⟩,⟨⟨(R Z728 u16 16),(R (R (R Z4498 u36 36) u100 100) u117 117),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R u65 Z1695 65),Z5245,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,(R (R Z5669 u36 36) u100 100),Z2658,Z2658⟩,⟨Z3710,Z6772,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4071,Z7218,(R u65 Z71 65)⟩,⟨Z1041,Z4935,Z1041,Z1041⟩,⟨(R u7 Z1986 7),(R Z5382 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),(R Z5838 u114 114),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4260 u93 93),Z7577,(R u71 Z329 71)⟩,⟨(R Z1229 u87 87),(R Z5045 u114 114),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2189,(R Z5483 u109 109),Z2189,Z2189⟩,⟨Z3324,Z6136,Z3324,Z3324⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4408 u93 93) u117 117),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1470 u61 61),(R (R Z5159 u20 20) u114 114),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z5595 u36 36) u100 100),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3547,Z6500,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z830 1),Z4556,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1760 u100 100),(R Z5281 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2710,(R (R Z5688 u36 36) u100 100),Z2710,Z2710⟩,⟨Z3760,Z6850,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3823,Z6931,(R u1 Z11 1)⟩,⟨Z902,Z4614,Z902,Z902⟩,⟨Z1873,(R Z5327 u93 93),Z1873,Z1873⟩,⟨(R u63 Z2827 63),Z5758,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4134 u20 20) u93 93),Z7291,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u54 54),Z4961,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2038,Z5415,Z2038,Z2038⟩,⟨(R u57 Z3022 57),Z5906,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4315 u93 93),Z7683,(R u1 Z389 1)⟩,⟨(R u28 Z1302 28),(R (R Z5082 u20 20) u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2240,(R Z5519 u93 93),Z2240,Z2240⟩,⟨Z3382,Z6244,Z3382,Z3382⟩⟩,⟨⟨Z618,(R Z4448 u114 114),Z618,Z618⟩,⟨(R u63 Z1566 63),(R (R Z5196 u36 36) u100 100),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2522 57),(R Z5630 u109 109),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3610,Z6628,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,Z6990,(R u65 Z27 65)⟩,⟨Z945,Z4667,Z945,Z945⟩,⟨(R (R Z1923 u109 109) u117 117),Z5345,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2885,(R (R Z5792 u109 109) u117 117),Z2885,Z2885⟩⟩,⟨⟨Z288,(R Z4184 u20 20),Z7366,Z288⟩,⟨(R u7 Z1139 7),Z4986,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2079 u100 100),(R Z5437 u114 114),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u28 Z3091 28),Z5996,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z458,(R Z4346 u114 114),Z7791,Z458⟩,⟨Z1367,(R (R (R Z5109 u20 20) u93 93) u114 114),Z1367,Z1367⟩,⟨(R u76 Z2284 76),(R (R Z5545 u93 93) u114 114),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3441,Z6360,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z4483 u36 36) u100 100) u109 109),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5227 u93 93) u109 109),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2626,(R (R Z5656 u36 36) u100 100),Z2626,Z2626⟩,⟨Z3668,Z6696,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,Z7139,(R u1 Z43 1)⟩,⟨Z1012,(R Z4910 u20 20),Z1012,Z1012⟩,⟨Z1965,Z5363,Z1965,Z1965⟩,⟨(R u57 Z2939 57),(R Z5818 u109 109),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4221 u109 109),Z7532,(R u7 Z307 7)⟩,⟨Z1206,Z5018,Z1206,Z1206⟩,⟨Z2145,Z5459,Z2145,Z2145⟩,⟨(R u63 Z3231 63),Z6076,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z485,(R Z4386 u93 93),Z7845,Z485⟩,⟨(R u28 (R (R Z1418 u12 12) u20 20) 28),(R (R (R (R Z5134 u20 20) u36 36) u100 100) u117 117),(R u28 (R (R Z1418 u12 12) u20 20) 28),(R u28 (R (R Z1418 u12 12) u20 20) 28)⟩,⟨(R Z2396 u109 109),(R Z5579 u93 93),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3503,Z6448,Z3503,Z3503⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4503 u36 36) u100 100),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1704 65),(R (R Z5251 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2662,(R (R (R Z5674 u36 36) u100 100) u114 114),Z2662,Z2662⟩,⟨Z3719,Z6806,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4082,Z7223,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R (R Z4940 u36 36) u100 100),Z1049,Z1049⟩,⟨(R u7 Z1993 7),Z5387,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),Z5845,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4266 u36 36) u100 100),Z7602,(R u7 Z337 7)⟩,⟨Z1235,(R Z5057 u20 20),Z1235,Z1235⟩,⟨Z2200,(R Z5490 u117 117),Z2200,Z2200⟩,⟨Z3333,Z6160,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z4422 u36 36) u100 100),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u62 Z1507 62),(R (R Z5167 u20 20) u109 109),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z5605,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3566,Z6520,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z847 65),Z4563,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R (R Z5288 u109 109) u117 117),Z1765,Z1765⟩,⟨(R Z2717 u100 100),(R (R (R Z5693 u36 36) u100 100) u114 114),(R Z2717 u100 100),(R Z2717 u100 100)⟩,⟨Z3776,Z6866,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3829,Z6957,(R u1 Z15 1)⟩,⟨(R Z912 u114 114),(R Z4632 u109 109),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1885,(R Z5331 u93 93),Z1885,Z1885⟩,⟨(R u63 Z2836 63),(R Z5768 u114 114),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4142 u20 20) u36 36) u100 100),Z7323,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R Z4968 u93 93),Z1114,Z1114⟩,⟨(R Z2053 u36 36),(R Z5422 u93 93),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3032 57),Z5930,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4320,Z7723,(R u1 Z405 1)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5088 u20 20) u93 93),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2245,(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109),Z2245,Z2245⟩,⟨Z3388,Z6257,Z3388,Z3388⟩⟩,⟨⟨Z624,Z4459,Z624,Z624⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R Z5204 u117 117),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨Z2576,Z5636,Z2576,Z2576⟩,⟨Z3632,Z6648,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,Z7016,(R u65 Z31 65)⟩,⟨(R Z966 u87 87),(R Z4688 u114 114),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1931,Z5349,Z1931,Z1931⟩,⟨(R (R Z2900 u54 54) u64 64),Z5797,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z292,(R Z4199 u93 93),Z7379,Z292⟩,⟨(R u7 Z1146 7),(R (R Z4993 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),(R (R Z5443 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6020,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R Z462 u12 12),Z4360,Z7808,(R Z462 u12 12)⟩,⟨(R Z1388 u92 92),(R (R (R Z5115 u20 20) u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2310,(R Z5556 u93 93),Z2310,Z2310⟩,⟨Z3449,Z6384,Z3449,Z3449⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4488 u36 36) u100 100),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u1 Z1668 1),(R Z5233 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2632,(R (R Z5660 u36 36) u100 100),Z2632,Z2632⟩,⟨Z3677,Z6712,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4050 u20 20),Z7167,(R u65 Z63 65)⟩,⟨(R Z1020 u92 92),(R Z4916 u20 20),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1972,Z5368,Z1972,Z1972⟩,⟨(R u57 Z2946 57),(R (R (R Z5824 u109 109) u114 114) u117 117),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4230 u114 114),Z7561,(R u7 Z311 7)⟩,⟨Z1221,Z5024,Z1221,Z1221⟩,⟨(R Z2161 u46 46),(R Z5467 u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6092,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4392 u93 93) u109 109),Z7851,(R Z514 u12 12)⟩,⟨Z1449,(R Z5148 u20 20),Z1449,Z1449⟩,⟨(R u63 Z2407 63),(R (R Z5587 u36 36) u100 100),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3521,Z6468,Z3521,Z3521⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z4508 u36 36) u100 100),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1720,(R (R Z5256 u36 36) u100 100),Z1720,Z1720⟩,⟨Z2666,(R (R Z5678 u36 36) u100 100),Z2666,Z2666⟩,⟨Z3735,Z6813,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4092 u109 109),Z7235,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4944 u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2007 71),(R Z5395 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2964 121),(R Z5855 u114 114),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4276,Z7621,(R u7 Z344 7)⟩,⟨(R u57 Z1253 57),(R Z5063 u20 20),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2212,Z5501,Z2212,Z2212⟩,⟨Z3341,Z6184,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4427,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u62 Z1515 62),(R Z5173 u20 20),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5611 u114 114),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3579,Z6572,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z854 65),Z4583,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1789 u36 36),(R Z5301 u114 114),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2735,(R (R (R Z5698 u36 36) u100 100) u117 117),Z2735,Z2735⟩,⟨Z3783,Z6879,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3835,Z6973,(R u65 Z19 65)⟩,⟨(R Z916 u114 114),(R Z4640 u109 109),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1895,(R Z5335 u93 93),Z1895,Z1895⟩,⟨Z2857,(R (R Z5775 u114 114) u117 117),Z2857,Z2857⟩⟩,⟨⟨Z247,(R Z4156 u20 20),Z7334,Z247⟩,⟨(R Z1123 u94 94),(R (R Z4973 u93 93) u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2059,(R (R Z5427 u93 93) u117 117),Z2059,Z2059⟩,⟨(R u121 Z3047 121),Z5956,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4324 u36 36) u100 100),Z7729,(R u65 Z424 65)⟩,⟨Z1341,(R Z5093 u20 20),Z1341,Z1341⟩,⟨Z2269,(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),Z2269,Z2269⟩,⟨Z3415,Z6272,Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R Z4471 u36 36) u100 100),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R Z5210 u36 36) u100 100),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R Z2585 u54 54),Z5644,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3644,Z6664,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z3876,Z7032,Z35⟩,⟨Z997,(R Z4712 u117 117),Z997,Z997⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5354 u36 36) u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2914,(R Z5804 u114 114),Z2914,Z2914⟩⟩,⟨⟨Z296,(R (R Z4205 u36 36) u100 100),Z7392,Z296⟩,⟨Z1191,(R (R Z4997 u36 36) u100 100),Z1191,Z1191⟩,⟨(R u57 Z2099 57),(R (R Z5447 u36 36) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6036,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z476,(R Z4371 u93 93),Z7814,Z476⟩,⟨(R Z1392 u92 92),(R (R Z5123 u20 20) u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3456,Z6408,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4492 u36 36) u100 100) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1678 1),Z5240,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2645,(R (R Z5665 u36 36) u100 100),Z2645,Z2645⟩,⟨Z3694,Z6758,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4060,Z7179,(R u65 Z67 65)⟩,⟨Z1025,(R Z4923 u93 93),Z1025,Z1025⟩,⟨Z1976,Z5375,Z1976,Z1976⟩,⟨(R u121 Z2950 121),(R Z5830 u109 109),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4240 u117 117),Z7569,(R u7 Z317 7)⟩,⟨Z1225,(R Z5036 u114 114),Z1225,Z1225⟩,⟨Z2185,(R Z5477 u117 117),Z2185,Z2185⟩,⟨Z3320,Z6120,Z3320,Z3320⟩⟩,⟨⟨Z519,(R Z4404 u93 93),Z519,Z519⟩,⟨Z1459,(R Z5154 u20 20),Z1459,Z1459⟩,⟨(R u63 Z2417 63),(R (R Z5591 u36 36) u100 100),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3531,Z6484,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z814 1),(R Z4531 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1735 u36 36),Z5274,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2677,(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),Z2677,Z2677⟩,⟨Z3741,Z6822,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4108 u117 117),Z7264,(R (R Z163 u12 12) u36 36)⟩,⟨Z1078,(R Z4948 u117 117),Z1078,Z1078⟩,⟨(R u71 Z2016 71),Z5400,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z5864 u117 117),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4284 u109 109),Z7641,(R u71 Z364 71)⟩,⟨(R u121 Z1271 121),(R (R Z5069 u20 20) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,(R Z5510 u93 93),Z2223,Z2223⟩,⟨Z3355,Z6208,Z3355,Z3355⟩⟩,⟨⟨Z599,Z4434,Z599,Z599⟩,⟨(R u62 Z1520 62),(R (R Z5181 u20 20) u114 114),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u80 Z2489 80),(R Z5619 u114 114),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3585,Z6584,Z3585,Z3585⟩⟩,⟨⟨Z873,Z4595,Z873,Z873⟩,⟨Z1803,(R Z5307 u117 117),Z1803,Z1803⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R (R Z5703 u36 36) u100 100) u117 117),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3789,Z6904,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3808,Z6926,(R u1 Z6 1)⟩,⟨Z892,Z4603,Z892,Z892⟩,⟨(R Z1815 u100 100),(R Z5319 u109 109),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2821 u114 114) u117 117),(R Z5741 u114 114),(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩⟩,⟨⟨(R u76 Z184 76),(R Z4123 u20 20),Z7287,(R u76 Z184 76)⟩,⟨Z1088,Z4957,Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R Z5408 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z5890,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4307,Z7674,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u28 Z1291 28),(R Z5077 u20 20),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2237,(R (R Z5515 u93 93) u114 114),Z2237,Z2237⟩,⟨Z3375,Z6228,Z3375,Z3375⟩⟩,⟨⟨Z609,Z4443,Z609,Z609⟩,⟨(R u63 Z1563 63),Z5193,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2512 57),(R Z5627 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3595,Z6604,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3858,Z6980,(R u65 Z24 65)⟩,⟨(R Z941 u20 20),(R Z4660 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1920 u117 117),Z5342,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z5786,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z270,(R (R Z4176 u20 20) u117 117),Z7362,Z270⟩,⟨(R u7 Z1132 7),Z4980,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2076,Z5434,Z2076,Z2076⟩,⟨Z3071,Z5980,Z3071,Z3071⟩⟩,⟨⟨Z440,(R Z4339 u109 109),Z7783,Z440⟩,⟨(R u28 Z1349 28),(R (R Z5105 u20 20) u93 93),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u76 Z2278 76),(R (R Z5538 u93 93) u117 117),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3427,Z6292,Z3427,Z3427⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4476 u36 36) u100 100),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 Z1617 28),(R Z5224 u93 93),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2620,(R (R Z5653 u36 36) u100 100),Z2620,Z2620⟩,⟨Z3663,Z6688,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,Z7067,(R u1 Z40 1)⟩,⟨Z1006,(R (R Z4907 u20 20) u93 93),Z1006,Z1006⟩,⟨Z1961,(R (R (R Z5359 u36 36) u100 100) u117 117),Z1961,Z1961⟩,⟨(R Z2929 u128 128),(R Z5812 u117 117),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z4216,Z7506,(R u7 Z304 7)⟩,⟨(R Z1203 u20 20),Z5014,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2123 121),(R (R Z5452 u36 36) u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 Z3228 63),Z6060,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4379 u93 93),Z7832,(R u76 Z482 76)⟩,⟨(R u28 Z1407 28),(R (R (R Z5131 u20 20) u36 36) u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2391 126),(R (R Z5575 u93 93) u114 114),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3498,Z6436,Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R (R Z4499 u36 36) u100 100) u117 117),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u65 Z1698 65),(R (R Z5247 u36 36) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,(R (R Z5670 u36 36) u100 100),Z2659,Z2659⟩,⟨Z3713,Z6775,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z87,Z4072,Z7219,Z87⟩,⟨Z1044,Z4937,Z1044,Z1044⟩,⟨(R u7 Z1987 7),Z5383,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R Z5840 u114 114),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z4263,Z7598,(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R Z1231 u87 87),(R Z5047 u117 117),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2194,(R (R Z5484 u109 109) u117 117),Z2194,Z2194⟩,⟨Z3326,Z6144,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4411 u93 93),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R Z1471 u61 61),(R (R Z5161 u20 20) u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R Z5596 u36 36) u100 100),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3550,Z6508,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),(R Z4559 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5283,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2713 u100 100) u114 114),(R (R (R Z5689 u36 36) u100 100) u117 117),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3762,Z6852,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,Z6947,(R u1 Z12 1)⟩,⟨Z904,(R Z4623 u109 109),Z904,Z904⟩,⟨Z1874,(R (R (R Z5328 u36 36) u93 93) u100 100),Z1874,Z1874⟩,⟨(R u63 Z2830 63),Z5759,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4136 u20 20) u93 93),Z7292,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z4964,Z1103,Z1103⟩,⟨Z2044,(R Z5418 u93 93),Z2044,Z2044⟩,⟨(R u63 (R u57 Z3029 57) 63),Z5910,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4316 u93 93),Z7686,(R u1 Z392 1)⟩,⟨Z1305,(R (R Z5084 u20 20) u117 117),Z1305,Z1305⟩,⟨Z2241,(R (R (R Z5521 u36 36) u93 93) u100 100),Z2241,Z2241⟩,⟨Z3384,Z6245,Z3384,Z3384⟩⟩,⟨⟨Z620,Z4452,Z620,Z620⟩,⟨(R u63 Z1568 63),(R Z5200 u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u121 Z2547 121),(R Z5632 u114 114),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,Z6632,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,Z7003,(R u65 Z28 65)⟩,⟨Z952,(R (R Z4679 u114 114) u117 117),Z952,Z952⟩,⟨Z1924,(R Z5346 u114 114),Z1924,Z1924⟩,⟨Z2888,(R Z5793 u109 109),Z2888,Z2888⟩⟩,⟨⟨Z289,Z4192,Z7367,Z289⟩,⟨(R u7 Z1141 7),Z4988,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2081 u100 100),(R Z5439 u117 117),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z3092 u64 64),Z6004,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z459,(R Z4348 u114 114),Z7792,Z459⟩,⟨Z1378,(R (R Z5110 u20 20) u93 93),Z1378,Z1378⟩,⟨(R u76 Z2287 76),(R Z5546 u93 93),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3443,Z6368,Z3443,Z3443⟩⟩,⟨⟨Z683,(R (R (R Z4484 u36 36) u100 100) u109 109),Z683,Z683⟩,⟨Z1659,(R Z5228 u93 93),Z1659,Z1659⟩,⟨Z2629,(R (R (R Z5657 u36 36) u100 100) u114 114),Z2629,Z2629⟩,⟨Z3670,Z6704,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,Z7141,(R u1 Z44 1)⟩,⟨Z1015,(R Z4911 u20 20),Z1015,Z1015⟩,⟨Z1968,Z5364,Z1968,Z1968⟩,⟨(R u57 Z2940 57),(R (R Z5819 u109 109) u117 117),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4222 u109 109),Z7533,(R u7 Z308 7)⟩,⟨(R Z1207 u20 20),Z5019,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2151,(R Z5460 u117 117),Z2151,Z2151⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6080,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z486,(R Z4387 u93 93),Z7848,Z486⟩,⟨(R u28 (R (R Z1419 u12 12) u20 20) 28),(R (R (R Z5135 u20 20) u36 36) u100 100),(R u28 (R (R Z1419 u12 12) u20 20) 28),(R u28 (R (R Z1419 u12 12) u20 20) 28)⟩,⟨Z2401,(R (R Z5581 u93 93) u117 117),Z2401,Z2401⟩,⟨Z3505,Z6452,Z3505,Z3505⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4504 u36 36) u100 100),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1706,(R (R (R Z5252 u36 36) u100 100) u114 114),Z1706,Z1706⟩,⟨Z2663,(R (R Z5675 u36 36) u100 100),Z2663,Z2663⟩,⟨Z3722,Z6809,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4084,Z7224,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1071 u87 87) u93 93) u117 117),Z4941,(R (R (R Z1071 u87 87) u93 93) u117 117),(R (R (R Z1071 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1995 7),Z5388,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),(R Z5847 u117 117),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4267 u36 36) u100 100),Z7604,(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),(R (R Z5059 u20 20) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,Z5492,Z2204,Z2204⟩,⟨Z3335,Z6168,Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z4423 u36 36) u100 100),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u62 Z1509 62),(R (R (R Z5168 u20 20) u109 109) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2454,Z5606,Z2454,Z2454⟩,⟨Z3570,Z6524,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z849 65),Z4564,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1779,(R Z5290 u109 109),Z1779,Z1779⟩,⟨(R (R Z2718 u100 100) u114 114),(R (R (R (R Z5694 u36 36) u100 100) u114 114) u117 117),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3778,Z6868,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,Z6959,(R u1 Z16 1)⟩,⟨(R Z913 u114 114),(R (R Z4633 u109 109) u117 117),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1888,(R (R Z5332 u93 93) u109 109),Z1888,Z1888⟩,⟨(R u63 Z2839 63),Z5769,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4144 u20 20) u36 36) u100 100),Z7328,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1115,(R Z4969 u93 93),Z1115,Z1115⟩,⟨Z2054,(R (R Z5423 u93 93) u109 109),Z2054,Z2054⟩,⟨(R u57 Z3033 57),Z5934,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4321 u36 36) u100 100),Z7725,(R u65 Z415 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5089 u20 20),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2248,(R (R (R Z5525 u36 36) u93 93) u100 100),Z2248,Z2248⟩,⟨Z3390,Z6260,Z3390,Z3390⟩⟩,⟨⟨Z625,Z4463,Z625,Z625⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5206,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2581 u54 54),(R (R Z5639 u114 114) u117 117),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3633,Z6652,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,Z7026,(R u65 Z32 65)⟩,⟨Z967,(R Z4693 u117 117),Z967,Z967⟩,⟨Z1937,Z5350,Z1937,Z1937⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z5798 u117 117),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z293,(R Z4200 u93 93),Z7382,Z293⟩,⟨(R u7 Z1148 7),(R (R (R Z4994 u36 36) u100 100) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R (R Z5444 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3121 u92 92),Z6022,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u76 Z469 76),Z4363,Z7810,(R u76 Z469 76)⟩,⟨(R Z1389 u92 92),(R Z5116 u20 20),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2313,(R Z5557 u93 93),Z2313,Z2313⟩,⟨Z3451,Z6392,Z3451,Z3451⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4489 u36 36) u100 100) u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1672 1),(R (R Z5235 u36 36) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2634,(R (R Z5661 u36 36) u100 100),Z2634,Z2634⟩,⟨Z3689,Z6718,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4052 u20 20),Z7168,(R u65 Z64 65)⟩,⟨(R Z1021 u92 92),(R Z4918 u20 20),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1973,Z5370,Z1973,Z1973⟩,⟨(R u57 Z2947 57),(R (R Z5826 u109 109) u114 114),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4231 u114 114),Z7562,(R u7 Z314 7)⟩,⟨Z1222,(R Z5025 u117 117),Z1222,Z1222⟩,⟨(R Z2162 u46 46),(R Z5469 u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3317,Z6100,Z3317,Z3317⟩⟩,⟨⟨(R Z515 u12 12),(R Z4396 u93 93),Z7852,(R Z515 u12 12)⟩,⟨Z1450,(R Z5150 u20 20),Z1450,Z1450⟩,⟨(R u63 Z2411 63),(R (R Z5588 u36 36) u100 100),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3522,Z6472,Z3522,Z3522⟩⟩,⟨⟨(R u80 Z804 80),(R Z4523 u109 109),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1729,Z5270,Z1729,Z1729⟩,⟨Z2667,(R (R (R Z5680 u36 36) u100 100) u109 109),Z2667,Z2667⟩,⟨Z3737,Z6815,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4096,Z7259,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z4945,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2010 71),(R Z5397 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z5858 u114 114) u117 117),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4278,Z7622,(R u71 Z361 71)⟩,⟨(R u57 Z1254 57),(R Z5064 u20 20),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2213,(R Z5503 u117 117),Z2213,Z2213⟩,⟨Z3351,Z6188,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z587 76),Z4428,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 Z1516 62),(R (R Z5174 u20 20) u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z5612,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3581,Z6576,Z3581,Z3581⟩⟩,⟨⟨(R u65 Z856 65),Z4584,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u36 36),(R Z5303 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2738,(R (R Z5699 u36 36) u100 100),Z2738,Z2738⟩,⟨Z3784,Z6880,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,Z6975,(R u65 Z20 65)⟩,⟨Z917,(R Z4643 u109 109),Z917,Z917⟩,⟨Z1897,(R (R Z5336 u93 93) u117 117),Z1897,Z1897⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z5777 u114 114),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z259,(R (R Z4160 u20 20) u109 109),Z7337,Z259⟩,⟨(R Z1124 u94 94),(R Z4974 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2064,(R Z5428 u93 93),Z2064,Z2064⟩,⟨(R u121 Z3048 121),Z5960,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4328,Z7772,(R u65 Z427 65)⟩,⟨(R u28 Z1343 28),(R (R Z5094 u20 20) u109 109),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2271,(R (R (R Z5529 u36 36) u93 93) u100 100),Z2271,Z2271⟩,⟨Z3417,Z6276,Z3417,Z3417⟩⟩,⟨⟨Z652,(R (R Z4472 u36 36) u100 100),Z652,Z652⟩,⟨Z1606,(R Z5218 u117 117),Z1606,Z1606⟩,⟨(R Z2586 u54 54),Z5645,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3645,Z6668,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,Z7034,(R u1 Z36 1)⟩,⟨Z999,(R Z4716 u117 117),Z999,Z999⟩,⟨Z1954,(R (R (R Z5355 u36 36) u100 100) u109 109),Z1954,Z1954⟩,⟨Z2923,(R Z5805 u114 114),Z2923,Z2923⟩⟩,⟨⟨Z297,(R (R Z4206 u36 36) u100 100),Z7393,Z297⟩,⟨Z1196,(R (R (R Z4998 u36 36) u100 100) u117 117),Z1196,Z1196⟩,⟨(R u57 Z2102 57),(R (R (R Z5448 u36 36) u100 100) u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3197 126),Z6040,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4372 u93 93),Z7821,(R u76 Z478 76)⟩,⟨Z1393,(R (R (R Z5127 u20 20) u36 36) u100 100),Z1393,Z1393⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5563 u93 93) u109 109),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3458,Z6416,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4494 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z5241 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2646,(R (R (R Z5666 u36 36) u100 100) u114 114),Z2646,Z2646⟩,⟨Z3696,Z6761,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4062,Z7185,(R u65 Z68 65)⟩,⟨Z1032,Z4924,Z1032,Z1032⟩,⟨Z1977,(R Z5376 u114 114),Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R (R Z5832 u109 109) u117 117),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4244,Z7571,(R u71 Z318 71)⟩,⟨Z1226,Z5037,Z1226,Z1226⟩,⟨Z2186,Z5479,Z2186,Z2186⟩,⟨Z3321,Z6124,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4405 u93 93) u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1461,(R Z5155 u20 20),Z1461,Z1461⟩,⟨(R u63 Z2418 63),(R (R (R Z5592 u36 36) u100 100) u114 114),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3534,Z6488,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z817 1),Z4548,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,Z5275,Z1743,Z1743⟩,⟨Z2697,(R (R (R Z5684 u36 36) u100 100) u109 109),Z2697,Z2697⟩,⟨Z3756,Z6827,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4110,Z7267,(R (R Z164 u20 20) u36 36)⟩,⟨Z1079,Z4949,Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z5401,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5866,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4288,Z7653,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1276 121),(R Z5070 u20 20),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2224,(R Z5511 u93 93),Z2224,Z2224⟩,⟨Z3357,Z6212,Z3357,Z3357⟩⟩,⟨⟨Z602,Z4435,Z602,Z602⟩,⟨Z1553,(R (R Z5183 u20 20) u117 117),Z1553,Z1553⟩,⟨(R u80 Z2498 80),Z5620,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3586,Z6588,Z3586,Z3586⟩⟩,⟨⟨Z882,Z4596,Z882,Z882⟩,⟨Z1805,(R Z5313 u93 93),Z1805,Z1805⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5705 u36 36) u100 100),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3801,Z6905,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3818,Z6928,(R u1 Z7 1)⟩,⟨Z895,(R Z4608 u117 117),Z895,Z895⟩,⟨(R Z1816 u100 100),Z5320,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2825,(R Z5753 u109 109),Z2825,Z2825⟩⟩,⟨⟨(R Z190 u100 100),(R Z4124 u20 20),Z7288,(R Z190 u100 100)⟩,⟨(R Z1098 u54 54),Z4959,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2024,Z5410,Z2024,Z2024⟩,⟨(R u57 Z3020 57),Z5898,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4308,Z7680,(R u71 Z370 71)⟩,⟨(R u28 Z1299 28),(R Z5078 u20 20),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2238,(R (R Z5517 u93 93) u117 117),Z2238,Z2238⟩,⟨Z3378,Z6232,Z3378,Z3378⟩⟩,⟨⟨Z612,Z4444,Z612,Z612⟩,⟨Z1564,(R Z5194 u93 93),Z1564,Z1564⟩,⟨(R u57 Z2518 57),(R (R Z5628 u109 109) u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,Z6612,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3859,Z6981,(R u65 Z25 65)⟩,⟨(R Z942 u20 20),Z4663,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5343,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2878,(R (R Z5790 u109 109) u114 114),Z2878,Z2878⟩⟩,⟨⟨Z271,(R Z4180 u20 20),Z7363,Z271⟩,⟨(R u7 Z1135 7),Z4981,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u100 100),(R Z5435 u109 109),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u28 Z3080 28),Z5984,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z447,(R Z4340 u109 109),Z7789,Z447⟩,⟨Z1352,(R (R (R Z5107 u20 20) u93 93) u109 109),Z1352,Z1352⟩,⟨Z2280,(R Z5540 u93 93),Z2280,Z2280⟩,⟨Z3428,Z6352,Z3428,Z3428⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R Z4478 u36 36) u100 100),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5225 u93 93),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2623,(R (R Z5654 u36 36) u100 100),Z2623,Z2623⟩,⟨Z3665,Z6692,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,Z7112,(R u1 Z41 1)⟩,⟨Z1008,(R Z4908 u20 20),Z1008,Z1008⟩,⟨Z1962,(R (R Z5360 u36 36) u100 100),Z1962,Z1962⟩,⟨(R Z2930 u128 128),Z5814,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4218,Z7510,(R u7 Z305 7)⟩,⟨(R Z1204 u20 20),(R Z5015 u114 114),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u121 Z2125 121),Z5455,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 Z3229 63),Z6065,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z483,(R Z4380 u93 93),Z7842,Z483⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),(R (R (R (R Z5132 u20 20) u36 36) u100 100) u114 114),(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨(R u126 Z2393 126),(R (R Z5577 u93 93) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3500,Z6440,Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R (R Z4500 u36 36) u100 100) u117 117),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u65 Z1700 65),(R (R Z5248 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,(R (R (R Z5672 u36 36) u100 100) u109 109),Z2660,Z2660⟩,⟨Z3716,Z6778,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4074 u36 36) u100 100),Z7220,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R Z4938 u93 93),Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z5384 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),(R Z5841 u114 114),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z334,Z4264,Z7599,Z334⟩,⟨(R Z1232 u87 87),Z5048,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2196,(R Z5485 u109 109),Z2196,Z2196⟩,⟨Z3328,Z6148,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z574 76),(R Z4415 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1472 u61 61),(R Z5162 u20 20),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z5599,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3551,Z6512,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z843 65),(R Z4560 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5285 u109 109),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2715 u100 100) u114 114),(R (R Z5690 u36 36) u100 100),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3763,Z6855,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3827,Z6953,(R u1 Z13 1)⟩,⟨Z907,(R Z4624 u109 109),Z907,Z907⟩,⟨Z1876,(R Z5329 u93 93),Z1876,Z1876⟩,⟨Z2832,(R Z5761 u109 109),Z2832,Z2832⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4140 u20 20),Z7308,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z4966 u93 93),Z1105,Z1105⟩,⟨Z2050,(R (R (R Z5419 u36 36) u93 93) u100 100),Z2050,Z2050⟩,⟨(R u63 (R u57 Z3030 57) 63),Z5918,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4318,Z7687,(R u1 Z398 1)⟩,⟨Z1313,(R Z5085 u20 20),Z1313,Z1313⟩,⟨Z2242,(R (R (R Z5522 u36 36) u93 93) u100 100),Z2242,Z2242⟩,⟨Z3385,Z6248,Z3385,Z3385⟩⟩,⟨⟨Z621,(R Z4453 u117 117),Z621,Z621⟩,⟨(R u63 Z1569 63),(R Z5202 u114 114),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2548 121),(R Z5634 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,Z6636,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,Z7005,(R u65 Z29 65)⟩,⟨Z958,(R (R Z4680 u114 114) u117 117),Z958,Z958⟩,⟨Z1925,Z5347,Z1925,Z1925⟩,⟨Z2897,(R Z5794 u109 109),Z2897,Z2897⟩⟩,⟨⟨Z290,Z4196,Z7368,Z290⟩,⟨(R u7 Z1143 7),Z4989,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2082 u100 100),Z5440,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3105,Z6008,Z3105,Z3105⟩⟩,⟨⟨Z460,Z4352,Z7795,Z460⟩,⟨Z1381,(R (R (R Z5111 u20 20) u93 93) u117 117),Z1381,Z1381⟩,⟨(R Z2289 u100 100),(R Z5549 u93 93),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3445,Z6376,Z3445,Z3445⟩⟩,⟨⟨Z687,(R (R Z4486 u36 36) u100 100),Z687,Z687⟩,⟨(R u1 Z1663 1),(R (R Z5229 u93 93) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2630,(R (R Z5658 u36 36) u100 100),Z2630,Z2630⟩,⟨Z3671,Z6708,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,Z7142,(R u1 Z45 1)⟩,⟨(R Z1017 u92 92),(R Z4914 u20 20),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1969,Z5366,Z1969,Z1969⟩,⟨(R u57 Z2941 57),(R Z5820 u109 109),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4224 u109 109),Z7535,(R u7 Z309 7)⟩,⟨(R Z1208 u20 20),Z5022,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2157 u46 46),Z5462,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6084,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z491,(R (R Z4390 u93 93) u109 109),Z7849,Z491⟩,⟨(R u28 (R (R Z1420 u12 12) u20 20) 28),(R (R (R Z5136 u20 20) u36 36) u100 100),(R u28 (R (R Z1420 u12 12) u20 20) 28),(R u28 (R (R Z1420 u12 12) u20 20) 28)⟩,⟨Z2402,(R (R Z5582 u93 93) u117 117),Z2402,Z2402⟩,⟨Z3517,Z6457,Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R Z4506 u36 36) u100 100),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1712,(R (R Z5253 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2664,(R (R (R Z5676 u36 36) u100 100) u117 117),Z2664,Z2664⟩,⟨Z3729,Z6811,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4086,Z7226,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1072 u87 87) u117 117),Z4942,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u7 Z1996 7),(R Z5390 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R Z5848 u117 117),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4268 u36 36) u100 100),Z7607,(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R Z5060 u20 20),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R (R Z5495 u114 114) u117 117),Z2207,Z2207⟩,⟨Z3337,Z6172,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4424 u36 36) u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 Z1510 62),(R (R Z5169 u20 20) u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2459,Z5608,Z2459,Z2459⟩,⟨Z3575,Z6528,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z851 65),(R Z4568 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u36 36),(R Z5294 u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2731,(R (R (R Z5695 u36 36) u100 100) u114 114),Z2731,Z2731⟩,⟨Z3780,Z6874,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3831,Z6962,(R u1 Z17 1)⟩,⟨(R Z914 u114 114),(R (R Z4636 u109 109) u117 117),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1893,(R Z5333 u93 93),Z1893,Z1893⟩,⟨(R u63 Z2842 63),Z5771,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4150 u20 20),Z7329,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,(R Z4970 u93 93),Z1118,Z1118⟩,⟨(R Z2055 u36 36),(R (R Z5425 u93 93) u114 114),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3034 57),Z5942,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4322 u36 36) u100 100),Z7727,(R u65 Z418 65)⟩,⟨(R Z1339 u94 94),(R (R (R Z5090 u20 20) u36 36) u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2254,(R (R (R (R Z5526 u36 36) u93 93) u100 100) u114 114),Z2254,Z2254⟩,⟨Z3412,Z6264,Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4464,(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R Z5208 u93 93),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R Z2582 u54 54),(R Z5641 u114 114),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3639,Z6656,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,Z7029,(R u65 Z33 65)⟩,⟨(R Z968 u87 87),(R Z4696 u117 117),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5352 u36 36) u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2910,Z5799,Z2910,Z2910⟩⟩,⟨⟨Z294,Z4201,Z7384,Z294⟩,⟨(R u7 Z1149 7),(R (R Z4995 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),(R (R Z5445 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6024,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),Z4364,Z7812,(R u76 Z470 76)⟩,⟨(R Z1390 u92 92),(R Z5117 u20 20),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5559 u93 93) u109 109),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3452,Z6400,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4490 u36 36) u100 100) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1674 1),Z5238,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2635,(R (R Z5663 u36 36) u100 100),Z2635,Z2635⟩,⟨Z3690,Z6719,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4055,Z7170,(R u65 Z65 65)⟩,⟨(R Z1022 u92 92),(R Z4919 u20 20),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1974,Z5371,Z1974,Z1974⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z5828 u109 109) u117 117),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4232 u114 114),Z7563,(R u7 Z315 7)⟩,⟨Z1223,Z5027,Z1223,Z1223⟩,⟨Z2164,(R Z5473 u109 109),Z2164,Z2164⟩,⟨Z3318,Z6104,Z3318,Z3318⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4399 u93 93) u114 114),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1455,(R (R Z5151 u20 20) u114 114),Z1455,Z1455⟩,⟨(R u63 Z2413 63),(R (R Z5589 u36 36) u100 100),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3524,Z6476,Z3524,Z3524⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z4524 u109 109),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1732,(R Z5271 u114 114),Z1732,Z1732⟩,⟨Z2668,(R (R (R (R Z5681 u36 36) u100 100) u109 109) u114 114),Z2668,Z2668⟩,⟨Z3738,Z6817,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z141,(R Z4099 u114 114),Z7261,Z141⟩,⟨Z1076,(R Z4946 u114 114),Z1076,Z1076⟩,⟨(R u71 Z2012 71),Z5398,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z5860 u114 114),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4280,Z7627,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1265 121),(R (R Z5065 u20 20) u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2217,(R Z5504 u117 117),Z2217,Z2217⟩,⟨Z3352,Z6192,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z4431,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u62 Z1518 62),(R Z5175 u20 20),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z5614,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3582,Z6577,Z3582,Z3582⟩⟩,⟨⟨Z859,(R Z4590 u109 109),Z859,Z859⟩,⟨Z1791,Z5304,Z1791,Z1791⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5700 u36 36) u100 100),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3786,Z6889,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3839,Z6976,(R u65 Z21 65)⟩,⟨Z935,(R Z4644 u109 109),Z935,Z935⟩,⟨Z1898,(R Z5337 u93 93),Z1898,Z1898⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z5780,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z267,(R Z4164 u20 20),Z7339,Z267⟩,⟨(R Z1126 u94 94),(R (R Z4975 u93 93) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2070,(R Z5429 u93 93),Z2070,Z2070⟩,⟨(R u121 Z3058 121),Z5964,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4330,Z7774,(R u65 Z430 65)⟩,⟨(R u28 Z1344 28),(R (R Z5098 u20 20) u117 117),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u76 Z2272 76),(R (R (R Z5530 u36 36) u93 93) u100 100),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3422,Z6280,Z3422,Z3422⟩⟩,⟨⟨Z657,(R (R Z4473 u36 36) u100 100),Z657,Z657⟩,⟨(R u28 Z1607 28),Z5219,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2613,(R Z5647 u117 117),Z2613,Z2613⟩,⟨Z3647,Z6672,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,Z7051,(R u1 Z37 1)⟩,⟨Z1000,Z4724,Z1000,Z1000⟩,⟨Z1957,(R (R Z5356 u36 36) u100 100),Z1957,Z1957⟩,⟨(R Z2925 u128 128),Z5808,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z298,(R (R Z4207 u36 36) u100 100),Z7394,Z298⟩,⟨Z1197,(R (R Z4999 u36 36) u100 100),Z1197,Z1197⟩,⟨(R u121 Z2112 121),(R (R Z5449 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3198 126),Z6048,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z4374 u36 36) u93 93) u100 100),Z7822,(R u76 Z479 76)⟩,⟨(R u28 Z1395 28),(R (R (R Z5128 u20 20) u36 36) u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u126 Z2386 126),(R (R Z5564 u93 93) u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3467,Z6424,Z3467,Z3467⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4495 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z5242,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,(R (R Z5667 u36 36) u100 100),Z2649,Z2649⟩,⟨Z3707,Z6766,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4063,Z7186,(R u65 Z69 65)⟩,⟨Z1034,(R (R Z4925 u36 36) u100 100),Z1034,Z1034⟩,⟨(R u7 Z1981 7),Z5377,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2954 121),(R (R Z5833 u109 109) u117 117),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4248,Z7574,(R u71 Z322 71)⟩,⟨Z1227,Z5040,Z1227,Z1227⟩,⟨Z2187,(R Z5481 u109 109),Z2187,Z2187⟩,⟨Z3322,Z6128,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4406 u93 93) u117 117),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1464,(R (R Z5157 u20 20) u109 109),Z1464,Z1464⟩,⟨(R u63 Z2420 63),(R (R Z5593 u36 36) u100 100),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3545,Z6489,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z823 1),Z4554,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,(R Z5277 u109 109),Z1756,Z1756⟩,⟨Z2699,(R (R (R Z5685 u36 36) u100 100) u109 109),Z2699,Z2699⟩,⟨Z3758,Z6835,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4115,Z7270,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1081,Z4950,Z1081,Z1081⟩,⟨(R u71 Z2019 71),(R (R Z5404 u114 114) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z5869 u117 117),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4292 u114 114),Z7654,(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R (R Z5074 u20 20) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,(R Z5512 u93 93),Z2226,Z2226⟩,⟨Z3359,Z6216,Z3359,Z3359⟩⟩,⟨⟨Z603,Z4436,Z603,Z603⟩,⟨Z1554,(R Z5184 u20 20),Z1554,Z1554⟩,⟨(R Z2501 u128 128),(R Z5621 u117 117),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3589,Z6592,Z3589,Z3589⟩⟩,⟨⟨Z884,(R Z4598 u114 114),Z884,Z884⟩,⟨Z1808,Z5314,Z1808,Z1808⟩,⟨(R u126 Z2812 126),(R Z5717 u109 109),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3803,Z6915,Z3803,Z3803⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41627 ok41627)
