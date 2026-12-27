import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s25428 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150503893848021368884) (lf 155653) (lf 155653)) (node (lf 2751766537) (lf 1130512369261789222) (lf 2751766537) (lf 2751766537)) (lf 14430134419) (lf 3162383)) (node (node (lf 918828891648401540) (lf 1035930175722438714) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131953274978448) (lf 972858889278242836) (lf 131953274978448) (lf 131953274978448)) (lf 15101305045) (lf 3473755)) (node (node (lf 1677910037) (lf 136347495776346) (lf 1677910037) (lf 1677910037)) (lf 34638576148527) (lf 62129454243941) (lf 7896017195049270280216)) (node (node (lf 4228112407) (lf 1130500273425743892) (lf 4228112407) (lf 4228112407)) (lf 1663051) (lf 958565) (lf 94569274638376))) (node (node (node (lf 1597587) (lf 1026919677798596660) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 1130507971886301232) (lf 58827831877675) (lf 58827831877675)) (lf 52232641470535) (lf 3440925)) (node (node (lf 2214731785) (lf 123158993305676) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 7969786166841337839658) (lf 34638307581975) (lf 34638307581975)) (lf 123160269275294) (lf 3457387)) (node (node (lf 119307280490633) (lf 15435907174) (lf 119307280490633) (lf 119307280490633)) (lf 5033730115) (lf 16175177933) (lf 116558433779736)) (node (node (lf 88521357631641) (lf 138001460477974) (lf 88521357631641) (lf 88521357631641)) (lf 44535388921925) (lf 16577781975) (lf 8265096200508301541416))) (node (node (node (lf 319495) (lf 1116991671688314932) (lf 319495) (lf 319495)) (node (lf 11068316686594672508964) (lf 1130525565414785092) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 66526963769431) (lf 3359035)) (node (node (lf 10403094675) (lf 9150611997831264501844) (lf 10403094675) (lf 10403094675)) (lf 8120606745) (lf 1859683) (lf 3219847)) (node (node (lf 85232590957989897477251082) (lf 1130491476527284232) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 15369543875) (lf 62129856913489) (lf 131951596797976)) (node (node (lf 2886000675) (lf 1130512368456482842) (lf 2886000675) (lf 2886000675)) (lf 5436465227) (lf 2105595) (lf 7527082324569524437036))) (node (node (node (lf 106507) (lf 8855446061760190873654) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 118755511042136) (lf 4228243495) (lf 4228243495)) (lf 15101272277) (lf 3260747)) (node (node (lf 117108257235077) (lf 123159664394326) (lf 117108257235077) (lf 117108257235077)) (lf 137451705688218) (lf 61029942616163) (lf 1106010)) (node (node (lf 10478020865789331144716) (lf 1130500272888872972) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 12027736550504854511622) (lf 974947) (lf 100066027552796)) (node (node (lf 88859811120685952419553286) (lf 999887086461632544) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1071978770998051014) (lf 3285391) (lf 94565114265644)))) (node (node (node (node (lf 286731) (lf 8265096207105371308084) (lf 286731) (lf 286731)) (node (lf 57727649128457) (lf 1130525563401519142) (lf 57727649128457) (lf 57727649128457)) (lf 12544308436063486623812) (lf 3293455)) (node (node (lf 647215) (lf 123157785346106) (lf 647215) (lf 647215)) (node (lf 3557187621) (lf 8191075026037589147668) (lf 3557187621) (lf 3557187621)) (lf 14832803997) (lf 3318163)) (node (node (lf 1677910025) (lf 9150612004428334268512) (lf 1677910025) (lf 1677910025)) (lf 12819316894) (lf 66528037642341) (lf 810731502924365848)) (node (node (lf 12819112095) (lf 1130514567077117972) (lf 12819112095) (lf 12819112095)) (lf 58829979639883) (lf 2007269) (lf 8264952085320225423400))) (node (node (node (lf 872488965) (lf 8412724202890844700724) (lf 872488965) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 1130525564072607792) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 65427317907479) (lf 3277089)) (node (node (lf 5436088337) (lf 131955086458956) (lf 5436088337) (lf 5436088337)) (node (lf 16510337207) (lf 999917870841004112) (lf 16510337207) (lf 16510337207)) (lf 53332690018337) (lf 3408241)) (node (node (lf 118757524668552) (lf 16643981418) (lf 118757524668552) (lf 118757524668552)) (lf 13356277955) (lf 15906480301) (lf 1116976278525394968)) (node (node (lf 123705863938201) (lf 16844980246) (lf 123705863938201) (lf 123705863938201)) (lf 1495239061920104516) (lf 13872496543863466164312) (lf 1008898681950912552))) (node (node (node (lf 1630343) (lf 136351522422836) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 1130525565549002822) (lf 97318390292621) (lf 97318390292621)) (lf 53332287332377) (lf 3350935)) (node (node (lf 1220629) (lf 1117009263874359380) (lf 1220629) (lf 1220629)) (lf 11511308763640348606488) (lf 15504023779) (lf 3441021)) (node (node (lf 86871888846994) (lf 137997836746760) (lf 86871888846994) (lf 86871888846994)) (lf 15369609413) (lf 1657386792662138928) (lf 6641602571436743295004)) (node (node (lf 15235080355) (lf 1130525562596212762) (lf 15235080355) (lf 15235080355)) (lf 5302214727) (lf 2105565) (lf 8412526040109193527340))) (node (node (node (lf 1155085) (lf 1116992771199942710) (lf 1155085) (lf 1155085)) (node (lf 7583703087) (lf 1130534363252768862) (lf 7583703087) (lf 7583703087)) (lf 136903762026649) (lf 3178833)) (node (node (lf 117110136348821) (lf 1117010363385987158) (lf 117110136348821) (lf 117110136348821)) (lf 4094124085) (lf 61029808365639) (lf 16644104312)) (node (node (lf 88521223348365) (lf 1130514566540247052) (lf 88521223348365) (lf 88521223348365)) (lf 14430101703) (lf 811091) (lf 9150593952646429409308)) (node (node (lf 127005875298467) (lf 137999849668644) (lf 127005875298467) (lf 127005875298467)) (lf 12396644407632502292496) (lf 3514795) (lf 11543593004)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150539922645040398388) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11812544678) (lf 1130511270018580522) (lf 11812544678) (lf 11812544678)) (lf 119311307530389) (lf 3277079)) (node (node (lf 1302663) (lf 126456320278586) (lf 1302663) (lf 1302663)) (node (lf 1999029) (lf 999887084514967574) (lf 1999029) (lf 1999029)) (lf 53332690034767) (lf 3514795)) (node (node (lf 2214797333) (lf 1117015860944126048) (lf 2214797333) (lf 2214797333)) (lf 516145) (lf 61030076801067) (lf 819738702179123224)) (node (node (lf 14966841503) (lf 1130525562193559572) (lf 14966841503) (lf 14966841503)) (lf 99740291233317385855918090) (lf 8121147495) (lf 98967321215016))) (node (node (node (lf 2483134469) (lf 123157382692916) (lf 2483134469) (lf 2483134469)) (node (lf 12483657899) (lf 1130512370872401982) (lf 12483657899) (lf 12483657899)) (lf 1108007568621101266) (lf 3260711)) (node (node (lf 11879456909) (lf 8855401042256591503444) (lf 11879456909) (lf 11879456909)) (lf 450601) (lf 1585320401054597152) (lf 3424627)) (node (node (lf 32437673631771) (lf 138000118751274) (lf 32437673631771) (lf 32437673631771)) (lf 13624729795) (lf 62129856929839) (lf 9150611964845915668504)) (node (node (lf 8264866511433774596240) (lf 138004682096662) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 121509793849485) (lf 136905708437720) (lf 9150593959243499175976))) (node (node (node (lf 9740061023700435124228) (lf 8265096208204882935862) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129754184654988) (lf 1130522267282505802) (lf 129754184654988) (lf 129754184654988)) (lf 14564384981) (lf 3162439)) (node (node (lf 99516071190675) (lf 117654858448982) (lf 99516071190675) (lf 99516071190675)) (lf 34638576115755) (lf 13134604255219359170628) (lf 3383707)) (node (node (lf 1286173) (lf 1130534357481406472) (lf 1286173) (lf 1286173)) (lf 15369543813) (lf 132507124990128) (lf 810733700873879580)) (node (node (lf 55528894308389) (lf 1130494776672829472) (lf 55528894308389) (lf 55528894308389)) (lf 7449731143) (lf 17249018097) (lf 819749697295401004))) (node (node (node (lf 81000834017446539126980612) (lf 112162668904506) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494582086001678942224) (lf 972852292208476168) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 16711884953) (lf 3375445)) (node (node (lf 7822230220957683957892) (lf 1035951066443415642) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 499757) (lf 61029808136231) (lf 8412471985918548705304)) (node (node (lf 990879889489035404) (lf 1130534357749841932) (lf 990879889489035404) (lf 990879889489035404)) (lf 14564253893) (lf 2056439) (lf 126454307012636)) (node (node (lf 1035927981061849222) (lf 138001997414436) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1728595) (lf 3260681) (lf 7822257255745224917044)))) (node (node (node (node (lf 1204359) (lf 8486466143189543338036) (lf 1204359) (lf 1204359)) (node (lf 11812544648) (lf 1130522265135022122) (lf 11812544648) (lf 11812544648)) (lf 9003002017000365523092) (lf 3244315)) (node (node (lf 1187857) (lf 116561923440716) (lf 1187857) (lf 1187857)) (node (lf 4228309015) (lf 7969876233336327274528) (lf 4228309015) (lf 4228309015)) (lf 12913148743045081579550) (lf 3506533)) (node (node (lf 2214797321) (lf 126459138850916) (lf 2214797321) (lf 2214797321)) (lf 401441) (lf 13355992209000575549482) (lf 112160387203096)) (node (node (lf 53328528777241) (lf 16844619798) (lf 53328528777241) (lf 53328528777241)) (lf 13826097355) (lf 7986667575) (lf 8264979106917989695528))) (node (node (node (lf 13221601413) (lf 9150611980239078457396) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 1130525565012131902) (lf 26941055131685) (lf 26941055131685)) (lf 1777753) (lf 3457325)) (node (node (lf 1204243) (lf 14227816532) (lf 1204243) (lf 1204243)) (lf 434217) (lf 9445746397716005191840) (lf 3424633)) (node (node (lf 50031738740763) (lf 138003608412254) (lf 50031738740763) (lf 50031738740763)) (lf 15235375299) (lf 16108085478) (lf 1080947480969691160)) (node (node (lf 1008894837687255184) (lf 1130496975293464602) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1062970472097464460) (lf 1007707) (lf 11275157544))) (node (node (node (lf 10268844169) (lf 117659958689846) (lf 10268844169) (lf 10268844169)) (node (lf 7449485359) (lf 138003608223824) (lf 7449485359) (lf 7449485359)) (lf 136904298930391) (lf 3293511)) (node (node (lf 86321931657349) (lf 8486511197877514797142) (lf 86321931657349) (lf 86321931657349)) (lf 94905178124558541550665754) (lf 134155788370116) (lf 12214919222)) (node (node (lf 15944730714125) (lf 1130491476795719692) (lf 15944730714125) (lf 15944730714125)) (lf 1630279) (lf 974965) (lf 8855247889082935050268)) (node (node (lf 30239321546787) (lf 1130512368859136032) (lf 30239321546787) (lf 30239321546787)) (lf 16040714443) (lf 3187075) (lf 8855392013067104190508))) (node (node (node (lf 112711552835717) (lf 963872580879171642) (lf 112711552835717) (lf 112711552835717)) (node (lf 132503030800529) (lf 7969759128750899150860) (lf 132503030800529) (lf 132503030800529)) (lf 50033349713947) (lf 3490133)) (node (node (lf 84023517546408279848181766) (lf 15301640282) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 4094009373) (lf 1108016365720846534) (lf 8264916047727113371672)) (node (node (lf 4228128799) (lf 1130491477332590612) (lf 4228128799) (lf 4228128799)) (lf 118760544960648) (lf 2056403) (lf 131951865233436)) (node (node (lf 2751782921) (lf 138004682096676) (lf 2751782921) (lf 2751782921)) (lf 14430150867) (lf 3244301) (lf 102266661453876))))) (node (node (node (node (node (lf 286725) (lf 112162266251316) (lf 286725) (lf 286725)) (node (lf 7046766629) (lf 1130514568285077542) (lf 7046766629) (lf 7046766629)) (lf 963886882651390098) (lf 3211535)) (node (node (lf 918828892453732493) (lf 102261695660090) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3691421747) (lf 999880487445118996) (lf 3691421747) (lf 3691421747)) (lf 15101305037) (lf 3490139)) (node (node (lf 18143619768329) (lf 868442) (lf 18143619768329) (lf 18143619768329)) (lf 11732412989545260630046) (lf 66527500755045) (lf 810731501850624024)) (node (node (lf 6375596055) (lf 1130507970007253012) (lf 6375596055) (lf 6375596055)) (lf 50032947060803) (lf 958549) (lf 6862999535715749363752))) (node (node (node (lf 1597603) (lf 98963160776756) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 1130512369932877872) (lf 58827831894059) (lf 58827831894059)) (lf 52232641470487) (lf 3522845)) (node (node (lf 3288473609) (lf 125358016593996) (lf 3288473609) (lf 3288473609)) (node (lf 65425170161703) (lf 999906875724660804) (lf 65425170161703) (lf 65425170161703)) (lf 122609909481630) (lf 3506539)) (node (node (lf 87971199090824) (lf 131956831289446) (lf 87971199090824) (lf 87971199090824)) (lf 5033746499) (lf 16175177901) (lf 8265105198911463276568)) (node (node (lf 123705863954589) (lf 138001863180310) (lf 123705863954589) (lf 123705863954589)) (lf 44535388921869) (lf 16577781943) (lf 8412670153098246389800))) (node (node (node (lf 581639) (lf 12080463924) (lf 581639) (lf 581639)) (node (lf 11068316686594672508940) (lf 1130534361507938372) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 53332287348761) (lf 3506491)) (node (node (lf 14161191059) (lf 125358553464916) (lf 14161191059) (lf 14161191059)) (lf 335897) (lf 6913040483) (lf 3375485)) (node (node (lf 85232590957989897410068490) (lf 1130496974085505032) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 117111747289283) (lf 62129856913457) (lf 136349643374616)) (node (node (lf 3422904355) (lf 1130514567479771162) (lf 3422904355) (lf 3422904355)) (lf 5436465223) (lf 2056429) (lf 7822230229749414133804))) (node (node (node (lf 221195) (lf 123157516910646) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 1130534362850115672) (lf 7449468967) (lf 7449468967)) (lf 123709622493337) (lf 3375437)) (node (node (lf 117110136316053) (lf 125358687682646) (lf 117110136316053) (lf 117110136316053)) (lf 1126004372998013082) (lf 61029942616135) (lf 15033491552)) (node (node (lf 10478020867438799912972) (lf 1130507969470382092) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 98531217821735768159698950) (lf 974931) (lf 8855274910680699322396)) (node (node (lf 88859811120685952352403462) (lf 1130525562998865952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 62128917192783) (lf 3318163) (lf 11543461932)))) (node (node (node (node (lf 286739) (lf 8412670159695316156468) (lf 286739) (lf 286739)) (node (lf 7046766601) (lf 1130534359494672422) (lf 7046766601) (lf 7046766601)) (lf 12544308436063486623764) (lf 3326223)) (node (node (lf 81605370723245044590002182) (lf 125356808634426) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187605) (lf 720657311219318804) (lf 3557187605) (lf 3557187605)) (lf 14832738461) (lf 3408225)) (node (node (lf 48929945346057) (lf 125359358771296) (lf 48929945346057) (lf 48929945346057)) (lf 12819284126) (lf 66527500738601) (lf 8855247886883911794712)) (node (node (lf 14966595743) (lf 81372115501076) (lf 14966595743) (lf 14966595743)) (lf 58829979607107) (lf 2007253) (lf 8412526037910170271784))) (node (node (node (lf 1409359877) (lf 1008905279691817012) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 138000521297968) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 122610110881991) (lf 3178789)) (node (node (lf 5436219409) (lf 136353133035596) (lf 5436219409) (lf 5436219409)) (lf 16510279846) (lf 53332689952801) (lf 3457393)) (node (node (lf 118757994471560) (lf 136355548954736) (lf 118757994471560) (lf 118757994471560)) (lf 13624713411) (lf 1957999) (lf 10201284632)) (node (node (lf 123705863938193) (lf 138003205521430) (lf 123705863938193) (lf 123705863938193)) (lf 1495237412451287052) (lf 1153058410315284696) (lf 11275026472))) (node (node (node (lf 1122313) (lf 837769593363054646) (lf 1122313) (lf 1122313)) (node (lf 129754184655018) (lf 138001997692998) (lf 129754184655018) (lf 129754184655018)) (lf 66526426865689) (lf 3408193)) (node (node (lf 46732801155093) (lf 14227947604) (lf 46732801155093) (lf 46732801155093)) (lf 34638710399019) (lf 15369789635) (lf 3473789)) (node (node (lf 102265185861787) (lf 1130522262853320712) (lf 102265185861787) (lf 102265185861787)) (lf 13758931077) (lf 1657386792661942320) (lf 6715425576528734748700)) (node (node (lf 15235113123) (lf 137999044902938) (lf 15235113123) (lf 15235113123)) (lf 6375989323) (lf 2007261) (lf 810742498040643628))) (node (node (node (lf 42334217805837) (lf 12214681654) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288703017) (lf 138004682096744) (lf 3288703017) (lf 3288703017)) (lf 16711950553) (lf 3211601)) (node (node (lf 6641530511650192507012) (lf 14362165334) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4094124077) (lf 61029808365607) (lf 85772107743256)) (node (node (lf 990879889489084564) (lf 137998105182220) (lf 990879889489084564) (lf 990879889489084564)) (lf 15503843527) (lf 811059) (lf 123155772080156)) (node (node (lf 819747502366670982) (lf 138000118136868) (lf 819747502366670982) (lf 819747502366670982)) (lf 12396716465226540220432) (lf 3178761) (lf 136350985551916)))) (node (node (node (node (lf 1204357) (lf 116560312827956) (lf 1204357) (lf 1204357)) (node (lf 96768366002312) (lf 1130512369530224682) (lf 96768366002312) (lf 96768366002312)) (lf 9003002018649834406084) (lf 3293463)) (node (node (lf 1695879) (lf 12483117114) (lf 1695879) (lf 1695879)) (node (lf 16376045716) (lf 999917870841004054) (lf 16376045716) (lf 16376045716)) (lf 53332690001951) (lf 3391845)) (node (node (lf 1677893641) (lf 15033253984) (lf 1677893641) (lf 1677893641)) (lf 516129) (lf 61030076604459) (lf 100065759117336)) (node (node (lf 999903581619609754) (lf 1130534358286712852) (lf 999903581619609754) (lf 999903581619609754)) (lf 99740291233317385788735498) (lf 8121147479) (lf 7527091329569755938856))) (node (node (node (lf 9463472261) (lf 8486529193584326639668) (lf 9463472261) (lf 9463472261)) (node (lf 102266125508770) (lf 1130514569895690302) (lf 102266125508770) (lf 102266125508770)) (lf 1108004270019068102) (lf 3309863)) (node (node (lf 10805715081) (lf 9150548947436481200212) (lf 10805715081) (lf 10805715081)) (lf 450585) (lf 123710025179297) (lf 3252619)) (node (node (lf 32437539397651) (lf 138001460928574) (lf 32437539397651) (lf 32437539397651)) (lf 14161600707) (lf 62129856897071) (lf 125354526933016)) (node (node (lf 1008894837821505688) (lf 1130491477735243802) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1062970472097464516) (lf 140754200461528) (lf 125355600674856))) (node (node (node (lf 9740061028098951421958) (lf 8412670160794827784246) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3288719403) (lf 1130525565817438282) (lf 3288719403) (lf 3288719403)) (lf 136903762043093) (lf 3211591)) (node (node (lf 117108257235091) (lf 1117010363385856086) (lf 117108257235091) (lf 117108257235091)) (lf 34638576115739) (lf 13134604255219359170596) (lf 1116991671687872519)) (node (node (lf 18143888236565) (lf 1130484879725854732) (lf 18143888236565) (lf 18143888236565)) (lf 117111747289221) (lf 1153054011731837104) (lf 8264952078723155656732)) (node (node (lf 55528894341157) (lf 1130496975696117792) (lf 55528894341157) (lf 55528894341157)) (lf 7449862223) (lf 17249018081) (lf 100067101294636))) (node (node (node (lf 81000834017453136398098442) (lf 8412670162993851039802) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390276241) (lf 999873890375467016) (lf 97318390276241) (lf 97318390276241)) (lf 9150593986187843240088) (lf 3391829)) (node (node (lf 7822230220957885309060) (lf 123152416637018) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 499741) (lf 127008828350631) (lf 9150341748868272947224)) (node (node (lf 1302559) (lf 137998641578004) (lf 1302559) (lf 1302559)) (lf 13356277897) (lf 2023651) (lf 1080949679992946716)) (node (node (lf 1384489) (lf 138002265882660) (lf 1384489) (lf 1384489)) (lf 5839167571) (lf 3293449) (lf 8412553066105004310580)))) (node (node (node (node (lf 1335431) (lf 9150548929844295155764) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 1130525563669954602) (lf 1400875) (lf 1400875)) (lf 9003002018649834291348) (lf 3277083)) (node (node (lf 1140957193) (lf 9150548943038434689100) (lf 1140957193) (lf 1140957193)) (node (lf 3691307031) (lf 8191237162221244547104) (lf 3691307031) (lf 3691307031)) (lf 123710025162959) (lf 3359083)) (node (node (lf 48930482233353) (lf 15301689444) (lf 48930482233353) (lf 48930482233353)) (lf 1441185969645944864) (lf 13355992209000575352874) (lf 7896161310237346398232)) (node (node (lf 6509830173) (lf 137999849668630) (lf 6509830173) (lf 6509830173)) (lf 13691871426) (lf 16712130791) (lf 102265856147496))) (node (node (node (lf 13221666949) (lf 125356405981236) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 138001460822078) (lf 26941055131661) (lf 26941055131661)) (lf 53332287348821) (lf 3522861)) (node (node (lf 1543675923) (lf 8855446078252865290324) (lf 1543675923) (lf 1543675923)) (lf 434201) (lf 1153045214564941984) (lf 3449251)) (node (node (lf 50031738707987) (lf 138004682154094) (lf 50031738707987) (lf 50031738707987)) (lf 1613893) (lf 16108085454) (lf 1116976278525526040)) (node (node (lf 1335331) (lf 1130500273828397082) (lf 1335331) (lf 1335331)) (lf 8707854107422429315212) (lf 1007675) (lf 131952670539816))) (node (node (node (lf 11342585993) (lf 1008906378532306998) (lf 11342585993) (lf 11342585993)) (node (lf 3154468903) (lf 8255242320) (lf 3154468903) (lf 3154468903)) (lf 123709622509721) (lf 3342663)) (node (node (lf 99516339658901) (lf 1008923971389489238) (lf 99516339658901) (lf 99516339658901)) (lf 94905178115550791936065562) (lf 1099008066820260036) (lf 12214255627)) (node (node (lf 18143888187405) (lf 137998104821772) (lf 18143888187405) (lf 18143888187405)) (lf 56630687883331) (lf 958563) (lf 9150395794262824747036)) (node (node (lf 88858040197222780681601030) (lf 1130514567882424352) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14966972615) (lf 3195139) (lf 116559775957036))) (node (node (node (lf 112711552966797) (lf 8265105217603160948794) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318323159184) (lf 7969786150348663422988) (lf 97318323159184) (lf 97318323159184)) (lf 12765696389844703002698) (lf 3539285)) (node (node (lf 84023517546408279781031942) (lf 1080990361923141722) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1564735) (lf 1108016365720846502) (lf 94568200896536)) (node (node (lf 2080595991) (lf 137998641692692) (lf 2080595991) (lf 2080595991)) (lf 13289160840) (lf 1859795) (lf 136349911810076)) (node (node (lf 57727112241161) (lf 1130496976098770982) (lf 57727112241161) (lf 57727112241161)) (lf 14295916739) (lf 3260685) (lf 7896125296833490157620))))) (node (node (node (node (node (lf 548869) (lf 7896161325630509187124) (lf 548869) (lf 548869)) (node (lf 57727112224777) (lf 137999850012710) (lf 57727112224777) (lf 57727112224777)) (lf 46734814781461) (lf 3244303)) (node (node (lf 918828892453707908) (lf 1080966172667232314) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3959857203) (lf 720657306655916052) (lf 3959857203) (lf 3959857203)) (lf 15101304989) (lf 3162463)) (node (node (lf 2214797335) (lf 16107044954) (lf 2214797335) (lf 2214797335)) (lf 105015911309471) (lf 66528037642343) (lf 8264952076524132401176)) (node (node (lf 6375858207) (lf 1130511268542185492) (lf 6375858207) (lf 6375858207)) (lf 58829040083011) (lf 958517) (lf 7822230227550390878248))) (node (node (node (lf 873787397950718084) (lf 1116991671688183860) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 90067113590792198824411146) (lf 1130514568956166192) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 65427317907527) (lf 3178785)) (node (node (lf 5435957257) (lf 126457528238156) (lf 5435957257) (lf 5435957257)) (node (lf 65425170161687) (lf 8191327254005001420868) (lf 65425170161687) (lf 65425170161687)) (lf 1843297) (lf 3285391)) (node (node (lf 972865490711117960) (lf 136354877866086) (lf 972865490711117960) (lf 972865490711117960)) (lf 5570617411) (lf 15906676941) (lf 9150548914451132366872)) (node (node (lf 123705863954585) (lf 138001997414422) (lf 123705863954585) (lf 123705863954585)) (lf 42336231399437) (lf 16577650871) (lf 116559507521576))) (node (node (node (lf 1122439) (lf 9150666023434607001652) (lf 1122439) (lf 1122439)) (node (lf 11068316684945203691532) (lf 1130514570432561222) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 66526426882073) (lf 3522875)) (node (node (lf 14161240211) (lf 9150621005030519259220) (lf 14161240211) (lf 14161240211)) (lf 991273) (lf 7181475939) (lf 3391869)) (node (node (lf 102815008792731) (lf 1130500272620437512) (lf 102815008792731) (lf 102815008792731)) (lf 125907840311491) (lf 62129856716849) (lf 6641584557038233780252)) (node (node (lf 6644129827) (lf 137999044706330) (lf 6644129827) (lf 6644129827)) (lf 6376005711) (lf 2056413) (lf 7896017206044386557996))) (node (node (node (lf 352267) (lf 125356540198966) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 122054045925470) (lf 7449600047) (lf 7449600047)) (lf 16711885013) (lf 3457357)) (node (node (lf 99516339626117) (lf 9150621006130030886998) (lf 99516339626117) (lf 99516339626117)) (lf 137451504222362) (lf 61029942616103) (lf 15435874315)) (node (node (lf 88521223397517) (lf 1130511268005314572) (lf 88521223397517) (lf 88521223397517)) (lf 14430036163) (lf 1007715) (lf 85769021243420)) (node (node (lf 100616656707747) (lf 137999447556128) (lf 100616656707747) (lf 100616656707747)) (lf 62128917192781) (lf 3350935) (lf 123156845821996)))) (node (node (node (node (lf 548883) (lf 8486457135990288580660) (lf 548883) (lf 548883)) (node (lf 97318121824393) (lf 1130500274902138922) (lf 97318121824393) (lf 97318121824393)) (lf 12544308434414017740820) (lf 3162391)) (node (node (lf 1302673) (lf 1035930175990972474) (lf 1302673) (lf 1302673)) (node (lf 4094074901) (lf 999880487445594132) (lf 4094074901) (lf 4094074901)) (lf 1826911) (lf 3440993)) (node (node (lf 5972893719) (lf 9150621011627589025888) (lf 5972893719) (lf 5972893719)) (lf 105015844192414) (lf 66528037642281) (lf 9150395792063801491480)) (node (node (lf 12819095707) (lf 137998642053140) (lf 12819095707) (lf 12819095707)) (lf 99739700883462732043010058) (lf 2007221) (lf 810740299017388072))) (node (node (node (lf 2483101701) (lf 8855446060660679245876) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431523) (lf 1130534360165761072) (lf 102815948431523) (lf 102815948431523)) (lf 9076798002144061571270) (lf 3162407)) (node (node (lf 9731940489) (lf 8265105231896812109908) (lf 9731940489) (lf 9731940489)) (lf 135252682399910) (lf 53332287299617) (lf 3482023)) (node (node (lf 972865490711117960) (lf 137999045009434) (lf 972865490711117960) (lf 972865490711117960)) (lf 14161584323) (lf 62129856929895) (lf 9150593950447406153752)) (node (node (lf 123705863905425) (lf 138003608223766) (lf 123705863905425) (lf 123705863905425)) (lf 121509793849541) (lf 140754200477940) (lf 8412724196293774934056))) (node (node (node (lf 79790579942186610048679940) (lf 102266795671606) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1062946280693907596) (lf 1130534361642156102) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 66526963769369) (lf 3522881)) (node (node (lf 46732801187861) (lf 131955623329876) (lf 46732801187861) (lf 46732801187861)) (lf 34638710399003) (lf 15369789603) (lf 3506557)) (node (node (lf 102265051635858) (lf 1130525561388253192) (lf 102265051635858) (lf 102265051635858)) (lf 15369674949) (lf 1657386792259289136) (lf 6862999529118679597084)) (node (node (lf 124256223805603) (lf 1130534358689366042) (lf 124256223805603) (lf 124256223805603)) (lf 7449731147) (lf 1941725) (lf 9150395803058917769260))) (node (node (node (lf 80999653353768227677749252) (lf 131953610063926) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695672361) (lf 666607513118081032) (lf 62125695672361) (lf 62125695672361)) (lf 15101272217) (lf 3244369)) (node (node (lf 7822230220957885309074) (lf 131955757547606) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4094124061) (lf 65428391780423) (lf 6641584554839210524696)) (node (node (lf 990879889489084556) (lf 1130525561656688652) (lf 990879889489084556) (lf 990879889489084556)) (lf 15503909063) (lf 111830139851395718072385586) (lf 9150611967044938924060)) (node (node (lf 1035920284480454790) (lf 138000520839204) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 101553901350691461298487312) (lf 3211529) (lf 819754095341912116)))) (node (node (node (node (lf 1335429) (lf 8265105214304626065460) (lf 1335429) (lf 1335429)) (node (lf 11342758024) (lf 1130514568553513002) (lf 11342758024) (lf 11342758024)) (lf 9003002018649834406036) (lf 3162395)) (node (node (lf 1695903) (lf 131953878499386) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 8191327230915257237530) (lf 1499191) (lf 1499191)) (lf 52232909938767) (lf 3424613)) (node (node (lf 48929945329673) (lf 131956428636256) (lf 48929945329673) (lf 48929945329673)) (lf 4228259873) (lf 58830516477995) (lf 8855355973274968883224)) (node (node (lf 1318945) (lf 137999044263958) (lf 1318945) (lf 1318945)) (lf 113813212455107) (lf 7986798679) (lf 8412535045109425029160))) (node (node (node (lf 10000343173) (lf 1026919678201331764) (lf 10000343173) (lf 10000343173)) (node (lf 12483649698) (lf 138001460625470) (lf 12483649698) (lf 12483649698)) (lf 1108007568621101254) (lf 3195179)) (node (node (lf 11879456905) (lf 117661971955796) (lf 11879456905) (lf 11879456905)) (lf 991287) (lf 1153045214564942040) (lf 3375481)) (node (node (lf 50029725442067) (lf 138001997799494) (lf 50029725442067) (lf 50029725442067)) (lf 15235342531) (lf 13503521126143666798638) (lf 9150620972045170425880)) (node (node (lf 1008894837821505680) (lf 137999044345882) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 990904631520952460) (lf 2056315) (lf 126455112319016))) (node (node (node (lf 10268778629) (lf 954863183674900534) (lf 10268778629) (lf 10268778629)) (node (lf 3288719399) (lf 138002266128458) (lf 3288719399) (lf 3288719399)) (lf 119311441764505) (lf 3227975)) (node (node (lf 99516339626131) (lf 14362034262) (lf 99516339626131) (lf 99516339626131)) (lf 34638576050203) (lf 13134604253569890156580) (lf 1116991671687872523)) (node (node (lf 18143888236557) (lf 137998104707084) (lf 18143888236557) (lf 18143888236557)) (lf 125907840311429) (lf 140753663541424) (lf 8412526031313100505116)) (node (node (lf 88253503491431971867082756) (lf 1130500274231050272) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 13893198023) (lf 17248952545) (lf 112161729380396))) (node (node (node (lf 112711552868493) (lf 954865382698156090) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030833321) (lf 8191327221019652587528) (lf 132503030833321) (lf 132503030833321)) (lf 52232909905947) (lf 3424597)) (node (node (lf 84022336846697872777953286) (lf 15033172058) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4094074925) (lf 131407143297191) (lf 92369177608216)) (node (node (lf 2214846491) (lf 1130488178797658132) (lf 2214846491) (lf 2214846491)) (lf 14564237449) (lf 2023635) (lf 1116978477548781596)) (node (node (lf 22542605918217) (lf 138003608223780) (lf 22542605918217) (lf 22542605918217)) (lf 6107603027) (lf 3178765) (lf 837768493851426868)))) (node (node (node (node (lf 1597575) (lf 117659824472116) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 138000118644778) (lf 32438747504683) (lf 32438747504683)) (lf 1761367) (lf 3375389)) (node (node (lf 2214731789) (lf 117661435084876) (lf 2214731789) (lf 2214731789)) (node (lf 34638307680295) (lf 972870983906312228) (lf 34638307680295) (lf 34638307680295)) (lf 123160269340878) (lf 3391851)) (node (node (lf 5972893705) (lf 131956697071716) (lf 5972893705) (lf 5972893705)) (lf 1597507) (lf 13355992207350703931434) (lf 8265096191712208519192)) (node (node (lf 6509830169) (lf 138000118136854) (lf 6509830169) (lf 6509830169)) (lf 13826089154) (lf 16712130775) (lf 918826689000734760))) (node (node (node (lf 73735) (lf 9150620987438333214772) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 1130534361105285182) (lf 24741897609229) (lf 24741897609229)) (lf 66526426882133) (lf 3178801)) (node (node (lf 1812111379) (lf 9150593983432754987092) (lf 1812111379) (lf 1812111379)) (lf 991285) (lf 1153045214564909216) (lf 3506553)) (node (node (lf 85231410240267290920763402) (lf 137997836271624) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 55531042086981) (lf 16040902862) (lf 10201415704)) (node (node (lf 2617548835) (lf 1130507970409906202) (lf 2617548835) (lf 2617548835)) (lf 1062970472097415308) (lf 2056379) (lf 136350717116456))) (node (node (node (lf 11342651529) (lf 100062672404534) (lf 11342651529) (lf 11342651529)) (node (lf 4228243499) (lf 16845176912) (lf 4228243499) (lf 4228243499)) (lf 16711885015) (lf 3195211)) (node (node (lf 117108525703317) (lf 8855446079352376918102) (lf 117108525703317) (lf 117108525703317)) (lf 105015911211163) (lf 134156258156740) (lf 1008923970718318603)) (node (node (lf 10478020867438799962132) (lf 1130494775330652172) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 12027664488512300269574) (lf 958547) (lf 98966515908636)) (node (node (lf 88859811084653856798556166) (lf 137999447359520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16040714439) (lf 3219847) (lf 8265105209906579554348))) (node (node (node (lf 774704907479523460) (lf 117660227125306) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1080961228892078224) (lf 972854491232206860) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 12765696389844703002650) (lf 3359067)) (node (node (lf 1253401) (lf 15435874394) (lf 1253401) (lf 1253401)) (lf 4228341815) (lf 1108012517094375590) (lf 7527082313574408159256)) (node (node (lf 4228112411) (lf 1130494775867523092) (lf 4228112411) (lf 4228112411)) (lf 14497136776) (lf 1126035163149254866) (lf 6641602578033813061672)) (node (node (lf 3288670245) (lf 1130500274633703462) (lf 3288670245) (lf 3288670245)) (lf 14295916691) (lf 3293453) (lf 8412634130898297126964))))) (node (node (node (node (node (lf 548871) (lf 954862083089530932) (lf 548871) (lf 548871)) (node (lf 3288670217) (lf 1130522264866586662) (lf 3288670217) (lf 3288670217)) (lf 48933972254741) (lf 3260687)) (node (node (lf 385035) (lf 12482986042) (lf 385035) (lf 385035)) (node (lf 1482805) (lf 720657309608706068) (lf 1482805) (lf 1482805)) (lf 14832804045) (lf 3277151)) (node (node (lf 48930482233367) (lf 16643981402) (lf 48930482233367) (lf 48930482233367)) (lf 12819316918) (lf 66527500754985) (lf 8412526029114077249560)) (node (node (lf 10805829787) (lf 1130512368053829652) (lf 10805829787) (lf 10805829787)) (lf 58829979623499) (lf 2040053) (lf 7896017203845363302440))) (node (node (node (lf 1089541) (lf 12080332852) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 138000521101360) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 52232641372183) (lf 3211553)) (node (node (lf 3288604689) (lf 13691076684) (lf 3288604689) (lf 3288604689)) (node (lf 135252682399910) (lf 8191327257303536304202) (lf 135252682399910) (lf 135252682399910)) (lf 53332690018385) (lf 3309935)) (node (node (lf 118757994471572) (lf 16107044970) (lf 118757994471572) (lf 118757994471572)) (lf 6644359235) (lf 15906676909) (lf 117657945423896)) (node (node (lf 88521223381137) (lf 138002265882646) (lf 88521223381137) (lf 88521223381137)) (lf 44535388872717) (lf 2039929) (lf 8265105207707556298792))) (node (node (node (lf 1368199) (lf 131953475846196) (lf 1368199) (lf 1368199)) (node (lf 11068316686594672459788) (lf 138001997496390) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 66526963769429) (lf 3277119)) (node (node (lf 115459056894099) (lf 126458065109076) (lf 115459056894099) (lf 115459056894099)) (lf 991257) (lf 7181492323) (lf 3416479)) (node (node (lf 102814874558611) (lf 1130512367248523272) (lf 102814874558611) (lf 102814874558611)) (lf 14295867589) (lf 1657386792662138960) (lf 9150341751067296202780)) (node (node (lf 11476983971) (lf 1130522264061280282) (lf 11476983971) (lf 11476983971)) (lf 7449747535) (lf 2105581) (lf 8264952087519248678956))) (node (node (node (lf 614411) (lf 126456051843126) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 138003608305758) (lf 1450033) (lf 1450033)) (lf 14564368537) (lf 3490125)) (node (node (lf 117108525670533) (lf 126458199326806) (lf 117108525670533) (lf 117108525670533)) (lf 499771) (lf 57731273252903) (lf 1106026)) (node (node (lf 86322065875085) (lf 1130512367516958732) (lf 86322065875085) (lf 86322065875085)) (lf 15503777987) (lf 1007699) (lf 1116978477548650524)) (node (node (lf 127005875314855) (lf 1130534359092019232) (lf 127005875314855) (lf 127005875314855)) (lf 62128917192721) (lf 3482023) (lf 125355869110316)))) (node (node (node (node (lf 548899) (lf 954862084163272756) (lf 548899) (lf 548899)) (node (lf 96768366002312) (lf 1130507971483648042) (lf 96768366002312) (lf 96768366002312)) (lf 12544308436063486509076) (lf 3227927)) (node (node (lf 1695889) (lf 8855473085556978401338) (lf 1695889) (lf 1695889)) (node (lf 3557072917) (lf 8191327227616722354196) (lf 3557072917) (lf 3557072917)) (lf 53332690034775) (lf 3490145)) (node (node (lf 18143619751945) (lf 126458870415456) (lf 18143619751945) (lf 18143619751945)) (lf 4228358193) (lf 61030076801099) (lf 98966247473176)) (node (node (lf 14966579355) (lf 999880489391865876) (lf 14966579355) (lf 14966579355)) (lf 99740291179273090748661770) (lf 2023543) (lf 9150395800859894513704))) (node (node (node (lf 4630585349) (lf 9150593965840568942644) (lf 4630585349) (lf 4630585349)) (node (lf 11544125602) (lf 1130511271360757822) (lf 11544125602) (lf 11544125602)) (lf 999917878962176198) (lf 3227943)) (node (node (lf 10805715085) (lf 8412679184486756958292) (lf 10805715085) (lf 10805715085)) (lf 450613) (lf 1585320401457315872) (lf 3359091)) (node (node (lf 1269787) (lf 137999850315814) (lf 1269787) (lf 1269787)) (lf 15235326147) (lf 62129856929871) (lf 123155503644696)) (node (node (lf 725166411895472272) (lf 16845176854) (lf 725166411895472272) (lf 725166411895472272)) (lf 112713566560397) (lf 1153058410315284696) (lf 1008898682622050344))) (node (node (node (lf 9739988966106397196292) (lf 112162400469046) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129753983303820) (lf 138002265931850) (lf 129753983303820) (lf 129753983303820)) (lf 123709622509781) (lf 3547567)) (node (node (lf 86321931657363) (lf 136353669906516) (lf 86321931657363) (lf 86321931657363)) (lf 33539064422427) (lf 57731139018789) (lf 3539325)) (node (node (lf 102265185853586) (lf 137997836943368) (lf 102265185853586) (lf 102265185853586)) (lf 14295801989) (lf 140753663541484) (lf 7822230220953321111580)) (node (node (lf 55528357437477) (lf 137999446999072) (lf 55528357437477) (lf 55528357437477)) (lf 6375989319) (lf 1153058959936815324) (lf 98967589650476))) (node (node (node (lf 81000833945388945089052676) (lf 136351656640566) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583703085) (lf 7969660047360073564168) (lf 7583703085) (lf 7583703085)) (lf 136904298930329) (lf 3342673)) (node (node (lf 7822230218758660702340) (lf 136353804124246) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 499765) (lf 65428391780391) (lf 8264898033328603856920)) (node (node (lf 990878240020267148) (lf 76974069186572) (lf 990878240020267148) (lf 990878240020267148)) (lf 8486466157489704943750) (lf 2056437) (lf 125354795368476)) (node (node (lf 1035927981128999046) (lf 138001460477988) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 12396716473473078771728) (lf 3227913) (lf 100067638165556)))) (node (node (node (node (lf 1597573) (lf 8412679166894570913844) (lf 1597573) (lf 1597573)) (node (lf 96768366002312) (lf 138000118448170) (lf 96768366002312) (lf 96768366002312)) (lf 9002984002601856041108) (lf 3195163)) (node (node (lf 113260302041222) (lf 136351925076026) (lf 113260302041222) (lf 113260302041222)) (node (lf 4228309031) (lf 882793493264105504) (lf 4228309031) (lf 4228309031)) (lf 12913153249393756454942) (lf 3457381)) (node (node (lf 5972893717) (lf 136354475212896) (lf 5972893717) (lf 5972893717)) (lf 499761) (lf 13355992209000575549514) (lf 9150503878454858579992)) (node (node (lf 2214830105) (lf 137999446966294) (lf 2214830105) (lf 2214830105)) (lf 113263389532354) (lf 7986798647) (lf 100066832859176))) (node (node (node (lf 10000375941) (lf 8855464075059188760628) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 1130522266477199422) (lf 1417261) (lf 1417261)) (lf 1108007568553951430) (lf 3244331)) (node (node (lf 11879587985) (lf 1117009263874228308) (lf 11879587985) (lf 11879587985)) (lf 8120623145) (lf 1013431976714764448) (lf 3408249)) (node (node (lf 50031738724379) (lf 138002266234954) (lf 50031738724379) (lf 50031738724379)) (lf 14161633475) (lf 131957436235982) (lf 126454038577176)) (node (node (lf 1008894837821472912) (lf 1130494776270176282) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1062962225558880396) (lf 1007723) (lf 1116985074618548264))) (node (node (node (lf 92919001391241) (lf 116560447045686) (lf 92919001391241) (lf 92919001391241)) (node (lf 4228259887) (lf 1130534361910591562) (lf 4228259887) (lf 4228259887)) (lf 15101272279) (lf 3260743)) (node (node (lf 117108525670547) (lf 8412724221582542372950) (lf 117108525670547) (lf 117108525670547)) (lf 32439015923739) (lf 134156258156770) (lf 12080701492)) (node (node (lf 33537319477275) (lf 1130488178260787212) (lf 33537319477275) (lf 33537319477275)) (lf 8412670172895966150788) (lf 140753663525040) (lf 810733701947621404)) (node (node (lf 1368103) (lf 1130507970812559392) (lf 1368103) (lf 1368103)) (lf 14966972619) (lf 3162371) (lf 8265096202707324796972))) (node (node (node (lf 112710479093893) (lf 9150539925943575281722) (lf 112710479093893) (lf 112710479093893)) (node (lf 132503030833297) (lf 972854491231846412) (lf 132503030833297) (lf 132503030833297)) (lf 52232909840411) (lf 3473749)) (node (node (lf 84023517438318590189256710) (lf 1117018059967332442) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4094074909) (lf 135805189808295) (lf 6641602569237720039448)) (node (node (lf 2214846487) (lf 720657312494387220) (lf 2214846487) (lf 2214846487)) (lf 14497136836) (lf 2056419) (lf 10469851164)) (node (node (lf 26940786663433) (lf 16845176868) (lf 26940786663433) (lf 26940786663433)) (lf 6107619411) (lf 3195149) (lf 8855274923874838855732)))) (node (node (node (node (lf 1335443) (lf 1008905279020679220) (lf 1335443) (lf 1335443)) (node (lf 58827026571307) (lf 1130534359763107882) (lf 58827026571307) (lf 58827026571307)) (lf 52232775720983) (lf 3391773)) (node (node (lf 3288473613) (lf 13690945612) (lf 3288473613) (lf 3288473613)) (node (lf 34638307680279) (lf 972874282441244708) (lf 34638307680279) (lf 34638307680279)) (lf 123160269340830) (lf 3441003)) (node (node (lf 88520954912905) (lf 136354743648356) (lf 88520954912905) (lf 88520954912905)) (lf 4765294659) (lf 16175177957) (lf 9150539907251877609496)) (node (node (lf 87046200935750735069642768) (lf 138000520839190) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1679437) (lf 16712130743) (lf 7896161319033439420456))) (node (node (node (lf 188423) (lf 126455917625396) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 1130512371275055172) (lf 26941055082509) (lf 26941055082509)) (lf 48934106603545) (lf 3227961)) (node (node (lf 1812127763) (lf 123159530176596) (lf 1812127763) (lf 1812127763)) (lf 8120606761) (lf 1153045214430691488) (lf 3187075)) (node (node (lf 85232590831888008332066826) (lf 1130488177992351752) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 14295802051) (lf 1974385) (lf 9150666008041444212760)) (node (node (lf 2885984291) (lf 1130511268944838682) (lf 2885984291) (lf 2885984291)) (lf 1695823) (lf 208915397509180) (lf 6862999537914772619308))) (node (node (node (lf 6198790635083801870468) (lf 12214550582) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7449468971) (lf 138004682096720) (lf 7449468971) (lf 7449468971)) (lf 14564384921) (lf 3244363)) (node (node (lf 99516071190661) (lf 9150593984532266614870) (lf 99516071190661) (lf 99516071190661)) (lf 137451705688234) (lf 1892455) (lf 1035945568885194763)) (node (node (lf 10478020867438799962124) (lf 1130496974353940492) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 12027736546106338197510) (lf 1007735) (lf 819740900128636956)) (node (node (lf 88859811120682653817520134) (lf 1130522264463933472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 16040845519) (lf 3252619) (lf 117659287601196))) (node (node (node (lf 918820095555379332) (lf 1008908577555562554) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 131953275011216) (lf 8191327223218675843084) (lf 131953275011216) (lf 131953275011216)) (lf 12765696388194831515674) (lf 3391835)) (node (node (lf 13745439023113) (lf 131948912394330) (lf 13745439023113) (lf 13745439023113)) (lf 4228309039) (lf 9076870067985174806694) (lf 7822230218754297856024)) (node (node (lf 6375596059) (lf 1130496974890811412) (lf 6375596059) (lf 6375596059)) (lf 14497120392) (lf 991349) (lf 6862963506918730334248)) (node (node (lf 26940786647049) (lf 1130507971215212582) (lf 26940786647049) (lf 26940786647049)) (lf 14430134467) (lf 3326221) (lf 918833287144243252))))))
set_option maxRecDepth 524288 in
private def p25428 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f4080810512f22d2459d45dd807e03d407c800b017e109c2ee89c115be270a5acc95912aa25b44ab80a7007e04141e98b57817e2b625aac04d000203d25a9c031000e16f44b0809d16a306241844b49806a017a04ec25f00ca16f44ea8309013a05cc0c8818d133e28a44dd8b47820a0f4c0aa87e096872cbc0454b3b807e26cc4a080bf0146042456ccad901152cce18c89e2966326bc08289e4965f183c58bc6b30c092c4618c89b295fb0c644cb4ad98c0e2b6407a4207840e24fa4a8c17b02fe26b24a4c00506bd251628989a683fb018c03289b8815702ac0518948800f16f40038308815305a45864007800e170c10e824b008e00c42e285770ae202340b98191031a06240fe806504be251405481f303da2544019805f00fa05ac067802506ce13e24a2c9ed133226d44e789f5014e0f4c3c081050fc11e060a8815300fa00dc4bd40a9806208740fe825f00ca06240c6819102e602342e1824b0f0227544dd899f14520f4c3d78945006601f40a881050fc202a451347e1807e2cca3d7c03f005a0284081804d01161e6e58885ea8f0300c410e81fd037e06240c6819102e6170c12582390f3616f418382950f011e6e05380ab13b91e0612f8065063226cc4cb89e3017e00fc1e985dd0116276c3028adf0bbe2764307842701f507f60c4818d032205cc2de8a0d1372267450d89d304b2018c05f803f07a6029c04586050bbe183c5a18306800f170c10e824b0062005400f8023165e1e0459b808d012a05cc0c88189010201f41ce839f02a21e6c00f8b2f00ca097c3d7800703fa26ec5148a25017e0f4c23b851307222cc409f45dd84be01941e685130fc2089c31a85dd0c06022c05389b308ee278a003c9ed136a273c4fa89f3017e029c003495183fa08044a247af933e07f44cc47818b7a1e040f283068f371ebc4ce4781802a170c10e824b006216f43c087b90f36267459d8081073e2bf4011839d003e2cbc10e89b902f60054023807d012e05440c881890f5d1e6e2de82210f351ebe4e98a0d1372286c50a80a704b2018c05f800787a611dc003421d8b7a1e62018c5c30b7a0874590803104961e660e38234806316f41838b4716422c7c4f38b1713f20a544d8803f020a2d2407a860d0bb217ac018820d12a200b4050804c8063297c14a89b1007e2c7c4f38b17020a2d2407a860f0bbe18145a3821d0062092450f80650b8a17042de80a90612064453484bb161612ac04587af04461e625a7c4df06c52d362de8b4b831a0c225a4c0b9017e2cbc4e64b4793f2080c5354b45852a0c1a5a1c295020a03d2590c5bd16412d060bd80f4967f059459a4615808a017a018c21d0b86093c4b8821d163e279c04e8b1700c208dc2de823513f2007c0118031165e27340aa806d0bea176430a8309012a06441ce8a691362295c05f8477027d2cf62e18250967716f459cc08d06112b0e1e08a5e8cc30e7c56f83af149a290c52f804307860c7c2f08a6907ae128425184a5083a2b0a30dc6bf0ca117861e1804302fe022c30086050bb2177c334865507d2123c1ae4007827e185c30d85dd0bc2180c330808b000e0e3210ec21d163f062459b4b1d852a0c3210ecb1f1632287c4f38b17166e02340c8818d14d226c44e68b0b020a2c3c58e821c9663186c3528660843b00fc03285bd1662022c10e821f11252cc605f803f16612cde2de8308966b16f40a54b33817e022c598c6010c0618142ec85dd0bbe189430b860f033e04fc24780f6965f06345824b2d8bbe2cae2f7805296531844593c6a50c612c9607a804d1647183435f85ea963f1f8c2de8b1f06112c865818306963f15e42b88191031a29a44d889cd08ee295c56f8a4d086e109c3ef4b1d8152297a34ec6c70d392c6e319808b0bc6182258cc5bd04612c5e0bb89b0962b07040ed4b13811618f4588c6bf0c012c3e0a8815302aa264c4b88b0d806e01f2585c3cf07962c265268adf14ad2c1e2e085710ade16b2355c5490bcf179c35540b38166017a582c5bd029d2c0e2b882aa960316f41834aff8b7a14f457ec09506112bee2c58347090e104a0e4c1c90af92be62c386bd88ca16aa2f4c5e90d79036e06d8af78b1a0a4a2d8c58708ba16c257ac59f15e7161c2d84af18b0e0fe42298af095df036c5774af181d21052577c58705252bb62c583f908aa122406e841495d7162c071829295d30fd420546b18d6215b2310c6210ceb1aec33a4ae78b0e166c2d64ae58ce219f6368867c8d6b19f436886b495c7161c2d542e18b7a0b82570c6b90d761a3256fc3d506620e722d9c5d30b650b962de82e495bb023c04a81b095b7195c56cc6a50c212b5e049802495ab16fc34a86bb0d912b4e061840295a315cc2bd8430959f166c2d84acd87820fb2196c32d065e15f20dcc483077906ce0dc808d03652b2e23585b29593161c2d94ac78b7a224a562c0b704fd2b0e1ae83e91583194421ac6bf0cd110be21a8575085d127e2c684dc893b127c04a849c957f122c2e74abd8b720e1c55dc47b0b7e19f455cc6d10d851a4e3638692956f16e41208ab58b7e18e435686ca9567120c2e748dd8b720e1c23f48bb818603140b548b1916222ec21e88dc9163110422388b08a630fec1fe80248a5f14bc298808a956309bc2a64aaf838e07c2556c5b9091e0fdc23d4aab84de09022d4c57f0b51) (q (ReplayFast.packedGroup 6 0x2d364ba895496230f2c1e789a715be2692043c187031a00f42de82a11736275c0508103009a17ac2f686bf0d82180430685f71622021c12a825b1442283c58c8975046a08dc4b1801f00da05440a64b11831a061c4eb81030142063c51c8173007a2c444c180bb01ee109c5188adf1466019c1e5808a962306340c389d70142063c51c8173007a059c4b1806101162c0e1e583c5079e2dac5194b0194420a844cf4ae9939a0b5450f49df873a28924bdc6490cb525d62de8249046110d6045843507d1254e04583ef086b10d4300493f8142026c4e88b9f12b91ee650682d5144102ce07f80b2820f041c3dc48db85aa04f239cc03d01361ce23b9c02b12f51ce6036804f16ee17e2339c0bf01e9107e1fb848f08f90b662e285bd04f60234058814b160a03040b84115822a042c4b94293846a093a103c60901160f141e583cf16d6276a090c5bd0296171458280c102e201a44a989730167043c4cb405f80be19cc2b885bd16960aa202fc2d900be26ec10380b31366048402f89bb052625d416c81f30b8a17042e18045006a2e040b68b87138a27342a985450e72065c3b940b382420a4c4ba82d903e6236c49f8045006a02ca090c05f13760a4c4ba82d90242047c103412180be2c444dd405f852625d433982d903e615c44ef8045006a02d402f8121083e0aa24efc8db127d271e30886a50cae0d822ffc6490bfd107e4e385c50ae217042de8579163e26cc1848191132a272421884b9083d236e46d89ca8bfb1a242fe4941805a26d246dc20b05b10a4e16c82b9019215bc149884290bb16fc35b86c70d891f462b88579086d1e6e045811b8f36013a083c107132e046c49e41078216041c4a047b99356277c081894a883f107c25488da8d730c8c1ae45e98bd219e233fc6c70cfd19ce16c82b110d519c635d86b885b30b643dc46418d8e19ca16ccb0105b21904338885d0fa22ba44eb4aff873a28ca574c31914411f462de8187029e2cfc00f80c1046a15bc2b885c3049a0aa414987d1055e1f2a434c235141d21762b887ed855216be2d78ac68ce30b644dd8641062226f2020c0410b7a2c540ed8b471371190616c8b4d160626ea16cc5bd05b22d2c16c85bd060e0b642b882ab0b7a0c240c889c9132a05cc58f89b3041a2bfc10e89b5127e00c44dc81fd07a6097c3d742d98ae20aa456382d90b5f0bf443542d98ae20aa45638ba110ba24cc173856f0ae216d42e0829113de1fb41478289057a0aec16c88690e2219042d784690da210e442a867115d12e862b785710b820abc15a829117552e761ee853a96032b1c2de8b01169615bc2bb85c3174a26d2580cb9d17422c045d6829517520a6c4d04baf94660f3451e4bad852a2ea44ff89ef052a2ea44d082370ade16f41488bad160a061c11889d7141e041411c823d1442258c10681670246260c1478708975b15bc1488295175215c42e080c113060a3c15a8bab8b5a21025d4c5bd031a0c32580cba1137a0a545804ba7805e01425d2c2911086135c0e9891a97470c444dd4ba185fa0bec5ce4b9f830e2cfa5cec571055221aa0b3c5bd02cd2e6e2de80290056258c4c181678182059c0a640a9815e02a24a9c10301fe25e459f8952973326e428989c2972f17042e183df17092e4605f8b70960716f41838b9116052e562bb8571172713f429e4b9184ce2bfc5994b8f8646004257fc5bd060e079c57f4b87806a2e1a5b9c3cf07962dca5c6c1ff13d12d660568b58971702345864b8997122e2c4a9815312ad2e2e0ad815512e92e264bc89b302b225625c3c0450b82170c02f808f170b155c29d4b6996d226540ba89969707274c0bb899c970302b402f4b7f96d6293a5beca1515be284a5bdc041162a07842788a12928726744bf894316f303fc07a4b778d6617ba5b3c04103ee2d9a5bac51314052dce5018adf14012dc601f808b165e03ea5b7c41d084e128c5044b6d8da219025b5cadf148d029e05380a312812da60bb817b13652d9e015804c96cb16f42b8818916c70aac1864b13940613c45224ab9962609c2357c9b7138613c456f89c08adb15b42df8ab90d5d2d862968902962f2c5c3174b5f8c021afc2fa4b5d807202025acc03300f925262de88908bb300a42f1805103ba17ac00785d90ca20d7a47dc3cd07a229122f2c65b0116179430545e38c5a18cc2ec85e30bd619644a445df8bbe223e302808a815702ac12c85bd03fa26e45098a1712860f442a288fb111e04e45a9c08b0c0218142ec85df0bd619544a4c94900a12d1e0dd8234967b07040ee4b3b86460d7a599c00716410d8e191842706c52cc600f823495fb01042de81db162a06ec11a8a0c8bbb2cfc4ea409f879a0f4404eca2515be288a003c5bd16a600c45a38b3b000e16f45a88b3d0b7a0c1c18482950322063404f809d12c1027e12f806503e62d6411d809f16662bf41e9803f0116180430285d90bbe18f430782710bba150c5984b5b95be29225a3c007167a2c64018895f163e2d1a5a9c17306112cee0038b3d163200c42de8b3b12be2d445a34b498c1e03d25a3ca0d013e018412c85bd13a60c240b98191031a267450d8b4713712cee0188007167a011c2de806504be2d4c58f830706120a540468173032206345ac8b3307a6027c11d8afd007e097c032808b0c0a177c3078b3b01ea177405f89c89677) (ReplayFast.packedGroup 6 0xc7420e839d093a28cc25f8321064628bc1b88a3085ff16f40dd81c110d1094e30c86170d661b04307862701ee067e0cf81df883a129424e418f8b7a053414a8307053227fa0a6c1030142021c0b9803d029a26dc339860d0d7e17ac4f48167805a0804026414d810e059c4da81030142021c0b98095007a07d40de89f70be6098c34489cd0c6605320b3c03d020605cc33986110d4a18c430686bf0bd6028404a862913ee01341318003005a27e40a6c1df09be14f2087c53d1459029e04381f51369021e04a85710b7a06340c78187010e2ca417f80a7055a24fc4ff8a0913a22eb45d989fb163208d411b801f004605341ce81511406019c18a885f13fa043c4ba86a512ba17ec03640a79652061c0c78095043a0c4c05d8b0b014d02ee2e285710b8215e4032806713a628545be8adf084e10dc25d8a1709561b72053c313043a0bfc5948187031e06340b9803d014e283c4e980a10206059c045860501761acc0008b4882cf08744e980950b8a15c42e0857904ca287c29e84f50976285c21b8a130956109c47040bb9652061c10e89d3020602840c68a0f06260bfc0b9808d007a16f430086050d7e1acc2fa85eb0c1e013407a81f301720c540a68a0d02a209ec05d823700d9029e594810917720bfc594818d02e600f40538001173603d412e8b42814f2ee418982ff165206340b98095012200f42de80a7029a007c01080b9073a03d430686110d7e1a942f586070cae013404581f304ba097c0f68a33147a137c27a83631461029e0c3804b02ce029c0c68167043e054418982ff025e017c0b9803d0116181c05d86a50e72191c11d82210606288210fc25d04a628820b3c313165204bc02f8187031e06340b98095007a17142b885c10b7a15e410f8bb90176022c12e825f0446275c51e853d09ea12ec51a8437146212ac213887a81770bfc5948187031a05cc01e85710c0a181c35986a50c1e03d405d8167021e0aa442f416792b2059c4bc4bb9830e2ede0508bb5814a277210fc151025e017c0c38173007a026c39c8237043e022c30086bf0bd601340f982d88627061c0c7818d14720c4c4f142ff9652063c0c682ff053228e25b9c09507920f345248a6916ab13d429e42ff810e061c0c68173012a00f42de8b55127e27fc4e88b73175a2ecc4fd8b19046a08dc00f8023029a0e740a88a0300ce0bfc36085f700da25744ba831513f90bfe30182ff01152ece0438bad16e62ca40c389d1020606344ff893f02e600f4032825d0f352eb6014802b12ba059c4be4b55812a2d54585c3d3078a0f3c5858bab8a7a13d45234b559652061c0c6803d16aa194435f85eb175600b45d689d70142040c026820514752ec61328a1e975b0a645944bab9652063414c89ee975314ec2e085c30aad2d5614a8b29031a00f45aa8299169d2e9604a803d13e62b7c1ce89f1063a109c1ae4b4f812a02445198adf073a28c4011831d084e2d3c0f84b9f884e21f25aac21d165204bc02f818d16aa144c5c0c299141d2d5614a8b29031a00f45aa8b81173e137c1b18ba509ea0a645184ba5853228f25cfc0950a7a27e25c0c067043a2ca40c3818d02e602545cf853d00ce087401e84df06c613d451889d91702284a5cfca3d13ce287c5c0c25d0f5d2d56048803d03e607bc26f8363168e27e41028a6a968f13d44f8820514952ca60c689a1030e17c6189899683af137c0f640b389560fba043c187031e06340b9803d010e02cc4cb89a1135a02841308b1103ae2e0404586050d6618bc5c385bd162a076c5a3899c83af063405989a1030e265c18a899e8167061c02581d70166029e05080a713a902ce0eb80b3040f07dc0fa89ec8167021c0c3818f02e600f42f8826113ee02cc081897913c6059c4ac8061164a18cc3448206964b16f458a81db168e274a4fbc03d0be61a2431981db0016000c59241d7810e061c0c78173007a16f431485f104c227dc0eb89e3020617cc3448633162a076c5a38a1a8be700f42f9861316a927de31485f104c2021c0c38173007a028404d895902ce25d44bc89d301fe02ec58a8b2901e9075e31485f104c2021c0b98095007a075c35286070c62076c0f0800909be022c29e852f87a62c2a0ebc6290be20984043818d0ae2075c156812f00be061c0b98095007a27dc08787970db62e7c13a853b10da279c296852f17432c5c0f04b9f8b7a213458c87d30442274a4fbc087031a15c40eb82ad10bd17c6043818d0ae2075c1568187031e00f45cd89d714720284081804d0be21a94087885e8c5307d40fd89f683b3276c56f89d8821f18a43088173007a16f408180f501f202e4247814d02a2067a043c18d021e0a84043815b83f628ea087c187031a265c4d0810f062a2c02087c18f135a2c440c689a104c2061c4cb80a102e6025401e85bd1702022c30086bf0bea043c4aa802902b602cc4b980c1029a0544037839f0732269c1d189a882b7043c4aa8029031e26b4588818d134209840c38997014205cc01e8b810116180c36085db0c021afc2f585f5025e017c04685bd009a07cc0ec815b029a05440368385846e09ea0adc187132e025401080b901820e740088973134e0e140ad806e821f063c4d68b11031a26841308187132e02840b9803d1702022c30086bf0bd6059c4b9802b021e01345c3c1f513312e060328061133a))) (q (ReplayFast.packedGroup 6 0x195432b86b30d4a1814308808b04ba26e450d849d133a107408180bf01ed0a9601e836106be1074191849d05491e4e08780950a7a137c0438041043a07f40b987928f3b00f404a81730082087404381fd0a7a137c08787610a7614fc0598793942e097410583188ec319b433786b30c921954305835f01160c74191825d0db70e7450a430783fa26e44e2825d0956254a087c0950a7a137c0208359010e08740fe81730b8a15c42e085bd0af2043c02f89bd1372272c4e28189032226cc25d8437132a272410584ab084e0c64111887a821f025429e84df02e60c1c51d8189032227944d7810f14cd0c1e04a853d09be05cc01e830706261b6c4d080bf084e0d8432b86a50c221b7608480f68db705cc01e8189132e042410580bf084e014c59180f68627041c51c818913c50c1e04a853b0a7e14f426f8173007a0c1c0c889a1146a040c05f831306be194432b86bf0d4a19a430883ef03be03da189c005001e0c4a183c0950a7a137c01e83070232082c02985eb0d7e19441af832305490c1e04a853d09be05cc183810f817e043a183c0950a7614fc01e89a90956046410583ef00a62ddc336410f807a040c087409f8082021c0b98095007a0c1c4dd809f144206240c8800713aa267c514853d16aa040c05f84df14460f3c087c427138e03da04fc307012a17042e1810f013e2e14516410f808208741838a0d010e26ec16a80950b7a043c5118adf144a2d54516850f8a26224a214c2f90ad90f4e12e82d5001a003c0a1838b0455043e0438041043a07f41838a0d04ba05cc01e808b0c0a1acc32a80951456043c1af831d0646277a087c09509be138c0874307812a17042e18b85060d08261048319807a2d4a053c3cd014d0c1e01e808700820c64003821d0c260c4418342a5812a00f45298adf073a292418e835e814f029c1e986da853f0a9414f856c884702fc23b850f028612641698429084615b236dc3d1031617c232ccadf14a50c1e10e81fd020e26f451e8a0f1472268405f83070c6705cc581808b0c0a1acc32a8a33169e2b7c14a8a310c53109c5b8422780820874507808703fa025401e802d037e0044113831d0a262bfa313c1030ce5186647d8a4d0792295a309c21f04ae283a2fec2d510fd17ce2f9826304ca27fa2f9ca0b04c228f22f8cb5b14a5139604582a38c021afc2f58050853b1094210856c85370a8c0ecc29d0ad90536289888280830764020808702e600f44ca899b135a018c0a68b11053626744cc81f50be226c413184e50bae028c04d8b4d133d139627289ae8be30104043899503b226b404a85bd0536267411a8023073a269c23b899b133207d41188b11029a018c0b9803d0b8a170429e853b09be10d42eb826104aa26844cf8b6504ea265c4d484bb09561ea22ebcb1b03b90a6e02081d9135a2c444cd814d010e26540318173012a00f412d829b136214f426f8b8703ba18cc3448609011610d605289a8853701044cd825b03b226b45888087132a0a6c4d3830788ee0bfe28989028537053404a803d15be0e744d2831d09e20d7c32c86890c6607e40ee41d9808206444d0818b0be105362de81bb038208d44ce40a7879a0f440ec4041829a021c0208107014e26f45b289b2820f062c0c889d6814f175c0fc814d0082029c2eb8571020e0ab414d82ff017e05cc01e830703b618cc344861301f6109c5188adf146611dc42f4307812a17142e185bd04aa096c1318a21141e28f411a823112ea14ec011896304ea0e7451a83b914660e8c3c94107817e175c0a68095007a17142e185bd16ca0c1c14a810713b611dc21a825504b6098c4ea89d313ce2c644ba853b12b209d44ee83b907461e7221ac03d017e041c4ed83cb00c605cc59286330d1218245da808a820f05cc04a85bd15be0e744ec8023084e08d407d89d30c22096c5938b14814f28e45b289e28083175c0a6808702e615c42e185bd05f6098415082ad10be16bc02080a7020e064c21a85f31452028c4fb80ff1322213416a813714361d84118816904a117ce21a82a10b7a17cc42645fb821219ca2f9c06304c200f42de82d5026e286c11a823112ea06ec11b896d03b6026c014806d0bfa18ca21ac1fb14cd041e150826102e600f4025818b086a041c33986110d4a18c459281f5139d12560e082d5092308dc1124435831602fc031843513b227740c58173011a00f405283c301162dc43008605083a1afc359849d0cd218bc2528b2507de07cc0fb853f0502275221ac18b00c605cc01e8adf0856276c24e8389070e12944ee80a50869029e4e4818b13650106150885f04c212440438173007a1b6c2fd84950be6022c30286b30c5e029c02045fb8db612340438173007a15c42bc8859086e2b7c4e183cb0be6022c5b8860500161acc31780a703b517ce04380a51389124617d8087091a064c42f81730ae215e403180bf08ee17cc09b87610346218c247849110b22dc421b80a515be293a2f9c5bd1099175e0a68087012a15c42de8579136e27445b2818b055a27fc50484f508ee280c56f839d140210dc0118427046a27ec16a887c89eb16f442f82fd110d0c8611b8b8a831f02fc0318253027905362de814d052a0c1c0c782a105fe0c4c01689ee8627021c4de80bf00c606540c98103014205cc04a803d0b8a170402785eb0d7e175c306801101ee) (q (ReplayFast.packedGroup 6 0x21c0b9803d0b7a064c05e809112cb040c3d4cb450ce502463c98041012a02444d68477134e0e743d4832b134521ee0438041043a07f43c98173007a027c07d8a3d141e097c0458095012218ce1ce87a9065628ba099c09f01f60d640438041043a07f401e85710af204dc099887b032a06240c58313134210dc5078a3d084e097c46885130c6521ee054819101f602a40188359008208742b88579086e0c7c3cec25f0dbb267450d8321884e235218fc041013e1e4c043821d03fa05cc01e808b0c02181435f86b30bd6183c05e816715fe109c4fa822784021eba0b3c03d0232059c4cc40bd82e600f41898997084e1b72054c151013e1e4c07d8087008208740fe8173007a283c51e89d704be054c0aa808b1306258c3018b8b0d8227bc11b85db0c6a089a04fc79301f6021c020821d03fa05cc01e88690116180c30286070d821acc35286170c6a195434387810642062c0ac809f063e04f44bc800b017a02fc1128973046e02a44cc823d12a90c7e0c58041043a025401e82d510f6267450d8a15084e0e7418e835c82b316f444382d5133a286c2138498813f05440438041043a07f43c98173007a03ec434808b0f020c840c586050d66195430186c10c6a185c09b8979013e056418f879d046e08944e781bf13311e7604a808d0b8a170c03e8083002e00e41ce83b2863f15e42b88359086e16f44bd8b9f12a905662bc857106b210dc2de806902b225ec5cf8972813f024404681730082021c10e81fd013e1e4c07d8869007a022c3c08321031625e418f86050d66195430186c10c6a02542e285c3130a271c58589d5139e08dc5c589650f3a0ee24e7c087008208740fe8225045206fc4fc89f50a262e924c2c041013e03ec10e808d0b82170c034824f0a9e09fa4bcc5790ae20d6421b85bd133a2e7c50d47818f2603ec0208087012a024449f839d0f520cac4df4321810e010410e81fd0f2605cc01e80fb10d2022c30386a50d0e1814359860f06421e0450b89d312f2063c50d84ab092d1e061908087008208740fe879302e600f407d88690116180c36086350c2e0b543c0813c92f30c840438041043a07f43c98173007a03ec434808b0c0a1acc30786010d7e19a404a8a1713a6063c50d8477095628541f48773873e0e62190c087008208740fe879302e600f407d88690116180c36086350c2e027c046809102a20c843b98b8912f20b5418f8143001602f41128985046e00e403e497993a6054c4bf47738642021c020821d03fa1e4c0b9803d01f621a404586030d8218d430b877305aa050c3c0c00b044a08dc3c0477382a2021c020821d03fa1e4c0b9803d01f621a404586010d7e19a42f5808d142e274c0aa895f006e01fc4f5839f005a0fa40cc804e864305440438041043a07f43c98173007a03ec434808b0c061b0431a8137145625e4001802d0ee627ac4ad8321044925e60438041043a07f43c98173007a03ec434808b0c021afc2f589cf13ca265c4bc8b1b81fe013a4f2c15313ca25ca4e7c9cf094a010410e808703fa03ec434879302e600f404586030d8218d409b8a2b02a2180435f8669011a271c58589e513ba256403f8b03873e0fa24f2c087008208740fe879302e600f407d88690116180435f85eb0206013a4e7c041043a021c0fe80fb10d21e4c0b9803d0116180c3608635026e18143598a2b026a054430789e5093a10744e78b03132e25e4588c0ff01ed2c0e0a98aff12e5273e0438041043a07f40b98b0b15fe25644e98b03139d2c2e4ce895513322c0e5c58491837e124257fc03d020603da515c15513a6273c0df823d0449279604382fb0325277e255888893ab0254046839900fe25a423b896c938f010410e80fb10d21e4c04f808703fa05cc0468091007600dc4af831f12c91e76195839c884b10942b64781810e010410e81fd0f2605cc01e80fb10d2022c30186c10c2e180435f85eb013e023413d81f300a20004014802d027a273c3c0895a863f00f404586050d66195430186c10c6a180435f85eb005e0c7c1af805109be07cc0f681bb070a0892013c03d002a009c3ce497b935a26444b680bf02b204f24a9c579091a15c41ac84370b7a221c43e8477084e269a49fc041043a021c47dc05f1732273243fc5130725063e0438041043a26e40b9803d133a040c33982fd031d21ee0b9818b133a286c2138477093121a612e8bb08f53181435986550c021afc2f5831d004600f4017805106be075e0f981d68f3b01440f981ec8f2703ec180c3d10786297a152c103031d03ee1ac8095009603ec1e483c3149e043e1ce832b06f503ee04a853b0a7e14f426f8041010e08740fe8173007a043c07d8a1d14ba097404587610c0a0fac359839f0caa0e641af832314a903ee08780950a7614fc29e84df010e010410e81fd02e600f43b082a501f60d841af8427063a0c8c1ce89a681f707f40b980950b7a195432b86b30d4a1814308808b04ba26e450b83eb133a0e7c05f8427073203ec50a830108ee221a152c03d012a05cc020821d010e07f429e84df021e1d8429d853f0f26062c50d82a514b11e4e3c9803d012a05cc020821d010e07f429e84df021e1d8429d853f13a62774152c25d07de022c252860b12f60a923c9c03d012a05cc020821d010e07f429e84df021e1d8429d853f0f3a1e4c1f784a5054a) (ReplayFast.packedGroup 6 0x2fc0a182d513ae28cc081851510fd064e4d089a707a621fa0b3ca3105aa124207dc0a7012a01040488037032206fc10e838f063d029e04a8041012200dc0c881bf043a2d54509810714620b540c940378082087401b80fb012a02440df803104be274c4ce810302e600f42de89eb005a080402685eb0d7e18343d4403781f6010404883130112021c10e81fd02e600f4045803700620e4456f80a7010e010410e81fd02e600f404586030d82197430086bf0bd602240b3899713b60424312887e82cf2b7c0438041043a07f40b9803d0116180c360865d0c021afc2f5808902ce040c312887f044e27ca312c03d0a2b001402743918122021c020821d03fa05cc4ec89a5044e27c2053c087008208740fe817313a6267411389ea806f181c35286870c061b0432e86350c2e07f40b98037028204fc00680a705aa28c451e8adf10fe28ca053c6070d4a1a1c4e98a1b092e12ac50b403782e602340a880a70266143c51889d715be054c0aa8a331306258c289803707220e7c03f450f8b7a0a7e16a88868267279c51e8b0f05aa08dc0a1800b0449029e4e98a1b0336125a044c091010e010410e81fd02e6025401e80890312062c05481bf013e0c4c16a808b0c06181c36086a50c2e191c053813315be067c129829f017e04f214fc2d50b6a0a94529893708ea2b1c181851105e60a7a152c2d5053316f42874253935a11dc4d3419f94d211dc5844133843a027c16a89a505320c0a053c087008208740fe8095012202240c481bf02e600f40c583130116180435f86690a762d5429f8a49148e11dc1f5877314890226048804102e602540998191011206fc0cf8515020e2b7c5aa8baf05aa0a9412980a6854b26c41e689a684a700f41524107832202440438041043a07f40b9803d13b2269408380bf0206094a28ac21d14262d541c741bf837e097412f8a3116aa28f20dfc21d141e284c5aa8868833f022409981910122021c020821d03fa05cc04a803d0116180c36086170c6a041c56f8b55031e067c09e800b017e08ac4a289b0833f04cc044818f0c0a1acc30786010d7e18940c8817302760b540cf89d6831f1814359860f0322010410e8a0f031e274a083c9a5142628c405f88da811304dc0838089032606fc053c0a713cd06fe020821d01220e3c044813702a2021c0fe803d02a6055428a83c7079a2dac4d3898912d2040c5c589f3046e00b40df82250c6e1acc2f7804e8a2b2b0c584438f96fa0f3450f41938122021c020821d03fa025401e853d16aa27644d28a130206124431b86b3168e2caa083c1330322010410e8193020e055e434897a820f04cc0c88193026e05440488087008208740fe8173011a00f404586010c06181435f86c10d6617ac30b86350cba183c18f849115be055c4f3810713b60f4c289838f04520e7c0358237010625620abc135026e05440c88091010e010410e81fd02e600f42da815702a6055432c810315fe19cc1fb85150cda14442898a33126e0a7a336c103010e010410e81fd007a08ac001804e8a2b0a542da893b147a2c242d78515053d19665858972892305444ec815302aa261c4b38b8b092227c218fc087008208740fe8173007a022c30286b30c1e274c4ce8103170219ca0c9c091010e010410e81fd02e6025429e8b5513b226945098a3104ba2d1c3d789f0826702440438041043a07f40b9803d0b7a027c189819301f600c412f808b0c0a1acc3078133135a25944f141338266010410e8091013e021c0c980fb0062097c18981fd02e611dc32c8adf13b60c7c4d346598122021c020821d03fa05cc4ec89a5063f040c3f04133810e010410e81fd01220c4c0b9803d013e064c07d803104be022c30186c10c6a054409b831f0266292218fc13702a2021c020821d03fa02441898173007a027c0c980fb0062097c04586050d66183c32a86030d8218d423b831f15be276c4d3815302aa26244b48b8b046e273a18fc135026e05cc2e285c10b7a27644d28aff091e12ec44440fb808202441898095007a2d5407d89d9134a292c336810304162cb2189c095062614bc5248b730cb10c4e5aa8a49078a291a099c9e315be054c0aa8a53132225b42898b8b046e08a207dc0910082025429d8b550a7e29244ec80b3148d02a65188a3915be11dc519409f96fa11dc50d4091810e010410e81fd02e600f407d8793012227344dc878104be022a048c313026616f444383130266027c0b9803d015202440c88107054a2682048c3130f2603ec0438041043a07f40b9803d032600c4048808b04be25e405ec0bf133902460548313017a02fc04840a986261e4c07d8135015206444bc831e8627027c07d8359008208742b88579032a06240c58313141e28f443d89a1086e109c519851308ee2342099c133013e1e4c07d8087008208740fe8173007a268c4e3808b130a0d642b88579086e064c3ce8030938f021c020821d03fa05cc01e86010c061afc36085eb0c2e04fc00080bf132e046402749a38266027c3c980fb010e010410e81fd02e600f409d80bd011625e44c2c19112f7283c12f8a3c92f3010410e808702e6025401e81930062097c4e9899d1436109c23b8aff142a18441ce86a5063a195c1ae40bd813e05cc30086050d7e1acc312860f017a0644083819f9342040c0cf8afe817b1814359860f013e)))) (q (q (ReplayFast.packedGroup 6 0x150627881f506311096048852f00c605fc17d85f3007a022c30286b30caa15c409d8adf0aee13fc23a85b50b7a027c49889fb09e2224416982cd064f00f42f08361064e109228ac063006e16f450f8231046a08dc011839b13f20e7c330802d00e225c2248c297060511de2718a54853716f444985770ae22254296825389f22242113c4ef09d615b209dc477149e02940488a5708ea14bc0bf8063006e00f42de813b010e285412f808b0c06181430386c10d661a9431a860f0c5e191c1138047053628cc1868295163e094c31389da8537293c52b85c10b8616f416a8097053602dc2a98a250a8a225214dca4f0b8a17042de84bb13be276a113c25f006e16f4501822714660c3414a8490844f280c0e0825f126e05fc03185b505aa0894115830305e2144414d4087807a08745018263010d04ee23b8a4f014a024452b852f02fe018c01b803d0b7a0f841ac813b142a097c04586050d66183c11380a9061a0a542fd8252892300f40fc8b14844f11dc52b8a4f0b82170c16a854f0b7a22542a08a548277024423b8a570a5e05fc0318037007a16f410e8235140606ec13189f3011607d430286b30c5e076c14a830d04a60a845194091812204ec56f83d907320e74524839f063a29641e180a50a7614f429f84df07d62b042f0420981460f24104413b8122296401b85bd0276145450d849102fa089a248c53d09be024452983c1014a018c01b803d0b7a0e4451c830d092218945248b551412299c12d81c10c6f07ec2eb4625878200f459d43918a7a137c1e080a500c600f412e808b0c06181436086b30c2e18d432a862f07a617845248b5514120e4453345e1807a0d7a28ac53b006e17042e185bd046208d400d809704ee155a09dc09114a6296401b85bd0276089a248c295007a195c3528611163e278c3138252827702441ee8a490646023c1e080a50276018c01e817d0082286c12e808b0c02180c30286bf0d821acc33486350caa0d7c26f85390a7e0fac1cf838707420e8c1148a4112da08dc5ae4041807a08745048261008227d221ac0a3013625821c7c66907d505560fb85d6812300dc2e285c10b8610d429d8091073205541ce409181220e3a21ac13b08ee0f741ec8953148905ce1848a0e812300dc2e285c10b8602441ec8399073a14ec0aac01d065605cc04b40918122097423b817f0276018c01e8253149e02fc05283c50116180430186050d7e1b0435985eb0cd2185c31a86550c5e04f40aa853b0a7a14fc26f82a3148a2d5450182a10382078a0aaca4f078a0294049808f07ba29140eb81550449024623b817f00c6059c04883d9003a0e720b9c17307790e460fd8b3c85470f14052803d07de123c1b041d7807a06ec007800303820d7c02881d7140505560a885c50b8608dc0aa807d010600e41d941558b8a170c2de83b912d201ac438415382a2023c0a9815513122c344b4409188ee05fc0318167040202445be4167949e0f14044413b827204ec0b380370b7a0a8c113c3091471059e2e1816707b20e642e2839d06560ef400e822682cf059c1c7c477006e0c7e2de8313861228ca0b3c4770b7a0b540b3801b003a024c11a86da8547018c2de82d51436087410082351412294c0dd826113ea07d40168a59007a02941e085d70116137c301853d0d820f742ed8b8f1491089e01b85c10a76025c0b9c0b10aad059e23b813900c616f416a8167013e087411a81bb02e608062de819f846a008c1ec839c82e700f45228a4f140627cc1ee80a5078a09840fa853d09be175a0b3c2d50272024604883cf08ee018c01b85c50b8602241ec8399073a0cac1de80af012d022601e8a15149e0874052808881230f3c23b8063006e17142e185bd01220f641cc839d073e008c18e832b077a059c0b98193846a285a0b9c063014a17820b3c5bd04ae025c11a80b11419024601e89db142a028410e808994060984043c9f30083022c0fa802d054500de0438037014a271404885bd110e02240c48037014a010416a8a348083010401b80a5020f087450b4091812200dc0528b6b149e0244044818b012a010401b80a51756067c10e809f031202a42b885130fd9040e5348427136103ee2bc857106b210dc36e40bd8b7a2e7a048c5790112062c2b88359086e062401b80a50082087421a8a17012216f451a8a5905aa109c43c4091811200dc04a818b06b2029404d804b14b225ac23b8a4f07320ebc1bd4089976e00de0208087012a024401b89c115be2d5449f40378122021c020821d03fa05cc04a803d011200dc0c4818b037e0c4c04586030c0e1b0435286170c6a1974343810316aa03ec09f8167017903ee0818adf020e03ec0c980bf02860b540c7c2ff146503ee4d880fb1479041e2da8931141e2df44ce8a1b143e02fc0a1890305da108a081c9a5142628c407dc0bf014f0b540a14037811202440438041043a07f40b98095007a16f401b8191037e029c07d810715be040c0b386170d82180c100808a82cf04fc0a080bf05aa2682081c095008202440c881bf010e08740fe8173007a0e3c0c7808a81f7029c01b8191011202442de80fb0206059c56f8201853e2eba0b3ca4d0c3204ce1e38b6a820703ec05380950082024401b8191037e0224043821d03fa05cc046803d0116180430186bf0d8217ac30b86350cba04cc0b38adf0326) (q (ReplayFast.packedGroup 6 0x24401b85bd12ea08c411a8237003606ec03682970152291214bc5c50b820f6c2518297094104d605b84be8153180c36085db0c021afc2fa8063007a27c44b3802d026901b6031803d0116180c36085db0c021afc2fa80a9005a1b6c501895d064601b236dc03d09e207d42eb40a98c061b042ed86010d7e17d4031803d13e6256c191802900db02a403646bd84ca018c0be803d011618143598655006e28544fd86b914260f6c339899c8d7313c43128a168a2b024428a82fb0ae2287c52b821d0d720e242d7c2ad0b5d1ae650f821d05f617cc0be8063007a14d4045464783ee191a339c4a3017e0a8420e8b708c8f00f43bc45358c0a1acc3178a1f043a282c17d85f3007a27e40fa81bd03b60a844d8451582fa018c01b83df0942129428a821d16aa14ec50986470a7e14d432886bf0cd20fbc50b46478c4e29141e08a468c4f0f241e18a4e8adf095c13089fc8a2b00dc28a8b968a8700f42de8a011426288c11a81f70376077229ac03707be128c20e803d0d72022228ac3df09df128c25085c50aee15c42e0853d09fa13ae0248297885612fc129c0b7012d04ee05f809f85422dc2048c091013e04ec56f8a49052e094c1878a3909d605d458f89e289d729a412f83d100c600dc01e85bd01161814359860f061a2c7c14a89e30c4e26b2187c2d5061d0e0e2e085c30b7a15142a98894861f0a6c53442978122027c534813b15be29241e88063143614540ec8a3902fa010209dc09f0276094e0528a5883c713fc278888c8277027c529813b1472076601b8b368277024404f8a69027608741528a1a8277024404f8a69079a018c0be803d04ca022c30186c10c6a282409d8a1b0a260b540e0822a8277027c504809114d20f34031817d007a09940458479027628a40fb81d90a86299a0ecc26501161814359862f127216d42de8ab9061e08dc11981bb0bae076c27784eb03b104ee30186c10bb6180435f85f5013e018c01e85bd12ea08c411a896d046e06ec01481358cda01b41c180a9826a004204fc0910276027c0f182530dba027c048813b03c6094c018825f0a5e05fc031803d0116180430286090d7e1acc34486690caa1a9c14b8007144202a451a84918a8a11d429a4297812214bc031817f013e04ec0f182530062097c01e808b0c0a1acc30786550c021afc33480370b7a0a5c2488a35061a17ec14a81190ce626a2248cadf0b8a17042de88930db611d601e83030a5a15ba181c03d0f010a5e01b806302fe097c23a85bd05ae0b3c1818adf006e124401e808b0c021afc33486050d66195414b84ed09d2138c2b7c3ef07d6123c1cf835d063a0e6a271c56f0ae216d42e0852d0ada15fc2c189290d7a232a181c3091469094e0bf806305aa2b7c18180a514be094c0528adf148e138c52e430384ba14bc01e808b0c02181435f86b30cd2195418186470f260c4451347938b7a224c56f852f007a17042e18553112a14b42a28a230f0317841b0831d091e2c0c1cd4647862228b2181cadf0b82170c2de83031126094c296854f1129094e2bb85710b7a094a181c52f007a022c30386a50c8e180435f85eb008e2b7c5268a5f06060a5414b84df03de07cc3bcc9f9005a014214bc03d0116181435986550c021afc33485e105460c6418e853f03e60e74047828083c70a5c0f186dd8142029432cca350bf72c7c4ee41e3812214bc031817f013e0a5c018825f007a022c30286b30c5e180435f86690ae204ec56f857709fe17142e085bd0bf6078c44888930a5a196436dca31163e276425d89de8cb313c405989ff163e27420f1c06302fe097c01e808b08ea0b5c16781e3064d17ee2fd8a4683c700dc0f18490864f00dc2de830913fd078e30286b30c5e195412f8037007a16d42de81c109e20c9c0f18b1d126517ee12f8037007a16f45028a35038213c4186829503c512462de830914610a5e048857102762b7c2bb84ff013e05fc03185bd05aa09742488891052e029436d42978a5e00f404586010c0e1afc35286690c8e0a5c18145df865602c41de42978b7a15c456f857709fe2244297829709e2177c5024297852e28022efc5bd112614b41f7848f0fa221f2248c491014a297a248ca0b04ba14bc01e808b0c0e1a943238490813f00dc2de809f0bbe05ce10e81728bbf177c048809f006204ec01b85bd0a2a17ec18485f28bf716f411a802307360e7c11882370ae22b7c2bb84ff0a5e05fc031803d0116180435f85f50cda17ec1d789750cb11b6e50284f1148d00c60188a3c8bbf027c09d8adf012214bc0bf8063007a287c4fd8a0f04c614542ef862f04c600dc2de830d052a07e45bd46598b8a17042e185bd077a154c03d8659026e224c448852d1129109601e8a0b145a290c0fb8ba6813f04ec0488515084a087404f847505a7087450f82d305372b7c2e085c30a9e0a6a169c21d0a5e018c0bf803d10d2022c30286b30caa287c49885b505a60b34193866189c6287228ac0a30136029450b8a2712ea25aa212c09105f617cc2b8813b15be15dc27f852f02fe018c01e85c10b8616f404586010d7e17d428a8425046208d411b802307360e7c33081371126224429688950aa625d42fd866d805201c2330c39f046e00f404586010d7e17d42b8857709fe17042e180730bf625d403d85530cb31de43bb852d0ee117ee4ae896712b6) (ReplayFast.packedGroup 6 0x5ce04883d7001e00dc2de8313077e018c007809107be00c404c825f007a04e404586050d66195430086bf0cd20b3c16b8479064618941ae84e909da107424e84a509c60fba04cc09107be003c04c8173043a001c507417381220f7c2e085c30132154c007803107ae0f6c1df812f0aee15c42de84ff015608c411b80a902722524278838313f902a60b98063007a02a45128a0303ee151455c417384b2098c4fe40ab807a012c50689fb03ee13c40554099801e00dc2de8173001e02441ef803107ae0efc0318037007a075418f8229013225d450789fb163e098c35c8b830bc90266007896301322c7c0ba8958845317142e1806907460ee42de887083ab003c04883bf00c600dc09c813703aa006c04c8975166e283a04cc00f01220f7c01883d7077e257c04c895c83ab003c04883df00620f5c1df8a1514060266131806c803700a419183a300de17e42fb86b30d8219543358132801f024401b800f0132028c04d80a5144e078c16a801b03aa081c5b581d505f615c42de8a47149e26a45028049055a0a8409d884b0a26297a0eac3db148d006e048800f0142026c052896b0146289c0f182d5013200dc025835903aa1284103801b073227741d784b306f1081e023809683ab02441eb81d480370d645ca8a4f14be144c00d41e392d625d450b41d5801e029404d80a30122077c5278a2712d625d41528a1680370d642bb85710b7a078c502400f812200dc007838115be0f5c250801b03aa054c52381ff8b82170c1e38b851611075600d8091006e003c1eb84a10b82170c1e883c314be2e140a9c39d065600741cc85c3012e02c40dc401b801e02441eb839d006e12841cc839f063a128c20e801b04ba018c0be803d0116180435f86690c0a1acc32a862b094a0fa45b5400f80360b5400783bf0c4e054c52281d516aa295c1e38a4e83ab269c17d85710b7a280c15682a11099054e0078627077e0f341e0838902a62eac52f415385f615c42d7413b8aee15c429e829709f9003e00d825d02fa02440318037007a022c30286b30c1e003c09d82a5148a0f6c4d384a3017e107421580f70216294209dc00f00360974031817d007a022c30286b30c1e180435f8669012200dc09e84a3083a07140eb81d502a604ec4d341d7806e128425281c2838b00dc09e84a3083a00f452689b1085602fc07b810b14c5070e5d5853b0a7e0fba0a9c091006e04f425084a50946107400d825d00c605f401e808b0c0a1acc30786030d8218d430086bf0cd20b540ea81c104560e1c09d89b102a6070c29b853f159a26a20e1c03d09be081c2eb413b82fa018c09d4153827a00f404586010d7e19a401b8153038629340248296838700f429e84df0c6e29720a9c037027a128425283e8827b0f6c1ef8a4c801f006c12e806302fa00f404586050d66195430186c105aa024424680370b6a07fc152893702a6128c20e835d0c6a185c031800d001e0c9409e822505f22aea0a9c01b04ba018c0be803d0116180c360863503fe0a940e180470a56181435986550c021afc2f582d5149e075c112823702a60e0c512415380c605f401e808b0c0a1acc32a86030d82185c30086bf0cd217ac0a984770bc1054e0478063007a00140068051009e04f40f980fd02a2054c13e89db0a7e145456e41c383fe0d6400d825d00c605f401e808b0c061b0431a86170386280c58981c103f2175a0e1c52b0ae20d642bb84ff05aa09740be80630b6a16f423c851304562234114800b038207140e184ed027a24bc21441ff80360974031817d007a022c30086bf0cd2024401b830103fe295c1ef853b094214fc5278515894a0fba0ffc04700360974031817d007a022c30286b30caa180c36086350c2e180435f86690bd60b54048803707a607fc312813306ba137c1cf8387074610740138229094608dc04783df010225c2180c359012215dc2b8830114ae0f7c5c9430180360974031817d007a022c30286b30caa180c36086350c2e180435f866905aa02441e981ff006e00f4099835d070e107411584a303820f7c50541ff806e00f40ff81df87be297a099c03d06ba077c1f4401b8122006c1c085150cc208041808133161119861c08b7d0786285a28ac3d7073a008c2de82350a2918ae01e835c8a2b00dc1eb84a1094a0e7418e8399073e0e045be82270ca21afc33483e9142d006e28a801b078e0f34527401b8a2a09940be809100c600dc01e808b0c0a1acc32a860f0036087450a815514260f6c4ce84a3017e107421580f702162862113c037007a07fa0aac21d142e1984312401b8a2a0994031817d007a022c30286b30c1e024401b86bd00da05540ea801b148a0f6c33989a6803702440be826500c600f404586050d66183c0ea84790035075601b803d14020f6c4cd84a3017e107421580f70216281a00dc265007a022c01b85c50b82170c2de8231046a08dc00d81bb04a207541ed84a30942025c21580af097d075630286b30c5e180435f862b04ca00f42da8935144627c40fb802d03aa07740ed828305de089a0aac26500c605f401e808b0c0a1acc31783590152280c5898a2503ee078415089a68153018c01e808b015205544fe41ff894610741ae41558c021afc2f5803d13d200b40ff8050815300f404586050d6619542de84f10c4a08d451381bb02a901b6031803d0116))) (q (q (ReplayFast.packedGroup 6 0x5f4031826103f307e4152c03d0116180435f85eb00a2000c2eb42998b7a08c40ccc277012d0016020800f00c600f41df8199147228c40bf8adf07ba28cc2f980310116180430186bf0d8217d432e8227000a0a6417f8a0e853316f44ba823112c608dc1d18070844f21fc1c68a0f074625d44b1415b807a00140ad805083330efc020800f00c600f40be81990be6022c30186070d821a9430b8687044e2b7c14c82a4859f294c50d838d12ea0e8c4b641418c061b0431a861702fa018c584853507a60502152c17d077e018c2da85bd125e28245018a0b110e240c166842313350a6600785c10b8609640a0890306d623f4296854f1209050630186c10cba185c0be83bf011e003c0318b090a6a0e3416a839f07420e8c0a08a4312e20544131c03900fd096630086bf0bd600f4002822b83f20142113c00f0aee15c42de8a01149a13fc443890311fa0b542968a13120a08c413a89f103ea1eaa0ccc17d077e018c2de83d907ba291450082610116180430186bf0d8217d430b86350cba05641c6800507a6284c4ba823112ce08dc038415984c2023c031839f07420e8c51f896712ea00e45098495010104fe01e800500a207d44f84041801e15dc2b8835900822e5427f813f13fe0264018413f86b201045ca85f30786018c01b803d02fa022c30286b30caa022409f80b702b20e7400e809682b3181435986550c061b0432e857106b215dc27f83c3001e018c0ac85e103322c4c278838d036321fc1d189fb12ea25720ccc6050d6619541e1800f0ae20d642bb84ff02b2178450584e714d505661ad88fc827f00f41e18359172a181435986550112180c360865d0c2e180435f86690bd605f42b8857709fe003c0ac813f07320e741cf831d07d62d842f0413f8b82171425d83c306b2003c031813f0bc22c4c27883931412274429680b282b317042e284bb001e16f453489e70a6a12ac2fe413f801e018c01e8005001a0c8c1ad804f027e276c0cc88f081130d641ae8361063a0c8c1ce8b1314ad01061ac800f0aee15c40208a3913fe05fc0448031026b13fc04cc4f111f902261e1800f00c600f41ec8a330646022431284e71475022632986550d821acc32e8605071a022c1d1825b12c625d4507404187860d64031803d02fa02242f983e101160264031817d007a022c30386a50d0e003c2de81590206010411a8427133206ec36d899a8133181435986550c061b0430b86010d7e19a42f5817d011e0f0c0078063006e00f41ae8361063a0014006839b009e050c09f839f01fa0b540a883e90a6a12940cc84f103622742044c17d0786018c01e8089026a022c1308098826b02241ec83c30c06181436086b30c2e1954036813481130f640be83c300c600f42de822701160974130808913f60c8c4ba823106ba257411b865b074617fc3364227807a180c30286c10d66185c32a806d06b904d62f080918122139c04cca09084e266a048ca67084e26ba036c17d001e018c006832302860b54044400f801e1b740ec800f146a003c0368091006e128c2508099026a08ac01883c7043a107403185c50b8216f4113830d163e0a540ba84bf0856284c4d2825f1721089e007806d012200dc25184a1013204d41158031078e06fc113422b8ae215e45aa822988ae10ca09ac037001e04d401883c7045217cc11342298ae216f45b142278132024401b806d094610740078063007a0756518842b134228dc05f817b021604e60458b2f01ed04d603680910b82170c5c28119806e13ba04cc06d001e04d404c81191752001c51a4099826a024401b806d09421294251841d001e018c01e83c3013208740b98031000e283c510825f0a8a0fbc33786490c16022c09c838282eb04bc5b4413580da024401b84a3094204642e285c1040e115c09a4173878614ec29e853f09be075208cc35900da003c0488063007a2e5401883d1013205cc08c86550d66181404581750cb104661e88359006e128c20e803d02320c74191839d16260d820b9c263140904661e882268133003c1ac806d172a00c41e88091006e128425284a3083a018c01e811902e60264278822913fe097c58f808b02ea274204cc03d00da024401b84a3083a1284252800f06b22e54018811902e60f442b8857709fe018c04c894884530d642de8b1309e20e744fd8023046907561b08ac107dd05ce1e883590c02181435f86b30cd219541f4835d06c20e7c18e839716250466007835900da2e5401883d1012200dc25084a509461074031803d06460d7432886550d7e1acc334860507d20e1c56380998272022c131832680db003c04883db07be02645188b33006e16f4007809107b60264518830d052a0f7c01883bf00c600f458f89d902ea0464036821d142607544d2406d81220f6c04c800f14622c7c4ec81750b7a00dc186829507be00c41eb83bf00c600f4500826303f201b40458b1716f50266007809107be026451a8b33006e16f40078091013228d4186829507be00c41df8063007a2c7c4ee8175023205cc10e8a171352075612f8b5682e70264048800f146a2c7c4ee817507be00c41eb83bf00c600f4502826309e207e403685d70382285a04cc00f01220f7c018809904be0f5c1df8063025e00dc01e85bd02e628cc1868b1f052a2da44d3810916ad05ce0b9800f01220f7c01882990131) (ReplayFast.packedGroup 6 0x9c006825302e9029e2518229094100360ec8027000a011c0318037007a00340df808b0c02181435f86b30cd2183c05380b3021628e414b8a3082170874023800f006e16f408784a3094207140a9810b05aa220c28982971489042e20e803d142610ac4ce8a19017e042c07b410f8b7a292450d8a6915be0b540a68a5281672d540eb8a48814f018c01e8027000a00340df808b0c021afc334821d001e029c09f8140814f009c0028047006e2d540e184ab04a62762006c027000a08740078063006e00f4059810f02ae022c30186c10cba00345078031147204d425081531465003630286b30caa180c360865d0c2e001410e800f00c600dc01e815b0946128420e815306ba055400680a682b7003c0318a6914360c3c09a8a52821f0d64002821d02b2043c51c4159806e00f425184a1083a12940b9410f8096286c1c8810f14a502ce0138005043a011c0078063007a02cc0ab808b0c061b0432e813f141e00c409a8633146504fe0138005008e00dc12986070d4a1a1c002821d001e16f4443849705aa12ac4e940b3804e0014023800f006e02cc09f825313ad04fe246815a81670014013853d09be14ec29f821d008e00dc129835900c600f402580b3027e022c087806c81671d840594027806e16f41848026826b0c8c43f41318b7a221a013c131004e05f401483db1461009e0988005043a009c00781350283283c518803115be063a09ac005043a009c0ab8063007a022c30386a50d0e180c36086170262003c2de8141026a0a7c50d83db142504d610e80630b6a16f4443890305aa0b345be893108462672098c027000a08740078063007a16f409a817d02ea00a4507803107ae28cc1918513044e220c32f81310d66006c3b285ef12c605a44c1802b0226013a09ac005043a009c0ab800f00c600f404581350c061b0432e8159147200c41eb8a330646089a0acc005043a009c0ab8063007a022c30186c10c6a185c30086bf0bd604d4047800f02b20b540a180010016014411281f30709056610e8a1b07ae055630286b30caa087429a8155142904d6013800f026a12341ac85710af210dc19089a0826b018c01e808b06b212341f0800f0b7a0a7c30386a50d0e0014007849908420b4a013c005043a003c2de83df07ba00a4013805394620a7c509402982fa05fc51c402787be001410e8063007a009c045813500c600f4013808b07b20f7c002821d001e056c09f815904ba28cc19181670a7214fc51d820b00521afc328835d084e2682014c03d0bd619a4029805107de03f40898029094a260c4b1816915b9059e191825d001e018c01e84df0c4a28ec328865304161afc36085eb0c2e197402883930002088c0a14159800a0874031803d004e022c00783df02b604fc1ec8a0f02ce0c8c0ac85390a7e287410581d5094a09642f586bf0ca20d74213899c84b300f4029805101fa044c0148add12fe05a44af41d587de19a435f8685092d056e2e285c1032a12ac25d88f482b3087401e84df0c4a2874328820b0d7e17ac02981091339009e1ec83df000a0874023800f00c600f4300860300da1afc36084df0bd619a430b8539004e14fc1f581591472286c53382d50416050c000805082b30e7c1ec806d09be14e4047800f02b606c45198a3b0746082c0ac89628363003c287415b873e0f6403684df0a72023c0078063141e059c50e83a30416257c0acc7ab04ea020209fc9d704ba274a09aca3904ba286a036c6050d66195430186c10c2e18942f0806d1465001601b8b37000904ce5d0808a800b001408cca35001e02262b882ad09e901062738a5c800b001402083bf07860f1c1e081191611010602089ff000a003c0318037007a02242518119083a17cc01881d50aee15c41ac81348113003c03183db07be0f5c5188031146613c41918625044e194c360865c8083001401b8041077e0f0c1e383c109de2c22020c005006e17142e080410946128427785f309d600dc251841d09de018c0be803d011618143598655010e180c360865d0c021afc33485eb094212945008a4d07d20e7c0448399148902260078063027e0e8c43f896712ea284a043c03d011101060be8005001e018c01e83db07be0f5c2f9808b0c02180c30286bf0d821acc334865d0caa01045008a0314160c8c0d881328083018c0be803d0116180c360865d0c6a180435f85eb0ae20f7c2bb83db09fe0f5c0078041148a056409f838c8083018c0be803d0116180c3608617001e16f402082d50286220405f84f113610106031817d007a022c30286b30caa14d427883190c4a07d44f94005801e018c01e8041000a08ac0438a3913fe28c40bf804915be28cc12c85f30062022c30086030d7e1b042f5865d02b6089a12cc0370a7614f414c84df141e096c0fc422b878a0f042f8408782fa0014020800f00c600dc01e82d70be6022c30386a50d0e0bfc02480871412125c255825313a1021e031817d007a022c30186c10c2e180435f85eb02fa003c031803d04b2021c16a8143000208aa043cadf0092181c35286870c061b0432e817d001e018c01b8535059e125c2538301010e0a641c683e512090c065be8a19071a0dc41d08a1085ff15dc2b885bd149a13fc47e888712061b8429682d5120a0a6450942d7801e00dc2de8b950a7614f402484df05320b5c14f89fa85af)) (q (ReplayFast.packedGroup 6 0x25a002c0410022000401b85c50b7a00140298b5513822cd40a782070182042a029c04100222e5456f8049000a14ec29e84df00a609740328037007a04ec006822b0116180435f8669027e07e4501413f8a7e0104000805f070e0faa002c041002214ec29f853d09be014c12e8065007a0f0c0ac800d0116001430086050d7e1acc334865505460fac3b98a528083000401b80a1013602944ee896b167e2712008c00107be00341ee83d9077e024c029825d00ca00dc01e85bd0116180430286bf0d6617ac3078011023201044e28027029e26a405c80c1026b109c588898c8233000401b803d0b7a27040a789a5003e02e40608987005603fc087c04d01ea041e0f9829503d501060008037007a16f400289c314a6053c4d380b90182109c58889888023014c032825d07be00341df803d0116180c36085db07ba0f640088099140a0104527401180ca000402f8037007a16f44e08a01148a053c0e0838b01720304008802b130d026600083df001a0f641df80370b7a00144e18a53140601b60a789a701720a843144053800200dc2e285bd00da014c10e8a171372041c59a814f01820264103810b816202dc0b84099800226e44ce85bd006e053c060897f01fe00ac02f803d07b20f7c1ee80291436018c043c38b009f109c027835d0c3617aa007c001006e16f44de800f141d014e036803700a62e5429e853b00920d6426f829916fa285c4fd80670782098414b800d03f1014e03683d907be0f74029806300520034130804080db026c05281e28083019c1df803d011618143598655000a009c02083631351018e00080370b7a27040078a1280a7000401b85bd136e003c4fd4029800200dc2de89c3142a003e598814e800b000402f8387000900360c0818513590016033803d0006022c26f86010a721afc29f838e800700f403385e50c4900060018001014a02842fd40038002029404d80a3144e28d40d881e2800307640008a350362000c002821d0622283a005cb751415001e1198237157100160008118800700040028a26800300142e085c30002155c1e383c307822c241df853a800300140068b33000a17042e1800d0aa6003c02980ab001a000c10e815700c600f40078007000a17042e1855300a6021c0be808b0c061b0431a86170c021afc2f5812f0001000e014800d00a600142e085c30aa6003c005800d00a600142e085c30aa6003c055800d0be6018c01e808b0c021afc2f58053141607dc028800300d9021e0188a31141e151456f81408003287c574800080db018c01e808b0c0a1acc317800f03ee076c14a84f480a700142e085c3001a154c0078a21145a04fc002821d13fa09940be800f00c600f42de823513da06ec0fa85d7120614b4482400d83b2001c002800f0b7a003410e8ba907ba014a014c17d02f62682006c005000e00345d48005001e018c01e85bd07be0f740148a01146209840fb808b0c0a1acc317806d09be14e429f8ab9046e13d41188295162a284a036ca01007a2cf42a1400d800a288c1ee8ba8800f00140068b33000a17042e1800d0aa6003c036821d027e001c0be800a800f0034036821d02ae003c002813f000e018c01e808b0c02180c35f86c10cd219740438031141e151409a83eb0ee628ca043c00d00da08740ab8063007a022c30186c10c6a185c30086bf0bd6003c00285c10b86154c09f810b05aa0002036c0050b82170c0068553000e003c031803d0be601b4045817d006202ac510406d8b82170c2a980370c0a1acc32a8087083a128c03680ab020501b61ac85710aee13fc4fe8099145900360028ba9000f001400785c10b8601b410e800d000e154c09f810f02fa00a40188a0f07ae15140a0ca330a2623fa087c00f000a01b410e800d000e17042e18553027e055c031803d0116180430186bf0d8217ac30b8635021e000416a800b815600c2000c00f00c600f42de8143110a0004005805104da089209fc5bd0f72221a087c5c10b86154c506810b943e02ae2a28904801b0f7c4a880370b7a0c2400640a99452109c4cf400d87b20014031803d0b82170c054821f001902a61ec806d043a0014031803d0b82170c5078a0d04ae0032036c005001e17042e1806d0aa602ac054817d006224142a28a21007a27f44f6810b09e207d42f140a9964201b405580a904360014055800f021e04fc28789fe827f018c01e808b0c061b0430b86010d7e17ac007812f03ee0a9402884f1000200c45748142821f143c51040ab964217ca054c5c3000a16f4097806d015608c411a8251046e008c031803d0116180435f85eb0cd2043c09f80a90c8e282a09fc39b073e0ebc1f58545084902ae1ac85710aee13fc2e085c30aa602ac50f410f93fa27b42a08a2c80db00dc2de83df00da0c24014406d8b7a00dc184806c821700dc2de830d052a27f44f681f515f901b61ec800500c600f403689ff144227bc12a81f7005a1392036c00500c600f42e085c30ade0036045806d09be155c29c4005806e0014023821d001a0efc083813f175614bc0878031079a042a087c52f001e00dc0878297148d04fe08383bf07920f3c085ca59149e054c2504107877e0f0c1e383c104562c242508b5502a62912059ca5f07ba291a006c1d90019009e1ef8a58801b003451a800f0b7a0a7c0068107000900360028047006e) (ReplayFast.packedGroup 6 0x53c00f8235018202e41ef800d00820efc01e856f0052019404586010d7e17ac0138041140a26a44c68a2701fe2d9a013c0030ade0f7c00680410b7a00dc002814f003e08d405c80c1005201942b882ad013213d2002c0011745000e000805f006e00f42de8005000626f44d08031029e2e6c01080c1130603fc013806504be144c519839d077e0f5c0208a3903061e6a013c00f0007001401b85c50b86009c001821d016600b41cc839d0bbe081a001c027000200dc2de800301f62b7c1ce89c10042053a07dc003000a17cc0138037016603ea08cc03d1362287c50581810542012c30886a50c622c540fd8a6a813716f401b814f018202e4000805f007a019c1e6851313f625fc4ce80ff054203d430886a50c0e022c050809b13a62cfc4af40fb8002017c01b803d0b7a27044e689b7138600b40248067079a25d41188299052e26d44ab8097001a06f40fa809b04e6175c29687ba8007009c01b8003094612841ac85710af208a2001c571000a15dc1ac84ff0be6009c0008037007a00340018381073a008418e8b05139a1abc1e8835f0dca195435986050082022a001c027006e000c05980fa821716f401b814f017200344d8810314160a845b880a101360222001c005001a17cc0138037016602941ac8619000227344db89c309e2000a059c5c50b7a042a016c00111f5009e000805f004e00b410e81190166285c2898b7e8233024c00280fb0b7a00dc0a7801f012215dc2b8835909f103ee00089c4805b00040138063001a001401b85bd0be600b44e2814f003e02e4060823516d6010403840638002017c01b85bd03be0f5c4e28a4f029e144c00f8192805b15c4002857706b213fc013857914be281452c84f1135210dc21388e6804f024c00280370aee15c42de802700c6003407d821d10d200b40a7801f0122046456f84f882330dac1f040fb804e018c00680050be603ea031c0930002017c01b813d052e0f5c0318513148903ee05283bf006e00f42de802d029e007c05c80c1046a01c41c08adf16fa28044d2898700ca0a8407f8ad880e30efc000805f007a00a4032808b0c0a1acc307804b0a26280c4d380731311012e01e89b1132601cc5054029877e00f4025802913f6267403382a101162cbc4a1402d814a0efc000805f007a16f44e089cd15be2e644e189750462019c4da8957046e022c01683a316be01c204fc0a5077e00f40018029010f269c4c4804f80ca00ac07f879a804f15c4002804f0016024c2de8037029e007c2bb835909f20242005c5bd006e053c00f8235018202e4000805f0ae20ab401383d7001601b60c089b1134e014e289899c801721a405283bf0002017c01e805300da019404586050d66183c005803d09e226c44c9807385422de2029c3590ae215dc27f80a5077e000c5018053134d009e2b882ad06b215dc27f85bd006e053c00f823510d202e40108b3502a202941df800100be00f400683e107360e7c043802701f6019404586010d7e17d433483eb07d212ac098822100e623f4296808993ce2cfc4b8408786b215c42bb84ff14d228244d684f100a5009e43480a50002017c01e802700da019404586010c0a1afc35986690caa0fa423a848f1362027c505406d943e13c44fd402786b215c42bb84ff10d2029401e806d00ca009a036c9fb133a014e1508866809f02941df800100be00f42da892d139a0994027821d03fa26e45cc851107ae00344e4808b0c02181430386bf0d661a9433486550d0e11d414d849905960b4414e404f800227341328359014a0efc02f85770ae213fc4db84f100a62e641eb804f11f9014e000803d12ea26d44ab81f50bb1013e00089cd136e13c41ac85710aee13fc13280a5077e00f400683e113921b94013c08b0c02181435f86b30cd219541814005800200dc2e285bd008200144de8b35029e00640608053000226844de85bd006e053c060898301fe2e6c01e83bf07b20f7c1ee8a33147228c4191804e800b000401b85c50b7a009c09d802700da001429d8001006e2d5410389c1016e09e413b82d8800b0014044406d8a7601041ac83c3172a0564000800d043a14fc0208037007a081c05b827904ee0b644e483071365009e00285710af20f7c1ee811900da009c04389a8823300041ef800d07ba0efc0498041006e00f42de80631382019412e814f0116269405c80c10c0218144c386bf0d6603fc2f5860f01ea04641508a0080db0f7c1ee83d9000a15c42bc806d14a6269c043c437064101b6036821d07be00341df8093008200dc01e85bd010e053c00f80b90182024426f86250006195c12e86a5143626744bf8611027f109c58840918ae20aa40f8408780ce01b410e800107be00341df8041007a26e412e808b0c021afc2f589cb128226d4102805080db00041ef800d07b20efc02080370b7a021c50180291386294c130806500d9021e1ef800d077e00dc2de8087029e007c11a809104ba09844fd40918646019c020803d0006022c30286b30caa02441ae408780020f7c00683bf008226dc13080030023139c4e540058082000401b85c50b7a00144de8b35029e00640608053000226844de85bd006e053c060898301fe2e6c02f803d077e0f641ef83dd146628e40438a30800b010400080370b8a16f4008800502772714085cb35029e006406080538216))))) (q (q (q (ReplayFast.packedGroup 6 0x16b2017c5bd05c500b62de82de805316341484027808e2aba000c0011299006e000894a803300044a34011800224f2007c001129d00363568638801711742ce85aa801301241b7400786da10ca002c3dd16a9000e23684be800307640008037007a16f40018005137a28844d0814f0082007c01080b90182001c5198adf073a0e6c51883bf07b20f5c1cf800f046a055c0188a3900ca060c013808a800f000400289a1137a16f401b814f0182260c07f80b90032007c00180411736017c033800713fe087450780b30a2600c4005800903062e5c51c4009807a0024045400b877e0f245aa8a30801300f430086050d7e1acc2f5860f021d001e0338001000a26844de85bd006e053c060898301fe2cd40a8800300822e6c5108b670bda1b042fb800702ee275c51a8b3f12c60e8c0374007800600145108001134226f42de8037029e03044c180ff00822d9c2f586bf0c1a180412a8067017200f404580f7077e0f2c20e84a314710016001800515be001c10e80b30016002456f8381000200dc01e85710b82170c2de8579001a2c2404e89c116fa028c0a7806500420e741cd83bf07ae0e7c0458a470aa617c421b86010a8a02ac35f88ed0cd2123c1f6400d95be00dc01e85710b7a15e40068b35029e010401080b901820e741cd83bf07ae0e7c21b80110036009c045806500c2267450d895f167e02ea013c03d0c02181435f86b30cd2183c01389a9026a2962013c54507d5006e01e8a1f1362013c4c9401182a2000402f8a29133e02a44c08a0d017a00ac07f806504421ce43ef807b12c100360008037007a26ec4ca81fd139a028c1e8808b0c02181430486bf0d661a2433486550d4e00341ce831d06ba107421384a31391003600089cd07a226ec05185c10b860f5c4e2855313921244055400b87b22ea2003c00515be001c004c00d07ae0242003c0030ade001456f8381000200dc2de8007013a270450080a3029e07dc060809e800f000c002856f000e2b7c01b85710b7a15e4004814f055a00841ce800b07ae26a45028a59086e0a842138858801315bc0038381000200f44e689bb136e1abc1e880a303ee0a942f1800903b9001e56f8001006e00f41ec8201073a00841958b05137e26ec4e089b7137200bc05181f700a217ac35f862d00222cf2002c00100be0014003821d00da0014003821d005a16f401b814f0182000c0208869003600f401389a71312285401580ff00ca00a404583bf03fe293a014c03d0235009e0028007043a00b42de8037029e0304001804110d200f4033802700c6022a013c00100be0874029803d0c021afc2f580270a2600a44bf40278c021afc2f5803d0052264a003c01b000a000c01b85c50b82170c2de85f3000e2cd40a780c1004e06040bc800d133e26c44d289a7132e0f6c25184a1167e10ac0d4855313520ee44aa89ab0a8a0e8c08a8714804f000c002801b0be6001c2de8037029e0304020802701420272013c0050be6000c00380270096018e1e68ac280972c6403385bd006e053c06080b9008200f404586010c0a1afc35985eb0c1e012c0318071175a266c4be80ff171a0132038c067007a022c30286b30c5e180435f863d046e000402f81f704e214b42eb81e1037a0a844cc4063807a267c4c0807313f9009e2de8037029e030405c809b0231001e00089cd005a26ec4e189b700ce0f3400381811329001e0fb80a30002017c01e85bd01161814359862f132a0a8409981db0a5a06ec003401b800a000c000805f004e0874016804100e201b401685bd006e053c060886906b2186401e80a70036021c50a401b8b7a00dc0a780b910d20d64000805f007a15c42bc806700a6022c30286b30c1e006c25184a1083a10cc259812101ed006e434803d00ce022c30086bf0bd6000402f85bd006e053c0608b3502a2018c04c801b0a260c5404440a7805a16f401b814f018202e41ac86190002017c01e80a700ce022c30286b30c1e014c07a851302062c444c940f5807a25fc09f8a1a80a7014c4d840a7807a28544d3898914a6019407f8427027101c65128a0d0a2628b2013c359000a000c07a8027001a02440058062804f000c00285f301ea16f401b814f018202e400f857100820d642bc8071014e00142f9800301ea01042de8037029e007c05c80c100e20d6430c803d0216022c30286b30c1e009c00280030be603d408585bd006e053c05c804106b2186408380fa821715e42b88359086e15dc27f806714ae269c5298b13084e1b7a083c1f706b215c42bb84ff007a042c278894905fa04ca07dca251602267c054806716e101c62de823500e103d61ac85710aee13fc00085c10b8627344dd89b709e2154c4e285451245027e4d2809f130d028650189a7131207dc04fc2a101fe27da048c0370ae215e40c08179001a265c25184a1096610ca020c0370142028c2ee8434804f266c4be8b6f162100160028003175100160018037007a16f404983bf07be0f74020800d000a053c00f80b9018208d40598027144629144d2898700ce00ac07f808b0c02181435f86b30bd6183c5b3804d01ea041c5004027800616f401b8005029e007c11a80b301820f7c0068093004e024426f809e8167087c3098a0c813f027c52e8a17149e289c03282088133010401e897f133a00a60158b1a804f16f401b8003000a) (q (ReplayFast.packedGroup 6 0x216042838c882f17442ab438d873a0cac1c6441585e60ee21e8c2f306c6208441488390382205a0f0c58703c10e361de85c90aad08363a78809102220140e0c19b041905f61c7838c810b0e74097801706560ce410d838100d202140e083d105b61744177858506c6230c209817d06bd104e30e867d02e60af447b43ef8baa12ea1e8c3ef05b5070610d82db0ba20f2442183d1071e0bcc3a8875502e613140e0868086670ccc420440f880e0ee2206c28304ed01ce17780730635102e2c2839310e510263f882e70719101e17387f884cb16dc2c1876f019a09920a0c363123a24642968140880b16a42c9881c87df17441e943ed88d612d21f5c2ef0b0a0f5a1f4c36311c50f5e1b183cc87a70af449443d18772210a1e6c2bd123d0f2e179875c82f716140bd8874879315fc2c18810878f0d541de43c585de0d8c48543c3857a24421e0c34b0049070e2db81c2877f10e457943bb833602ca176c2bd119104563ac82ed0fed02f604d8089017a028c08a43b986c620ea1d7c3630f460afc460439f871e0e5e1b188c287270bbc1b143918d6e16a21c7c2ef05e61d3a1c6c80b101e0e2e2c0836287130bcc3ab436f819a0dba1c2c75b056a1d2a1c1c4410e350dbe099867b017205760cd815c86d7202c3a787f1101e0d742c084c505da070a1b1c5b7098a070a0bdc5bb02f50d860668161131e262c255897686bf0af43b64325857a1dd20b0c58305ee03340b0420588720c9425384ad040a101c5444325864a2a8c2548a96822b04fc2b584c5022a1fca1aec5bb0b6e1fd21adc4470876206a1acc2f305ce1d3219ac2b50fdd0cce162878c828316dc0a043278b6e210a192c407151a12a454342ad858e0ab2191c5d50aad0b6e290855683f7122c16d40b5816a07ea0fac50103e901362e9804c83bb174c0ee43218a461484190808f0102005c1cd43218a420e6218fc56902350c761778088848b074c122424384de2ad4121431988e22b22119c0cb04650c5622880408627117c2174311867a07fa187c5950b26249208bc11714d90c362d184c909f1071e0e3822e821329bc0848a80860f10fc221844511790c0e17782830ad90c06245817085ff0fd408740b3816612c217ec4c900c90b8e2bd857308650b7e261810685b714a403d83bc85b3147c02742d787e6043a16ac4c909f90b4e2bd81cc85a30b8411a42cf802e0074011853100910b36047853c859715442e38554855b0b0c15d878e82ff05fc14d42a58112028c09d42a381461a02142c06b05f20a12150c5910b510a7e2328afa853b1314083429b890a12ea14cc569080a03e20a1c4c9009d04d60a18134852f14b4263813a849b14a403d824c85230d041a88024850b058c310813084fb017410c42778b2e131c2b64271898616042b6426d816612ba132c1df03e109862358ae283bb11640ee425f8152043a12ec05d0251096e1c38aac84b3122c1dc425788ce017a12ac0dd02dd094e02e812a82c3026c05c8160846f11241fa812084670fcc21f812084631aac044422b8112027c0834181830204f2114c0890bce152a113c5e90241064e0c98086844b077c08742238afe16a435b869301221594081421f838e018a10ec1cb0af908365568441091e082633f868b095d037e06f8af6840b081425384ad1535081655284ab153108060588249010102de05b8189012d062e05b818b012d07fe26280f8816702cc04c41fd8b4615f2042c04f0a4a149c04241fb841a09f20fcc48b00f605c20fbc2ef0ff107d6261810283e30fcc21d812083df142c2d441ed890201020f5c59f01e7174401840ed81e6004c07641e3808215ec02741e18ba2173a0efc0a9013107762ce8ae283b7190434981070ad2043a0ecc3f30c82043a0a0c08b013a05020ebc5a5086d07562ea85ce838b175425f41c381120706051813e837f0fe402f41bd8b4a0aa20ddc05d06fd06c62d2845f086106ae2d284550861064e33a8120831f02e404d4185899a132c0124181813a022a0bfc1ab0346025a0bec0cd02c105ee045828516da04520bcc85d0b5105de142811482bf066c0af4175898a04fa0b9c3f5023505a61cc839d065606e20b3c48502e1056e29483ba82b312f42e484b680db01b40da4157866a0ccc2be415588a20fe457d415386520022039c0bf013500f601e8b2300e505362e88ac88287029c04c404d8b0e2b2a01ec03d009905062db851a827f16dc28e413d8b6e146209dc5b70a2d04e62dc847a81f3160426a404380860d8201fc03f01f104d61f283a88267160c20741318b061032090c5830815046e2dc847e823316e423e41158b760b6a087c5830811042e1788aaa820f160426841038b02134a005c587001503fe35d86b081f71aec34a40918d8e024207bc6c70c3d03d6359863e817f193c32640bd8c9e191205dc64f0c7502e6327862281671a4434740ab8d221a0a054c6910cf1029e348866681471ab435040a18d5a199204fc6ad0d2d0276368869a81371b3c2df40998d9a16fa048c6c50b7d022e36185be81131b2c2df40878d9216fa039c0bf007e2d02038c5b9083d01be2448af080db161c2d940678b0e2b3a032c58909ad018e02381ec80c3011c0f7405f8b161052029c58909b901462c484d8809f162426d404b8b16106a024c58b082d01062c58412806f162c20c40318b0e) (ReplayFast.packedGroup 6 0x3dc15e82b90e8d06660cc883081ef066c0af831b01ee192a081cad5020507e62db84c50549024e04680928397035c01241c38982013a0cfc2bb0e6105ee257813795c216a2098c2ef0711024e0a4808f00420e72013c21b0702009c04981370262232c40981cb0b0a0e5c174840a826305ec0fc82bd033e2b7c10d8381039604c209fc5b70b06021c0e1867509820e7a098c5830b6e04c409f41f9857a0c740fc8928863b240c56f838107fe244a0fcc48b0ba60fb20bdc1cb0b06086c1c0840f108504de049813703f20af40e5858504360e041f488c9118205ec43b41f984360e040e5840882ef0b143c24137812605dc15e81cb026d05f615c87bc826f0e0410d81370b0605dc177836307d2247a0bdc2e906c505de09b858304360e042038363039620ea09bc843057a0fa44944093804e0d640be82bd012504c6051831c812707e41ac858504360e0409882ef072e024c467413186b208b400e8131026e024c0bb816385761d0a098c1f906b22b7c10d838102c605ec098813f87d60c7c14b813f098213141c28918863f16141c9891c82f71614177817a83f3106c15e835882ef06a40fc80d9019e0c7c0124137845a01ec0bb4093891616f4116807b003a105c09b401d803a024a20dc3591206232c2dc85850b7a01ec2458adf07020ffc489841705de022c33e8173025e05b40d4841985761cea20bc5870ba6173a1ffc07b09160ffa20ac67d05de022a1ffc3f50b7216141778087011619d433e8173155a04bc475816f0192048421c842e878b0ffc012417d804e0d64116821b02fa0f1415e848b0b7a07841c083eb8b0a0e4c48f43c5804e0d6415e848b0b7a0784494435984360d64421882710260e04098813f098e0f1209bc13703f50d6610d83811086204c4138131027e131441d413187ea01ec24583810d3e1a8c33a80ab02e604bc0b780c902620d5619d81fa868b0f641ce831f865607ea0bec48b0b7a16242e7807b0baa05de0fd8345026e024e049839c826f122c1a28355073a00940478095028e05bc0b680cf036d02f60d482c70e11009e01380bd05de0d6205ec02704360e0405e817707d6072c2c283630b6e05f418f813711150fae2c2821b0702072c0bdc36311f105de01380bd12061ddc10d8381112604dc0bb8643015605cc0bd43e98ba2067c2a7431f863e156c2ae813f0546046a18fc08b038619f418f40bd804e02f40e5c1cb04690dae19c832b009d072e0e58064817b086c1c0836b0b060d74045867d07d20d8c05e87f3104204dc3aa43e98fea208c3ab813702e50f5e1ec854e87a30bbc1e543c5828620fa132c2ef04c90ee615e88ce875f168427c40278282009a0a1c34902850e7e098833b009d0e565568ae503e1009e013821b0702063c1f583c9075d0996179875a831f0f4c421417d86c61dba0b1c3d90a75021621c842c80eb15a40e14027804e024c1ca808500ea05061a4805280eb174c2e4822d15be086c1c08141077a01a403c802502c605f42c283c5073e1614177836304ca0fa4200807482c7210c46582ef0b0a240c3bb89130b7203340cd818f02c505061c0833b028205f42c2839f0b0a16dc17783630ede0ee447c41419086232c177833b02810eb62618501045505062c289030eee16e41dc40858b0e02142de8adf0702173c1d6805302810f162c283c4877303341fa81df0261050610d8140856f131c0e14027810a009c1dc40758b3a117421640278b920e7419583bd00ea2b7c29d839d06720cac00b8249070a007404b82b70422009c2cf83c1860a0aa21dcc39d06560ce40428adf04360e040278140870b166c27c414186ee11c4018859b070a05040bec17d0b060ebe1e583b8870b210c018859f05760abc38841418b0a0bbc0a042ed85720abc3cb42b7875e0dda042c08507b20adc2e4854e856f0f641ca8093056e0b462ea854e856f0b2c12483bd0b7a078456f821b07020b4415b82ed06920faa1afc3f506be05ca176c2750b7a078410242b784920ef413a85bd03c2086c1a4884307920adc0cc82ec856f057420a82b686bf2b9408742d184920ef411683c083831e24162882e8333209c3ae881d038221220aec40103ad021610d8381073a007419c832b010a0d7c13a8199009e0e142e485cb07a205742c282d1060a0f5c102415d84360e040ae4413855e214a1ebc2ef06c60abc15c879487a30e7419b83390b7a10621d7c37b08e218521c2c39d065609241de435f873a0cac19c804f06bd0dbe157885486bf0e041ce801d010a105c1288075012e086c168830506be16141e982ef07ad0d7e42183c9070a086c20a4325833609b2168c22d05a10bb61e88752840b0ae415e87b682bb0f24199815d06c620e40f7c2c50f150576179875b058a1d12042c39d00420cac19c85bd04360e040978149030e0214124827502d2013c20d81ef0b0a013c10d820502ba0e3c1d7415d840a1614010801701e2086c177836302ba1eb415f890882bb0bbc0ae835e840b008400b80f105da0bbc19283c302bb0814066819b06de05745428a8b099e104a0f7c021002e03c41958339066e0e041e483bd0b9615f42c7841d082a1d443a787530eb61d540f78744883b203c411882b0f1a20d442081ef82e6081435a81ee856f1d6c3a282b70e95106e1ce8339066e161c2e884198afa166c1c6c53d0a9d))) (q (ReplayFast.packedGroup 6 0x1f3203bc48b0a4a01dc1e3433786920cda209c4cd02d103be07781b6881b1644463440985721bca1ccc01f08060e6200ec01d0765101e1a680e687df0bc43e043e985e21f121cac4890872012c06e83e9105e206c221870c81d303a457b4315904e123c40e40e789120c5407341cb85e21f3a073c39501ce035c02884cd099613240e58ad7001201141bd43ed85e21df21f5c2c70e090fa641883d9889a1104380439589120e5401b41b7836e0b841ebc18902d50f4e012814702d106de0b5816f015e06da1dcc5b90b6e24021cec48f15790e662c485bd099a15f2150c48905410e562bd8050871f16e4045867d0912123c556807104da0e1c097819502d6067406e8718862b0fe418a438b89120374233804a8713168c0f384c909f50dde2e3803086df147c0f0436b855e216a1acc59f08ca2bca0e5c4890af6133426581cb006d0d162348af2866f149402941438a4a050a017c21b005d0cce4828aad11d9019e23480668657167c01642a188d20a82190c5b912050c7e0ca816a861711c403342f98b3a2bca0a8c5b902a10a9e137854a85430374025429b8a3e014a12fc2bb0e5100b6153802c849b074c3f541f9858a1e1a0bfc2f10f8d05e617883e882d308bc17240bd80ba0dea035c57f02f100be17d802e804f1334032401d80d6148400e8027101e05fc18f839d066e0ce4126836e804f05fc035852102d202f4035852102fe161c2e88027003a0e3c290831f073a0cdc19c824d0702097c295858503f2104a12fc52105f101ae1cc817f012a0e6c19b8339049a0c2c011806b045e00b2035c3d90ba201aa126c5870b7a167c2be42058a3e0bf20bfc01d077202f20a0c2af10a102f600e88128173097c34c409387e6234a042c2f305e21d22035c5230a9d007600e809307da00742e385210126148c28f8381010a0f4c420806b0179024e00e852107360e6456f80930a46008c11780170656008404a808f0642173405c837708e206dc07781708263213c20688a481270074290851f0a46024c042c01d0a46147c2908130803b00740bf80850ba2161c3bb8027028102f63ab80bd053505fe00e818e8127240c48d88430fd224a448988a70b720fd417a809282eb08141994093888e0cf4112401d812600720b4c36b063e0e72049c5d10a9e0f6420340278b7a2afa00ec093004e17540ba848307de00741ec82d0803b00741ce8169002e02bc0bf807c84270b1c381420d858e1c3a0bac175004d024e01385d502ea024c1a2854e82eb17540a0c3d70731009e0a0802682c304bc10d82e482830dac0a0839a82a30fd41124149867a076a013c02702910536145856c82930e040a681510b6e160c17782bd02920faa0a8c2bd120d05362db85830f9e20ec41382f107160526045821b0cfa0e2209fc2f1013104c61c0813105de0af448f87eb081e22aa098c4090f9d028602e837c804f02840988093004e0af4126827502f904c62db858307020af448f88ab05de0e2c043821b01f60a8418840a1810a0e043ae883b104e212441883f5088e0284401835902c20932050c33d021e19dc05080a3075605d4034821b049d02160a880850262210c0668583120616e41fa80870cea048415e8439029a24a2042c41715be0e04106808506d60e7404a831f07ae175417b80cd02a2241c48b83f5072a04fc477821b01720abc0ae886e810b083420d841705ee033456f85bd07020524109891f010a161c559421385ee160c1c08212810b16dc2c18adf0702247c47c890b063e0fd41ca839d010e238c19b86750b3a02140904149819a05442ea85d1122e241c1f58395043623bc157886f02ba0522106c2bd082d0526172820d0291106e1cd802100460e641ec8095082e054400e80b904360af42a783810ba2077c1f544178b6e160c1c0841705e60d8c045821b0cfa209c1c4c38902e5105e20b81411075105e1cd836b1075103e2db83928817086c0ba406b864e01aa204c2f108110fb62e685c707d910262db8803072620ea203cae70a790ffe15d872087d3067405943cb96b20dfa112c58304490e7e2c1839f01310f0e0348246876309e4165439f815208ca153c1c7054d0e5e15e881287270cf42c18099010e0d8c05380fb075608f41884389825e0b921c2c59f00610d8621e844711ad0be62e8854e80d71f2c17c806a863f17441eb406b8b061f2c41a87ff067a01ac04c80a707550a860e8824b04ea1ef20e0c503054103de0e082bd01ed0c7613a824a854b0af4421421383f214ac2a741df8522014a0d7c05d042506660ef813282c309d40afc2c50f2103de15c87b08127009c04983b1049d02e60a482e48127009c05c85d507de12d40b082e5012611b40d740b98b7a078405c83b9102502e601380f702c202541ce832b0042005c07883810172057c0cc4161830e0624017415f8b7a07841de806902be0bbc106802f025e05842db858306c2026405581730ebe0ad43b3420d860a00b20ccc5bd03c20f4a05cc0f7004e02e40afc18d05c902e61938095073a0cac1c0802f025e0ef403488310796160c04d8099017202ac0b9815f0ea103de01382e50b7a07840138adf070204bc0a4802d05f60c2c0ae80f70772083440340f7804e0e040cc80f70786093c0348161857a16dc0b0876881ef0e040138021073a0f640cc82ef0596099c13a824f00d2) (q (ReplayFast.packedGroup 6 0x3cc454413195de04c209ac44304122ab2098c581005e04d439e86fb02621c9a09ac581033a04d4247844304da12bc178868b0fd219fc12d413591d61f7c1c382f1081e03a445a402f913a1f5438c848f005d042e5778073021500be178802e8217241439585d1070a0acc42f4073802a0c84014829f0846160403987d50fd21f7c1d487ce80e7160413782f10136022c05d867d021601cc42188eb03a601c40b08ab680e709bc2c082f1011619f41c38aad026a103c40e833b116a0a841578727033a01ca085c803113a074c038816102150a7e0148827055e0a7c17043a987ee123c1778abc868b0d143ed40b387ca02ca1a2c44906bd0cae39982bb107502be577806f0e8202bc4664247870209bc1788581013602ec12380690112027c0ff833b07690c7e1ff8812802b108c00a424380d2090a170c72b0052008e15d8826802b005409783210016008c3f388e311f20bc403880ab01321614014883a8047008c5778581002a04bc19082e10fbe1f8c3e7841500e10b8657782f10b020c84045867d05c2209c038881c85c30abc14f807104ee216214fc85f04ef167c0f0c47115e500be0ce844304d9008e00a8581025e16f424581b7064209dc014802305de0c84045867d055e00bc13781e100e701cc17d82bb06561c4a13bc7df0fc61bec2218071091e067410441e1833a1cac0388726805f241403888ec802b00bc00a800b15de16f424581b70642161c41d891d0fce161413782af10ca167c19582b705f6037418f8072805f160400a8aef0b7a122c0db802f03c20bec17041e18b7a122c0db858703c2167c1a282b683c30bbc19082af0b0221b43e9826f03a60224039800d032a091c034816c805f0c840e58843108e1f3c40e826f027e0244054864b03c205bc0b58069032a090c017831a83c3032406e81f11025008e387881d0886160418a81cb04ee1c3a00ac48b004600a400a41b78a42078209ec4c50279008e24581b702d2008c00f8403082215d4579424385e2090a00ac29f00290a8e1a3838a802b00540b4413b854604ea143c3f5050d0e761c383a886bf0e1c19e82ff06be19dc09780a308160b921ccc09d052d04c61fb813086070bbc1f742b78b7a05a4172801f056d055e1bd815700110ade0118403043905e6218843307b6128209fc5b7027d04c6178839c8017002c2d382b680ab0bc4181400b80aa002c0988029105504c619b800b125201540bc86e70262210a0bcc17900aa210a0bcc40706422bbc46587e9114e249c0bc873c8017015400583990052207a1ccc3370016241c02a8827080e0e64370813087332bbc19088b90fc6227c395890502f3160c1f2844902f108de137854b0d520bc4048400b801601540148830815f02bc11b400b866e002c15bc029056d002e02a8407001600a4409400b864201542c183f50052072c401808b157a19f418a8425001604bc2e3841a826304c41e983778a3e01921b7c0db0e5d0c0e04382a78cea0a1e057812084ef0674136413181ca2bda057c0c915ed0156143805480ef02bc01c816e80ab0bbc03b813100aa0c841d78585056e101c19b809101161aa404e830308560a9c1fa8277055e219a13bc5850116027413b828306dd09de045809d04ee0dbe43680ef109d0c0e1908407013202ac04886a9073204bc18182a7913e241447e87e307ca14b415343038b3e16c41814131856e174457385bd056e0dbc2458055080e07ac098430380e2227421088b482630eac0978131055e217a098c58506420264055830307ea10840984303855e215a02ac3af056e015403bc2b70b360dda02ac42d080e0c842c2805500ee024435488cb0fd2249c4538921120621ac13783e50b2e0fd42a6854b09c20c0a02ac4070b3e01dc46588a712060efc02a40778a4a01dc1a4804f0dce0f4a216c5d10642161404c83ab015604bc005890300e223aa215c8991172231c46680ef870e0a5a00ac015003e03ba1d7c3af056e101c15788630733167c0b4841b00460e642e3800a883f14b448743af883e04bc2c2840705de0ebc04c80ab122610ac45f437786ee0bf2215c8a1084223d2211c59d0b61104e2e8800a875f01dc37183d30a4a019215bc2b7104e101c15b842310220cdc400882f064e0f241fa8841070e1f3417880990116022455e80ab013a179c2478173103604bc20983ab108a0f9414b826f107a152c1b6852b075d10a6264842c88470adc20388311026111c2038337056e0f2440983270396026405480ab0855032e06582368757147c20d42b7866e0af448382ef085e10a44948585122e10ec1dc80990156108c09782e5043622ac1c382b7075623ba214c42f0b0a0ee404c80a907ea04840648151067602ac211812f08510eae1d58924885f101c46743a58992014202ac3f50b72161404c8151015202ac19d81210192032c214812f02e601c446e873d074a0e8447580b308be0654092805900aa020453e442d86da0eba1d5c41306da168427e81c705c901d61c383a90756129c11e8075027110ae1fa842502a20484097833b019210a62098169009e00542e680ae884b05cc4018387108504661fa8118815f05ac0b780af0101108e0b988ab070e24a2210c3f511b9107e2dc85b711e510762b182248837104c03244178b1213240fe43218b6e0c821e9c4cd09960f4a1e3c2ef05e2) (ReplayFast.packedGroup 6 0x6740cd86ea850f123c25742838b8e0192111c581044615842af810284d7147c013849f00ca2bdc197803b01a20092130c3a10a8d089e24383bc835f06bc15c82b10fdd011e36b8227008e0abc15586d8844f089c374859f0dae0abc36c4227857a1b5a00ec4890039076611385a882b7076435b407b80f6056a042c2ef0109097e293805284b7149c01340e98b3e03a212cc58104d9095e1db85cd076907560ea800a84ab09d410c41c380ba117c0944121810e19d4090822505160cec0e1856c849b168c123c1e7055502b60568080848b1694219424380ca09062b982a8830f061c0a7423f899a0dda11ec1470383033c063418f861e063a0b1c163057a070211dc2e70f7d07562de81d4847316e42dd8886846f0b34165423384662a8453d823d153d08ce1198239047e29e2119ca7704762a72089c2cd04f504260848113020229c208cc08d023108862c283c88437018c09a420d841a1faa049c401018d00360068093116d05de15e8176841b24a4110889681ab035401241f983220c220bec2bd03f105960b2812282bf057c15e817c81af1224298802501ae017a0eac48503a9082603d825880e301c40ffc2bd0419072e0d48158838f0aec3c841c58e56123c393416382c60ab420441c1855a0b1437641b7818615f20afc15f1091056e245815a835f0bb43c8418f8b22239a0bfc3db06f905ce085809082d709344244163855a1c320b0c1a9097d050615e87ce827f16dc465413d88da0712097c05d08da0dfa08cc08f094503a62e9846f15c502ae2cf85d304c100561f988d4801b0fd41fb88b280170054006800b015602ee15e883a8157036c053c2c70e6501d61b08441115d005600680150016247a00ec0dd04ad003600e800c80df0aec396400d802a003448b401d857a0072034c43d11c101560f2811a803b00340348055003a003445f883108960dba02ac055001a01a6074883080ab01a42dc800d0b0222fc41887e507ea0152034c00d11e900760068015105e03a4037400d823201a400e812f088211342238075001a210a03ac7c50f862bb437b400d898a01a4097844d087202ec2dc801d0b0200540068489027a2bb41fc8041027e0bc40aa833b014e02ac04380750df904f626284410b7216041ec839507d20a8c19d813f010e1fec05380ab00eb03ec03a80f8825f0074421812f001a2bb4034801d041904be05d801d001a0c542dc8581103a042c136838f033a0a8c387411b80ba085205dc0bb02330af403440bb803a209a034c06f00d22bb400a801d00e3058c4244069802a046400e88490b7201bc034812f002a212417785b90b02022c33e807111dd01a617784890b020b943f5821b013602ec15d82450e8601a412a4119802a241a016c25f10490076074800d80de15fc00a83210232111c08d810b031e024404586b70cfa0704098813d07ea0af40a8835f0f9e20fc19d88030b46122c00e8847005a003200ec521003a0ecc2468381027104f615e882682630af419a411b8232046c06d8447064215fc0438675050e0b1c395402d85f600b208dc0db05e20b1c37d4119872e036c163872080df002c00a891f002a245c00a806f0fd5032e42482af10dd01be00a8929002a046c014858107720bc404386750112027c045867d013602ec424890703a6032c03781ff0e8622ac19d848b026204bc08c8173091a091c4958521003904c60e982e50436071c09882410f7a099c0d741358b4a0aaa08dc015119d03fe15e882881e70af4405400d8b0216e417880910c9609bc18d848b04de160417880990156022400680870cea024435483f5032a046c09080ff01922ac40b584ab01e5046e0ca813f01560fd425484ad023204e411b812f0a26090c0b640ff8242043c06484cf07860c02079c12f023100be225843d0e45005601780150016242a017c02f002a244a037c5b7041100be211802f002a00a405785b70b0223d447088a107ee022c1c3867d01e500be00a802900de0d6401740f3823605841b140af85de05fa017c7e5098a16dc2c082f10282021c43188e1005e20c2037c06f002a1f92037c135002a00a424582770b0216f40db82f10b6e02bc079813f011602ac04e814100de04bc07f406f8b0e0adc172859b043601bc09e414186d6207a09ac0290b6e005409a87c70fae1f7437c82ef073d04d62c0813f015222fc470883104661cba07fc173048e074c41840f390c20abc41640af82822022037c41f122900be1fb82830b3203fa00ac42300160054017806f11f202bc451891b11c620ec1fb848f0b0a2af2057c00b002a00bc47c8aef1146246c4718733070e123c0ce813480e70bc43e4406f801600bc17887e6805f03cc00a807300de108c057802e8263074c09840af8b020c84085808b0cfa02bc3f4825b0fbd02be2c08321011619f40578843124e1744157838510d504c61358240815f0e1c2078aad066622d440e85d1055e02bc42c410b85de072a017c3030b020c84044809f011619f42c38803005e227445387d503a601c415781ff025e213c19d859f05420ada079c06f00e600542c08321120a240c3f18827113e174417881d30112027c157831110be22e4057c59f15f101be03980150642042c098859d15de03cc03784130e8101be03780af068a1fa2057c58105e2021c33a8413015d08261c3839281e7)))) (q (q (ReplayFast.packedGroup 6 0x1404082450b9205b200ac0c100ea05e428f81df00ba09ac06781230252070c21c800b16a2090416c833b03ee08e41cb822502a20052058c0b104a1030601480c103fd064e5a581bc818305e402e825500ea05e4135808500ba147c0ef802700a6019410c833b0482064c0cd8123087203240608169047206641cb42378102023c1c9417980ea049428f817900c9082e22f83008163098c0588236824b081403a403f819e049200cc8bf088222d2008c01b036e04a2000c011003200fc00041798a3e15cc0bc41938a3e064c121419b843204ac0c9c27905d905e6155802700c5038e04780950369029e1e9815280eb038c1b3807504160f540bc8153014d05e616380750416038c1e9873281c70d9c03a820b07aa038c0a98503054d054e2ea846d014206ec0a983db07ba0c22071c3d50416140c03a83d3054d034617b80cd032501d607180a701c601d410580d1017501d6071890b01c6029c071817900ea230c0cd80db0175066e07188e30ede066c15e883b05ca1a3414388f882f305e407180a682f30b9c0bc820a85cf038c05382eb0415038e1ea850301c60a9e163873681c7140c10583d501c605e4473890f054e231c5758158854f110428183d507e60af441f80db054e1dc4346819b050e23f2167c2bd103105e62d2845f038604d41e081e5037600ec061817881c7082c28183d505d622442dd82e707aa140c10580e3118e03440acc2bd107d038e28183d511ce15fc15e8159107d034623380e301a20cfc16742eb80ba117c0958b510379082e1ea820a858320fc16087368417082c17542f587ae2a3a175c7b30a0e2462105c5030a161ed2101c203041629ca174c2eb05ea0ba43bf43d7838a0b0402142eb8f060bac3be43d5805209341a9c5a702bd0d0e3cf84410f410cb61968ad315ed0c16182809680bf121c025805f00820d0c069404b890e0fec1b780d306a6012a06ac0d515ed0f261e486ff088a20121e4c43d08961c020dfc275037d0c961798324825b06a409643678792140c284836712450dee145837a86cf09341b383c887a7115c02e812b035a069422b809707530da405040df88ae01740d4812a81a301741d480df01a200920acc2e5010d0346068825c823304640ac43cf857a205a1e6c2bd106d0f2648e850d0f662474126850512310f1615e88328787173402041ed889e07b2140c273012d061e244805f07fa05be0c3816e849f092c12780b105010efe0f28024846b06341eb40838162020a023c04704690126023804881a7011c06943ab808e0eaa0e4c0470391030e02380c2830b011c0c2426b808e09aa0efc04703bd035e02380d68523011c148418b808e062a05bc047016d025e0238096804b011c012436f808e14c2172c3f3087a0a9a083c33d05ca15842b180b9020d061e0c3817082970d0c1b740e585ba052a06ac04701ca03521d6c55f0ace076218dc3f30325011e0148046817f02fc18d43158986140408341e38b020eb20c1c34d08ca2b8c2e385c903c5010e18a8830807f060c213803f00850d9e284850b0f7506fe2918322805f06fc017404981a6012211ac367046a00921ddc52903710ede13b815e876b10f422387a685db06240da422b8b7208aa0e8c73f05762112022c1e5041d00d6022803505d9073e3c881cf03a21f3a1d7c81d087a204a0b0c5cd0b8e05821d5c52700a6096c14840eb87fa03aa1d4c1e5042903c62338116803f0f942a6400788be04ac078805d003e1004003821a824f12340d840f1824e04ac01a80f083db0fe40f643a1858e1bfa037c06f105d07be15e81ee873f0af43fe40eb80f203aa1cac3950f160aec378439585860ae4383411586061cc415d883881c3045417482f70ec5034e06980e10049001e2d0800680870f3c02140ad88aa02b20c7c5a7031d059606081648007120c001431d8a4e0c72036c06d02550b9619e844705c90ce620e833884d309a4299854882030404548439386fe054c1be43198ba20c621c8c4c9056213e20c9c583032504b606e812c871f11b409640cb8262032a1c1c925125614b4494436f890e01021b1c363055506662c181988623021c2b281068187030c1e241c986ca16941fc858b069e0dcc0078311026a0724012436b857a20c2003c45f000d0ce6223806a860f0ce41cd41df804e077a14fc5630abe064a104c1e7026906fe18381bf0896113445641bf860e237c1838449116500be017872d0e3e10ec392402f837e00bc38e41bf888e0e0a08ec455037d045e1a3829e821b14a410441098212043408e811686c707240314235818a13cc27b857c843b087411a403f95b600fa021c42700850d861ee800883ef0b9c0fb433386660aec163880086bf0f3441d425388be094a030c21900c10d162d28430866b122c1d943338e2e0af437e433185e60eea09ec485035204f2197c3e5096104861f9812082770d341d24139870e04ec09c431181a61154094407f849e02c403f4309896a17342a74303858e0af4383430186d210ca115c4c3045507160e2872e84c314b4130829685db06dc01242e583b60e42170c2bd0e090b2e29382fc856f149c03242458a3e153a056c3f9048900ce01980ac83570fe40d542b187be14ea156c5830b0a1bfa150c1e704210a7e243804a849309240e6428b87aa0cc4004419785161dac0cb872e8517) (q (ReplayFast.packedGroup 6 0x149c19d8131005200f401f805302ee060409a811302fa056c2d440538a4e017415b825b0af6014c14981df02ca0702029c57b047a0eaa01fc377047e15ec2b9829103820aac0a38799063a018a00cc33b000a04c4014803d06820d4400c8053016a002c051816d0872016401f81e9002901662d38177023a03da01fc1d7007d014e014805306820d440ff8439000a00a409881a9007e01640df403f80ba00fc1df821480b3037c1a94053867600a401e805900a60514002802900b2014c051833b007a0234089806a811b037c0cd405980520cec01e80590216051202cc131000a0234242835100520cec01e81a908da03bc0c2820b00b2044c08c81670192030202cc46d035204d4095849b00b2081a00cc0290676001409885890a3e07540518053027a05b40ff83770af600640d881f9037905b601e806b0066103209ec0050052169c09e8070828b00cc00a40c18b521adc320818d02660304035408d890a02340d1814516ba05b2105c1a9090a0a0c25c40ef828e033c45d80c6800b00140fe40a3857a0d72041c3d103250016002808280930fe422a80488107020c01480a3007a044c077813f857a0eba077c3d100d6086c09f40a3857a00a41e880290262020c1058847064e210c2bf8089014620fc40180ef104d086e019833b04bd00ce2bf80330d6e16a42af841c841708fc01b821a806719040194203857a0f22041c08303fb00a40ff41e9888e112c170419380d605fe2db82a48227164c2c882ce810704c4089817f0106006401481e8810700f4014813102fe02141a9827d03ae020c003818f0b5207f40358a5b0d6e25bc1d3819282ff044c0988029007a0ddc14d823f067605fc0c781fd037e10e402e827d0256090407180b683fb02142d486b70c820634035417f8ae615ec22f8ad1000e086c105818b04f9044e014846d022605fc0fe81bf00ba075c09541fd805204c408981e9800e0d4c0ebcac504f905fe0148085007a0c84035859102b1044e236851f02fe1754168838d02260f7405041bf82ee10f40be41b788520db41588312835b15ec2bb8362833715fc04c806b0152158c0878176832715fc04885b7114d06362b3810f027d00ce01980908303087c1274157811e055a0bfc51f064505e62bf823082df05fc1c9415182a20eca0a7c521068e089a040c16f010202340a7409f81120664112809f0531015e02b81ad025501fe03f824a81c30eb407041038b02040a004c00906f105c619e822a823304645ae40e181c201aa0b4c1c30b4a04d40f282070186082a0aec593088201aa098c0290261042635b86710d26042201bc2cb006d01a60348805088220220a8c28b06f104b61b7822d05a502d605a8084824b118c0964107888e041a072c18d01c9048e2db8180823b111c19c41098b020c42070c559053d00ee01d835681ab119c12e40c585de0fb202dc21500b609fa060c2ef05e21f0a05ac00b00a502c6177870a80e70bbc03940a588da0294067816103bd029e22f83a880fb11b403e40a580ba06a41c7407d869206ea034c447087a205200cc019088e01a203ac27504f90186030821680cb0b341d8404781ba011a029c2ef05e208ea01ec0290079011e2338128802f005c03e403d856a000415e87ee806f148c13a80b100a500d622a83f9090e052c069811c8067159c0874005869a0012017c03302e100861398057043100461a6805d0021001602880530af6132c26685cd01a600da000c2bd000200142828029107d001600282bd00410006000800500ea168c0f38389173a0b52010c029108d000603a8001004200ae1a6846100690086002802b058a0082015c353000a01d42d1802f0b86105c0158589065a0e92017c2fd00e9004e17e85cd0b8e0e9425f8013097500060008005005e14342838922806b0144029857b078500be000800500431eec28287b4803700a41a9400180ea1324000834d00a10046233837e8003001403a802f06a20004008861506e6023c29d830c8023168c15585a300ea13242c4802f06a20d040f480050056169c00084730022006c01281b715ee01d4002802b0b4e0004239837d0b4613242c4802f06a20d040f48011003600940db8047052a0084084870e8003001403a802b002200bc1a883410676050c26485a30b1200041ba837305aa019415b802903d202d42e185cd045e00cc01281fd006a08cc062832107e205a403b803d0a1a038411287d8802322c428683b5068500062d182ab00ea00bc1a883410992168c2c481e9004a004403a802f06e20b2c0f48075005e0d441a080250b12132414a80050056127407e84df000207f406283f1067600a41908169007a127415f8043040500f617482250f4900be1d28074805713242d1836d05aa07a4028829107220572010c49d02120bd40e28a95152629d4554802b014a0afc01e401386e20e42002c029000a004c0df8352802700a40028013049a029c0ff4015857a0e82009c0750a3e0014168832304f608141664005800a01d41a6829a800b01d428f817903be008401380c101aa00142d3827504fa01c2002c0750a3e009c0ef80210182035400280750a3e077c01085a7066e12741cd8125002a11cc017801307ae0ccc5538aa9074629fc0198236800b030403a83370016169428f81df055606f4009840116a2064c59c81f903ae) (ReplayFast.packedGroup 6 0x152435486930d3a004c14b833b070201ec4018387004501ae177800880bf0024014810a80b7016c088810080b72a0c0828a8880b31c9c39b870f0e42165402a40098012108c004804d00b200240f58007005200fc57a843900b6010421c80510096140415d819d093a010c532825880b7010426185810e1e1c9c2ca80550b721caa02cc009000e00a457a8465063d015e15d881280a30aec423404b857620c2020c737057620fa01fc59f048d00f640d82bb0e49007e39a82bb1079007620c88428013028c003c0030052002400380e900350026003824d07a6054c0748003025e0cec49280511255001e0148003000e07ac0048075078d00260048017808a094c00a80e3009500260038075000e07ac001891700060024003802903d600fc1268017003a212200bc05d03d60cec19e801f0a42016405e828b0766095c2e482db0a9e09e400b8360803f000c455401d8b0223bc3f5843b03a6016a003c003000e00a413b801b85de2122003c277000e0cec00d845f0375006e004801d000e09340148003003e015c01f803d105e243446f850107e616541dc84c3003500f600f80fd000601041dc8501067600a40f980030b020a5404485e703f6017c36a82c90da600f440d875b01ea09a4198832507c60f9c249888e80bf160404c80a9098614040818003051e07c44774057800600a4126801f0772160404380fb124a05ac0fa405587e6053418d405387e603443bd400784ee00240148003000e0994029824d00ae0c5434c80a9013a0154177803d05ae206a003c003122e00a4004801f0006093402f806b008a0054003406b8006249418a81e30d32159c054810f087623ba02fc8c503c616e445b405b813e15942b380b901f1007e001892a803b002413b801f0006007201fc003119d007e0018277049a00a401f805300ae140418a86930d520bbc18b882f003e200202bc2ef10790156177881080a70bbc422403f84ee093401f8003008201461dc81e28083000c492403f800609dc495403d905e0d6c408402f8876233a00ec8ab067a233a004c0d508ce0154069833f0375000e01481ff00520d4c00183d3003a00f40018009010a00040e180c9057a204c0178447106100be0708396803b027400140158b4a070c22f80cf01b200940618365086500260aa8aed0029000e014800900060b14000803d037e0af4062806a80130af402d805d0006007400483af08da120c15e8113000202cc35b869310860a7419d815102c2020a004c003000200f42c0806901661adc0bf81728007007401e802f0006119c0a783470795000e01e802f010a007400085a7001205f42c9846701e20d1c1bf8b59023e014422080f70006171c0dc4009807a0074233834700ba017c01f81e500b601040478008805f0a8c00ec01d01b6005200ec001003a00f409f80b30d6e0af4409805302920fba00ec01d007a005424081a901ba00bc092401d807a0072020c27f042d007600a80dd09120e2c00e8077069e0ff40058080807b00a40ff8353049a0d4c01e804101be00f4020845b00ae094c0d2801500f205a2020c353007a0104045c46d00ba05bc0e5404186a6005401e808d0226000409f8082807b169c0af803d013a0d4c01e8041000f029c003804b84fa02dc0de404182aa005201ec353009601040348113000216a435b803d01160d540ed408b8d6e1a4c15e808a809701040348113000216042d486b707a20242020c0410546012a048c17f01210106020801480f301e41a583ba81670af4202409d8386094c06c81a1034e05a2045c80d06aa0b7a034c2bd00d1012e02e838b08ce00741a7833f0af6035c0f281cd041e04b4100808a808314a4243834700ba119c020857b009607941078249077902362308029068e2bec08b83bb025e03aa045c46701ba061a02cc37b0669006e00d827080930bcc1778754802b00a400a8005017501160f28134802b00a41e88029002a0af4401401b8512040a00ac02900360af400a804506d6110440e40458262000400d82bd002a07f401e846710622074530815c807b0af401e401583fa0af42d3815f003604c4000805d04a6038c01e80ad035600541b2818b008a012201ec00100b1006e098801b03fa023415e8aeb0002169c2bf815f00b62bac41f8153108e209c2dc803d0122022c354809d04c2210a00dc01b03fa04c415e802900b600042bf8813104e05c441f40a3805201c2046c001002a07b2035c1cf0445018e2bf80b3065e157c09b405b83ce046a02cc8311026041c40140538212204c19e880280a32984035403f87f6052a01ec581045500560e480ac80270a7416f8920800b0014165800f800a04ec00281310052169c009800f02c5004e0988005001e00a42d381750b6e00542d1803d074a004c19d80b500b1004e10281a90025005600283a5000a08140148085026200f419d800f02ee06dc0df8032801f081415081e700b500160078005002a039a00cc2bd07d500561a6800f802a097c01481ff002a0a6c01e85890036075c02e8253001e014410c857302ae09fa00ac1310052169c00c8015087200fc0b182b70af6080c1718345037a0da41b981910502086201fc015000a00642938131005200fc0298181026a06fa00ac33b005200f40318015058216442d480330d6e190409982ff051a084a031c0050032))) (q (q (ReplayFast.packedGroup 5 0x233c424830f0772006c02a401981e6230200bc00306bd004e13b800a801f002c001827706bd002e005804d00e10036160801e8017001c02182cb001e002c002825f069a0adc260800d066600f40e8806f003e0074016852d091e04e2007c00700860b2c007859f070a097c19b85c9056e2bcc19d853908720d641b883750432090424e830704e60f8404b8305046a032419081f703320c7a007c0070016010c293825f03be0d3407682b70ae615dc2bd825f06a2149c2c4807f043a0aa416e80c680170cdc02140078006004c0078007001607ba003c007001e0f4c00c400f80260d4c0098023002e003a011c0030176004a00bc019000e004c000800300fa0f3c039812f06760d1c079843d0065004e0098007002e03a40af40178156058a009c013000e02ac1e980708027004c00380ab1091004e00380130156006400b80a511de01f402e846d119e0fcc3f5877b115603341bf833b050a06540954019800e02ac0384017802600ac00340138006001c026891e8017003c1a481430a4a16242d281ad009d001e003815f0016008c01f80130032082402281bd00ca00ba009c00b002e008c00c8011049a000403480af0026064a011c007002e00fc28f802700460934018402380160004011824d031e20740858441032500fe0058001057a05040858847049a09bc0ac8327108614b40bc4023857a002a00bc00b000602ea005c007122e008c0058007002e147c1268027006301940de8071005f094c00a82ec802f008c00380031072005c0cf4023800e21240058585000e00fc28f83c700e2004412683b911de233c187843b0241002e005804103ae094a005c0071092093400388ef007e16140208011000e0f1c1dc8031001600bc0114041800e01c2018c383125208340188924807f001c001891e8063131c091402380a6233a009c5930b222362003c2770b3e000c01f83950062171c17e8003007e0e54211859f006217042e380b50b922bcc21c8183000e004c2c3802303bd00fe211801300860d642cf8af308720e142e485c7007e2c1c2c381df016a0104011c00b0472008c0ca88bb0afa1304025819d0e1d012e2c282bb00b1010e001832a8027004c020c04b0e5d004e2118af506b2065c24e80ed087202140d980410026016a020c49d055a07144f0826c8047008c2c180570559008e1368013838a0aec02140038052004c001815e802709dc01480030013002415c82c30e1d00260e386f4800f001c16182b90e09001e37782bb0f11000e00180290012001c0f5801a800f002400380290026014405840138012017c035824d0052210c00383d10e1e0104280852d062e) (ReplayFast.packedGroup 4 0xc003c001057600a43f7400588a60be2001c713000300a400083b700120006003800104ea002c00782b704be08641ba837305c5000600080030016037c005800103ba01c2001c00b00020f4c00280070006149c00580010056097c0ef80ed06a2024c0de80e500fd001619b8003801600040ee800307a60452000c00d000a003400085a70016000c0098045002e070c1298015079a03fc024839f0022065400c844700c5005e0058013008a003400085a7000600d412681c304a60f1407f8019019206542c8844703b205ec1f88126802700340018302801b001c005800f001a149c0ef845f00ba008400f8242801b001c005800f0596004c211825f03a201bc0068333003a0cec1f2802d073a0e1c1cc866280270cdc0074011815a0d94069400f80060d7c211800b801e002c00382b7099a097c291827504a200e4265802504220c743cc857b04820b740f58337006e0704038400f801607ac00b400b801e002c002c3370009002e0058007002603a400782cb00ba0044236822101160adc13e812b077209941338241032a026c17d80be8027001c00785270596002c009805d00220cdc0ef8005056e09f401084c104ce090400f84391256088400d889b11d2206c46f88e507ca16dc29682ef0451007e09581290312033c0da401b8442)) (q (ReplayFast.packedGroup 2 0x14005400d80120c64211800908e20c2c0f0805d014215cc1bf839305160ca4047809500c201b413f82b7021a00ec094400b80ba011c1c9808f012a01b2001c0290005001e014800a800b00140044003800e000a004c0290011000e001870e800f0acc0034003855e000a005c001035d002600080ca8007) (ReplayFast.packedGroup 0 0xe000c000800d0006001c004806708d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25428 : (runProg 6 (evenMask 217) (s25428,get4 s25428 0) p25428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6339 := (m.poolC false [15, 46] [60] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h63 h64 h69 h75 h82 h87 h89 h94 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s25428 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5371,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z984 28),Z6424,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u121 Z2125 121),Z3382⟩,⟨⟨(R Z296 u69 69),(R Z5561 u109 109),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z7049 u75 75),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,(R u126 Z2386 126),Z3738⟩,⟨⟨(R u28 Z549 28),(R (R Z5833 u109 109) u117 117),(R u28 Z549 28),(R u28 Z549 28)⟩,Z1564,Z2667,Z4790⟩,⟨⟨(R u7 Z722 7),Z6128,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1871,(R u62 (R u57 Z2970 57) 62),(R (R Z5072 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5391 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z6500,Z1032,Z1032⟩,Z2200,Z3454⟩,⟨⟨(R u7 Z339 7),(R (R Z5737 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,Z7639,Z1358,Z1358⟩,(R (R Z2451 u109 109) u127 127),Z3806⟩,⟨⟨Z587,(R (R (R Z5865 u63 63) u117 117) u127 127),Z587,Z587⟩,(R u1 Z1666 1),(R u126 Z2812 126),(R (R Z4867 u63 63) u127 127)⟩,⟨⟨Z785,(R Z6200 u75 75),Z785,Z785⟩,Z1925,(R u121 Z3058 121),Z5150⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5413 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u54 54),Z6620,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2248,Z3589⟩,⟨⟨(R u65 Z418 65),Z5777,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u28 Z1410 28),Z2507,Z3868⟩,⟨⟨Z623,Z5972,Z623,Z623⟩,(R u100 Z1741 100),Z2884,(R (R Z4902 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),Z6268,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1981 7),(R u126 Z3195 126),Z5197⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5491,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z6695 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u100 Z2279 100),Z3666⟩,⟨⟨Z481,(R (R Z5801 u63 63) u127 127),Z481,Z481⟩,(R (R Z1496 u89 89) u94 94),Z2614,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨(R Z677 u46 46),Z6060,(R Z677 u46 46),(R Z677 u46 46)⟩,(R Z1790 u36 36),(R u57 Z2939 57),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z942,Z6339,Z942,Z942⟩,(R Z2024 u104 104),Z3324,(R (R Z5288 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5375,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z989,Z6440,Z989,Z989⟩,(R Z2157 u46 46),Z3388⟩,⟨⟨(R u7 Z316 7),(R (R Z5571 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z1290 28),Z7079,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u126 Z2393 126),Z3756⟩,⟨⟨(R u28 Z554 28),Z5841,(R u28 Z554 28),(R u28 Z554 28)⟩,(R (R (R Z1603 u87 87) u96 96) u127 127),Z2677,(R Z4795 u117 117)⟩,⟨⟨(R u71 Z739 71),Z6148,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1885,(R u126 (R u121 Z2996 121) 126),Z5081⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5397,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1047,Z6524,Z1047,Z1047⟩,Z2208,Z3472⟩,⟨⟨(R u7 Z343 7),(R (R Z5751 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1390 u75 75) u89 89) u92 92),(R Z7843 u104 104),(R (R (R Z1390 u75 75) u89 89) u92 92),(R (R (R Z1390 u75 75) u89 89) u92 92)⟩,Z2461,Z3827⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,(R u65 Z1689 65),(R u126 Z2818 126),(R Z4881 u109 109)⟩,⟨⟨Z797,(R (R Z6216 u75 75) u104 104),Z797,Z797⟩,(R (R Z1945 u46 46) u54 54),(R Z3092 u64 64),(R Z5165 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5417 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,Z6644,Z1105,Z1105⟩,Z2255,Z3613⟩,⟨⟨Z440,(R Z5784 u117 117),Z440,Z440⟩,(R u28 Z1418 28),(R u121 Z2535 121),Z3876⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z6012 u104 104),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,(R u100 Z1750 100),(R (R Z2900 u54 54) u64 64),Z4921⟩,⟨⟨(R u65 Z853 65),Z6284,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1990 7),(R u126 Z3202 126),Z5202⟩⟩,⟨⟨⟨Z247,(R Z5504 u117 117),Z247,Z247⟩,⟨(R u32 Z1191 32),Z6708,(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2284,Z3689⟩,⟨⟨Z485,(R Z5812 u117 117),Z485,Z485⟩,(R u62 Z1507 62),Z2625,(R (R Z4730 u63 63) u127 127)⟩,⟨⟨Z689,Z6080,Z689,Z689⟩,(R u100 Z1796 100),(R u57 Z2945 57),Z5040⟩,⟨⟨Z958,(R Z6352 u82 82),Z958,Z958⟩,(R Z2052 u36 36),Z3337,(R (R (R Z5309 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5380,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),Z6464,(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,Z2166,Z3427⟩,⟨⟨(R u71 Z327 71),(R (R Z5580 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u94 94),(R Z7199 u75 75),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u94 94),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u94 94)⟩,Z2403,Z3763⟩,⟨⟨(R u28 Z558 28),(R Z5848 u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,(R u32 (R u28 Z1611 28) 32),Z2732,(R Z4809 u117 117)⟩,⟨⟨(R u71 Z751 71),Z6160,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1895,(R u57 Z3020 57),(R (R Z5087 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5402 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z6576,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,(R Z2238 u75 75),Z3503⟩,⟨⟨(R u71 Z363 71),Z5758,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u32 (R u28 Z1399 28) 32),(R (R Z2480 u46 46) u64 64),Z3837⟩,⟨⟨Z602,Z5906,Z602,Z602⟩,(R u65 Z1698 65),Z2829,Z4892⟩,⟨⟨Z806,(R Z6232 u75 75),Z806,Z806⟩,Z1959,(R (R Z3121 u92 92) u116 116),Z5176⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5466,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1128 u82 82) u94 94),Z6660,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,(R u100 Z2270 100),Z3642⟩,⟨⟨Z469,(R (R Z5792 u109 109) u117 117),Z469,Z469⟩,Z1458,(R Z2581 u54 54),Z3881⟩,⟨⟨Z652,Z6028,Z652,Z652⟩,(R u100 Z1754 100),(R (R Z2927 u104 104) u116 116),(R Z4944 u109 109)⟩,⟨⟨Z879,Z6300,Z879,Z879⟩,(R u7 Z1996 7),(R u126 Z3301 126),(R Z5218 u117 117)⟩⟩,⟨⟨⟨Z270,(R (R Z5541 u63 63) u127 127),Z270,Z270⟩,⟨Z1205,(R Z6760 u75 75),Z1205,Z1205⟩,(R u100 Z2288 100),Z3707⟩,⟨⟨Z491,(R Z5818 u109 109),Z491,Z491⟩,(R u62 (R u32 Z1515 32) 62),Z2632,Z4762⟩,⟨⟨(R Z704 u94 94),Z6100,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u100 Z1846 100),(R u121 Z2954 121),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R Z969 u87 87),(R Z6376 u82 82),(R Z969 u87 87),(R Z969 u87 87)⟩,Z2083,Z3355,Z5330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z6480,(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,Z2187,Z3445⟩,⟨⟨Z334,(R (R Z5716 u63 63) u127 127),Z334,Z334⟩,⟨(R u28 Z1347 28),Z7464,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2427 u63 63),Z3782⟩,⟨⟨(R u28 Z563 28),(R (R Z5856 u63 63) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,(R u32 (R u28 Z1623 28) 32),(R Z2741 u54 54),(R (R Z4858 u63 63) u127 127)⟩,⟨⟨Z771,(R (R Z6180 u75 75) u82 82),Z771,Z771⟩,(R (R (R Z1921 u69 69) u109 109) u117 117),(R u57 Z3034 57),Z5108⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5406,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z6592,Z1077,Z1077⟩,Z2242,Z3531⟩,⟨⟨Z387,(R (R (R Z5767 u63 63) u109 109) u127 127),Z387,Z387⟩,(R u32 (R u28 Z1405 28) 32),Z2503,Z3860⟩,⟨⟨Z615,Z5942,Z615,Z615⟩,(R u65 Z1704 65),(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z4898 u117 117)⟩,⟨⟨(R Z810 u96 96),Z6248,(R Z810 u96 96),(R Z810 u96 96)⟩,(R Z1974 u104 104),(R u62 (R u57 Z3130 57) 62),(R (R (R Z5189 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z5480 u63 63) u127 127),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u7 Z1139 7),(R Z6680 u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2274,Z3649⟩,⟨⟨Z477,Z5797,Z477,Z477⟩,Z1470,(R (R Z2610 u82 82) u116 116),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z657,Z6044,Z657,Z657⟩,Z1765,(R u57 Z2933 57),Z4949⟩,⟨⟨Z919,Z6324,Z919,Z919⟩,(R u71 Z2019 71),Z3318,Z5274⟩⟩,⟨⟨⟨Z292,(R Z5551 u109 109),Z292,Z292⟩,⟨Z1227,Z6978,Z1227,Z1227⟩,Z2313,Z3713⟩,⟨⟨Z518,(R (R (R Z5827 u63 63) u109 109) u127 127),Z518,Z518⟩,(R u62 Z1520 62),(R Z2660 u116 116),Z4777⟩,⟨⟨(R u7 Z713 7),Z6112,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R u100 Z1866 100) u104 104),(R u121 Z2959 121),(R (R Z5055 u63 63) u127 127)⟩,⟨⟨(R u28 Z978 28),(R Z6400 u82 82),(R u28 Z978 28),(R u28 Z978 28)⟩,(R u121 Z2112 121),Z3375,(R (R Z5339 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5372 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z985 28),Z6428,(R u28 Z985 28),(R u28 Z985 28)⟩,(R Z2131 u109 109),Z3384⟩,⟨⟨(R Z297 u69 69),(R (R Z5562 u109 109) u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u57 Z1239 57),(R Z7050 u75 75),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2388 126),Z3739⟩,⟨⟨Z551,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z551,Z551⟩,(R Z1579 u63 63),Z2668,(R Z4791 u109 109)⟩,⟨⟨(R u7 Z723 7),Z6136,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1876,(R u62 (R u57 Z2971 57) 62),Z5074⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5393 u109 109) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1038,Z6508,Z1038,Z1038⟩,Z2202,Z3458⟩,⟨⟨(R u7 Z340 7),(R (R Z5742 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1359,(R Z7809 u104 104),Z1359,Z1359⟩,(R (R Z2453 u109 109) u127 127),Z3808⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R (R Z5867 u63 63) u127 127),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,(R u1 Z1672 1),(R u126 Z2813 126),Z4869⟩,⟨⟨Z788,(R Z6204 u75 75),Z788,Z788⟩,Z1928,(R u121 Z3059 121),Z5151⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1100 u54 54),Z6628,(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2249,Z3595⟩,⟨⟨(R u65 Z422 65),(R (R Z5778 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u32 (R u28 Z1411 28) 32),(R u57 Z2509 57),Z3873⟩,⟨⟨Z625,Z5984,Z625,Z625⟩,Z1743,Z2885,(R (R Z4903 u63 63) u127 127)⟩,⟨⟨(R u1 Z828 1),Z6272,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u7 Z1984 7),(R u126 Z3197 126),Z5198⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5493 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z6700,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2281,Z3671⟩,⟨⟨Z482,(R (R Z5806 u63 63) u127 127),Z482,Z482⟩,(R Z1497 u94 94),Z2619,(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R Z678 u46 46),Z6068,(R Z678 u46 46),(R Z678 u46 46)⟩,Z1791,(R u57 Z2940 57),Z4976⟩,⟨⟨Z943,Z6340,Z943,Z943⟩,Z2038,Z3326,(R (R (R Z5291 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5376,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z990 28),Z6448,(R u28 Z990 28),(R u28 Z990 28)⟩,(R Z2159 u46 46),Z3390⟩,⟨⟨(R u7 Z317 7),(R (R Z5576 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1291 28),(R Z7080 u116 116),(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u126 Z2394 126),Z3759⟩,⟨⟨Z555,(R (R Z5842 u63 63) u127 127),Z555,Z555⟩,(R (R (R Z1604 u87 87) u96 96) u127 127),Z2681,Z4796⟩,⟨⟨(R u71 Z740 71),(R Z6151 u104 104),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1888,(R u126 (R u121 Z2997 121) 126),Z5082⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5399 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,(R Z6528 u116 116),Z1049,Z1049⟩,Z2220,Z3488⟩,⟨⟨(R u7 Z344 7),(R (R Z5752 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1391 u75 75) u89 89) u92 92),Z2463,Z3829⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R (R Z5872 u63 63) u127 127),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,(R u65 Z1692 65),Z2825,(R (R (R Z4882 u63 63) u109 109) u127 127)⟩,⟨⟨Z799,(R Z6220 u75 75),Z799,Z799⟩,(R (R Z1949 u46 46) u54 54),(R Z3118 u116 116),(R (R (R Z5171 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5427 u117 117),Z141,Z141⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z6648 u116 116),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,Z2258,Z3615⟩,⟨⟨Z456,(R (R (R Z5785 u63 63) u117 117) u127 127),Z456,Z456⟩,Z1449,(R u121 Z2541 121),Z3877⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z6016,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,(R u100 Z1751 100),(R (R Z2902 u54 54) u64 64),Z4937⟩,⟨⟨(R u65 Z856 65),(R Z6288 u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1992 7),(R u126 Z3205 126),(R Z5204 u117 117)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5505 u63 63) u117 117) u127 127),Z267,Z267⟩,⟨(R u32 Z1193 32),(R Z6712 u116 116),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u100 Z2285 100),Z3690⟩,⟨⟨Z487,(R (R (R Z5813 u63 63) u117 117) u127 127),Z487,Z487⟩,(R u62 Z1509 62),Z2626,(R (R Z4750 u63 63) u127 127)⟩,⟨⟨(R Z701 u94 94),(R Z6084 u104 104),(R Z701 u94 94),(R Z701 u94 94)⟩,(R u100 Z1797 100),(R u57 Z2946 57),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R Z964 u87 87),(R Z6356 u82 82),(R Z964 u87 87),(R Z964 u87 87)⟩,(R Z2053 u36 36),Z3351,(R (R Z5312 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5381 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1019 u82 82) u116 116),Z6468,(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,Z2183,Z3428⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),(R Z7287 u75 75),(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,Z2408,Z3776⟩,⟨⟨(R u28 Z560 28),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,(R u32 (R u28 Z1612 28) 32),Z2735,(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R Z754 u75 75),Z6168,(R Z754 u75 75),(R Z754 u75 75)⟩,Z1897,(R u57 Z3021 57),Z5091⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5403,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1074 u69 69) u117 117),Z6580,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R Z2239 u75 75),Z3505⟩,⟨⟨(R u71 Z365 71),Z5759,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u32 (R u28 Z1400 28) 32),Z2487,Z3854⟩,⟨⟨Z605,Z5918,Z605,Z605⟩,(R u65 Z1700 65),Z2832,(R (R Z4893 u63 63) u127 127)⟩,⟨⟨(R Z807 u96 96),Z6236,(R Z807 u96 96),(R Z807 u96 96)⟩,(R Z1971 u104 104),(R (R Z3123 u92 92) u116 116),(R (R Z5182 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5467,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u7 Z1132 7),Z6664,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2271,Z3644⟩,⟨⟨Z470,(R Z5794 u109 109),Z470,Z470⟩,Z1459,(R Z2582 u54 54),Z4305⟩,⟨⟨Z653,Z6032,Z653,Z653⟩,Z1756,(R Z2928 u104 104),Z4945⟩,⟨⟨Z882,Z6304,Z882,Z882⟩,(R u7 Z1997 7),(R u126 Z3302 126),(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨Z271,Z5545,Z271,Z271⟩,⟨Z1220,(R Z6803 u82 82),Z1220,Z1220⟩,Z2291,Z3708⟩,⟨⟨Z492,(R (R Z5819 u109 109) u117 117),Z492,Z492⟩,(R u62 (R u32 Z1516 32) 62),Z2655,Z4766⟩,⟨⟨Z705,(R Z6104 u75 75),Z705,Z705⟩,(R u100 Z1848 100),(R u121 Z2955 121),(R Z5051 u117 117)⟩,⟨⟨Z970,(R Z6380 u82 82),Z970,Z970⟩,(R u57 Z2086 57),Z3357,Z5334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5388,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z6484,Z1023,Z1023⟩,Z2188,Z3446⟩,⟨⟨(R u7 Z335 7),Z5723,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1349 28),Z7465,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2432,Z3801⟩,⟨⟨Z564,(R (R (R Z5859 u63 63) u117 117) u127 127),Z564,Z564⟩,(R (R u32 Z1630 32) u64 64),(R Z2743 u54 54),Z4859⟩,⟨⟨(R u32 Z774 32),(R Z6184 u75 75),(R u32 Z774 32),(R u32 Z774 32)⟩,(R (R (R Z1922 u69 69) u109 109) u117 117),(R u121 Z3046 121),(R (R Z5114 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5407 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,(R Z6596 u116 116),Z1079,Z1079⟩,Z2243,Z3534⟩,⟨⟨(R u1 Z389 1),Z5771,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u32 (R u28 Z1406 28) 32),(R Z2504 u104 104),Z3861⟩,⟨⟨Z618,Z5950,Z618,Z618⟩,Z1712,(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z4899 u117 117)⟩,⟨⟨Z811,Z6252,Z811,Z811⟩,Z1975,(R u62 (R u57 Z3131 57) 62),(R (R Z5191 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z5481 u109 109),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u7 Z1141 7),(R (R Z6683 u104 104) u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2275,Z3651⟩,⟨⟨Z478,(R Z5798 u117 117),Z478,Z478⟩,Z1472,(R Z2611 u82 82),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨Z663,(R Z6048 u82 82),Z663,Z663⟩,Z1779,(R u57 Z2935 57),Z4950⟩,⟨⟨Z938,Z6328,Z938,Z938⟩,(R u71 Z2021 71),Z3319,(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,Z5552,Z293,Z293⟩,⟨(R (R Z1229 u87 87) u96 96),Z6988,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,(R Z2316 u46 46),Z3715⟩,⟨⟨Z519,(R Z5829 u109 109),Z519,Z519⟩,Z1553,(R Z2661 u116 116),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨(R u7 Z716 7),(R Z6116 u82 82),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R u100 Z1867 100) u104 104) u116 116),(R u121 Z2961 121),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z980,Z6404,Z980,Z980⟩,(R u121 Z2117 121),Z3376,Z5364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5373,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z986,(R Z6432 u104 104),Z986,Z986⟩,Z2145,Z3385⟩,⟨⟨(R Z298 u69 69),(R Z5563 u109 109),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u57 Z1242 57),(R Z7068 u82 82),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2390 126),Z3750⟩,⟨⟨(R u28 Z552 28),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,Z1591,Z2671,Z4792⟩,⟨⟨(R u7 Z725 7),Z6140,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1877,(R u62 (R u57 Z2972 57) 62),Z5078⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5395 u109 109),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1044,Z6512,Z1044,Z1044⟩,Z2206,Z3469⟩,⟨⟨(R u7 Z341 7),(R (R Z5746 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1360,Z7812,Z1360,Z1360⟩,Z2454,Z3823⟩,⟨⟨(R Z594 u75 75),(R (R Z5868 u63 63) u127 127),(R Z594 u75 75),(R Z594 u75 75)⟩,(R u1 Z1674 1),(R u126 Z2815 126),Z4874⟩,⟨⟨Z791,(R Z6208 u75 75),Z791,Z791⟩,Z1931,(R u121 Z3060 121),(R (R Z5156 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5415,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1101 u54 54),Z6632,(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2252,Z3596⟩,⟨⟨(R u65 Z431 65),Z5781,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u32 (R u28 Z1412 28) 32),(R u57 Z2512 57),Z3874⟩,⟨⟨Z628,Z5988,Z628,Z628⟩,Z1744,Z2888,Z4905⟩,⟨⟨(R u1 Z830 1),(R Z6276 u104 104),(R u1 Z830 1),(R u1 Z830 1)⟩,(R u7 Z1986 7),(R u126 Z3198 126),Z5199⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5498 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R Z6703 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u100 Z2282 100),Z3675⟩,⟨⟨Z483,Z5809,Z483,Z483⟩,(R (R Z1498 u89 89) u94 94),Z2620,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z680,Z6072,Z680,Z680⟩,(R u100 Z1793 100),(R u57 Z2942 57),(R (R Z5032 u109 109) u117 117)⟩,⟨⟨Z945,(R Z6344 u116 116),Z945,Z945⟩,Z2044,Z3328,(R (R Z5297 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5377,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1002,Z6452,Z1002,Z1002⟩,(R Z2161 u46 46),Z3422⟩,⟨⟨(R u71 Z320 71),(R Z5577 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1300 28),(R Z7164 u104 104),(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2401,Z3760⟩,⟨⟨(R u28 Z556 28),Z5845,(R u28 Z556 28),(R u28 Z556 28)⟩,(R (R Z1605 u87 87) u127 127),Z2684,Z4797⟩,⟨⟨(R u71 Z745 71),(R Z6152 u104 104),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1893,(R u126 (R u121 Z2998 121) 126),(R Z5084 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5400,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1054,Z6532,Z1054,Z1054⟩,Z2236,Z3498⟩,⟨⟨(R u71 Z361 71),Z5754,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1393 u75 75) u89 89),Z2472,Z3830⟩,⟨⟨(R Z598 u92 92),Z5890,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u65 Z1694 65),Z2826,Z4887⟩,⟨⟨Z802,(R Z6224 u75 75),Z802,Z802⟩,Z1955,(R (R Z3119 u92 92) u116 116),Z5172⟩⟩,⟨⟨⟨Z162,(R (R Z5430 u63 63) u127 127),Z162,Z162⟩,⟨(R Z1126 u94 94),Z6652,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2261,Z3619⟩,⟨⟨Z459,(R (R Z5787 u63 63) u127 127),Z459,Z459⟩,Z1450,(R u121 Z2542 121),Z3878⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z6020,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,(R u100 Z1752 100),(R (R Z2904 u54 54) u64 64),Z4938⟩,⟨⟨(R (R Z859 u82 82) u89 89),Z6292,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,(R u7 Z1993 7),(R u126 Z3207 126),Z5206⟩⟩,⟨⟨⟨Z268,(R (R Z5507 u63 63) u127 127),Z268,Z268⟩,⟨Z1195,(R Z6731 u75 75),Z1195,Z1195⟩,(R u100 Z2286 100),Z3691⟩,⟨⟨Z489,(R (R Z5815 u63 63) u127 127),Z489,Z489⟩,(R u62 Z1510 62),Z2630,Z4752⟩,⟨⟨(R Z702 u94 94),Z6092,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u100 Z1799 100),(R u57 Z2948 57),Z5045⟩,⟨⟨(R Z966 u87 87),(R Z6360 u82 82),(R Z966 u87 87),(R Z966 u87 87)⟩,Z2054,Z3352,(R Z5323 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5383,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),Z6472,(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,Z2185,Z3441⟩,⟨⟨(R u71 Z331 71),(R (R Z5585 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,Z7392,Z1341,Z1341⟩,Z2412,Z3778⟩,⟨⟨Z561,(R (R Z5851 u63 63) u127 127),Z561,Z561⟩,(R u32 Z1614 32),Z2738,Z4856⟩,⟨⟨Z758,(R Z6172 u75 75),Z758,Z758⟩,Z1898,(R u57 Z3032 57),Z5096⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5404 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z6584 u104 104),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,(R Z2240 u75 75),Z3519⟩,⟨⟨(R u71 Z366 71),(R (R Z5760 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u32 (R u28 Z1401 28) 32),(R Z2501 u104 104),Z3858⟩,⟨⟨Z606,Z5926,Z606,Z606⟩,(R u65 Z1701 65),(R Z2849 u63 63),Z4896⟩,⟨⟨(R Z808 u96 96),(R Z6240 u82 82),(R Z808 u96 96),(R Z808 u96 96)⟩,(R Z1972 u104 104),Z3124,(R (R Z5186 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z5469 u117 117),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u7 Z1135 7),(R Z6668 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2272,Z3645⟩,⟨⟨Z472,(R (R (R Z5795 u63 63) u109 109) u127 127),Z472,Z472⟩,Z1461,(R Z2585 u54 54),Z4307⟩,⟨⟨Z654,(R Z6036 u75 75),Z654,Z654⟩,Z1757,(R (R Z2929 u104 104) u116 116),Z4946⟩,⟨⟨Z885,Z6308,Z885,Z885⟩,(R u71 Z2016 71),(R u126 Z3304 126),(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨Z289,(R Z5547 u117 117),Z289,Z289⟩,⟨Z1221,Z6878,Z1221,Z1221⟩,Z2308,Z3710⟩,⟨⟨Z514,(R (R (R Z5822 u63 63) u109 109) u127 127),Z514,Z514⟩,(R u62 Z1518 62),Z2658,(R (R Z4767 u63 63) u127 127)⟩,⟨⟨(R u7 Z707 7),Z6108,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u100 Z1859 100),(R u121 Z2956 121),(R Z5052 u117 117)⟩,⟨⟨Z973,(R Z6392 u82 82),Z973,Z973⟩,(R u57 Z2089 57),Z3372,(R Z5336 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5389 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R Z6488 u116 116),Z1025,Z1025⟩,Z2189,Z3451⟩,⟨⟨(R u7 Z336 7),(R (R Z5724 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1352,(R Z7508 u82 82),Z1352,Z1352⟩,(R (R Z2448 u109 109) u127 127),Z3803⟩,⟨⟨(R u28 Z566 28),(R (R Z5861 u63 63) u127 127),(R u28 Z566 28),(R u28 Z566 28)⟩,Z1659,(R Z2744 u54 54),Z4861⟩,⟨⟨(R u32 Z777 32),(R Z6188 u75 75),(R u32 Z777 32),(R u32 Z777 32)⟩,(R (R (R Z1923 u69 69) u109 109) u117 117),(R u121 Z3047 121),(R Z5140 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5410,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,Z6600,Z1082,Z1082⟩,Z2245,Z3545⟩,⟨⟨(R u1 Z392 1),Z5772,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u32 (R u28 Z1407 28) 32),(R Z2505 u104 104),Z3863⟩,⟨⟨Z620,(R Z5964 u75 75),Z620,Z620⟩,Z1729,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z4900 u63 63) u117 117) u127 127)⟩,⟨⟨(R u1 Z814 1),Z6260,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1976 u104 104),(R u126 (R u121 Z3157 121) 126),(R (R Z5192 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z5484 u109 109) u117 117),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u7 Z1143 7),(R (R Z6684 u104 104) u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u100 Z2276 100),Z3663⟩,⟨⟨Z479,Z5799,Z479,Z479⟩,Z1487,(R (R Z2612 u82 82) u116 116),Z4595⟩,⟨⟨(R Z675 u46 46),Z6052,(R Z675 u46 46),(R Z675 u46 46)⟩,(R Z1787 u36 36),(R u57 Z2936 57),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z940,(R Z6332 u104 104),Z940,Z940⟩,(R u71 Z2022 71),Z3320,Z5278⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5558 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1231 u87 87),(R Z7027 u104 104),(R Z1231 u87 87),(R Z1231 u87 87)⟩,(R Z2318 u46 46),Z3733⟩,⟨⟨Z546,(R (R (R Z5831 u63 63) u109 109) u127 127),Z546,Z546⟩,(R u32 Z1554 32),(R Z2663 u116 116),Z4788⟩,⟨⟨(R u7 Z719 7),Z6120,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R (R u100 Z1869 100) u104 104) u116 116),(R u121 (R Z2964 u89 89) 121),Z5057⟩,⟨⟨(R u28 Z981 28),Z6408,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u121 Z2119 121),Z3378,Z5367⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5374 u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u28 Z987 28),Z6436,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2151,Z3386⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1288,(R Z7077 u104 104),Z1288,Z1288⟩,(R u126 Z2391 126),Z3754⟩,⟨⟨Z553,(R (R (R Z5837 u63 63) u109 109) u127 127),Z553,Z553⟩,(R (R (R Z1601 u87 87) u96 96) u127 127),Z2675,Z4793⟩,⟨⟨(R u71 Z733 71),Z6144,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1879,(R u126 (R u121 Z2992 121) 126),Z5079⟩⟩,⟨⟨⟨Z35,(R (R (R Z5396 u63 63) u109 109) u127 127),Z35,Z35⟩,⟨Z1046,(R Z6516 u104 104),Z1046,Z1046⟩,Z2207,Z3470⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1389 u89 89) u92 92),Z7837,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,Z2459,Z3824⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R (R (R Z5870 u63 63) u117 117) u127 127),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,(R u1 Z1675 1),(R u126 Z2816 126),(R (R Z4875 u63 63) u127 127)⟩,⟨⟨Z795,(R Z6212 u75 75),Z795,Z795⟩,Z1937,Z3071,Z5158⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5416 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u54 54),(R Z6636 u104 104),(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2254,Z3610⟩,⟨⟨(R (R Z436 u75 75) u89 89),(R (R Z5782 u63 63) u127 127),(R (R Z436 u75 75) u89 89),(R (R Z436 u75 75) u89 89)⟩,(R u32 (R u28 Z1413 28) 32),(R u57 Z2518 57),Z3875⟩,⟨⟨Z631,Z6004,Z631,Z631⟩,(R u100 Z1749 100),(R (R Z2899 u54 54) u64 64),Z4919⟩,⟨⟨(R u65 Z849 65),Z6280,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1987 7),(R u126 Z3201 126),Z5201⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5502 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z6704 u116 116),Z1182,Z1182⟩,(R u100 Z2283 100),Z3677⟩,⟨⟨Z484,(R (R Z5810 u63 63) u127 127),Z484,Z484⟩,(R u62 (R u32 Z1504 32) 62),Z2623,(R (R (R Z4718 u63 63) u117 117) u127 127)⟩,⟨⟨Z683,Z6076,Z683,Z683⟩,(R u100 Z1794 100),(R u57 Z2943 57),(R Z5034 u109 109)⟩,⟨⟨Z952,Z6348,Z952,Z952⟩,Z2050,Z3335,(R (R Z5302 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5378 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1017 u82 82) u92 92),Z6460,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,(R Z2162 u46 46),Z3425⟩,⟨⟨(R u71 Z322 71),Z5578,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1302 28),Z7167,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2402,Z3762⟩,⟨⟨Z557,(R (R Z5846 u63 63) u127 127),Z557,Z557⟩,(R u32 Z1608 32),Z2731,(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R u71 Z746 71),Z6159,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1894,Z3018,Z5086⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5401,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z6572,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,(R Z2237 u75 75),Z3501⟩,⟨⟨(R u71 Z362 71),Z5755,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u32 (R u28 Z1395 28) 32),(R (R Z2477 u46 46) u64 64),Z3833⟩,⟨⟨Z599,Z5902,Z599,Z599⟩,(R u65 Z1695 65),Z2828,(R (R Z4888 u63 63) u127 127)⟩,⟨⟨(R Z805 u96 96),(R (R Z6228 u75 75) u116 116),(R Z805 u96 96),(R Z805 u96 96)⟩,Z1957,(R Z3120 u92 92),(R Z5174 u117 117)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5463 u63 63) u127 127),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z6656 u104 104),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,Z2269,Z3620⟩,⟨⟨Z467,(R (R Z5788 u63 63) u127 127),Z467,Z467⟩,Z1455,Z2576,Z3879⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z6024 u116 116),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,(R u100 Z1753 100),(R (R Z2925 u104 104) u116 116),Z4942⟩,⟨⟨Z877,(R Z6296 u82 82),Z877,Z877⟩,(R u7 Z1995 7),(R u126 (R Z3210 u94 94) 126),(R (R Z5207 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,(R (R Z5508 u63 63) u127 127),Z269,Z269⟩,⟨(R u32 Z1197 32),Z6744,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2287,Z3696⟩,⟨⟨Z490,(R (R Z5816 u63 63) u127 127),Z490,Z490⟩,(R u62 (R u32 Z1513 32) 62),Z2631,Z4761⟩,⟨⟨(R Z703 u94 94),(R Z6095 u116 116),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1817,(R u121 Z2950 121),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R Z968 u87 87),(R Z6368 u82 82),(R Z968 u87 87),(R Z968 u87 87)⟩,(R Z2055 u36 36),Z3353,(R (R Z5326 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z6476 u104 104),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z2186,Z3443⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R Z5586 u63 63) u127 127),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R u28 Z1346 28),(R Z7463 u104 104),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2425 u63 63),Z3780⟩,⟨⟨(R u28 Z562 28),(R (R Z5852 u63 63) u127 127),(R u28 Z562 28),(R u28 Z562 28)⟩,(R u32 (R u28 Z1617 28) 32),(R Z2740 u54 54),Z4857⟩,⟨⟨(R u32 Z770 32),(R Z6176 u75 75),(R u32 Z770 32),(R u32 Z770 32)⟩,(R (R Z1918 u109 109) u117 117),(R u57 Z3033 57),(R (R Z5101 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5405,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,Z6588,Z1076,Z1076⟩,(R Z2241 u75 75),Z3521⟩,⟨⟨(R u71 Z368 71),(R Z5766 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u28 Z1403 28),(R Z2502 u104 104),Z3859⟩,⟨⟨Z609,Z5930,Z609,Z609⟩,(R u65 Z1703 65),(R (R Z2872 u117 117) u127 127),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨(R Z809 u96 96),Z6244,(R Z809 u96 96),(R Z809 u96 96)⟩,(R Z1973 u104 104),(R u62 (R u57 Z3129 57) 62),(R Z5188 u117 117)⟩⟩,⟨⟨⟨Z184,(R (R Z5472 u63 63) u127 127),Z184,Z184⟩,⟨(R u7 Z1137 7),Z6672,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u100 Z2273 100),Z3647⟩,⟨⟨Z473,Z5796,Z473,Z473⟩,Z1464,(R (R Z2608 u82 82) u116 116),(R (R Z4310 u63 63) u127 127)⟩,⟨⟨Z655,Z6040,Z655,Z655⟩,Z1763,(R (R Z2930 u104 104) u116 116),(R Z4948 u117 117)⟩,⟨⟨Z917,Z6316,Z917,Z917⟩,(R u71 Z2018 71),Z3317,Z5270⟩⟩,⟨⟨⟨Z291,Z5549,Z291,Z291⟩,⟨Z1224,(R Z6955 u82 82),Z1224,Z1224⟩,Z2310,Z3712⟩,⟨⟨Z515,(R Z5826 u109 109),Z515,Z515⟩,(R u62 Z1519 62),Z2659,Z4768⟩,⟨⟨(R u7 Z710 7),Z6111,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R u100 Z1865 100) u104 104) u116 116),(R u121 Z2958 121),(R (R (R Z5053 u63 63) u117 117) u127 127)⟩,⟨⟨Z976,(R (R Z6396 u82 82) u116 116),Z976,Z976⟩,(R u57 Z2095 57),Z3373,Z5337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5390 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,Z6492,Z1027,Z1027⟩,Z2196,Z3452⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1353,(R Z7518 u82 82),Z1353,Z1353⟩,(R (R Z2450 u109 109) u127 127),Z3805⟩,⟨⟨Z583,(R (R Z5862 u63 63) u127 127),Z583,Z583⟩,(R u1 Z1663 1),(R u126 Z2809 126),Z4866⟩,⟨⟨Z780,(R Z6192 u75 75),Z780,Z780⟩,Z1924,(R u121 Z3048 121),Z5148⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5411 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,Z6604,Z1088,Z1088⟩,Z2246,Z3583⟩,⟨⟨(R u1 Z398 1),(R (R Z5773 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 Z1409 28),(R Z2506 u104 104),Z3866⟩,⟨⟨Z621,Z5968,Z621,Z621⟩,(R u100 Z1740 100),Z2878,Z4901⟩,⟨⟨(R u1 Z817 1),Z6264,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1977,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z5194⟩⟩,⟨⟨⟨Z188,(R (R (R Z5487 u63 63) u109 109) u127 127),Z188,Z188⟩,⟨(R u7 Z1145 7),(R Z6688 u104 104),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u100 Z2277 100),Z3665⟩,⟨⟨Z480,Z5800,Z480,Z480⟩,(R (R Z1495 u89 89) u94 94),Z2613,Z4603⟩,⟨⟨(R Z676 u46 46),Z6056,(R Z676 u46 46),(R Z676 u46 46)⟩,(R Z1788 u36 36),(R u57 Z2938 57),(R Z4958 u109 109)⟩,⟨⟨Z941,Z6336,Z941,Z941⟩,(R u71 Z2023 71),Z3322,(R (R Z5284 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z5559 u109 109),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1232 u87 87) u96 96),Z7031,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,(R Z2320 u46 46),Z3735⟩,⟨⟨Z548,(R (R Z5832 u109 109) u117 117),Z548,Z548⟩,(R u32 Z1558 32),Z2665,Z4789⟩,⟨⟨(R u7 Z720 7),Z6124,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R u100 Z1870 100) u104 104) u116 116),(R u62 (R u57 Z2966 57) 62),Z5059⟩,⟨⟨Z982,Z6416,Z982,Z982⟩,(R u121 Z2123 121),Z3380,(R Z5369 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25428 ok25428)
