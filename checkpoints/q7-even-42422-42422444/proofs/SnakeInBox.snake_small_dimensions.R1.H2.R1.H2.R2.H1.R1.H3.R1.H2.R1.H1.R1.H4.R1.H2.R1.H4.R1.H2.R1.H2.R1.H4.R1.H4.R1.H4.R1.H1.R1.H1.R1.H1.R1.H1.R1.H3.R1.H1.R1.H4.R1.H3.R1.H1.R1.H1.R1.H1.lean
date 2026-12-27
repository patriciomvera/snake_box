import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s26782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136350985551916) (lf 155653) (lf 155653)) (node (lf 16040468655) (lf 1130517867088445482) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332425) (lf 936859778536783904) (lf 53332287332425) (lf 53332287332425)) (lf 3227913)) (node (node (lf 3288604689) (lf 123159530176596) (lf 3288604689) (lf 3288604689)) (node (lf 69823350956087) (lf 96760244731912) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101264080) (lf 909828291207708714) (lf 15101264080) (lf 15101264080)) (lf 3227975)) (node (node (lf 121506572181645) (lf 9371954915616207143002) (lf 121506572181645) (lf 121506572181645)) (node (lf 5302181955) (lf 7969687071156861091852) (lf 5302181955) (lf 5302181955)) (node (lf 7315742765) (lf 8781623070961850581072) (lf 7315742765) (lf 7315742765)) (lf 3375485)) (node (node (lf 100067236438178) (lf 1130500273559961622) (lf 100067236438178) (lf 100067236438178)) (node (lf 5302214727) (lf 7305658332095684329492) (lf 5302214727) (lf 5302214727)) (lf 2007253) (lf 125358956118106))) (node (node (node (lf 1409359877) (lf 8634085127377715462188) (lf 1409359877) (lf 1409359877)) (node (lf 12953460909) (lf 16845832286) (lf 12953460909) (lf 12953460909)) (node (lf 52232909905947) (lf 891813892295540772) (lf 52232909905947) (lf 52232909905947)) (lf 3227925)) (node (node (lf 14161191059) (lf 139653412798566) (lf 14161191059) (lf 14161191059)) (node (lf 1144019871287591070) (lf 101166478606344) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1603340847750348836) (lf 7453340386469849055280) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3342673)) (node (node (lf 6375596055) (lf 138000520839176) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 7453250294686092181516) (lf 44535120437257) (lf 44535120437257)) (lf 13503584176538449985582) (lf 119857237147676)) (node (node (lf 129204361732267) (lf 1130511268944838682) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750412361) (lf 891794096388620308) (lf 53331750412361) (lf 53331750412361)) (lf 206716307161176) (lf 7379472334386467536924))) (node (node (node (lf 4899086345) (lf 7822320307239519846454) (lf 4899086345) (lf 4899086345)) (node (lf 34638307581975) (lf 138002266046538) (lf 34638307581975) (lf 34638307581975)) (node (lf 794717) (lf 7969759143044550311974) (lf 794717) (lf 794717)) (lf 3211559)) (node (node (lf 954848892909928580) (lf 9150620994035402981440) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1597507) (lf 891820483057057800) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 891820490707484740) (lf 16040911015) (lf 16040911015)) (lf 3490145)) (node (node (lf 3422904355) (lf 738667312957390860) (lf 3422904355) (lf 3422904355)) (node (lf 6107521091) (lf 6051207677487115059220) (lf 6107521091) (lf 6107521091)) (lf 1941713) (lf 1490998)) (node (node (lf 11068532859376786243596) (lf 138002668584992) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 981901281160872082) (lf 891797393312579610) (lf 981901281160872082) (lf 981901281160872082)) (lf 2056429) (lf 7822284264148849655836))) (node (node (node (lf 1216014783430770704) (lf 9150639002936354357302) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 9076653869361651925142) (lf 81366008102920) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376087631) (lf 7453367402570055188518) (lf 6376087631) (lf 6376087631)) (lf 3391797)) (node (node (lf 120407060603027) (lf 9371999941716876279880) (lf 120407060603027) (lf 120407060603027)) (node (lf 5704851525) (lf 7010429357724455305228) (lf 5704851525) (lf 5704851525)) (node (lf 136354878750920) (lf 7969903271426765963326) (lf 136354878750920) (lf 136354878750920)) (lf 3309935)) (node (node (lf 303109) (lf 1130494775867523092) (lf 303109) (lf 303109)) (node (lf 7315480645) (lf 693635712783958036) (lf 7315480645) (lf 7315480645)) (lf 2023669) (lf 2031736)) (node (node (lf 8707709974640019669132) (lf 134702523793446) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002017000365523092) (lf 8781559990880253329434) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204511772862) (lf 8634085118581622439964)))) (node (node (node (node (lf 548883) (lf 8633977040986658373676) (lf 548883) (lf 548883)) (node (lf 12819226791) (lf 1130507971886301232) (lf 12819226791) (lf 12819226791)) (node (lf 123709622493385) (lf 828753601907441700) (lf 123709622493385) (lf 123709622493385)) (lf 3195149)) (node (node (lf 14026940557) (lf 139652204838996) (lf 14026940557) (lf 14026940557)) (node (lf 11732696719620923834398) (lf 792723697592205320) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 7181475939) (lf 7453367404769078444074) (lf 7181475939) (lf 7181475939)) (lf 3457353)) (node (node (lf 990895282651873420) (lf 9150639026026098540640) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1035941177416278210) (lf 855760899175350284) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1941739) (lf 3473789)) (node (node (lf 3288653861) (lf 1130512368188047382) (lf 3288653861) (lf 3288653861)) (node (lf 7449731143) (lf 6494019607249497178132) (lf 7449731143) (lf 7449731143)) (lf 991351) (lf 125359358771296))) (node (node (node (lf 2483134469) (lf 8634112148975479734316) (lf 2483134469) (lf 2483134469)) (node (lf 450611) (lf 909831586588475454) (lf 450611) (lf 450611)) (node (lf 104576584825608357357961242) (lf 7969849213937586257956) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227927)) (node (node (lf 12013756563) (lf 8265042170506912530496) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028272) (lf 891809487940616200) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369543845) (lf 7969876242132420296752) (lf 15369543845) (lf 15369543845)) (lf 3539285)) (node (node (lf 12819095703) (lf 138001997414408) (lf 12819095703) (lf 12819095703)) (node (lf 12101460469257547055112) (lf 855785093665898508) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 17114718443) (lf 128653330300956)) (node (node (lf 128654538801323) (lf 137999044821018) (lf 128654538801323) (lf 128654538801323)) (node (lf 15101206729) (lf 909809593067241494) (lf 15101206729) (lf 15101206729)) (lf 16712130745) (lf 8633850931400998748188))) (node (node (node (lf 9887652997286160605188) (lf 8265096208204882935862) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 105015777091763) (lf 1130534362313244752) (lf 105015777091763) (lf 105015777091763)) (node (lf 761885) (lf 7674638259462424887334) (lf 761885) (lf 761885)) (lf 3457321)) (node (node (lf 100066162565266) (lf 8265096218100487585864) (lf 100066162565266) (lf 100066162565266)) (node (lf 5033746499) (lf 1071967769371164680) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 909835988728627270) (lf 131407143526599) (lf 131407143526599)) (lf 3424613)) (node (node (lf 12013838499) (lf 1130500272888872972) (lf 12013838499) (lf 12013838499)) (node (lf 12175328519692063694914) (lf 7453160227091591118868) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 130857723101360) (lf 125356540198966)) (node (node (lf 130304007577771) (lf 1130494776941264932) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933972254741) (lf 7969732114849716273178) (lf 48933972254741) (lf 48933972254741)) (lf 1941693) (lf 8486403079600620503068))) (node (node (node (lf 1433759) (lf 123158187999296) (lf 1433759) (lf 1433759)) (node (lf 12886417590) (lf 891794094777597960) (lf 12886417590) (lf 12886417590)) (node (lf 1843297) (lf 7674737338654227218470) (lf 1843297) (lf 1843297)) (lf 3522869)) (node (node (lf 119857237680274) (lf 9150566961834990714964) (lf 119857237680274) (lf 119857237680274)) (node (lf 125908377182403) (lf 7674512144379207122956) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 7969885260326791331908) (lf 61030076604459) (lf 61030076604459)) (lf 3391859)) (node (node (lf 125905692565637) (lf 1130511268542185492) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436383245) (lf 855765297221861396) (lf 5436383245) (lf 5436383245)) (lf 2023651) (lf 119860189937736)) (node (node (lf 3288719399) (lf 1103492970520854566) (lf 3288719399) (lf 3288719399)) (node (lf 5973270551) (lf 792724797103849504) (lf 5973270551) (lf 5973270551)) (lf 3195139) (lf 100067101294636)))) (node (node (node (node (lf 1335429) (lf 8634031084182186917932) (lf 1335429) (lf 1335429)) (node (lf 4362477615) (lf 1130514568956166192) (lf 4362477615) (lf 4362477615)) (node (lf 123159866671304) (lf 7453250307880231714852) (lf 123159866671304) (lf 123159866671304)) (lf 3162383)) (node (node (lf 1543675923) (lf 136354072559706) (lf 1543675923) (lf 1543675923)) (node (lf 140200686117047) (lf 936838887815544840) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369789635) (lf 972870984309342250) (lf 15369789635) (lf 15369789635)) (lf 3260747)) (node (node (lf 2214846491) (lf 137998104625160) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 972854491231813644) (lf 1646665) (lf 1646665)) (lf 1941677) (lf 3383707)) (node (node (lf 162730942447652) (lf 1130534358420930582) (lf 162730942447652) (lf 162730942447652)) (node (lf 16040730831) (lf 7453277320681902964756) (lf 16040730831) (lf 16040730831)) (lf 974951) (lf 139653010145376))) (node (node (node (lf 10000375941) (lf 9371999926323713490988) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 1130534361105285182) (lf 12282388627) (lf 12282388627)) (node (lf 1126020867820175514) (lf 7969885242734605287460) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3195163)) (node (node (lf 5704491029) (lf 8634031095177303195712) (lf 5704491029) (lf 5704491029)) (node (lf 106115691421873) (lf 107764488110088) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400242012121219142) (lf 7969903263730184568880) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359067)) (node (node (lf 10625612834976808796176) (lf 138003205521416) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13490512069) (lf 972878683977744396) (lf 13490512069) (lf 13490512069)) (lf 17114718383) (lf 1409068)) (node (node (lf 26941055131685) (lf 138000118136864) (lf 26941055131685) (lf 26941055131685)) (node (lf 696403) (lf 7453277321781414592534) (lf 696403) (lf 696403)) (lf 1007723) (lf 8264961085922410414108))) (node (node (node (lf 774704907479523460) (lf 9371900852629469298742) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 135802505339063) (lf 693631310173929480) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305045) (lf 891813892429758502) (lf 15101305045) (lf 15101305045)) (lf 3260715)) (node (node (lf 100066162565266) (lf 8265123239698251857992) (lf 100066162565266) (lf 100066162565266)) (node (lf 15235326147) (lf 5534689831825006821388) (lf 15235326147) (lf 15235326147)) (node (lf 1892581) (lf 972888582535184458) (lf 1892581) (lf 1892581)) (lf 3424615)) (node (node (lf 15235080355) (lf 1130512367516958732) (lf 15235080355) (lf 15235080355)) (node (lf 119860593516738) (lf 6272586620770541846548) (lf 119860593516738) (lf 119860593516738)) (lf 974899) (lf 1572928)) (node (node (lf 103915728511141) (lf 1130507971080994852) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544200349672429617172) (lf 7453277323980437848090) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 69826975227967) (lf 8265096193911231774748))) (node (node (node (lf 1187857) (lf 139650862661696) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 1071938082556772360) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555735073) (lf 909818390502785062) (lf 53332555735073) (lf 53332555735073)) (lf 3244351)) (node (node (lf 18143888236557) (lf 9150593983432754987092) (lf 18143888236557) (lf 18143888236557)) (node (lf 954873085387358340) (lf 7453160222693544607756) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407411765419) (lf 7969903275824812474438) (lf 131407411765419) (lf 131407411765419)) (lf 3408249)) (node (node (lf 125355399856260) (lf 972858891627593748) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249052440094292082700) (lf 972858889278324756) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 2056403) (lf 139651399532616)) (node (node (lf 4228243499) (lf 137999850127398) (lf 4228243499) (lf 4228243499)) (node (lf 12618104419557378146326) (lf 909823886718533664) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3260675) (lf 8633895976193365557292)))) (node (node (node (node (lf 1597603) (lf 8634058105779951190060) (lf 1597603) (lf 1597603)) (node (lf 106114751783085) (lf 138001461477438) (lf 106114751783085) (lf 106114751783085)) (node (lf 1117015867454554312) (lf 7453277329477995986980) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3293455)) (node (node (lf 1812127763) (lf 136354475212896) (lf 1812127763) (lf 1812127763)) (node (lf 140200551833759) (lf 891803990382395400) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 891813893100847152) (lf 1876069) (lf 1876069)) (lf 3178833)) (node (node (lf 2080595991) (lf 16844587016) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852103) (lf 7969732107153134878732) (lf 48933703852103) (lf 48933703852103)) (lf 61030076833871) (lf 94568469331996)) (node (node (lf 1342097980676988962) (lf 1130496975293464602) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1071971074416656582) (lf 7305766418486741418004) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 17114783927) (lf 136355146301546))) (node (node (node (lf 13221666949) (lf 119858981978166) (lf 13221666949) (lf 13221666949)) (node (lf 20669825044) (lf 1130517868967493702) (lf 20669825044) (lf 20669825044)) (node (lf 6241869909) (lf 7969930278730879074340) (lf 6241869909) (lf 6241869909)) (lf 3178785)) (node (node (lf 85771907383428) (lf 8486511185782886891584) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115624304824) (lf 118759604551688) (lf 106115624304824) (lf 106115624304824)) (node (lf 15504007367) (lf 882809992917844030) (lf 15504007367) (lf 15504007367)) (lf 3277151)) (node (node (lf 10625756967207516209168) (lf 1130484879725854732) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 14027399365) (lf 7674755338759085572108) (lf 14027399365) (lf 14027399365)) (lf 9372022478413690945710) (lf 119858310889516)) (node (node (lf 59926403964941) (lf 138001460477984) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916739) (lf 747682203089240090) (lf 14295916739) (lf 14295916739)) (lf 2056411) (lf 119857237147676))) (node (node (node (lf 94568470126724) (lf 9150593966940080570422) (lf 94568470126724) (lf 94568470126724)) (node (lf 105015642742935) (lf 909804095508938760) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034767) (lf 101166210596902) (lf 53332690034767) (lf 53332690034767)) (lf 3457325)) (node (node (lf 10404368998033204142098) (lf 9371954905720602493000) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 14161633475) (lf 6124985642184786214924) (lf 14161633475) (lf 14161633475)) (node (lf 2040037) (lf 1071975470918910040) (lf 2040037) (lf 2040037)) (lf 3441003)) (node (node (lf 1351717) (lf 1130534357749841932) (lf 1351717) (lf 1351717)) (node (lf 1053962173398212802) (lf 7231817312605183361044) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 811091) (lf 1835104)) (node (node (lf 103915460010125) (lf 137999715909668) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510599237829) (lf 7453340374375221149722) (lf 121510599237829) (lf 121510599237829)) (lf 14093884496544902398014) (lf 8265123215508996046876))) (node (node (node (lf 5435957261) (lf 128656283091016) (lf 5435957261) (lf 5435957261)) (node (lf 12684992669) (lf 909811792090447880) (lf 12684992669) (lf 12684992669)) (node (lf 123709890961617) (lf 8781623047872106397734) (lf 123709890961617) (lf 123709890961617)) (lf 3408193)) (node (node (lf 103914386186389) (lf 9150639019429028773972) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026937276696404100) (lf 7010456379322219577356) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9224435015574619766954) (lf 972886377472131142) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3506553)) (node (node (lf 3691372583) (lf 137998775877654) (lf 3691372583) (lf 3691372583)) (node (lf 5436465227) (lf 738671709057744916) (lf 5436465227) (lf 5436465227)) (lf 1728691) (lf 128657088397396)) (node (node (lf 7449600047) (lf 1130507971483648042) (lf 7449600047) (lf 7449600047)) (node (lf 8120901717) (lf 909831583300042784) (lf 8120901717) (lf 8120901717)) (lf 3514795) (lf 119858310889516))))) (node (node (node (node (node (lf 286725) (lf 139649520484396) (lf 286725) (lf 286725)) (node (lf 11745452199) (lf 138000118562858) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 1071967769371164704) (lf 66526963769429) (lf 66526963769429)) (lf 3260681)) (node (node (lf 5436088337) (lf 126458065109076) (lf 5436088337) (lf 5436088337)) (node (lf 69823350956079) (lf 12348293128) (lf 69823350956079) (lf 69823350956079)) (node (lf 123709823844560) (lf 972878685991010346) (lf 123709823844560) (lf 123709823844560)) (lf 3260743)) (node (node (lf 846763051944411276) (lf 9371999951612480929882) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630151012419) (lf 738667307118886924) (lf 56630151012419) (lf 56630151012419)) (lf 893029) (lf 3391869)) (node (node (lf 126455515504802) (lf 138001058545686) (lf 126455515504802) (lf 126455515504802)) (node (lf 6375989323) (lf 7453232284685629177876) (lf 6375989323) (lf 6375989323)) (lf 2023543) (lf 128657491050586))) (node (node (node (lf 2483101701) (lf 9150593961442522431532) (lf 2483101701) (lf 2483101701)) (node (lf 11879686289) (lf 138004682702958) (lf 11879686289) (lf 11879686289)) (node (lf 52232909840411) (lf 909828290805055524) (lf 52232909840411) (lf 52232909840411)) (lf 3277077)) (node (node (lf 10403111059) (lf 136355146301546) (lf 10403111059) (lf 10403111059)) (node (lf 1144019320927797406) (lf 909820588183601160) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15369789637) (lf 7969849220534656024624) (lf 15369789637) (lf 15369789637)) (lf 3391829)) (node (node (lf 6375858207) (lf 16845832200) (lf 6375858207) (lf 6375858207)) (node (lf 48933166948361) (lf 7969759128750899150860) (lf 48933166948361) (lf 48933166948361)) (lf 13503584176538181550126) (lf 123155772080156)) (node (node (lf 129204227498147) (lf 1130512368456482842) (lf 129204227498147) (lf 129204227498147)) (node (lf 6510223433) (lf 7674755343157132083220) (lf 6510223433) (lf 6510223433)) (lf 25233924214) (lf 7822194192156302082076))) (node (node (node (lf 1188989885118226436) (lf 8265042165009354391606) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 65425170161703) (lf 1130534361910591562) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321693) (lf 828759099599880230) (lf 6510321693) (lf 6510321693)) (lf 3227943)) (node (node (lf 116558702747780) (lf 9371981922920320254016) (lf 116558702747780) (lf 116558702747780)) (node (lf 4765294659) (lf 909835981346619400) (lf 4765294659) (lf 4765294659)) (node (lf 16577781959) (lf 909834889216999492) (lf 16577781959) (lf 16577781959)) (lf 3514795)) (node (node (lf 6644129827) (lf 1130493675819008012) (lf 6644129827) (lf 6644129827)) (node (lf 7181262915) (lf 6493929535256949604372) (lf 7181262915) (lf 7181262915)) (lf 1941681) (lf 109963377180726)) (node (node (lf 97318390292645) (lf 138003205521440) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 909811792090497050) (lf 1744981) (lf 1744981)) (lf 2056413) (lf 8043645193033766928412))) (node (node (node (lf 1302673) (lf 109964048269376) (lf 1302673) (lf 1302673)) (node (lf 9076626847213796245654) (lf 747678904554258440) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523604059) (lf 7674728331454972461094) (lf 8523604059) (lf 8523604059)) (lf 3424565)) (node (node (lf 86871888846994) (lf 9372062992111659581512) (lf 86871888846994) (lf 86871888846994)) (node (lf 6778593349) (lf 7231790286609372577804) (lf 6778593349) (lf 6778593349)) (node (lf 1925227) (lf 7969930293024530235454) (lf 1925227) (lf 1925227)) (lf 3342703)) (node (node (lf 827429) (lf 1130496974890811412) (lf 827429) (lf 827429)) (node (lf 5033730061) (lf 738671705165398036) (lf 5033730061) (lf 5033730061)) (lf 2007267) (lf 2080894)) (node (node (lf 8707709976289488437388) (lf 138001058676774) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002018649834291348) (lf 747687700647411744) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140204511707326) (lf 9150638988642703196188)))) (node (node (node (node (lf 548899) (lf 9150485875051465343020) (lf 548899) (lf 548899)) (node (lf 16040452263) (lf 1130512369932877872) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930389) (lf 7305658340891777351716) (lf 136904298930389) (lf 136904298930389)) (lf 3244301)) (node (node (lf 14027202705) (lf 123159932829786) (lf 14027202705) (lf 14027202705)) (node (lf 11732696719070564040734) (lf 101166075904008) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7181492323) (lf 7674755355251759988778) (lf 7181492323) (lf 7181492323)) (lf 3490121)) (node (node (lf 8117414155484147122316) (lf 9372063005305799114848) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 126457260597442) (lf 882782497342226444) (lf 126457260597442) (lf 126457260597442)) (lf 15906726117) (lf 3506557)) (node (node (lf 2617548809) (lf 1130514567211335702) (lf 2617548809) (lf 2617548809)) (node (lf 7449862223) (lf 7453250299084138692628) (lf 7449862223) (lf 7449862223)) (lf 8121147447) (lf 126458870415456))) (node (node (node (lf 4630618117) (lf 9150620983040286703660) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 1130514569895690302) (lf 417827) (lf 417827)) (node (lf 120410684874907) (lf 7969876235535350530084) (lf 120410684874907) (lf 120410684874907)) (lf 3277079)) (node (node (lf 14161240211) (lf 8633977051981774651456) (lf 14161240211) (lf 14161240211)) (node (lf 175926223028256) (lf 909823886718533640) (lf 175926223028256) (lf 175926223028256)) (node (lf 9003074083391570215076) (lf 7453376415266868084784) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359063)) (node (node (lf 104464276209814) (lf 134703730999304) (lf 104464276209814) (lf 104464276209814)) (node (lf 12101460473106039078920) (lf 882806691430170636) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16040943823) (lf 136349911810076)) (node (node (lf 128654404575394) (lf 1130534358689366042) (lf 128654404575394) (lf 128654404575394)) (node (lf 15101206673) (lf 828753600967917590) (lf 15101206673) (lf 15101206673)) (lf 16711884985) (lf 100066027552796))) (node (node (node (lf 86321394720901) (lf 8486457137089800208438) (lf 86321394720901) (lf 86321394720901)) (node (lf 101717107957927) (lf 1130534362850115672) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305051) (lf 7969786164642314584102) (lf 15101305051) (lf 15101305051)) (lf 3162411)) (node (node (lf 10604437650) (lf 8634031099575349706824) (lf 10604437650) (lf 10604437650)) (node (lf 13356277955) (lf 972891874627551240) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 936857586492899398) (lf 135805726941383) (lf 135805726941383)) (lf 3457381)) (node (node (lf 15235063971) (lf 138001058463756) (lf 15235063971) (lf 15235063971)) (node (lf 120410416439491) (lf 675621314274443284) (lf 120410416439491) (lf 120410416439491)) (lf 1007735) (lf 128655075131446)) (node (node (lf 103915460059301) (lf 1130496975964553252) (lf 103915460059301) (lf 103915460059301)) (node (lf 12544200349672429731908) (lf 828753601236353050) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 1810621) (lf 8633977032190565351452))) (node (node (node (lf 1695903) (lf 126456722931776) (lf 1695903) (lf 1695903)) (node (lf 136352328261814) (lf 909808493555515400) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018385) (lf 7969885243834116915238) (lf 53332690018385) (lf 53332690018385)) (lf 3359031)) (node (node (lf 119857371898002) (lf 9371927890719907987540) (lf 119857371898002) (lf 119857371898002)) (node (lf 125908377215173) (lf 7969660049559096819724) (lf 125908377215173) (lf 125908377215173)) (node (lf 109412288176133265261609034) (lf 7969903274725300846660) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3506547)) (node (node (lf 94569074278532) (lf 1130512368053829652) (lf 94569074278532) (lf 94569074278532)) (node (lf 6241787917) (lf 882786895388737556) (lf 6241787917) (lf 6241787917)) (lf 2023635) (lf 123158724870216)) (node (node (lf 4228259887) (lf 909818392448942118) (lf 4228259887) (lf 4228259887)) (node (lf 6375923735) (lf 101166210138144) (lf 6375923735) (lf 6375923735)) (lf 3219847) (lf 7822239236948668891180)))) (node (node (node (node (lf 1597573) (lf 9150539918246993887276) (lf 1597573) (lf 1597573)) (node (lf 4362477613) (lf 1130517867491098672) (lf 4362477613) (lf 4362477613)) (node (lf 136354476007636) (lf 7969759141945038684196) (lf 136354476007636) (lf 136354476007636)) (lf 3211535)) (node (node (lf 1812111379) (lf 139652607492186) (lf 1812111379) (lf 1812111379)) (node (lf 140200686117039) (lf 972867685371379720) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789603) (lf 8781623050071129653290) (lf 15369789603) (lf 15369789603)) (lf 3391821)) (node (node (lf 2214846487) (lf 137998641561608) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453701) (lf 6493992581253686394892) (lf 44535120453701) (lf 44535120453701)) (lf 15906676909) (lf 3408255)) (node (node (lf 162730942431240) (lf 137999044313114) (lf 162730942431240) (lf 162730942431240)) (node (lf 13893198023) (lf 7969786154746709934100) (lf 13893198023) (lf 13893198023)) (lf 974903) (lf 128658162139236))) (node (node (node (lf 11074117765) (lf 9372062976718496792620) (lf 11074117765) (lf 11074117765)) (node (lf 100067571941522) (lf 1130517868833275972) (lf 100067571941522) (lf 100067571941522)) (node (lf 9224362949183415074970) (lf 7674755351953225105444) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244315)) (node (node (lf 10182981046450943836164) (lf 8265123235300205346880) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691389105) (lf 108863999754248) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219110) (lf 8781560002974881234992) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391835)) (node (node (lf 10625756950164884652048) (lf 16845094920) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 119311039013063) (lf 7453340366678639755276) (lf 119311039013063) (lf 119311039013063)) (lf 140203773485287) (lf 105564659515436)) (node (node (lf 26941055131661) (lf 138000520839200) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 7674755344256643710998) (lf 6107603027) (lf 6107603027)) (lf 1007707) (lf 8486322014807327686684))) (node (node (node (lf 85771571798148) (lf 8634058111277509328950) (lf 85771571798148) (lf 85771571798148)) (node (lf 101717107859607) (lf 76967961526280) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 909828290939273254) (lf 15101304989) (lf 15101304989)) (lf 3309867)) (node (node (lf 1269787) (lf 9150566955237920948296) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 5682263784414951669772) (lf 13624729795) (lf 13624729795)) (node (lf 15504023753) (lf 1071967774337515594) (lf 15504023753) (lf 15504023753)) (lf 3457383)) (node (node (lf 12013887651) (lf 1130514566540247052) (lf 12013887651) (lf 12013887651)) (node (lf 128656686538946) (lf 6493947549655459119124) (lf 128656686538946) (lf 128656686538946)) (lf 1007715) (lf 1638472)) (node (node (lf 97318390243469) (lf 1130512369127571492) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530437) (lf 855785094605422618) (lf 119311307530437) (lf 119311307530437)) (lf 69826438225983) (lf 8486457122796149047324))) (node (node (node (lf 1140957193) (lf 116561655005256) (lf 1140957193) (lf 1140957193)) (node (lf 16644571321) (lf 909809593067159560) (lf 16644571321) (lf 16644571321)) (node (lf 53332287299617) (lf 8781559997477323096102) (lf 53332287299617) (lf 53332287299617)) (lf 3277119)) (node (node (lf 15944730714125) (lf 9371954912317672259668) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026930679425286276) (lf 6051225687487578062860) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234498250) (lf 909835982688829510) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3424633)) (node (node (lf 125355869642884) (lf 137998642167828) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249124497688330010636) (lf 7305649324896429572116) (lf 12249124497688330010636) (lf 12249124497688330010636)) (lf 2056371) (lf 123159530176596)) (node (node (lf 7449468971) (lf 1130534359494672422) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 104465953177632) (lf 1777753) (lf 1777753)) (lf 3318163) (lf 105564659515436)))) (node (node (node (node (lf 106663500726404) (lf 9150566939844758159404) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879702701) (lf 138001998348358) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 7674638258362913259556) (lf 1794139) (lf 1794139)) (lf 3326223)) (node (node (lf 10134659219) (lf 139653010145376) (lf 10134659219) (lf 10134659219)) (node (lf 864796144030826654) (lf 909818389160312840) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603340847750594628) (lf 909828291610361904) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3244369)) (node (node (lf 4228112411) (lf 137999715434504) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 828753600296828940) (lf 44535120453641) (lf 44535120453641)) (lf 61030076833839) (lf 1277980)) (node (node (lf 10994736874783114616866) (lf 1130500273828397082) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1712209) (lf 7453340371076686266388) (lf 1712209) (lf 1712209)) (lf 16577781943) (lf 139653681234026))) (node (node (node (lf 13221798021) (lf 128655075131446) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 138001997611078) (lf 1499191) (lf 1499191)) (node (lf 761947) (lf 8781623046772594769956) (lf 761947) (lf 761947)) (lf 3211553)) (node (node (lf 954848892909928580) (lf 8634085138372831739968) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115624304816) (lf 130854232637448) (lf 106115624304816) (lf 106115624304816)) (node (lf 15504007335) (lf 936853188446388286) (lf 15504007335) (lf 15504007335)) (lf 3318163)) (node (node (lf 1335331) (lf 1130485979237498892) (lf 1335331) (lf 1335331)) (node (lf 14564270277) (lf 8781559983183671934988) (lf 14564270277) (lf 14564270277)) (lf 1958097) (lf 126455380754476)) (node (node (lf 26941055082509) (lf 138001863180320) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 101165404782618) (lf 14295916691) (lf 14295916691)) (lf 1007725) (lf 126454307012636))) (node (node (node (lf 385041) (lf 9371954895824997842998) (lf 385041) (lf 385041)) (node (lf 135802505322647) (lf 972854491231649800) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701915) (lf 1071957877524906022) (lf 69825498701915) (lf 69825498701915)) (lf 3211569)) (node (node (lf 1270064574955225115) (lf 9150620998433449492552) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 15235375299) (lf 6272559594774731063308) (lf 15235375299) (lf 15235375299)) (node (lf 1876169) (lf 7453367415764194721854) (lf 1876169) (lf 1876169)) (lf 3162479)) (node (node (lf 6778298403) (lf 1130488178797658132) (lf 6778298403) (lf 6778298403)) (node (lf 5436432453) (lf 7305604288900155785236) (lf 5436432453) (lf 5436432453)) (lf 811059) (lf 1867876)) (node (node (lf 130303739076749) (lf 1130534359360454692) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307415701) (lf 7453367395972985421850) (lf 119311307415701) (lf 119311307415701)) (lf 140204310388927) (lf 8634058096983858167836))) (node (node (node (lf 2214731785) (lf 136352864600136) (lf 2214731785) (lf 2214731785)) (node (lf 105565801250972) (lf 972862187813158920) (lf 105565801250972) (lf 105565801250972)) (node (lf 123709823844560) (lf 828759099868315690) (lf 123709823844560) (lf 123709823844560)) (lf 3522881)) (node (node (lf 103914386186381) (lf 9371999948313946046548) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 7231817308207136849932) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 8781623065464292442182) (lf 1941613) (lf 1941613)) (lf 3539321)) (node (node (lf 6912663591) (lf 1130493676490096662) (lf 6912663591) (lf 6912663591)) (node (lf 5436465223) (lf 6494001592850987663380) (lf 5436465223) (lf 5436465223)) (lf 9224480056518695862450) (lf 136353669906516)) (node (node (lf 11879702699) (lf 1130511270018580522) (lf 11879702699) (lf 11879702699)) (node (lf 6510288969) (lf 972881979022753824) (lf 6510288969) (lf 6510288969)) (lf 3383707) (lf 123156845821996))))) (node (node (node (node (node (lf 548869) (lf 7822320301741961707564) (lf 548869) (lf 548869)) (node (lf 12819226795) (lf 1130534359763107882) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865737) (lf 118753564753952) (lf 66526426865737) (lf 66526426865737)) (lf 3326217)) (node (node (lf 5436219409) (lf 128657088397396) (lf 5436219409) (lf 5436219409)) (node (lf 69823350956063) (lf 111055640723464) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859683) (lf 7453340383171314171946) (lf 1859683) (lf 1859683)) (lf 3342663)) (node (node (lf 990878240020267148) (lf 9372063002007264231514) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736546106405347394) (lf 747674506507845644) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 7315693613) (lf 3416479)) (node (node (lf 126456052375714) (lf 1130507970141470742) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449731147) (lf 747678908312502292) (lf 7449731147) (lf 7449731147)) (lf 8523817079) (lf 136354072559706))) (node (node (node (lf 4630585349) (lf 9371954890327439704108) (lf 4630585349) (lf 4630585349)) (node (lf 12953460881) (lf 1130511271360757822) (lf 12953460881) (lf 12953460881)) (node (lf 50033349713947) (lf 972878685588357156) (lf 50033349713947) (lf 50033349713947)) (lf 3162391)) (node (node (lf 12013723795) (lf 139653681234026) (lf 12013723795) (lf 12013723795)) (node (lf 1581121) (lf 972870983906312200) (lf 1581121) (lf 1581121)) (node (lf 15369789605) (lf 7305793455477668479024) (lf 15369789605) (lf 15369789605)) (lf 3473749)) (node (node (lf 10671579287) (lf 138001460477960) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852041) (lf 7453277316283856453644) (lf 48933703852041) (lf 48933703852041)) (lf 110621361574202983892762670) (lf 125354795368476)) (node (node (lf 95669055742114) (lf 1130514567479771162) (lf 95669055742114) (lf 95669055742114)) (node (lf 12396644407632502259728) (lf 909808494898135060) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 206716307161176) (lf 8043555121041219354652))) (node (node (node (lf 1155085) (lf 8486403093894271664182) (lf 1155085) (lf 1155085)) (node (lf 65425170161687) (lf 1130522267685158992) (lf 65425170161687) (lf 65425170161687)) (node (lf 761941) (lf 7305703377987562766374) (lf 761941) (lf 761941)) (lf 3260711)) (node (node (lf 1237015) (lf 9150639008433912496192) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 936859778536783880) (lf 5033730115) (lf 5033730115)) (node (lf 16577781927) (lf 936856486981271620) (lf 16577781927) (lf 16577781927)) (lf 3375461)) (node (node (lf 11208532131) (lf 1130494775330652172) (lf 11208532131) (lf 11208532131)) (node (lf 7181393995) (lf 7010438369321756573716) (lf 7181393995) (lf 7181393995)) (lf 15906513073) (lf 116560447045686)) (node (node (lf 103915728511147) (lf 16845094944) (lf 103915728511147) (lf 103915728511147)) (node (lf 48933972369429) (lf 972862187813208090) (lf 48933972369429) (lf 48933972369429)) (lf 2056381) (lf 8633941003393546321948))) (node (node (node (lf 1433745) (lf 116561118134336) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651826838) (lf 765693303332175880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451407) (lf 7969876236634862157862) (lf 69825364451407) (lf 69825364451407)) (lf 3473717)) (node (node (lf 981871590655615122) (lf 8265123246295321624660) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 55531042054213) (lf 7305577262904345001996) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030211084331) (lf 972881979425620030) (lf 61030211084331) (lf 61030211084331)) (lf 3482023)) (node (node (lf 6778363941) (lf 1130500273425743892) (lf 6778363941) (lf 6778363941)) (node (lf 6241738765) (lf 747678904554356756) (lf 6241738765) (lf 6241738765)) (lf 2007251) (lf 128655746220096)) (node (node (lf 1433647) (lf 1130507971215212582) (lf 1433647) (lf 1433647)) (node (lf 6376071239) (lf 792723697592205344) (lf 6376071239) (lf 6376071239)) (lf 3162371) (lf 9371999917527620468764)))) (node (node (node (node (lf 1161964990027153412) (lf 9371846803936382615596) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 16040583343) (lf 1103492971191943216) (lf 16040583343) (lf 16040583343)) (node (lf 136903762026697) (lf 7453232293481722200100) (lf 136903762026697) (lf 136903762026697)) (lf 3260685)) (node (node (lf 114361021636748) (lf 126458467762266) (lf 114361021636748) (lf 114361021636748)) (node (lf 106115691372719) (lf 891802890870751240) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504023779) (lf 7969903260431649685546) (lf 15504023779) (lf 15504023779)) (lf 3162443)) (node (node (lf 990895282651824268) (lf 9372063008604333998182) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 126457663258823) (lf 891789696731185164) (lf 126457663258823) (lf 126457663258823)) (lf 15906726061) (lf 3539325)) (node (node (lf 3288653833) (lf 1130517865746268182) (lf 3288653833) (lf 3288653833)) (node (lf 14027448523) (lf 7010555462912068419604) (lf 14027448523) (lf 14027448523)) (lf 8523800679) (lf 128657893703776))) (node (node (node (lf 2483200005) (lf 9371981911925203976236) (lf 2483200005) (lf 2483200005)) (node (lf 417811) (lf 1130517868430622782) (lf 417811) (lf 417811)) (node (lf 1126020867820241098) (lf 7453376408669798318116) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3326231)) (node (node (lf 7748434236364146507923) (lf 9150485886046581620800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926222913568) (lf 972874282441244680) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 7969885249331675054128) (lf 1892455) (lf 1892455)) (lf 3424599)) (node (node (lf 53328528777233) (lf 138002265882632) (lf 53328528777233) (lf 53328528777233)) (node (lf 114912455614661) (lf 891813890684928012) (lf 114912455614661) (lf 114912455614661)) (lf 16040943791) (lf 139648446742556)) (node (node (lf 128654538793122) (lf 137999715434528) (lf 128654538793122) (lf 128654538793122)) (node (lf 1008921229322158224) (lf 7453232285785140805654) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2056315) (lf 7379517370382741323804))) (node (node (node (lf 95118293082253) (lf 8634031089679745056822) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015777091751) (lf 138004682096734) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853205) (lf 855785095410728998) (lf 14832853205) (lf 14832853205)) (lf 3195179)) (node (node (lf 12215050386) (lf 9150539933640156676168) (lf 12215050386) (lf 12215050386)) (node (lf 13624713411) (lf 118753564753928) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 972886383511928902) (lf 131407143297191) (lf 131407143297191)) (lf 3506533)) (node (node (lf 11476983971) (lf 1130507969470382092) (lf 11476983971) (lf 11476983971)) (node (lf 129206509461699) (lf 6051225691885624573972) (lf 129206509461699) (lf 129206509461699)) (lf 974947) (lf 136351656640566)) (node (node (lf 95119232770189) (lf 1130500274499485732) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544200349672429731860) (lf 7453232287984164061210) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1126034063100707004) (lf 9150485866255372320796))) (node (node (node (lf 1695919) (lf 128655746220096) (lf 1695919) (lf 1695919)) (node (lf 136352328261814) (lf 972858889278226440) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018337) (lf 7674755353052736733222) (lf 53332690018337) (lf 53332690018337)) (lf 3162431)) (node (node (lf 1286173) (lf 8486511196778003169364) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 666609716973174796) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407411962059) (lf 7969930296323065118788) (lf 131407411962059) (lf 131407411962059)) (lf 3252619)) (node (node (lf 125355869642914) (lf 1130514567077117972) (lf 125355869642914) (lf 125355869642914)) (node (lf 7315529741) (lf 891794094777696276) (lf 7315529741) (lf 7315529741)) (lf 2023603) (lf 128656283091016)) (node (node (lf 7449485359) (lf 1130514568285077542) (lf 7449485359) (lf 7449485359)) (node (lf 7986733079) (lf 909818389160312864) (lf 7986733079) (lf 7986733079)) (lf 3227907) (lf 8264961094718503436332)))) (node (node (node (node (lf 1335443) (lf 9371900847131911159852) (lf 1335443) (lf 1335443)) (node (lf 3288702993) (lf 138000521216048) (lf 3288702993) (lf 3288702993)) (node (lf 136354006204616) (lf 828759099465662500) (lf 136354006204616) (lf 136354006204616)) (lf 3244303)) (node (node (lf 3422724115) (lf 126458870415456) (lf 3422724115) (lf 3422724115)) (node (lf 140200686117023) (lf 101166210138120) (lf 140200686117023) (lf 140200686117023)) (node (lf 15772475619) (lf 855785096081817648) (lf 15772475619) (lf 15772475619)) (lf 3457357)) (node (node (lf 4228128799) (lf 137998775795720) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964805) (lf 7453223273088327909388) (lf 48933166964805) (lf 48933166964805)) (lf 1957999) (lf 3441023)) (node (node (lf 1400875) (lf 1130493676758532122) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 792714904586289172) (lf 16040714443) (lf 16040714443)) (lf 17114800375) (lf 136354877866086))) (node (node (node (lf 13221601413) (lf 109963377180726) (lf 13221601413) (lf 13221601413)) (node (lf 20669939748) (lf 138001863393348) (lf 20669939748) (lf 20669939748)) (node (lf 1810525) (lf 7969903257133114802212) (lf 1810525) (lf 1810525)) (lf 3277083)) (node (node (lf 117108525670547) (lf 9150566950839874437184) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115557171377) (lf 111063023042568) (lf 106115557171377) (lf 106115557171377)) (node (lf 13208400238163494748198) (lf 972874282844225584) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3440987)) (node (node (lf 87046201075363972919820304) (lf 138004682096648) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14027399367) (lf 7969876222341210996748) (lf 14027399367) (lf 14027399367)) (lf 140203773485263) (lf 109962706092076)) (node (node (lf 59926672416811) (lf 12349038624) (lf 59926672416811) (lf 59926672416811)) (node (lf 745555) (lf 8781559988681230073878) (lf 745555) (lf 745555)) (lf 2089211) (lf 105563585773596))) (node (node (node (lf 94567664820356) (lf 9371927874227233570870) (lf 94567664820356) (lf 94567664820356)) (node (lf 135802102669479) (lf 101164465094664) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 936849888703545382) (lf 14832803997) (lf 14832803997)) (lf 3326251)) (node (node (lf 50029725442067) (lf 9371927884122838220872) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161600707) (lf 666609712812425228) (lf 14161600707) (lf 14161600707)) (node (lf 2040039) (lf 972891881070067792) (lf 2040039) (lf 2040039)) (lf 3359083)) (node (node (lf 15235113123) (lf 1130517865075179532) (lf 15235113123) (lf 15235113123)) (node (lf 128657491869899) (lf 828747003763834900) (lf 128657491869899) (lf 128657491869899)) (lf 1007699) (lf 1736788)) (node (node (lf 103915728511117) (lf 1130514568150859812) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307530389) (lf 909828290133966874) (lf 119311307530389) (lf 119311307530389)) (lf 14093884496544902529118) (lf 8634031075386093895708))) (node (node (node (lf 2214731789) (lf 119860189937736) (lf 2214731789) (lf 2214731789)) (node (lf 12953559213) (lf 84664543035400) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 7969930279830390702118) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309887)) (node (node (lf 18143888187405) (lf 8634112170965712289876) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670170696942895236) (lf 6125012663782550487052) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444023324234498218) (lf 8781560015069509140550) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3449251)) (node (node (lf 1368103) (lf 1130534358286712852) (lf 1368103) (lf 1368103)) (node (lf 12249124504285802430476) (lf 7453223277486374420500) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 1859795) (lf 125358553464916)) (node (node (lf 4228243495) (lf 1130500274902138922) (lf 4228243495) (lf 4228243495)) (node (lf 6510288981) (lf 111063023042592) (lf 6510288981) (lf 6510288981)) (lf 3350935) (lf 109962706092076)))) (node (node (node (node (lf 1089541) (lf 9371927868729675431980) (lf 1089541) (lf 1089541)) (node (lf 12953460911) (lf 138002266783818) (lf 12953460911) (lf 12953460911)) (node (lf 52233044189259) (lf 7969786163542802956324) (lf 52233044189259) (lf 52233044189259)) (lf 3178773)) (node (node (lf 10403094675) (lf 139653278580836) (lf 10403094675) (lf 10403094675)) (node (lf 1144019871287656622) (lf 936839987327189000) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1603340847750594596) (lf 972878686393663536) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3260753)) (node (node (lf 6375596059) (lf 137999849668616) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964745) (lf 7453232280287582666764) (lf 48933166964745) (lf 48933166964745)) (lf 69826438291535) (lf 109961632350236)) (node (node (lf 1342130966160048171) (lf 138001058578458) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 5436465225) (lf 855765299369590804) (lf 5436465225) (lf 5436465225)) (lf 1144050661371723958) (lf 139654620758136))) (node (node (node (lf 882795696851353733) (lf 136351656640566) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 34638307680295) (lf 1130534361642156102) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241869853) (lf 828755801064947750) (lf 6241869853) (lf 6241869853)) (lf 3244321)) (node (node (lf 116558702747794) (lf 9150593972437638709312) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115624272048) (lf 909831583300042760) (lf 106115624272048) (lf 106115624272048)) (node (lf 16577847527) (lf 972881985465417790) (lf 16577847527) (lf 16577847527)) (lf 3408225)) (node (node (lf 2885984291) (lf 1130488178260787212) (lf 2885984291) (lf 2885984291)) (node (lf 14564335817) (lf 8781623033578455236620) (lf 14564335817) (lf 14564335817)) (lf 1958065) (lf 136350985551916)) (node (node (lf 11068262641749675245580) (lf 138001997414432) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698569923) (lf 855768595756744730) (lf 14698569923) (lf 14698569923)) (lf 893021) (lf 128653330300956))) (node (node (node (lf 647185) (lf 9150620988537844842550) (lf 647185) (lf 647185)) (node (lf 7010591510958326464662) (lf 675621309442588680) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523620447) (lf 7453340380972290916390) (lf 8523620447) (lf 8523620447)) (lf 3309873)) (node (node (lf 1270064574955216914) (lf 9371981927318366765128) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 8338874188302428700867) (lf 6493920523659648335884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16711983305) (lf 7969885257028256448574) (lf 16711983305) (lf 16711983305)) (lf 3260783)) (node (node (lf 368677) (lf 137998641659924) (lf 368677) (lf 368677)) (node (lf 7315529803) (lf 7453178241490100633620) (lf 7315529803) (lf 7315529803)) (lf 679987) (lf 1884262)) (node (node (lf 8707709976289488486564) (lf 1130496976098770982) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002018649834406084) (lf 7453376403172240179226) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204511772910) (lf 9150566931048665137180))) (node (node (node (lf 3288473609) (lf 139651399532616) (lf 3288473609) (lf 3288473609)) (node (lf 1564735) (lf 90162369658888) (lf 1564735) (lf 1564735)) (node (lf 15101296856) (lf 7453277332776530870314) (lf 15101296856) (lf 15101296856)) (lf 3547567)) (node (node (lf 121506572230797) (lf 9372062998708729348180) (lf 121506572230797) (lf 121506572230797)) (node (lf 5302198343) (lf 7305604284502109274124) (lf 5302198343) (lf 5302198343)) (node (lf 7315742821) (lf 1071965570348073030) (lf 7315742821) (lf 7315742821)) (lf 3187075)) (node (node (lf 10847144912193109418018) (lf 1130494776001740822) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6376005711) (lf 828753600833699860) (lf 6376005711) (lf 6376005711)) (lf 2040053) (lf 139652204838996)) (node (node (lf 11879702695) (lf 1130512369530224682) (lf 11879702695) (lf 11879702695)) (node (lf 8120967257) (lf 972885277557686304) (lf 8120967257) (lf 8120967257)) (lf 3178761) (lf 126455380754476))))) (node (node (node (node (node (lf 286739) (lf 8265042159511796252716) (lf 286739) (lf 286739)) (node (lf 16040452267) (lf 138001058758704) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769417) (lf 1071975465952673824) (lf 66526963769417) (lf 66526963769417)) (lf 3178765)) (node (node (lf 11879456909) (lf 136353669906516) (lf 11879456909) (lf 11879456909)) (node (lf 11732417495893667069982) (lf 118753161641992) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6913040483) (lf 7969849217236121141290) (lf 6913040483) (lf 6913040483)) (lf 3424585)) (node (node (lf 990895282651873428) (lf 9150621011627589025888) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 113263121064130) (lf 101164465258508) (lf 113263121064130) (lf 113263121064130)) (lf 892973) (lf 3441021)) (node (node (lf 126456052433063) (lf 1130511268676403222) (lf 126456052433063) (lf 126456052433063)) (node (lf 6375989319) (lf 8781397857995132813332) (lf 6375989319) (lf 6375989319)) (lf 8121147495) (lf 139652607492186))) (node (node (node (lf 1409392645) (lf 8634103141776224976940) (lf 1409392645) (lf 1409392645)) (node (lf 864788446912544912) (lf 1130512370872401982) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825608357357961290) (lf 7453340379872779288612) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211543)) (node (node (lf 14161207443) (lf 139654620758136) (lf 14161207443) (lf 14161207443)) (node (lf 35738356162593) (lf 101166881308680) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676901) (lf 7453367408067613327408) (lf 15906676901) (lf 15906676901)) (lf 3490133)) (node (node (lf 12819095707) (lf 138001863180296) (lf 12819095707) (lf 12819095707)) (node (lf 12101460473106039095364) (lf 7969786150348663422988) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 16040943847) (lf 126454307012636)) (node (node (lf 1053937981860438178) (lf 1130517866014703642) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 15101206735) (lf 7453178242589612261398) (lf 15101206735) (lf 15101206735)) (lf 25233924184) (lf 8264916049926136627228))) (node (node (node (lf 3020136461) (lf 9150485880549023481910) (lf 3020136461) (lf 3020136461)) (node (lf 11437512784544503578662) (lf 138002668699728) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241820701) (lf 7453277330577507614758) (lf 6241820701) (lf 6241820701)) (lf 3309863)) (node (node (lf 1252030385236402194) (lf 9372062987713613070400) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 5570601027) (lf 111056983244808) (lf 5570601027) (lf 5570601027)) (node (lf 15503777959) (lf 972885284000301124) (lf 15503777959) (lf 15503777959)) (lf 3391845)) (node (node (lf 11476967587) (lf 1130496974353940492) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 7305586274501646270484) (lf 58829979607107) (lf 58829979607107)) (lf 1712305) (lf 119858981978166)) (node (node (lf 97318390292621) (lf 138004682096672) (lf 97318390292621) (lf 97318390292621)) (node (lf 51133264076821) (lf 7453223280784909303834) (lf 51133264076821) (lf 51133264076821)) (lf 1941725) (lf 7822320292945868685340))) (node (node (node (lf 1695889) (lf 119859653066816) (lf 1695889) (lf 1695889)) (node (lf 9076653868811560468630) (lf 855765297221763080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658228184424664121374) (lf 7453376409769309945894) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3506485)) (node (node (lf 119857371906203) (lf 8634058127770183745620) (lf 119857371906203) (lf 119857371906203)) (node (lf 117111478853827) (lf 7453151215494289850380) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076801067) (lf 7453376426261984362564) (lf 61030076801067) (lf 61030076801067)) (lf 3359091)) (node (node (lf 125905692565667) (lf 1130507970007253012) (lf 125905692565667) (lf 125905692565667)) (node (lf 7315480589) (lf 101165002129428) (lf 7315480589) (lf 7315480589)) (lf 2056439) (lf 116561655005256)) (node (node (lf 3288719403) (lf 1130512369261789222) (lf 3288719403) (lf 3288719403)) (node (lf 6376071191) (lf 909817289648668704) (lf 6376071191) (lf 6376071191)) (lf 3187075) (lf 9372062967922403770396)))) (node (node (node (node (lf 1204357) (lf 8265096202707324796972) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 909823890007081008) (lf 1450033) (lf 1450033)) (node (lf 1117015867454554312) (lf 7969741127546529169444) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3293453)) (node (node (lf 1204243) (lf 128657491050586) (lf 1204243) (lf 1204243)) (node (lf 106115691372703) (lf 909817289648668680) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772459235) (lf 909820589526040618) (lf 15772459235) (lf 15772459235)) (lf 3195211)) (node (node (lf 1302559) (lf 9372063010803357253738) (lf 1302559) (lf 1302559)) (node (lf 126457663250626) (lf 909804095509102604) (lf 126457663250626) (lf 126457663250626)) (lf 1941733) (lf 3359103)) (node (node (lf 3288637449) (lf 137998776385558) (lf 3288637449) (lf 3288637449)) (node (lf 14027448519) (lf 7305703368091958116372) (lf 14027448519) (lf 14027448519)) (lf 1040503) (lf 136354475212896))) (node (node (node (lf 4630683653) (lf 9150638997438796218412) (lf 4630683653) (lf 4630683653)) (node (lf 12282388643) (lf 138001460740158) (lf 12282388643) (lf 12282388643)) (node (lf 1126020867820241050) (lf 7674737337554715590692) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3162395)) (node (node (lf 1220629) (lf 9371846814931498893376) (lf 1220629) (lf 1220629)) (node (lf 106115691421881) (lf 104465953177608) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808136231) (lf 7674755358550294872112) (lf 61029808136231) (lf 61029808136231)) (lf 3490135)) (node (node (lf 53330676293661) (lf 138002668584968) (lf 53330676293661) (lf 53330676293661)) (node (lf 119310502125765) (lf 909828289194442764) (lf 119310502125765) (lf 119310502125765)) (lf 17114718415) (lf 100067101294636)) (node (node (lf 1417261) (lf 137999849668640) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 7453250300183650320406) (lf 1728595) (lf 1728595)) (lf 1040507) (lf 7822239228152575868956))) (node (node (node (lf 95118293049477) (lf 9150539923744552026166) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091735) (lf 666609712007053320) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853149) (lf 882806693175001126) (lf 14832853149) (lf 14832853149)) (lf 3244331)) (node (node (lf 12215107735) (lf 9371900862525073948744) (lf 12215107735) (lf 12215107735)) (node (lf 14161584323) (lf 1071975465952673800) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 936859785516154954) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359079)) (node (node (lf 12013854883) (lf 1130511268005314572) (lf 12013854883) (lf 12013854883)) (node (lf 129207314800843) (lf 6125012668180596998164) (lf 129207314800843) (lf 129207314800843)) (lf 974931) (lf 139650191573046)) (node (node (lf 103915460059277) (lf 138001058660388) (lf 103915460059277) (lf 103915460059277)) (node (lf 12544200348022960848916) (lf 7453250302382673575962) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2089087) (lf 8043735265026314502172))) (node (node (node (lf 113261375897744) (lf 136352327729216) (lf 113261375897744) (lf 113261375897744)) (node (lf 16644513974) (lf 81370168852488) (lf 16644513974) (lf 16644513974)) (node (lf 53332689952801) (lf 7969903258232626429990) (lf 53332689952801) (lf 53332689952801)) (lf 3211583)) (node (node (lf 18143888236565) (lf 8634085149367948017748) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276696404162) (lf 8781316788803793485836) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 131407411962027) (lf 8781623064364780814404) (lf 131407411962027) (lf 131407411962027)) (lf 3375481)) (node (node (lf 1026915284114751620) (lf 1130517865612050452) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124504285802479684) (lf 909808493555613716) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 2056419) (lf 136352864600136)) (node (node (lf 3154468903) (lf 1130517866820010022) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856315781190) (lf 909820588183601184) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 3252619) (lf 8486322023603420708908)))) (node (node (node (node (lf 1597587) (lf 8265123224305089069100) (lf 1597587) (lf 1597587)) (node (lf 11215908654132681342992) (lf 1130534360165761072) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136354476007624) (lf 7305703376888051138596) (lf 136354476007624) (lf 136354476007624)) (lf 3260687)) (node (node (lf 5570207763) (lf 128657893703776) (lf 5570207763) (lf 5570207763)) (node (lf 140200551833775) (lf 882796790993436680) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772442787) (lf 882806693846089776) (lf 15772442787) (lf 15772442787)) (lf 3490125)) (node (node (lf 6375612447) (lf 137999044263944) (lf 6375612447) (lf 6375612447)) (node (lf 40136939708425) (lf 7674584201973245181964) (lf 40136939708425) (lf 40136939708425)) (lf 69826438324327) (lf 3506559)) (node (node (lf 58827026571307) (lf 1130494776270176282) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040714439) (lf 972878684514615316) (lf 16040714439) (lf 16040714439)) (lf 17114783975) (lf 139653412798566))) (node (node (node (lf 11074183301) (lf 116560447045686) (lf 11074183301) (lf 11074183301)) (node (lf 20669939732) (lf 1130514570432561222) (lf 20669939732) (lf 20669939732)) (node (lf 6510321755) (lf 8781559996377811468324) (lf 6510321755) (lf 6510321755)) (lf 3293467)) (node (node (lf 117108525670533) (lf 9371927879724791709760) (lf 117108525670533) (lf 117108525670533)) (node (lf 869299194305118384) (lf 114361557975048) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911075) (lf 8781623053369664536624) (lf 16040911075) (lf 16040911075)) (lf 3162463)) (node (node (lf 10625756967207516225552) (lf 1103463281961631756) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 119311039013061) (lf 7969885229540465754124) (lf 119311039013061) (lf 119311039013061)) (lf 140203773485231) (lf 116559775957036)) (node (node (lf 24741897609229) (lf 16845832224) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 738675003700281370) (lf 14698586323) (lf 14698586323)) (lf 2056427) (lf 109961632350236))) (node (node (node (lf 94568470151309) (lf 8486511180285328752694) (lf 94568470151309) (lf 94568470151309)) (node (lf 105015642841239) (lf 891789696731021320) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510338139) (lf 972878685722574886) (lf 6510338139) (lf 6510338139)) (lf 3391789)) (node (node (lf 1270031589472165906) (lf 9150593976835685220424) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 15235342531) (lf 6051198665889813790732) (lf 15235342531) (lf 15235342531)) (node (lf 1892553) (lf 118759604600920) (lf 1892553) (lf 1892553)) (lf 3391851)) (node (node (lf 8338730055520019054755) (lf 137998105296908) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128657491845314) (lf 7010456383720266088468) (lf 128657491845314) (lf 128657491845314)) (lf 1007667) (lf 1785946)) (node (node (lf 130304007577741) (lf 1130517866685792292) (lf 130304007577741) (lf 130304007577741)) (node (lf 117112149942421) (lf 972878684917268506) (lf 117112149942421) (lf 117112149942421)) (lf 14093884496544902529086) (lf 9371900838335818137628))) (node (node (node (lf 3288473613) (lf 123158724870216) (lf 3288473613) (lf 3288473613)) (node (lf 12953559197) (lf 101165404733448) (lf 12953559197) (lf 12953559197)) (node (lf 12986944727638820388896) (lf 972868785286086694) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3350935)) (node (node (lf 86322065875085) (lf 9150621005030519259220) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276495052932) (lf 828747003226963980) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9224444023324234301610) (lf 936857580453101638) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473785)) (node (node (lf 3691307043) (lf 1130488178931875862) (lf 3691307043) (lf 3691307043)) (node (lf 1695823) (lf 7969732111551181389844) (lf 1695823) (lf 1695823)) (lf 1859763) (lf 126458065109076)) (node (node (lf 7449468967) (lf 138001058709546) (lf 7449468967) (lf 7449468967)) (node (lf 5973385289) (lf 118759604551712) (lf 5973385289) (lf 5973385289)) (lf 3449251) (lf 116559775957036)))) (node (node (node (node (lf 872488965) (lf 8486511174787770613804) (lf 872488965) (lf 872488965)) (node (lf 106114751766673) (lf 138002669437008) (lf 106114751766673) (lf 106114751766673)) (node (lf 52233044189211) (lf 855785095276511268) (lf 52233044189211) (lf 52233044189211)) (lf 3195157)) (node (node (lf 12013707411) (lf 136354877866086) (lf 12013707411) (lf 12013707411)) (node (lf 1144019871287656606) (lf 972868784883023880) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1603336999258325028) (lf 1071957878195994672) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3293521)) (node (node (lf 4228112407) (lf 138000118136840) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852101) (lf 7674593209172499939340) (lf 48933703852101) (lf 48933703852101)) (lf 13503516619794991923246) (lf 116558702215196)) (node (node (lf 1342130966160039970) (lf 1130507970409906202) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 6510223439) (lf 7453376399873705295892) (lf 6510223439) (lf 6510223439)) (lf 2039929) (lf 6715389547731715719196))) (node (node (node (lf 4899020805) (lf 139650191573046) (lf 4899020805) (lf 4899020805)) (node (lf 34638307680279) (lf 1130517869235929162) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510321749) (lf 7453250308979743342630) (lf 6510321749) (lf 6510321749)) (lf 3277089)) (node (node (lf 116558232961156) (lf 9371954901322555981888) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115490054320) (lf 972881979022753800) (lf 106115490054320) (lf 106115490054320)) (node (lf 16040911047) (lf 104465953439806) (lf 16040911047) (lf 16040911047)) (lf 3440993)) (node (node (lf 2886000675) (lf 137998104789004) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 5682272796012252938260) (lf 1663051) (lf 1663051)) (lf 16040730801) (lf 139649520484396)) (node (node (lf 11068532859376786292772) (lf 138002265882656) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569875) (lf 882790193923620890) (lf 14698569875) (lf 14698569875)) (lf 208915397443676) (lf 139648446742556))) (node (node (node (lf 647215) (lf 9371981917422762115126) (lf 647215) (lf 647215)) (node (lf 9076653869361651925158) (lf 693635708220506120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338079) (lf 7969849215037097885734) (lf 6510338079) (lf 6510338079)) (lf 3375413)) (node (node (lf 120407194837147) (lf 9150639012831959007304) (lf 120407194837147) (lf 120407194837147)) (node (lf 1613893) (lf 828743704692031500) (lf 1613893) (lf 1613893)) (node (lf 2040009) (lf 7674755366246876266558) (lf 2040009) (lf 2040009)) (lf 3285391)) (node (node (lf 6778363941) (lf 1130493676355878932) (lf 6778363941) (lf 6778363941)) (node (lf 5436432397) (lf 7969687075554907602964) (lf 5436432397) (lf 5436432397)) (lf 13651140118577370775602) (lf 1917034)) (node (node (lf 8707709976289488486540) (lf 1130500274633703462) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834406036) (lf 7674755346455666966554) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1148555360443678910) (lf 9371927859933582409756))) (node (node (node (lf 5435957257) (lf 119860995244116) (lf 5435957257) (lf 5435957257)) (node (lf 35738356211759) (lf 91262015504392) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101296848) (lf 7969786166841337839658) (lf 15101296848) (lf 15101296848)) (lf 3162439)) (node (node (lf 103914386137229) (lf 9150593986731289870426) (lf 103914386137229) (lf 103914386137229)) (node (lf 6912811079) (lf 7453178237092054122508) (lf 6912811079) (lf 6912811079)) (node (lf 893035) (lf 8781623067663315697738) (lf 893035) (lf 893035)) (lf 3219847)) (node (node (lf 127005338427555) (lf 1130496975025029142) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449747535) (lf 7010510426915794632724) (lf 7449747535) (lf 7449747535)) (lf 2007269) (lf 123159932829786)) (node (node (lf 12819243183) (lf 1130514568553513002) (lf 12819243183) (lf 12819243183)) (node (lf 8120901705) (lf 909835981346619424) (lf 8120901705) (lf 8120901705)) (lf 3211529) (lf 128654404042796))))))
set_option maxRecDepth 524288 in
private def p26782 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18a26ebcdcb140d375631486ed0c29372e4c1892303da01f44ce8dcb0132374e30b8dbd9a66031a6b9c2090b8a16d46b9465d83da36f42f9c0610c32085c2f9865c9ba3373c4d4812112ed373e08c811d131d3716274898a9b7b021403e892e9b7300cc0b54959841217142da895905420a8c12682be92bf1bf431249599b7217142e0820912b2077414f8063021e04a40938dc503e6257c0c0824d1b79257e4e6897b132a26b44ec80810716369407680ef00a200c44af4dcd80c236266c485fc9b9728841c580609b9308246e3c24d030137161048181049a27da6e1c6df0c6937060c781b1125a36fe0f985b90b6e0e142748819033619342f5861300c202044c98423138936f6503818f124536e62e285c1041225640ee8db89b7717142da80631ae536e600885c11b6f1524511c08900a925662db8db6853f17142e085b7053e25646ba8209144607746dbc14d0359288e6ba8da7144536d619682f29b5b0a940984da78b6a0acc126829c9aeb25644ed89f3031624d26b0cd7d149925664ac829f03a6285c6b08d749b330a9411d829c9ac308240a28d610301363608c80c692b3256414f8dab138e01d40ff8dad140a369c6cc8129024e29344c889ab01e202646be8d8d1b3e01840f789f3030208ec6d9c0c70c4e36c62f5863101ad366614f8dab03fe16d46cc4da7853e36ac0ff85b51b4e36666cc82a09b4f256414f89c7002a366c4d580f11b5a28142e285c103c205144f981ef003201d46c685b90b6e01ac0948359149a26445218d7d0132108c6d34daf8dfe18c26d6c959053e36ac4e380751b1a07fc0d785b90b6e16d40e181ad13b6005400c80291b3626ac07880490c0e179c3178dad054201ac0948359149a26445218099084603626d6c29f1b3236ae2e285c10b6e077c0f182051b53051c0d6467f8dfa19fa6d3c0d900c218c46d1c6ff0c250a7e14f8a229b4318e40994d9f8132368a6bcc5b5054201bc1528377026201846c486388bef16e4073429f8b6a17dc14f8a1705660a840318226853f365c502829f0362276c0d98959006617dc4e389351b4203b40288d9f1af136860408d8d03ce36840948127149a26444d58d7d1b4b02640308da38c22184c2f385eb0c7218c4099845701b136862da82a31b3f09346cec18d13e5366e0938d649b0f18ec30fc6ff0c3d0a7e6ce8a230566285c6c3829f0b6a05b44ed818913e6366c12682a29b3b361c2da82a11b370a7c10481ff13e6285c0c4816d13b5361e2dc85b700c604a40938a4d1322361c5218d3907d628f26ccc2b31445365e2db81728c8f17cc3234d938846364a6cac7130daf1c1436b4d9386aa290a6c8c24f0191363e32380610be618626c5c5b91b1505ce10281a882db05b400881729b1b043c2dc8111022626ac4c88d8b814603aa6c4c6fd0c21361e4d589c71b0217142e185b908461e946c2c1091b07041c01880549b0303b407780f112ea25646bfc03100a135f62dc85b7070e0e0c6bdca3d1a72290a14fc29f0bef08240ff89f30bee285a14fc29f0b6a0a7449a8a230566285c0c6818f13e635dc4ed4d798b6a018c03282a29aef05140c04d7593e617de0c68934853f17dc14f85ab144535c610485fb828a060a2fbc4db0bf616d441985b7105e16b413e880b126a1344415848b0b1a35c436885f70e2a175a6b8c4b11ae212ca2fdc5890bf535ce15f82a08bf709f42d6829f07e634542da84db101a16dc41885a10dde17ec36784d1105a122c25884b3126a35c618d818d1492151c50b4d158b0a175c525cd150b410a7e14f85b709b2292c4174d6f85960c2a6b6c0131ad700640b54a4b853e136c52585b5101620cc268882b0b1a122c6b587150bee1b44258831d126935ae2da88330b5a09f42eb4d698b1a175c6b1c70f0bf61c0638085be853f0a7c6b14d6787fe1cd26b2c5b901d5358e13e8991149616dc2da85ad1a2e20c46b1880d09a620b424585870b461bbc2fd86cf07d212c26b1c3ff1495345e2c28d169ac30934511429f849e288a14ec29f00d20a726afc5b70b6a083429c806b054135760a781510af5356e1e68d598d4e16942fcc5f90df1352e2208d4a9aaf161c2d045d98b0a17626aac2371aa71bc4330c7050cc135462c882ff07dd353e1cd85488cd71c443354d4d8a12173235ec4750d461c1435e42ab825e0aaa2ecc5af0bb1352e1d184749a930fec17f8cfa8d631c4435846ab8e221aaa331c6f50cc50896112821d00dd351e13b85cc9a8b08140d241a78406069a6a1c5a108ea1afe37986f50d7d35061fb8d3f87620f2a69ec00f002e0bc269dc1470396069204fc09f017134b61698d2c9a730e4c16983589a6f02e400a81708cdb1bf43364d3584ea1732699c6df0c5512e625c84c30af51b2625085bf0d921bd438341498292052c2bd4d3187260c1a35bc6fd0d6d34be37e86989a5b0e4c1a84d2b925a108c4994d29859a348a693c38f065a349616583089a470e341a846798b7e0aa438187050cf1348638887009a3f081c0d44d1d829a069268dc5a3093a346637886c78e0a1b1a32cc5b30876141c0df85bf0cb21b943844d178b46175c68ac6ef1a271c443874d1181560392687c4070b4d34362c585a49a170ee41dd801a9a1310dc2d98457076a109a683c3fb0746340a454c3fd07fe22a2682c8bd07f622b2681c2ff064d) (q (ReplayFast.packedGroup 6 0x1bb4321817d095e275c74fc9bf1a7226f24ebc63f0c56043c2dc80c7011e115c07480ed0265216e2e185b51d2a3a7c2e185b513b214f42a389db10b6275a74fce75140614f42a38a051402216e23f85d308de216a74ec6171d371b7c3394e95936239d44d64e9380f601fc2a389c09c7f043c2dc80c70262023c74a41779c8a049c0bb8241031a062c504834393a239d44fc806b0b7216dc29e8a3109d20d545154177824e362c0bb818d1d2505de6c58e3f1276007c4c78e97024e26140fa897900f6043c03480610c261bfc2f486110dfa18e43038e4500c616e40bb834301d203b409880491d330a940d782268687362c03585b90b6e005c0478359001a0d0c4c54e3f9b16263c74b8127130a07d44bc807b021e018430886fd0c721c3c0c5897b1c7e37c274bc5b90b6e0e0c1c3898b1a72262274ac0ed01d13a4e5048241130138fe0768d8b021e25ec4bc8dad1c7d3a46087806300d217142e081e1135a36b41134d6183de04fc2da85b70c2e1914030817d095a146429c8d609c6316d40ff8e309b531aec32949cd8b6e27346d489f49d1f093c7214e8d93720acc1394e75828e39d2741c11b1d053a2e29e89de9b23026c6c846858cee1a12742c1e51d1227740f98e849d1316dc0e381a89d0f0cec20a4e858a7a27ca741c28701ae19d435d86369bdb37b40304e818066073473fc14702d539f630980609a5f01841d28d2f0c2139ee03d89ae9cf3024c04889971b1625f273bc0ed01e237c44a54e758b6e070c0d54dc9828a3722305c0730c1539ce2cf82728c17012402186010c1539c604c80c69cdf16d40938e6d83fe0a820c8ce410322192437b4e6b84260ab2724c5c50b8616e400780370066392272ac5b71ca939a629e89c69ccf01ec0898131018e39966ec863c9cc71b7c3284e6189a205c272fc38f1cbb0b2c1834e5b8ca61aec3074e59932a395e04381d3044d37c604381d31be117d62fa86a09cab053410181ac9ca71bc47204e518ef202c43944e4f83fa0602726c5a31c9716fc37887050e05192637286489b1301846c480429c93043407440cd813603322fcc5f90d4d391e0fe8d769c8b16dc3af4e3f8b8a170c03480631c7e089a721c5b505660a72720c5850b4538fe0e9810c8d671c143594e3d8f36118c3c146f38dea1bca71dc61900c138e64cf8d8b130938de6c5899c8d471c143514e3586b228aa719c2b3133938be2db8e2e9c63049c1514e2f835606a400a80691ac9362e0928d8a8e1f16e43874e2d8b72007c010894d12ce1c3e04e80f701d11766388870f0bb138ae4cc84e9134934ae69589169c5328841f589829c4f079c0f489dc9c4b280c711c3eb13f938061c383831c0138862da8129049e0a8a70fc18f1391387604e8d9a9aff018c6bf495b9c3a256c49c80ef1279256e07a80f112b538764ae899301e624fa6c8c1291b2135ce6b985389c370d6470cc38d0a91385e4df81131315384e08889c49c13043c4d88111022626646c5897e8bd7083c2f54dbd9b7a36de30b864500c214740be4da3833619760308da30c99192e37e864a8bdf17046a745eb853e03240c685eb070a0e242f345eb853e0324709818d010207b470b891f00c2184c30a85eb0bde1934321865d1c1206cc6db89109c130a7c0f680610c2a17bc32186130bd6193409f85b5033613a42f384af02fa08ec2f982a5053936de70485c1006636da32ec13f03da16d40d7819b09d224b42f38de9095e19746cc817c9c2f16dc10281a91b5607347044e158b7216dc4ff8d3913f9384e064818d1231384609f84af02f9383e37686429c1b031c4bf4e0b80fa01dc4884e098312063448d4e078252093c0674e058c7a180637686008bcf16e42db892d1a7224a2064c29f129216d42f38129049e0a8c036820513ba03246c58997135e17142e185b90b6e005c04d835912c2041c4f680ef09d21f6c21189f08bcf2524702897d0bce044c4d74e0580fa24722f3c94912fa0a7c70181ed00c2184430a85e70bde18e43148e0513ba26bc6fe85b90b6e16d4063823b053a0a9409b89f107d6115c22e89e7120634e427489ec9c0b16dc10281ad028e27240c7891c9c0716e42db8385071238064f68d3913cd37f604780991bf937fe1f589f09bfb366c4cb4dfb80d60a8a6fcc08100fa24626fbcd530b4537d637f86089be716e42db8997134a12bc69c89a29a43157c2df8d210dcd37c601980508c8319046f7c6ff0c9937b630886fd0c0d37ae01a80549bd30e346ef4de7870a0e2451b4de58d0a17d603085f50c35378e30a80609bc31bb43404ddf8b7216dc1aa4ddd8b8a16d42b9856704c60afc14e4dd7802a06b26e5c2050359371e2dc85b7070a0e246e0ca111a72282a6dfc4e90592108c1a44a079a7228ea4acc629018d252614f8959129208242e285b5140e0afc14e82a10476096408781271b95197632e837f125d35ce1bb85f2940f0a7c4ac8a07129336ac6cb82090b8a170c2dc85b70b6a0934151818100d6043c09380190276051408483591ae626cc4cd8949139a27d450a8a1101e2108c0db87a49ae735cc6e08dbf036206cc4a14dc19b8227526b9c5c50b8604242dc8947139626644d889ff140606ec07884230f4925661048959028a371c14f85c50b6a35cc0878129024e0afc14e823b1bad376e6ea80609ba7374c0304dd98dda) (ReplayFast.packedGroup 6 0x3266d9827f0a32031403580690b6a16dc4ef8ddd0192191429c495d85960f6c17846459d6a27c228cc5190c8a257431f86df0c2e01ec087806b031a05e450a80610706377c508495d821e01ec09b85b50c8a16e40c68a1508ae3aaa4a5c0370171191628c823b1c862884322818b139d19160bb899d00f6043c0358e751cee27dc6cf81ef00c20e0c6ef8a1c8a3305dc0c686451336267415985188c8b043c0c6807b013239c4733862b01da03c436f85190c2e19140c5895d0566252c6f889ce9bb7088415d4db783e20a1a13fc5b5054a09fc11d829d1b6703140bb812a939303bc0788967129a1836018805284ff0a9403d8177021e018c034827f0a32265c73886250c561bf436f86070c2e18340308db71392008c0c789df044e3a140d78db3128936de0bb8997054a01ec03180690422277c6f88227128a06bc4e5c01f1b65183670089f08a3305dc03585b90b6e063428c899b1c8a062c4ca8e750a7a26ac1aa8e2a8a33043c0c6807b1ce218ac36f86170c8a14640c5895c8a33043c738862b0dbe189437e86070c1a272c28c49d7895a14e228cc07b00c601a40c58227035e36dc28c81f70a7a275a6dbc0690b6e04ec00181ad128e36ce07880488a33185c08780610c8a01ac03485b50b6e05f4256853913ae14646db88a493af281473a89da9397043c738862b0dbe19440318069027e07bc1138961835e0662306c07b021e018c034860d1ce218ac36f86170c8a19440c6818b12ba3a241138e57035e272c09f81ef0a7a066c030817d0a32276a4aec10f00d601a42da85b7139a04fc0f7806102fa371c2568539142d09fe152827f0b8a170c0bb8109021e183473886290dda18cc04c80ed01ad18360bb8069031a062c72c899a8c1301ac6ef427f82ee03b40878997013236ca0bbc10f00d216e42b985670b6e362c09381771d2e09fc30482671cf627944f889af1d663ac44ee8e2f035a06bc00a80e901da2574153883913be275c74486df128a1834024495d9d6639ec0988e670c7e39e436f89610c1a1c3c02489448c1301ac03485b90b6a16dc75e8eaf1d7a395413f8e97024e043c30489f9136201ec6ed80610c2a2574376800112b1376e72a806b00d216d42db81f9140a14e42668e2292bb3a5c72a89b100f6049c4fc8ebd04fe043c03180690b72184430a86fd0dda181c31c8629018e38fc04782a5054e03a44fa80ed044e25740d780488c13392413f8e97024e043c30480011c5a031c0f88dda8c13392475e827f1d2e049c08780690b7218240748015011e031c31586df0c2e01840f881f303063afc5184e4980f637e474889b28c13392474981271c923b040768ebd04fe043c03086110c2e257437e86df0c1218e433981b313662824099845d05153b060f881e7141139260768ebd1d2e049c087806b00d216d42db8e491d22257403081f103e628c429c8ebf899a0fac513495d84fe3a5c08785b90b6a184430a86170dfa1bb436f86390c52031c048895d13ae04cc755c45d0f0d257649f870f12b93a46722807b00fe27046f48eab137d39260768e551c8a043c02280730c1206bc0cb81b700c2184437e86391d220514724816a8c1301cc75e8e97024e043c03580490c16182418886ff0c2601841f581f103e6289c51884cd06193af672a827f1d2e049c087806300d216e451789c5140601ec0f88ebd00c2184430a86fd0dda181c31c86291c7e031c15282a7011e00040488a1501d225cc11380ed0e1e06bc02489569d7b16e42db8eb9148234e451d837b1d7737a45234eb980d601a42da85b707020e1451d8a4d1d6f133429c427f84fe08ec0bb89f11caa280c722806b00d216e42db8181003235841ac8a4d1d4f13a4520427f82ee049c08780690b7216dc7538e7b13ca26bc7008eb31d62277471781ad035e00540a380e9139203b413f86ff0c1201244a28e89031e277a13fc6130c76018413f81309d6305dc74b8e4500d601a42da85b71d6227b427489f30a723ad61f584bf13cd3ace00f8021128a1c3c4b04eb182ee3a5c2dc85b71a720fac4f34e018b7216dc7004eaf87060e2c1c38d7d0a7213341aa8a369d5b07e45024eab89d214fc4e34ea98b7216dc4ea8d3907d6274a753cea704763a5c03580690b7216dc0c0818700320d6426383eb146d3a9e72a823b1d2e39140348ea709d2061c2638e229aef01a46bb4ea784763a5c034818707d635842638a3c9d4b0c5c1824ea3895a060a750c46f07493a5e6c5817712fa39544bf8e4500d616e42db8d61132213a41aa898a9ac301ac03485b50b6e0d0e260853882ef049c6c5810f00d601a42b985670b6a16dc0ba826702ee0d0c4bc8985131e01ec0fa8e971ac2018430a86ed0c86062c4bd8e7512fe04fc0be84ad0a7226442e9883e9ac3362c1a1818d13010d0e1a18d611d2701ec6fc89b29ac30d0c0bb8d8b024e15cc2b3817504ce3914087806b00d206340c58a15136627346b086df13ae20e242dc38b1af90d0e722812703160d0c034818b1d2605dc6c581270ae6159c0ba82671c8a043c035885b1ac21b7c41c8ea11cd2275c29e8a4c907316e441c4ea183163a4c722806900d6043c0bb8d8b024e15cc2b3817504ce216c6b086df027e16e42db84e91d420d545204ea183ea05dc6c581270ae6159c0ba8267021e16e42da85b70716174c03088550c2a))) (q (q (ReplayFast.packedGroup 6 0x251a4ddce7b0b8611fc4dd4961827a25824d6c0f1136226b409e81b7033126ee4d98e7b01da26ec07780f11d16253c7424e8b8b6a25bc4ba897308de174c44d4e8580d6018c2dc85b706aa014c4a9842312ad253e0648e551366379c6b085f5021e018c03480390062251c734894e9377032472a89b31bce35842fa810f00d6018c03485b90b6e271c4d889c51cd218244dd82cd06b1398607680c902ee01a40a28df10306256c01b8e609cf7151c2fa4e79819239546b0810f1366379c03086170dbe19cc30a86ed0d0217d40318069060a12b473bc187044e08ec15282869cd3018430b86df0ce6185437686810c261bfc326831705860c142568183030e04ec11d81991d320a1a72cc2a5044d39262dc85b5112638fe2118e3587d6262a711c0c91caa05dc700ce451c5626aa6fec4e90691379e0f88eac9bbb185437686810582006418b8ea3060935de11d81809ac326cc1c48387149934be2378d2e9a43369c51049839b4e260a2fac0c90bea34845048d611291348606485f500d601a42dc85b71aee371c50b8d9f14160e041aa8a108283050c0a085071a41367e2da85b71d6d0d1e0f88009001603741a3819e9aef032472a85f513ea07c408780610c2e1b7c33981770bea266c064810f00d601a46b08a17142a39544fa81f10b7216d42db85d311260a2c211823b14220d6400c81808beb03246b085f48c8b377c51b45f59aee032472a894909ca17d408785c50b6a16dc4e3864500c218544d882bb0dda21c4436868109d237726bbc5f5138e03242fa89491caa13944dc810f1b3e26c4274864500c2185437686811aee3776322806b0b7216dc28b89bf1a720d644de82c1059a0c1418b89ba9aef17d4064810f00c2185c36f8673051608ec72a85c50b6a17046bb89ad03ba06c44014d9f9362043c6cf864d0dfe184c32280609b6734e45204d9f842606720dac1b51a41273e0648e5513f201ac2dc85b7004604f4006819b058213a471a49598dda25622fac0c91caa043c03485c50b8217d44d989490a9213944e781af03ba05146f48183098e364c2f982a7145d364e6f38a3d0702290a4fdc1b313f5273e064818f00d2273c4ec4d7d8c220182503cde9145527ee15387f28beb032403580690b7216d42db8eaf02ee032472a810f00d226cc4a4812b09ca018430b86df0ce6063c2fa82a70be606bc4e789db0ba60a224e7c14503062736268816c8beb17d44e849b39ac203222faca1904a635da272cec103d627e2064c5c50b86032409484e50bea26bc4f289f113660aec4ef82a70a7611fc4f789cb88de21a24d9c53d09c917d62fa84e5031a14f450a497b897e282a2fac4e50a2a06344d9853d00f614ec2fa837d142517d62728515136625ec08785f5139526ce73489b2939701ac2db85b500d2139429c853d097e14ec5058a1308de0c6c1d2497b89ca0324094897b03ea07a429e8a0892f71394064812913ca07ac74544e5819204a4272893f927e07dc0fc89e4927f27cc0fa8a3089cb24fc03485b709ca27cc4e38a4d12f628140d681470316276a4bdc1771356043c6be80610c261bfc326863100d6018c2dc85b7027e06640d78d811b26036a272c93f0b7216dc27289f112f60e141c489c3940e29024bdc97b140604fc087806b0b7216dc03086130c2a1bfc376864d0d02067c2748a411a720d6451d82c1059a12bc7528a3492f701a42db81ad0fbf051c0c589d889cb24fc0648129021e17142dc85b507161f7c15d84e51386018430a86ed0d0225ec4e689af13ca27b44ef85d313952736034818d031627324e5c2a7084622da4e1c177132913963ef817709ca26564cb818d13351f7e1c5893f02ee043c03585b90b6e1f7c7228997132a2664715806109d234e41ac86151be6268c16082cd0dda26843408ea4932b05dc4a1ce75031626523efc4e50fbe26bc0c58e948fbf0e2c49f810f00c21854376868109ca25ec30b86df0d72184437e8607019204a40bb80690b6e270c4a185d30fbe108c4ff81a91d1206bc4e58952928701a42db89f903523a240d789cb12991f7e087846708de1f7c2a38a008fbf05dc03485c50b8616e42da8e891cea04243ef80f10316250a4e1c5c50b8616e42da89e513da27742e984231d1204244a280f10fbd25ee03580690b7216dc19f835900320b0416681ad13f627744bd8e1489cb0e2c49f810f00c2185c36f8673019204a403585b90b6e0d54272497b895e3a92272c10f0b7216dc12189c31455090e2dc85ad0b6a16dc2e98893051622942118421083e139c27289ed047b090c11e8d208c1316e42db8608927f05dc03485b90b6e01ec03e807300fe264c4e289c7136624fc4e08e891bd226c4304c9c3137d032606480690b6e25f4304897f035a051c0c5897a8c1303244be86091322063429e89808c1303244c7817712ee16e42db86091316270e21184e9111d20e603485b7027604fc0d6897e8c8b16e42db838507123a7a312ce9d00c103263228625019227140c689b713660f9c4e185ab1d191ba638286e90abd191613e8db28c4b03244d745198b7216d441c8281112509fe2dc8866819309fc6d985190192189411d8e4313c51896064827f1b6614644f88e011bfa05dc4cb807b021e01a47388e670c4a18ac07886fd0dbe251431c86171d1204dc03089dd08de07cc4f7853f13e5) (ReplayFast.packedGroup 6 0x28442608969831a27b24a8c00b08460e5c1ca8a3712d638fa005c53b0b7216dc0bb895103e225a4211811d0b6a16dc4a78a3f013201fc1be80610c22184c30a86fd0dfe1bb434c86310c9a1a0432180d7001614e425689b3146e367c4f68241027e05f2005ca3f06fa019c1cb8a370636002c4c2819892d3108c0648987072214fc4b48ddf00de254e50889ff04fa17142e08089137e0aec4a981df13f525a62e285c10b6e06a40d6806f028e25a24c3c5b90b6e25440f88177084604742da85b7147e01fc1be80610c221bf434c89870a7226cc25f8a3693670df403f89ad8636115c1d24987884628fc03f811d06fa018430a86ed0d02184c37f864d0c6203240338397146e0c6c0058199130a035c04780ca801704ec005813f060a3a8c4f6498581da06bc02b804712a504ae72a812a930706c439849739c4228824b5ca2b041a388450e49698112078a4b0c5b7040e06b400c85b9072a0d624a8c4230b7216dc0bb85b713fe3954103812a82ef0e541aa412b835a27b40a3818b13a903260bb812b00fa01fc064899b134e37a429f8e22911b131c186468f949a0fac4c846459bd2292230dca431482174c7244609945e28b42118a068beb280c50084231bd227fa064c12b00f601fc4e08de9019239544d889b3138e18244e2428983a636e2095c0c902ee01ac03485b90b6e223409589a31a72367c711412b8192395409589b300d201ac4468645053e07cc2fa8da713ed04ae4d980c90bea22344c2812b1caa043c03082891b4e0a7c4a8861b0b6e16e469c810f00c2184c37f868f0c221bf42fe812b12c237f450e496180d60b0400283070622010a4a8c88d1435186e0648e5513ed0a2630986ff0c9a18c408780db021e018c076861b12a20a244e489b8851316e42da85b70512224c4478d390ba63a9a4a8c9c71b0206bc06e80070331186e2dc85b513f2280c50285d18ba61e1a212c61b00c1050621e85ad0b6a16dc2748425114a06740cf85d10281253e4c784231315191632281f103e6289c6cf8a308c8b39544fc89fd1b3e379a144c0ed137a03bc078896b12a237c46bf896113a504ae44685f502ee032472a810f0b6a251c4c282890256253c14f81f300c2184430a86fd0dda18e4314864512d2263c4dd89c492d319140648e55111a251c0bb82890256253c14f81f30bea261408785b90b6e108c4b48d39137e36944c54969911a043c4de8da5131119160bb80c91caa17d44468985021e251c144812b129e0a7c0f980610c261bfc32685b90b6e03b43228973147519160768177019239542fa888d130a043c4a382890256253c14f81f300c2184c37f864d0b7216dc21186451a7226fc4c580ef01e225b44a98df11afe06bc4b44645884601ac322494f8bea03240bb812b1b4e223403580691b3e286a144c0c90bea22344c28e55128e043c2dc85b7025225340f880611306184c37f86310c9a26cc06b80070332067c0d782891476293469c8ea68513043c03086170dbe19cc44685f500c601a4211894f0ba63964144498580d601a42dc85b7130a216c51d8eb91b6526166cf853f14760df451c498381da032472a888d128e04a44a681f1021e16e42db80610c261bfc32689b3130628ec5268973938a34e407780f1148225cc4ab84e91afe06bc0ce4983929a108c4a7896f8ba616d43b1494f8b7216dc6bd494d8b7216dc5138a2f1a72108c51549479c2a108c501488d82ee032472a810f1366358444689ab1332253c0f98060911b16e42db8983111e16d444989ad1ac226cc2fa817701923954087812b12de0a7c0308517128e22344a684d70132151c43a831b1319260e4d68d611366043c4c189b700c1260e4c380d51299251e4d689470bea032408786130dfe18c406c8099130626124dbc0c91caa05dc4b7c12b12de0a7a4c3c6150dda18a430886fd0c7226b42fa80c902ee043c2da812b1b4e26dc4c389bb826236647384987935a3584064806b00d216e42db898f0846262c1ac8ddd059a261a4d6c9471ac226cc0648e55021e04a451789f9146207cc03086130dfe1a3c4d68dbf145526b60648e551ac2043c4a389b3146227e40f9806100d601a42dc85b706b237741668a2492df07cc4bf896787d6280a4a6c94d025217d40648da71c51253607689471ac226cc2fa80c91caa043c4fc8a31137207cc07780f100c2259c4a686131be235fc37f89d1035e17a432689ce928f35844d980c91caa043c6f38061128e253a4b4c199033a04f44ed89d909d23aa24a7cd61136603240bb806b00d216e42db8e2306b2377416689a0928f39ec0648e551ac2043c4d98de700c2185c36f86b9128e281450089b1129e280c2e9846f08cd251e4a38e7b019239546b0810f1366379c03086170dbe19cc30986ff0c9a18c42fa806300d2170c73480d70012001c0cc81af1cf20c4418e831b148a28cc73b84d508fe256c049896e92b70f6c20c494f8192395403585b90b6e280c211835513fd251e0bb80c91caa358408789b31bce018430986ff0c9a18c42fa806300d203b44dd894712b6253c73480dd000e024c0cc8969035e00d4028494f936203bc4b14947937603b473d80c91caa358408789b31bce018430986ff0c9a18c42fa8063128e398406e89ad0012001c4a78199035e014473c831b12a9251e07680c91caa018c4d880f10c1a)) (q (ReplayFast.packedGroup 6 0x1bb434086430bea185c36f86730c261bfc32680c903fa26dc5238609130e12b40c18187027608ec0cf8517051518262dc85b70c3517d652681f3147603244f8813f095e05f411d8241019e263a095c041140639544f8812b03f6261206ac04101aa01f450a807f0a8e291a26bc1fb1d11035600580411482035451784d709cf27c4690894889af01040a0c12b019216d40ff89c9054103560058041149a0e1408d81f900c2184c37f86310c9a035472a8a0309d205041a0c19f000e035a06ac00b008229341c2811b03f2018430986ff0c9a27c406a8a0309d204fc0cf40d5808227c40058a4d070a046c0fc806101aa04ae0c68a1481ab184c37f85e90c221bf430380410b6e07ec74481a9035a255c0d7813b003e01241a080d50019010600580c9025617d44a3804109ae01ec03f8609041226bc4a444d78bea002c0958947008226ec0f9885b023a16e42db80610c221bf434c84d7129225344d689db1459135e005885b023a17d40958947008226ec0f980610c221bf434c80c903fa26dc26b80c9136e16dc2dc8d390b8616d423189ad09cd18662dc85b71365135e5168da7143d010608e804103fa25bc2dc85b7008201b41ac801903fa07c442d806112e6185c30c85d30dbe1aec33986e10516148c11d84ad03090106341807f0c8a174c4a985b51142010426b887c8d0707c44aa8de90d0526ce30d898692e717046a7864492ab216c03086190d761b8430b86df0ce625cc2e9828b047625542914973819226dc42d85b70b7234e451e89b3149125562568186928f04ac4b9812b0192251c03d807d00fe25544d7c9b71381251e2fa800b128e26ec0f985b70b7204ac69c885b023a018430a86ed0c8626bc4de89d913a2276e1c6835493b3216c08e89bb03e626ce03086110dfa1a644d949bd93ce063450549af8016216c08e85f5128e26ec0f980610c2a1bb432186110dfa1a642b385b70b7204ac69c856f099e03242e185b5136e276423188a1135e139e4de847f09cd26be18d84af1d4226ba4ecca3913a307cc06485b513de28b409f84af054608ec0be49478016159c2db85b9025634e42b784cf0bea04742da81f1128e174c4508de913b201fc4e849d98ba6216c03086110c2e1bf436f86990ce60a2c2db85b906aa174c2da85b70ace16e469c856f099e228442d838d13b212bc4d689ee93b305ec4f34947928e01fc322494793e607c42b385b70b7234e42b784cf10b6018430b86df0ce6251a4eac2cd06ad251e2318946936f0e34045806e928f16d4450817b0515186e16083568beb03242da85f50c3639544a389f904120a8c12c83eb12fd186e2fa89b70c3608140fd89e513a70634504461b936e04ac2dc85b70c3527464f784af147126ee14f8a30936f17d42db85b9025634e44fc89b7025625ce2dc85b712e526de712897f1c4227da2fac12b0b7216dc2fa897380da0d524b7c07d00fe25566f48a128d0717042a445f58256002c2fa89550d05107e2da887d09ae107a4aace5510b604746f380610c321aec3708a050ba6148c4a9c4ad083f16e42db841f030517d6064807100fa01cc03f85f500de0e345098e8912a91a0e00585b70b7204ac341861b0ba6002c42d811d04fa24fc03086190d761b844a389dd095e148a341c5b90b6e281430dc1ad083f00641ab412b884604ac4b9800b084625bc521423d80c218640bbc6bb0dc2148a095c12b0016108c521841f0842216c08e80c90b6a05dc4ff81f30c361a0c51582a304761f7c03086130c2a185c37f86ed0dbe19343148673137608f23efc07b137d1a0e037808b12a5186e0058423148605dc4ff81f30256216c08e861b00c201f42a38a108c37002c211817713fe04ac08e80c90b6a185437686290c3628ac15182a104761a0c4dd89ec8c37185c36f8673071e28dc52181f3023a174c145861b048708ec067412b8016108c42d811d147e01fc09581e500c2185c36f86730fbe27fc1218973945608240ff89508487170412181fd0a91090e211824314851f7e2e081fb0a9104ae2118a3f00fe002c521841f0842216c08e80c90b6a04ac4ff81f300c2184c30a86170dfe1bb436f864d0c5219cc11e87df14560a8c11d89ba8fbf290c2e98a3f0b8616d423f89bf09cf11bc44d423d819216d44f6823d14561a0c150423d93da04fc0f9811d0b5a174c0cc819f05161404273823c8d07063450e82b31421090e08e81f3048505de211812b8b6e04aa005c5b90b6e05dc0054347872a377a005c53b00160d1c100820b142a06344f843478016291c4b987df1406384c2da85b70a7212b40058a4101920d1c51782a30d0626dc4e7c3790592261a1a3c5b50b6e14e4256837900fe07c403086130c2a1bfc37686310c9a1a041a38987136f12fc51d498786360c123efc5b700161f7a4b9c00b1482291c03389b7145e2614501898712e6373a4c3c0c90b6a0a840058a4100fe261c0f38a1513930acc510498786f2261a341c23b14820de403f86810d061bb436f86150c5601840f789f113770964738894e936f002c033837900fe046c4c28a0303e2261e03086130dfe19341a2835b06be067451a8957035e37aa4c2c5b70fbf39540d687df13e1002e005820b040201b421185b90b6e0d544a8c9691421002e2dc85b712a20d542da85b712a214e40058423019228ac150822512d7) (ReplayFast.packedGroup 6 0x1b4183493f8c221bf42fe8975147a008402183110d1f131c18546838016276420f812b0d0625a44d64683808224fc20f86810d06065434789bd070a2722347ce2f035e16e406480eb011e17dc0768e931b16018430886150dfa1bb430386290d1e06347598049128a073470f468f930228144ef468392861a0a095c0410256395430c8d8b1c8a2694267896709d21a3a267ca071321050650889f509d2285a095c41f0d02362c4c4841f0d02362c0c689848083133c095841f099e010434080c90b7203ac00b814113ce254625f830e8283107c26780410d0203242dc80eb002e063420f8a0b02820c3a020c4cf0256133c4ab8965083e3a4c4b78207008225424b2c00b13b1010616483810082362c03086130dfe17a44b98965131337fc4be49658b720324075809d011e04fc0068021031a25924b7c0c90b6a16dc29c806f095a01c429d8041001627644a88381139e27bc0c68a1292af133c095841f0d03002c4ca44cf883e002c06485b90b6e01b41bb8391072e27044ec84cf1b1603ac00a808f035a13943408a0b1312018430a86ed0c5206340638d7713cd1a0620f806d0b72032426780eb002a1a0441fc4c10305139676084e513e91a0620f84cf1b1615cc2b382670b8a27dc4d744cf801627641c889c1072e0ddc4cd89a71352268c0f5831b00c2184437e86991d42264a20fc00b1c8a03242dc85b70a7a107c4cf8e39137603ac7168017099e07cc2748a2b1a720d645138377071a27045168a2f063604846c444cf883e27ec0fd89f8883f14f406485b90b6e107c2678e5503fa24f41aa8618899f107c00580c90b7216dc26786811a720d644d1801701d51a06267853d127e107c06485730ace1a046c5893d04ce07ec6c5800b0b6a27643418943138627b44c585d3048220fa4a1c5b9019203ac0478d8b1c8a0e1427489dd12fe0904063862b0dbe185c030807b13611a0e00589d90b720324075808f1b1629344f9885b0c561b7c30b895700c11a0606486830c31133e29e893f083e002c06485b90b6e2764267833f06b2005c16082cd1aca26844d58df3062e0e2418286810dda1854030885f9bd22702267c5670a7a107c72280c90ae6217c4a18d8b127a099c0fd84cf12de13a44d2ce35148125be6c5868e92af01ec4e34943801603244d3894d0c31217e29e82fb1b26002c4ec893f083e391406485b90ae6159c03f89431b1603ac49e8267011e07ec267885f00c21854376862913e60fac6e2494380fe0bec6c9800b1356265c4d284af139d24f62e285c30b7227fa30cc00b1c01107e72280c90b7216dc036841f0c32395449e895712de13a44df8a37071e28fa49ec06d0a7a39544a18d8b01920bec4f889b7127a291a4f8c547073125664bf8e671361250e0058e450192269c4d589b71c551866005841f13b201b429e8e45019216e42db893f0c32255c4a18d8b01d6005404781ad12de13a44ac89bf9a7226dc51c495993e227041c78a369287269c1c789a28c33107c036800b019218644db89a7148e362c49ec3eb1319186600589d90a7a24fc0368e45019216e42b985670b6e24f46c580eb04ce005404781ad13e201ec26789c709d226fa267c5670ade0bec2678a031402186249ec00b1c8a26ac4cb89431c55107e1bb806d0a7a002c06485b90b6e01fc20f89d9142a39546f3893d1b1603ac00a808f0306286c69c898900c2393c30a823b12b1286e1cd84c707312856005841f13b214f449f807f06ee01b406485b90b6e24f46c580eb002a023c0d689f11a72279c4c482411ba527c61bb8e4513e2018430a86ed0c5227cc27489ed140a262a4f9c991140a27ca4f8c37713ba25fc12080611baa383249ec00b1c8a16e42db89a3135634e471589a509ae0d7c49e441f8a7a27c420f4a09823e26444c58a0789d225fa502c241018d27c617d85b70b720324075801707360d5c1cc485f8016276417d85670ade133c6f385b5149a280c4f8898f095e04fc1208dbd10bd280650284af13b918662da8a0513ba25fc2e9824110bd107e18d806d001639144d586191caa38ac4d485d3083d186600589ab132e12bc17d81f900fe0e6c1bb89d90732018430a86ed0d0218624ffc5f701d602744ff806e938301ec03f89c093ef002c1ca89f7134a29046c58e3493ff021c08649fb801603242dc85b7133e27e46eb80ea93ef0d1472249d9823e048c4c78d8b1351273e6f289ce8017002c2dc875693a306347014519854e219a13fc51904fd270e2dc85b7138527265028e551b3926f66e38a169367022402b488d866a22324d7c519057609fa4d6c5b90b6e37024c2ca1507d626022f7c93f0bde35d24bdce2703de277a4b9c9f5031a27724abc95714920e3c51e496f94020e3c4fe495787220e5c51c49559cca04da4a9c2c91bf917462dc85b50ba12536045894783f601ba341c1fb0b6e06a4111806e8ce703b4322c03500a5186e00b83568c1316d42db820d0a7212fc4bd818d13cd17d62dc85b706b117be0f681f713bd139e0fe806e8687082c6cf412b8b6a16dc0954141831a25ea095c20b0685035606a8a3706f214ec51c40d587020dec29d8a3e808307ac0fa89de8017002c02080d5025617bc517814109cd17be2fa811b0bdd17d603f8eba8bdf16dc2dc85f50bde276c52345f58b6e16e469c8a4d14760e240f980610c2a)))) (q (q (ReplayFast.packedGroup 6 0x46c0f58e710c5618a436f86ed0ca219c40ce8213050d15ce23184610c4a0a2a267c5730b8a07d408d85ed027e067c32686ff0cde0a1c26782a504d117b630d8c7c80c3185c0308573188e30fc54d8bcd163a07ac03e801f0366067432986bb0c1e0124181c0f117d901863088617023601846238c3f175a2c740f581b3033a193c37686291ce1018608d81f50c5e2aac63e8bb1164a04fc04c8073003e067c327864d0dda1bfc2f686430c2600340be806105820c0c2568377061e32aa317c1f50236186c09f819f0c9a1bfc3378287031a0a9c542461b831a2a8a30cc46100c1185e62e8ca10c2b063455e4611979a171653c818d17a116b62d6819e8b8314a42f145ad9cc618d22b9c2411762063453944d78d7619d2267cc9b068f063455a40c984fe15cc2b380c91b16186a064c27f0192390c31140c98c4608ec13f8e8f1ba20d1c26b823b099e09fc0ff85b505660a840318e8f1ba2002c48e8933123e0e0c0f7813f044e06bc0cd80c90c99133e1a3827f1d1e374426784d79cea135c6cb81af0016245c48c8d2b1236244404c802901e201d402480d90c0e139637e862e899f002c32e434784fe07fc2da82b3054201ac7478dd10b7216dc4be897712f220e44c7894f0706133c1a3888e899f09fc74782b312ee253c4bc820f04fa17142e185b90b5a135c084893b01e21f0c1b383650cf10d1e2da85b712fe133c0f7853f0a72263425680831b1e05f213fc27f143a0d1c13f8a18868f0d1c2b985671b1609fc1308e450c2e171415b861884ff002c492800b125a185c3408e5509ca171415d83471b16002c4908df9122a246408f82a70b82244c04889330706018430886150dfa1bb431c8629026e031c11d845704fd1706005891f124217142e0870f1222077c0d987f28d030d1c6c585730ace099c2e28617057609a230bce450c2e3954005892d0cbb247c29e84e91269188e00589228c2f185c1a14619868a09fa30bc3471b1615cc2b382671c8a362c00585b90b6a24744968915048214f449a834510aa174c49940c98dfe184c03085470191182632e819e868f0d1c1a145f7840e14e22f7c00b12411746005892c8a33185c03043478b8a0d1c15d800b0b72248448c8d2b0a31107e0058916868f002c492853d001624d469585d112650d0e0058924853f022c0a0c38f00dd04ae3d582810f6903260058919010624ba020c91f00170504020800b019216d4104812a8283010442d800b808203242dc85b50b6e002c1a180eb002e0d64036812a8017010406485b90b6e0d0c07580151b960d0c6c580410282002c14f41978dbe188a005c00b1c8a38242748e168283010406485b5041a04ae15082a3054a08ec2dc80c901d6023c2fb80ed1b16002c0958e6702422712095c979022e263a005c0410016217c0958141068e25220a0c0410016217c09580c90b6a0824151825904760a841528e550b7205042fb80eb0d0624f4076808f072a25640f9829e82830324005804110be1a04095c00b019216e42db812b068603ac00b835900da0ddc1ca85ef083d002e0208e45019216e42da81411caa082415082a3054a08ec12c800b13821f7c30485f701d63a4c076808f0a7e2564274829e801701040a080c90b6a08241518259049a0a8472a85c5127e0afc2dc800b019203ac04785f701da01042da82a304760a841528e4512b2065c11087308017010406485b50542002c30c899903ce266c1128977072e26a41f589a2927f01040a080c90b6a0824151824d0542171449f82bf0d0716e406480eb011e00542fb80ed008216d410482a304b224f403383771af201843418978927f01040a0885b81921a062da820905460934005899c828301042b98567028218246c58e930c3739bc71882b304c5182603d800b1325050602080c90b7215cc2b385b50b6e05040f282a105460a9411d86091b1617dc075826301da005404782b3035a25ec4ac4609808203242da81e50542002c4cb81e91c66266a0a0c041019216e42db834301d600546e5861b025601047228609053e27440a046098c360ddc020812b0b6a16dc10685390c120e044b5461b9c8a04ac0208343083e08141068141053e25cc2748968883f16e406480eb011e17dc0768d8b008216d415082a3054a08ec03086110c2a1bf437686390c5204c4063897886871a04095c041001603242b985670b6a07fc15082a3056638dc1314041801603242dc85b70082267c075801702560d5c515412b8016010471c899f0b720324075808f002a107c7498e450256279472a89f909ca13a44dd820b0686186c341806086870ddc1c08343144d1a0e30a86ed0c5235dc063461b822626e2095c41f13a6010620f8041068e16dc2dc8d39001603242e0812b134603ac00b8e1a825716dc2dc80c902561a0c30d80ea8d07002c4bb83eb135104ae064812b0bea005c065412b8b823862020ce4500821a0c72a86191b16282402086831caa18642dc80c901d602740478017002a107c7498d8b1bce04ac49f8a37131625b4010894300c2216c52049438c22185437e86ed0bfa18a402180c7062208ec4a1493f80821a0c72a86190b720324075809d011e005c00a841f1d26362c6f3812b127e01841c18385149924fe7228e550c22185437e86ed0bfa18a449f84e913fa258c70680210476010c18889438302) (q (ReplayFast.packedGroup 6 0x5b40b881af0032066c6f78e7d06ee0dec65584c386620c1a230c0430bfa1b0c2f2837706f60dfc1608cab12a232ca0a4ca0d06220c8418d8325194e32ac65884a90b56138423084c307a605240b843e9866a0cf465583e91961129e1c783ac83b715042e6407d80fa18420a1c0ff0b9901f62e88061111a04fc253808903120634547892b14f200cc309814310aa16a407f807c83b3076c0ec85cc90ab022408080528287079c53c814314d51f0e26c816c828703bc0498081151e00cc0448142894f223409f85d100c21f0c0388189031a2a3c4958a79158a2a14019885514d616a402680ff020205b425385cc90ab044407781e710aa066c10981310c7220e436147c3911a04fc0f38189031a2a3c53c8ac50066184c088808510721f0a454c57d0b9922360ce8bcc90bf1b0c6d0485b879202ca0a1c14308b304443288def1b8618fc22c8e7c90ab37bc73e883986fa2b1a2f6c5ed0535065e059800d832e003222cc13301b2116456346138c2606723efc2cb061d1f0e71d8da902851ed6256830e8f5700cc0294711872e34920a1c14303351c2e2fe864b033d01f603e85cc8bdb08342ee414b82d6052c27c446185960cc417a419d80c22fb454d808103ce118458e81b301e2007c024819d0c0d118654d818f181a02044f689e903ce00cc23081af042617b45c1816d094e016407f81010b9911866298c0d0e1611845c18d91175a02643888c6f0b5609bc139823b054a399a388c111033a18e4099846d18e11186606870b08c11c3609480ce84d3008408880430c0618fc6d6826888c311840108043033a17f2230c0210126314c08883110e1a31bc2d5871109ca1b0c06c846118e11c4630e8639016604cc1e1846908311c3601080930222067430e863901661004099470b8066314c4f689e901da03bc2d48b828e1300cc37ac08900a516a637a809f01721294050857b04a216a41374615895205b20cec64b033914761888325063631bc63383db09520b2c17a44cf874204ca232c50d03bd0b46014813d0517012472d819a850f0b44167857a80fb076c02a406180c208ec03e8615050e32845e88c7d141e2c940f8811b027e067c32786511bde383c6e18e9b02fa0a2c2c68bf101e201d406d84cf1cfa11940dc851d0baa1c4c21d86da84cb03cc13246978d2e1c1a382c09b019519be1d982e10795186e04d894a8c2b01f413f806104760a1c6508bd118fa283455581f1027e067c32786511bb2370c0c58c1900662fc43128b910d022ec404d80bf0172115407f85cd094e076c0b6428780fa186c03e80610c2a04fc0f4823b031a2a1453c82a70e1e067c6f7866e84cb024c210425d84ba15b4132407d80c208ec5e68c5d187e311c0f8807d163a06cc0ce86511d361c3c1538bec80fb2f3462e811b187e07c4623806104762a6c03e8bed054e0a1c2f6866f170637bc018819f033a001c0d78e8301da01622f6c1110bd915ce0918572899f07c426747038702273a210c1f108411bfe1be8ea08dfb16bc68b46f5806e34da376c8a91a091b961bd89868017002c69546e3806e05aa370c5af1a291b7e0328dba89d716c427544278b66109a2eac5af0ba910a62d984288baf16bc2eb45c18b6a1702368c6f50da11ab637a86ac8d0f1bd434346db8e0a1c0a349c7050d25195e38286568c431bb431046c38dfa35f22f2c6fd0bc91a3637e86da8cfb1bf4346467b8cfa19ea334c67d0cd11b0636186c08d5f1b0c35746a78d861a9a34bc6c30d2d1a2e361868a8da71b9436946958dca1a52344c6e50d111b2e37286ca8be31c442f846d58e221b52367c7110d9d19de33b86e28d4319dc35046bb8d761b8235cc6df0d7118fe36f863e8bd31bfc2f445bf8e1a16fa383c70b0b7d1c0e38185be8dd71c242df46e78e0e16fa2afc6eb0abd17c6373855e801b17c400645e98bd200322f2c5e500191c3e08d8db68d07081429481ac8d0302646c646258222189206ac0d51b2519d61c7888c813f00dc04f44f58b6e13d22f1c5b50bc5177e2da85de8bbb16d42ee45e18b6a17821efc58107bd10be2dc842e89f316dc27c44318b7210c2219c5b9086510b62dc842c895715fc25543e38b020f8a1eec58107b90f862c083e089ef16dc27b44f38b6e13ca064c33f019119c608d89d88bcf002c2f3465d85a634c2329c00b1269193600589328c87002c4984637801624a231ac00b124d18c6005891c8c5f002c48d462b80162462314c00b1229185e00589128c1f002c48840618c2e01843078bd1188e31f408d81f5027e067c32986bb0c6e2fc431280cd1721189604980ef01ad183e30786118c3630fa307c0610c1e184430cc18d14f1184630c80cd0c2118660f5813f012610840778613831a2a12308c18d14d5183e0f58a9b179a2fb403e811b054e17b40668b828bdb03bc2e2c2450261041613a81dc820704142e581028b5b16b407880ef15cd16b658780f316dd133e0cf86530d76183c21080010091108608d83418b5a035a122c63f0c761b7c37f86510c620d0211fc11b048239c2030c0610c2d06d616584a905e5050e0d7805480c301842678c47187e2a6c5e68bad03d601f408d80990b8a091411f85ed01ba035c21e8c7113d61084308819f033a050c0da46118c9a1bfc30986188bdb07ac31a86df0ca2067c0ce813b027a06bc6dc8c0c8b8b) (ReplayFast.packedGroup 6 0x3c41ce83410b8a2eca1a0c099068111660458c0106fe14f4601439f856607fc11381af0336193c6f786011cfa0b0400f828b00860e7407883038a8e3002160c5470a7a2ce41bf8b3a83ab0df4361413b810e07fc0c5813b05661794611413b810e07bc09f8e57044e06bc2a3853d033630cc0ea8c3681af035c5ec830300a2035c030800302760b045ec41b597be0c4418d832117ba06d45ed42c197862bfc00f81ef027e116402185fd0c06192c361863f0336011c099839f058111660c58bc715fe07bc09f845908c203b414581af02da12a45ed854706d22f7a230c03703de04fc30d8ba7048211840cd81af0dc6005405c4461862207bc09f864f1bde383c73e817d06ee0bf4256830d17b911665e18aff16ba040c07a853d0743150c27b8728860704545e1413b810e04ea160c54717bd06e615a85cc8277062c2f28bc681af014400180610372021c04580d716662fe466f80f106d2336c09f81ef051606bc1608615184d035e09d81ef027e067c32786511bde18046ec8dc30c7e39f40c5823f0606035c000809300860e8422c86131752133c5d9445997ce133c61943a196de133c5d143038b5a118457880f1175106e609d81b884cb0c9402186050d420e920dcc0510006062c0f7813f00c209941d08c271666007c5fc80f1051606bc0dc816d0952336c22c863d0c02010c190830288b328a41078131026619e42a3847119bd0e86030800300a2062c13281ef027e067c32786511bde18046ec8dc30c7e39f411f837708b20e8423080d70002010c30e8613806e026c30d80bf08aa04242e481d102961d7a230c0ed0c362c540788be687430ddc5788ba9003e03c4099804308d20e8418883ad176511662d680d70002024c0218b6f062204cc1d18469075a2e8a132c26503de04fc0cf864f0ca237bc3008dc30c7e39f422c80d70002024c02186130062118430ecbe702660e842a38c328c272dbc09983a10a8e2e8a22cc0ed1be22f9c077860d16e90c0e2a38cde84cb1794613405180060184132805114f1075e29a85dc80a30144031808b150a2b140eb8a730b8a2ad20ebc11103fe07bc0eb829b04761a0469988390a31075e1598ab480a301445398e07156907566f7837f1cf9014655a809903fe07bc09f82b300a2296454280f103a90146159809903fe07bc09f8a8500a2075622c830280a32a1408c892b0ba207bc09f805101de06bc0eb81d514d6066c0188def1cfa20e456288550b990c0e181822684d3142413445c5825207fc159824f05350d1e088811917510c0e0d7819a84cb099453c42898402089a132c061000607bc09f813b033e37bc73e8ac706fa0e2c562853f159104ee08d811117f101460768051150a00c40778a6a8007018461f85c500c22f3461f8a9b00062c745f68111060601cc00f82c1181a04ec0458c6d04ca010c2fe86030d8618fc1cf813284cb0c44190831b18c2319c0dac03b036904ee0308bcd1536000c58e813b17da0994088830303fe01cc00f853d18e6089c0d780490c0e1b0c1c58c7084cb0acc62942458a8a173209dca9b00062c74039801f187e2f340308c5d03e2046c14482c10c26091460686070bfa012402181af062204ec5c1826518da022c5f6834702660a9423485a9844e147603683ac84cb00dc190851d18c104ee309861d01260994059813b05c205ac01d8c6085132f3400183031639000e54d8bcd187e01840438bed022201ec00182890bca3032144c1ff027a314c1598705044d000e4468c3f179a31740018bcd187e2fb462e81f1111a2a6c03d8111048a04cc30985fd00c2021c1448043170600c42d48461181916a609e819f1bde39f41d085a88513024c1448420911b01840438a9b179a30fc0768df1181a04f45f6811100f603bc5c1803100a21c160d7853d0a8e31cc63681f306fe368a30cc37f0d85000e00080030841184e0f884e50c96035c003819e8c23021c2f2c03308c10a2609d813d0512303206bc11b01ad17160f9853d18e516a62a38c6c88c3074c02a4347822217120a4c52b00dd0186030814919350b466fa863a84d3123c27c4149829201841a3407d82521c12030c06104fa01f41348c4717a231f45078a11141a2c940f7813f17e20444078807505823064555801f051606bc0dc82d11722364401b8bb1013205b42548461194e32c419180430bfa16a427280d885a307bc09f80f102220b422d4c0750c0618fc098843b0cf10b460498340858306dc168428b803e01cc145426980fa01840a482690c32063416043e98132035a160caa3027e07a416085a903d204fc1f445a994b229cc0138d9114d50fa604c808114b206cc078845903350b0652c808101e206cc14542699786184c5f7419d807225720a4cbcd033a30fa03ec0610ba201f46238bd118fa2aac09f81ef17e204440a48caf031630641608269176236445c880930b510c0619a8306858300cc0128ca709520ce4179801902e109a604c807b02220fa413480430bfa1b0c2f2837705820c041838caa84d3044404c83e9183200cc5068269196211845c885a981de0d022a0c38f060d09a6191831d194e09a465544618b5609cc13785a9054a08ec0768e6684d300cc0da414980f604442308bb1049e36445c880ef03163064019814904d111860f7813f0132062c60c8033029211840128ca70952))) (q (q (ReplayFast.packedGroup 6 0x35740fe81828937140c24d49f388720ecc1e549f1949617524f7c251049215ea4f6c4790b9927ae0b584aa85a301d416843c1878215ea4f4c0f501de2c024f3c56b0af2099a4f2c6230b99277e0c58c168bd304fc2f449dd8c4218ca4ecc57507c1274e280839e93a3114c20c49c393860c9a18ac31515660c8c6604315863a0c5455849cf8b1216924e4cd550b45128628281650472255c25045d98bb239024e3cdf7046d260e4c18040819303242e849c589e206b22f8c5a10be21bba210c13f0841270e34586f8938327040c5818f18ea151c62549c1981e30e40c68547183926fe3308238937b0c5c66249bb93762f040798b0c937703d40778afc8c2715fc30949b98b0a17524dbc6f11363198411a49af935e298452780f114bd26be4d78a5301e629d24d7c0f501de29424d6c9a9156526ae13a8221057d26a618d83211981269e28985cc934b2b3418d8cf89347302c0c78c449343063c624499f8312062c556499d92ae08d24cdc5cd08aa0bc24ccc1c3044d265e22785cc932b06340c58c149327063464c49918aea15e40ab498f824a032a0e4c3970611069e0a681c90a12069a4c6c2cd06a1262e2cc85de80ef07b403b8de28cef108c06e465585b615ea28fc1ef02f9085625784e9027e08540cd86550cee147a10ac215129f253c28f498985da00dc25549878e4a02c43ba45978b2e17724c2c50706dd25ee281897a9303122424d493d8a9e154449e497f88a611fa4bec599052217824bdc2e3093525e62e482ba92ef13ac6ca85d48b8f17242e38d848c3b123c134861d09e525d624781a109e925ce375869506e9109e21b845b084d25be01a805892db2a54627831718a125ae61e8c5309d2316a331c663046925a62038443073d259e1ad8c4e92cb1bc42d1455f8abe1a9c1e54963888a0e7a4aecb6716aa03c456f49598cd21bec2d249578d96199211bc229046d253e35d8e3a928b2d8c0788ad69287141c1cf493f868a109a49ec3cd0d5308dc33486a8896f12dc2bd49338dd61b2c24d492d925a2f4a498c93312622da40798b08926724cc5de442988b610a2304c609079524ee2e582be926b14a42a4493396ae03d457c493181de03c4570492f81e62c42496cb2901e22fca495c203029a060a494c1fd0bf505562d785010a2e35a20a9c15302aa15ea493ca2304f2014a0e7c0fb039e0162492c3830d85248e694842f07b211e420c4921872e0c3248fc1fb038624760a381a48bb31764377491b9a32168a48cc35f122f0d6c57149159c963432489c1e903da2e1a1f4c037017d046608c83e890b700bc42d4911840a01ba446c51100a920e601d84a902e11c2e2cd857a8c330e4c30c4707824e081414d4705810e015233cc17b1899193e22885cc8c4f11441ee40c3813a038a05ec0c3001e02f230fc3b707b918761038d3a8c37102c303461985a60c2230ac5b90b99184e28785cc85f309e428885cc85df0bbc00982f88c2300d416682f08c131a9c3834607889a0edc1ef45e5876e0f822d6c2eb07c5150e37985a28a5f157411b4521891e13ca27bc5850b49137610282a0899f124c248801a89970edc21644c98ad610b2238c5310a5e01bc230c3ab08fd11662df854b0b490e861108548873f392c2d2439d801e05aa1a3c2cb065e0c1a168c13105a201221a0c0f500910c0e229810c85eb0bd4656832319490bd618b831d19510b5e09280a301c50b0602482d1026508fe25482f305ee0cec22683de8157038c07380ab0859074609480ca836b1324265857a829711542e6413b8b321772030c2d705aa15ea028c1f10c11000e001805100c201fc03d830281af0e3c18440518006018454280830a8e2b12001c00300c2014409d80d7029632020bcc52f0bb9052e0ff8bcf0566062c6088e570a8e2c84645801f02962e2c01b81b506d23224254816d02e206bc00c860b06220c9417a83db1919052e0a5818b18220acc0ff8e571642151c6458bcf01e60da464484a901260b0408c868102f20e740d7816c829717145d740d780a232040288bcf190a046c00181f5027601840c58c110c222c841a0803701ae08fc5d7809b0c3602fc22a81090b92074415a814b02da09cc26e84a90b561db464483231919035e00f8d330c06146406b8042868330443088b21179e046c0fa8b8b01e60d040458bef19160d1c099846f191d0e7600f860b00920e746f64341979e30443088b21171603cc5f78103068206bc1a38131054a089c10083a0868f03cc0498db10c750d0600f860b0092181c36180d7873a035a160c01f0c4e34cc6fa861f0c0601240598043035e0b840b684a9191106d60788bee8277014455140d78a8e322a028c00300c207bc02880d702760b0457f801f03162f1c5ea8bc30a8e2f7c0da80430bfa171429e8ba717c2044c30c42c1827607fc0c58bc717aa0acc72b413b827604445fa813b0b8a0d1a09dc1ef027e04ec0c582c1165e308c00f834100ce022c5fa8ccf01e20da41458cc3035e00ec254816f00320e7c6f1860100860c44179439f86fe0dec6698cc9097e0cc4184434183fe0d0471d85191b5218fc0cd81af044e0a945fa80f102610d062a3853d199e0dfc66942c1873e018c22c82c1003e0d04385804288b30acc0ff8e3b1bc61aec6ec85c505360a8411d85cf0d02148429e8bb486830e7c04582c108b2) (ReplayFast.packedGroup 6 0x31b66218995154d319e01c80be907b0a0441e4c61910e224444c86bd10f522d645a845b117921fe231887e98bb10ec4334c4993e62242623c0eb02053116227842c980721f46018888987f11744344c018a1a09e46008c378a7a0772600c4d102ce300428682790afe16dc296818309b2136c29e85cd08aa2cea61aca3d12152cee2078b5504e62cea619c59d0af5309e4748c239806234a60cc2ff19ed014609f805098070e8c6014c11846a19a437d8c0a981b0efc217425d84e60972605c5890b45258e1fc896298070b842008cec980315fc28682790b6e28a622985cc937328a44dc464b8c9618e25fcc3bd06a52fd61fc877897cf2f9c3bd4bf187f21cda5f7c3f907fe20125f6c3f907fe232a5f3c3f70edd2f8621d86e697bf304c61a84e918752f7621d839e97b716bc2d888fa97b3084c60e4bd588a611c42ee4ac581263a0a4cec99d093917c62c585f091e72b1447948eb887e10dc47546cd88ae1e1a345c68b0d9919660ae82130cb12f4e10981be8cc71574331482789fe209a030c061061d2f461708b3599da33ac1af8b34979f1a543b8455f8916157a5e6c3fb0ecd2f1e1fb876a978b01ac1d64bc3840e178a20ec41d0a851af617083a308021af44f94bc18aba2b225dec15d0426306a5dac03b1ad60bc25d9c5af0b62243a5d8c2e11a812ebe481839e975b2c3c50d4ba98d6610a25c3c445170d1a561d9834508020b841d183cb06de1a543524ba78b1639325d1c50709fe1fc25c8c50709fe20425c5c01100320bc25c3c44108762392385c57f091a1c2a464c4411191240e2d8890288b311643348b2504692c3e27f8b0e88530ecc214482189fe141c4104a2d8aba15445164b838b6616c44734b758b16161c4254b6f91e6101c467485990b2100442342478452162c1234b6984260aa25b3c8ff076623c247cc849080a210a47bc78f0ede10043bd48d791ae242c484890705fe145c67d48c3881e23c447e88f711f122be4578d5111852d565aa83f507fa1dea5aacb6707f22d525b3c8f107fe23225aac3f711ad2cee62b8ab9031a327212ec0cb04b927ae00c8013092227aa59cc41707b92cce1ff876a965f2fec671846f19c9214e2d985b110a5116637d8458964b155c2a8839e964302cc6c38132930b0b341a946978d2e2612418c4ff0a0e20c258ec3a313092c5627f8507105d2c3e28388189593057411a441d9c8228ec3778d13083a2bc2481c5af0b66240a35ac15d15451ab62d98ac887df0fbc35686b49363346c378855b136126762a8899c9613021c2a44901888210ec48048b3888210ec45945438a8613aa54dc50f153528be2458a2e8db30ffc40346d18db21b442594b01889a0edc01d803707c10b6e28782da8743143c1aa8357071a0e541d082da95fb13f457e4aff8a220e8248dc4fd12362602364c441147505960b286c895fb12240b1849c95f3161c1cf4af18a2e16342ea4ac9876618222f8c2290be12b1e5188354958b10e421f8900957b2b9451bc3eb15d91aa635483d0945f0bfc1ff85a50dee1b4c25849d38916145c51746af8b5e274a2c7c6c10d5e1a9c2c783b108ba28da556c9b71a19274e2c289d2955716542ee4a9b85b62a6a551c2290469195616c8654953729e41a94a278b6213fc51342db8032004c16d4a7980da019c53c44eb8916145c2754933891216c449948278a06141c4134a8f815e14ba542c56b085d29e61138a3085b70b6c16689ea94eb12ac26d82f094e702c429747d1888a112422087d08f8311243e0493d871a11ea297c93d0a5d2986009805294b3161c2d14a538ba60aa2518c38d1461294605889c6949b0e341a94a4b8b3217824dbc229136d292629d85dc937f26fc2d24a479a160f741ef82cd016a006a51cc517147104be0978728942f162450b4a45802a005c0d6806d06b12906034806b1481290e09382a082170fa4075810a92cb16c424585870dd22592520c1ad00320d62514ca290e2928fe09280a301c914be2d286f10cc21a8c2974a3d936e169a51dc5af144d150e2c285430db128e623182ff19f926fe4df86f0884f0ecc2134a3787960fbc1898474943b02c43ed48f7919a287447b4a35920a243447182ff08ae33e2519c5610b9928c61ca8548945f0bfc2584a2d9ab20f2a515c169095528a63798e40944f1b6c7294a258802100c46f4a218b2a178250fc8950a2e226a50ec5171a9114be29783cc943716bc2c2839e9433392c2d34a1787fa0e7a10ac1e7042908fe01d823e858301d416040518236014250ac07b02651c0e03f87028c3b172430e4677823a19da446c08911190d060138340833307c40cc46ff81061bfa4a9c38112a5284e0f98e108c17007c3054a03829e280a4fdc03b13f525d62868974931f028c4c749278112249a36fc0870dbd28462dc80e9002e16dc073806b06b2049c13f45218a1614822b1c4bb0ac5283e1028d3a90ab00c442a4a0d84063472505c35506a60edc16683e094130f840578238940f0a444c54a0583fa061a0b8c015001e05c2501c24b030928060a281848a3f04fc28f49e98e3e1c74202872a925f27a44978bc493ff11441ef49fd8b2216242c7890c93f7070c4fcc4a9028e05ba4fbc44b13eb0edc21749f18b0a27c24efc4bf0391268e4d1818d13bd04ee150813b05350be622982f88ac715a42b1856f0aea)) (q (ReplayFast.packedGroup 6 0x12ac0e68c0102ce0c9c02784d10c2a157232fccbd19ae174c66c4615884e0efc00d455d82b22e1c022855d10ce2e1c42c8a3c8abb2e1c41e86b10e25109e227842f01c2006a193c2790a1e15fc59d8b550a1e12440de84ab039a30040e98159002e09e426880450cca109c16982d5188a0bec5c383270e2e15745c385a70de21a8c32f8a1f061a239403583cd01d602bc08344278afe143c0de84d1092212ac0ac81cd03a6300433282790c2a109a436c0df085d109e5c384270e2e2e1c42c471790ce1c4e5c38717120a23f44858695121d197e5c386b0884f2e1c0228427075e197a213c04505ba0d541ca838d084d19960268045086a113c389866505ba0ebc207865f10b228d4433c6ed18c121663588a1f11ca28b4421c2e110b11ac62a8890318e20e7a32fc83d147a08d432f86671a261a9c5e885d518fa0f2c47244278c320cfc2078b55170e20f460888c311ae08d432f86b1084e308a389c44f158d199649084a70a910c9e5c3883d064e28f463e455f90ca218c43488670d2a21b2193c903064e28f4484890711e22d9c2c6855e864f28f411a87130cca1a241d18326907b30d46478a3d12e51c5642088430806211a0dec4d103791c4e46688df194e234a382c83d10dd1bb622e88988d0f0084021443f8b4a1bc432b88710426141c0e041cf919e238446e88d9087e16c42808af911c506f60e781af006a1c140de8453039e06bc4bb847e837b073c0d7850f0afe32bc0de45f7842617dc43d41bd8952073c0d781bd04d637ac032818707bd196628781ab196614821efc99b1516265460441bd9986073c0d78deb080201944bb82df008a143c1ef8c1b035e06540d485210a2a15cc0de88b5117a22b446085d51a0e1a1c38a41bd913215cc22e85d50e26195c0de4573918e196448243df839e06bc6f58977008a143c60586f10cae0f7c37688b71835153e1fe8b3287bf330c0e781af1bd625dc28783df141a306a200c3b718890f7e01a82e9039e06bc6f5822f094611540388065047612a4200854f02ae105c1ef454f835e143c2bf81a90a42145452386fd13e203ec2188c3f08ba0a0c2b9888a8803302c37786ab0de2195c0d78deb198a09fc25484a3006a10041d785550a9e311448089428803011445783b71a1610044c888b7832a06f2457c1af0afe15ec6228583120210040de819504d220c45d74401916e22ba0dec15d042606f20aac401144a055446d48f3880e21ca475c8eb11e5333e13180a70af517de0ae85f6998b019403182a09987073c0d78977006a143c6f582f100ca00640d28c1b84d22a2660c85488bef306c60b831b1511073e01a85f70e0a073a659c4f90a5a0692402c807080620120e7c5f70a1e15fc0e78caf8c220b346f580670bea26341db8455085e328607d85cc98db1bdc34487f50ffa341c3fd422f845e3282523ca470b99073e2fb89770a1e073c2a44977806a288a417c80b10461004409482b8ffa145c3ff4475900611d450f882f0a2e20aa23ac5af13e220bc41585d510462c54245858d08ea25da0e7c5f7039e00d402a8c1980ca019c29c41cf894617dc287857f0b6e148427c85150a7614ac29687df039d2fbe5f788f687f7208c22d881a839f069400c803505e211542e681cf08aa11fc2188caf183231b44dc880b07f6208a657c81d195b11743fd481d904a115c40e4c6d983227c44004c19904a203441683a31831266e4cd8c6c8bef12a42fb4c01980213d2653c4ff0d593286118801a842b045c10a4c378416060a523cd5f04fd1c5e46788d911c2238c21f84ff08b117562ea858d113d11d638b86c11a26110423a835d0e0125ce48788e3176625ca2fbc2790a1e15fc52385f70c220b3422a861506ad2cee51482730c4517de2fb845504f2143c2bf827313c911de22083a308ed17de52380350bee09e4287857f05e2006461b8c8d03ba2cec0d68a29040a09fa646c21b030603242e64b3b84f207744958b3a9917117446b48e588ba239261bc03505e20064026827908a622fc10d81830832322a381ccd519a2315c65e8ccd157233645eb81f7095e046c38148bf83ba152428e81ac916f22fc22b88b6943f39044f886f90d82287c2208c3708e931c627f88a495e30eb42a448c58b5e31c446288bd11822bc422084ff1ac531c64f88c6f90da145c4354a1f943e225a61bc5af0b0a0e7c1d184ff10f12f464518517113d25ce27f83a312e52cd61d1887c8d2b13fc34a4a47806a17dc13c850f0afe16dc247852109ea28a430881a308aa105c523499b831e062454a45f784f2143c59a8c370a1e15fc10385f7035a01ac1ca801909ba09fc4cd4b3584f2143c2bf85b7132e21fe26d84d910fd27461d6806301d60fa4081487f8b6e14342bf8279029621fa1efc4551a16006c05a83de90ff149c60084f10346068413c857f0a1a16dc29d853d0306173422989d1191a078c2548c0316aa145459a8c7d13e221645e8887e96df31c46378b6e991f28f46394c039806226a646c453039a322e5aa8c8984e6321251aca351215321662b8c251903062c55c49d18b6e15fc286827913a2173263ec88705c221ea639c8e305c223f242cc46310e9213e42c884e98e3238c47e8401121531be202840311b1312638988870d4631225fbccbd193a0a9c5fb48e588c623923bfc45d08c61dfa5e6c3f51799) (ReplayFast.packedGroup 6 0x13406ac9ab0dbe0152026c04b0afe143c13b84550b9a09fc2b784ab05d218bc26885b7054a0acc2f78df902e606bc02681dd064e0b1449585391c4218c46e8830b03d203542f940ad809615fc2878277001611542e681d9015a03f436f82ce81fb012c2bf850f04ee11542e6862b08d23a0402085b70ae20a9407682b31b9217bc3188e271bf204fc07e80f71b2209bc6e8823b051a17ac09a863d0c72383c361817d06ee275a167c033135601520ecc04b0afe143c13b800b08aa173431180ad03b2041c20b8d910c8618a41f3864c83b315c422a80f701fb12a41f040ad8afe143c13b84550b9a16e42db83a104fd026622d8c608017012c13b850f01da15fc0ec84d10016170c21a844f08a6040407e809905be00d430882f11a7a006424882cf015a013411081dd064e0aec290827d0a2a14ac488828f16aa08cc2bd858308521744351854288531bf462485d6815b143c4bb86591bd613e42af4099886a143c26884ab0922124c247832701320afc2b1840f015a3212193c22103a707746e582ba81330d5c21a81ab01322d5415984290a9202241d6806d0306103c19381d30efe057440e4429856609f461b840f042e15743c842178a2a1b8423a41d3983a2a4c0c68c0e81330a9415d853d0ac609bc11d8099015b2dbc5f781d311ed026620c8099015a085c481866507f617d40ae81da87f7240c1848e410de21acc2c281f1073e2e44587852f158a10a20edc81b10260fec0ed45f582ba208a2f4c82b0ff2116c4dc43099042286a10bcabf0316317a056caa50316310204ccc13181e2f7c5bb8bc9015a30a2005c50f04ee0a94076857f0b9a15bc31184ab0c2209fc15985ef0c5637e410b8107083e3644088862901320c2423481350c7636bc00580d882e716dc0b989828613256c18442178c2209fc69e8d9a83b3012c13b82a50a1e15fc0198e8103b2114c51484a90c5616dc311804109a2085c07b841f022209bc1f4801502d606bc11085ef0576079c6fc85eb051a35ca0ecc4a9009609dc287857f03b204042e6841906132d5432141d989a2012c13b857f0612085c2e1844f03b208844d582bb094a27bc13745d18de2168445345439112224c337887c858b01b410683ad15fd0766019850f02d6124c0ec42179d0200cc13b82a50a1e15fc2e685b70b7218d431180410c2e00bc2a1816b035e08841d085ef04fe17440f38dc9058a18c40838df91b36085c04785e90cb5150e13b81070a73006400a85b901d6366c03585f504fd0c26268804b04ee143c2bf85710aea173422781d9009a26ac74085390a1e13442ba81d904420aec13e84191b920c245b785430f2115765b784190a871b3419345398aea143c27a82690a560b6616c83508613106411084d1061223dc23a8aff094e322c19344758a760c9c2318c2711fd0c263bf85d883b33a04019816b00aa288c00c80870a92157427c8c1883a30f842b585790776342c0a281bd84c6074412f404b8612012c22a81bd0a1e15fc23a83e103b215d4255447581fe2cea0ecc0330afe0c240258455037a0f842b881d9144611fa1eecd0b16710c262bf81bd0096143c184841708aa0f742b885cc884f0edc59c43998a7a291c2e68a310be90c260258455037a03fc20b83e2842b23e4203871483b71af4405404b8096114c0cdc41508f9013e63e860880972d543768399009e06f4268819b0095071e1068538833700cc0b581451d020564511805500ce021c6628c1906a60c242078c03038e23140cd8cb718f20634567419b8ba60e2c5fd8ca319ba321c62f821519c1012e0de84d1009e1bb40cd83990a1e15fc2558493107a15d422785b9084e3114217804b067e18641a980df00da089c15081db081e11d422e8821117622f42a188b888eb09cc5fb41db88ea03ec46281db143e17da41ec575107a0d4c1c68702907b113c2dc8ca108651bb602781bd09a2143c24784ab16aa00cc02a80650bf633140438a2302b2103c38181c7187e0c9a0e3c40f038e1bb438bccad08ba220451e8507088a2c92381c40f1805190664985d31921175663786fc8337066c0198641009e13442878a2300aa157e0438a88833719040cd8b870abd066e0de84d1009e0e64320870303362e1c28781bd09a2013c32084ab09261754381419b841e021c29e822716aa01b4184840f0e2e235c22e819a8e2f390450f86fb11ca19ec529884319dd17562ea854901120eb403681830e2709cc1ef45d58a2a2d544818713162a1c0468986ed0ba91c4e50f86e1081e23944218bfd054e32a2381c641009e1ac65b788eb120619964188a19114d19061cc804f037a143c24784ab0066157421046158df619ec15482131005157602a806706a11086247850f0a4213e40a38cb28733013c0de850f13d50c9e5668cb5031a31da0e9cbed0a0228ea0e3cc0519ca0a9c65a419b970e3182056c0930841013e0de84d10a1e15fc0d78279064e013c2298a290b6e15bc2dc84ab06ae07340e98a470ba209fc02085490bde194c14e894903ce035c274823b0c6218dc09f8a130c82066a027cb550aba124c193804f0c2a157425283270aba123c1ab84930aee15d4027804d04f21344287857f038e077410d85470a7a32342b1810101fa103c1858399003601bc056827302521c0a0e3c04d04f2071c0d68207117d15765aa850f037a))))) (q (q (q (ReplayFast.packedGroup 6 0x73c1fd82ed06860d3c1db848f0016143c2c784f50a7a14ec29685c3085d163e0ca815d09ee1bc432b850717a5157628386c886870d0c08643fb85be01342af8099039e13dc37886f30b5e0fec19f84011166147628386e687f71a4c434886308822c720e7c48f0a1e073c17ac4ab059f109c144c0fd123e0b620e7c2df18da13da086c50f021a0b120aac5b70c25035645185010e021b54275889e8133073c06a809917662c541448155188a0ebc02788868513111422088f083b3143c0ec41cf8132013454d40998906123c026800b0a1e02645da82050baa14ec20782730ab9026624184d1091e013428782cf0132004410285d88133143c04c8a74836306c463f8b27036e30720d8c1cf036206ec59141cf963206cc609419385021fa20b5c5e90ff5035e4e0832a81ab013406a828902aa163c1fd88711006311420783bd01ae14ec2d48bb51805035e26882890a1e152406b804d0b4e0fec06a88711006073c0b5858f02aa1bdc3248c45081e15d428e8159176a185415382f50325147628784ab14ea18a400881aa87f7163c06a84d10512002c28e8a1f081e32b41fd8213164e0d9465843fb94360fec5c8451d809a147428a8c3f13e114762c780d502aa157c21882890a1e15240268609198a14745214609881e09cc32f458f81aa0a241ccc50f146217d20b5c6fb0cf639aa06ac0d50032004c16d816b059d0356268855f009a143c2bf80d50a420e6430e82ce81ab123c144850f0b1e03543048bb50baa14ec3814609809a1344247850f14ea00442ecc5d9186e1c4a06ac58f091e0a24005850f01aa05642ea85150e2e27c22eac5d9028e13d206ac0d5091e143c2558a75002200e42ec853b0a5a040c2e1c0df0b85163e144850f14610fee27b86f90b0a16bc1cf8501112e163c43c42898baa0134241810b0bea134414483fb0bee083c00585a70df619ec15486091006103c6018629976a05745ef88a48c13287c2e9840f167a34041af8cfe81c3038460645f783f606a22eac483009a1344144887107f6231420785d50ba6301c4e58d008beb0b6c1a9410b80da042a0aacb8702a917ce73f84f48bd707ec10084f48907123c2878483059e0b6c29e8a7509ea179e00885d183f606922afc45508a62d54229855f08aa113c21a815589a205522afc455089e01342af82d90ba117662a484f5075a01940d245d784e232f20b9c0631789055635881730bae287c2e981548baf2c544438c7d0d5a22422e8c20501aa0b3a2e1c08d00dd16a60ae8bd88abf120c08643fb811616a2144cc1905110d0e73f80fc83b7141c50d41c78a7a1482086c48f0a1e12ac29e852109ea0b340fd83510217019c113404d8016143c2bf8277009a114c5148109021a042c70e8dda809b09dc152800b0a1e15fc02684550b9a16dc0e381af044202b46d581df02ce09fc0d68961067e079432985ef0686179c1c48e0b0ce217ca0e3c50f08aa042a020cd970e6206cc020410b8afe09dc2e6856f07f6076c255404d84ee002c287857f009a071c2e685b70b72076c1108dab03be09fc5208a45021514e60a381aa83b709dc084810d0a721b8a0aac15503b50b6621080d5040b143c2958a310a41071e22785c3009a09dc005850f0afe071c11081671356077c15d8205035a123c137825104920a3c2bd82d90a5614ec046891085b32bfc290838d05b1071e5aa81c68abb2cc466a8369198d150e032806d15e1120e48f84758a1e123c29e84f48853049c07541c7809a0e741f4804d073a113c21a8277001603b408180eb024e0ae415d891f01fa09bc11d8761038e20c43c8879b0efa2f3c3c341c78832247c15280fd0a7a071c0b9439d802a0e72026c2770016143c2bf804d0b9a15bc25583fb8212043429c809d1c3a00e413f8309859a006a162c2cd042f28c41a841db904228ea0aac9f108b62c3c51d4107820e21dc2028880820f100c47940d386ae124404cc2cd0955013622784350a1e002c13b80ad09a2034c15c827d020e0b3c0268b6f042e076c417809902aa23a2026c04d02e70b141fd8172859f0b3c29040d396aa034a10bc821147622620edc403172228ea069c50f001609dc056844f020e10d406981db059e01320edc50f04ee02b42278107086a1484026c9031062286447e804d1215034e13b844f09a2034c20c81db0a2a14f415d827d049a085c16f89fd0851076e069850f001609dc056844f020e10d426880ed0a420b1420c830903b605745e88c3a861308ec1fd827d06120aea1fdc5d908b62eb2184c2a5043a0acc2a381a9165e071e1fd864081a7143c0058277015a113c08384d101a60b3c29e82bb038e08346fd42cf8a1e123c65981d98022006453a40d38a1e002c13b80ad089e041c21a8521058a10d4227817303b2286c0698b91151e040a162c309113107660b98e4114361bc45c88ba9161d05ce04c8890820f143c1d082db091e03f453a8351002201b40d240fd891e143c27a84f90a56035616d8350815b08840f1404d921e238c34a8904809709bc4d5400b809609dc287857f001611542e685b70ade16e405684ab006a0e8413f804d01aa18bc2db845504ee0acc2f7817303ba0c9c10285391c42041c6e883db0bd614ec241404d809615fc2878277001611542e685b90b6e02b41d0804b0afe143c13b84550b9a09fc2b784ab006a) (q (ReplayFast.packedGroup 6 0x112c21745738416061a2afc93d085915362af854d1339157e4d885a28abb17e44e7451d8aea10ba241cbf10e7910fe518852b09e5109e29584f488430a3c15e441d93861682200c2751bb50fee2248a1887d335740c243dd898e1f7a0aac021012603bc03d80d902aa010a030ca03061e018400c825503090f46049811101b10ee6236811714290dbe24784f486d714a427a4355889a27d21a6c27d0bc10d0e22086da868302c411b430388aa351a167c44707a10ab62bb856904c50aa654a84af15650a2e289828993b212aa142c4cd186d073e28481ce845b16d4309422b89fa260210dc0750681038622780e0843316bc1dc41958b5e065210bc44d0c3d085619b892284270c840128042840b112c23f40bb807234f405d41e1888a2ec20edc03905e105ae14a829300dd05860f181e1043206b20aacdaf0bfd043613b830281fb0ecc1e740d5888a2322027c215109d002e268800a809b110450b400b809e09e4026850f0afe09cc00586231451002e027800b04f203f4086816701aa05a422a83dc81fb013c13c80d500161154174850f0afe12a40f081e30b9a24ac0aa85b906ae032206ac4d1009a09cc02782790a1e15fc4f2804d04e6013c13c81af0016143c076844f08a603f40b380d502d6070c4948161083214f45aa81da82c30d5c1aa801707d2081206ac44f08a603f4287848f1802058406a887f069a247c00b89d10a9103f613c850f021a34f46338205131a03f2102c06b188d076e6418cd118ae2cc455c8cd903de04fc274828a838331340c58aae81fb035407e81bf892607620b5c1df035a0194036820715e10586227850f1802035448f8216821b143c0f081e30956086c249848f035903f60f081e3043606b206ac87f0a41026629685eb0a91013e04c804f07e6157c23e40998ec2153c027c4d1009e229c40180fd009a013c0868831032a229c06a8a9b02d6157c04c82df0409035645088930b0e2f7204cc3b7086603e41f0404f809a043454d804f0132200420088910876035204cc04d0132043454d804f078611a40768161080206fc27b86fb0cf61bc433086570b0a141c1098b691cd60a140ae89bf046a07041168075004e2c820dfc50718ba286a0b0c4010ffe1fe43fe84ff0839013e0b0804e808317bc020860e82d715fc2878099009a2cea0b0c10d013201342c285a50de21b5c32b846901da058416781db0a0e084c0ae81c1037e11141b284eb110505862c285af0ffe1fdc27f8962821b05ac02681610132157c086822b05be0a243ce422b876e143c2bf85b7045628a2144c04d02c2081639f85070b4e1bdc34488a110fa161c0ae843f051211620b5c161009a120c0b58c7301fa200a0b5c205091e143c1548bb5084218640b588c71066238c486821305fe3292154c4ab0fbe05ac463883311c62434109815d05fe305a0b5c16b01fb2224283844501f905ae40a882d101a11146ab86f10d4635020b0c16b0132143c2bf85b71452157c026810d076e058416f822b87c203e44fb416182d601342af8099021a143c0b0822b10022c04247850f1cfe13d4210861910de227c43d821305fe12a429e8ca48457123c25582e910020c2c44f822b10f50a261b58d0282c305ac026855f01320434287848f02c212ac0c88b010be5058602680990a1e05ac2af810d091e0bb40b084211cfe0d3c27a852d08fe0eac03780df13ed05860b582e9009a0264287800b0abe03b40b0828902ba09cc23f854704263052144c30b10d6218c115c15d0455058618587330b0a169437d867b0dee1a2423487fd0fea08ac0b08289050a0bfc194818f05520b0415642a984e62cb2144c5850b4a1bec33d86f70d121b841548515041e063c2a4839b065508ae17f827318410436287848f051212ac0868521032314ec23f416b891e143c0c884ab01320564234804d01da05ac63e84e304561fdc17087f482d7013c271846901da05ac115c2cf03b606fe2de8e410df619ec37886610cae08d411582131cd62da40e081bf022a0a0c1a1419185be0264026800b09062ed40c8804f8e7a16bc4438507088a05743738663009d0646271846901da13dc37886fb0cae19ec0b582cf03b616f41098e6b16d205740c88b13037e0454141813f068701d40cf864b02650b3e0ed844510c905ae27b86f10d461fdc2228d3e813313440b58099114e20c40ca8a190882226a0cac5b1114903f60ae845881330264287848f01fa0b3c25540fd82d6026416f80fd114e065444d855d0b4e1bc4349850708822cd41b7419590662094416880d0b4e1bdc3448d0681fb01340b582df01fa24040ca83b9068615cc41943438b4e1bcc28e8342877316cc44943438dee1a24412882d1a0e203217ac2e907720f820b5c4d102d5073e29384f482d705ac3b040d58b5e228c448834501a905ae17a81cf0132157c213816a85eb073c2d7809905be0bd4400834311320fec2aec33f08010d0e2d788a3113222441a283fa85eb02640e782f5080205ae0b5855d1042225c445841d11290bd602681cf0a1e29e44c241cf891e02642af850f05ea073c026886f0b1e1484210853d0a7622641a188008b1f0b7c19f8801113216bc1fdc87b0746141c2208696868721ec1d18bbc839f073c287848f09560264167c55f059d073e2af8099039e0fec1a1858f04d10d0e026855f0132) (ReplayFast.packedGroup 6 0x18239eca3715a11cce0f581f915ba2bbc045839109cd1c660fe8929030e1b5c56b47178a7a2b7238ac5230e27174c57644d7854e1b0c31c8e3b09ae08ec129870f15a22b4c6e98695011e1bf212cc113022a2b4412c8ae08e1b2b9c2d48ae48e0b0fac068470386fa34ba380c33515d11bf607680e28ddb07c46f146e383d207bc56e894d15b51b861bc837f15ca2b9c57784bf0b511b5e0c58adf04a62b62346cadf04a62b42212c53d15dd03460688ad0810b0214346869907120c6c21283a488bf094c56f44258636109422f8aec844f07ec11381c30dae2b6456b818b149d1b7e1268ade8daf24ac26a827315bd1b360c68a4e8d7b048c576442583da02141bd84250d421af457646c992562b6a35ec6ff15a91ade08780ce896f12f425b46658b621992358c71f0e46100c3954119823225720c9c7f30326200a356c705114d1a5e24384b48d2b01ec09846718e6e02c438c466f889e21b2332c5b3111d0bde1b481d986b62b9a0a8c01902a2076417b4285872e0a142668019061d198e2a3847e84cb08ec509407f80fe099232fc397061d0f36140883487630ec41fc83cc834f24bc0d3465b88a619022d6c451081216b232bc945169903ce5818bb701e62d8a329c0f31609054e4dd81528c9b03c4099464b8032005c119464988aa09dc11646438b6213fc22486da8c8316d42e646318a260bb4515462f810e014a2b1c92b0ac613d2315c58b1bee2a8a2adc55b046918a67258a588c4301fc109461d89fa24ca30bc4030f1518263bf86cd0f21052e2c08279029517fe2c0854d84be098c0948ccf0195107e548831d185d10760b1854c881716042dc844d0b990fb62c484571a850246048811316410bf6225845301c9073e1da893e827312540e7411985fa046409c40a1813a0284217436588aa0f8217ec0f502710bd607a80ef15e9095e1c7830c848b05ac2f04215842a03cc0778b0a842b2bec07a8bbe82a7054c572414d829a2b620d3caeb16be03c45b8415396da03c45ad414d969e03c45b24139960e03bc57b411981e62eea084c0230085036e0c3818304aa3572013c4510c3a009a04ac277021101160a981a4804f01d40d38045021a036c01383c308d20a9409a81390e5618f431d86211bea02cc02480950976102408c871c826b11442ff411987fe16242d08d531591036e228847f034e011408680db08a211f420487b681b7011408681a708a211a42c080db131e12ec1f9840b07a60464320862b0232007c03a82a5026a18ec31c8df5009206bc4c7861700ea0bf412286c3029a0fac10a8b9c829b08545a24119931e0c4472f839b05be2d1c5d0872b07da107206dc3111cbe01d4022810d034e0a9422884690b020bd408881350c7618e46fa86b701b629a400f80490a0e11f44fb8ba107e6102c6948b9f07060d9206dc2a500ea069c234858105ea044409a863b1b5e04644fb8a6f1a5229ac21180da823305341528075034e11a42c0845105ea044409a86390d6e18ec6fa8daf0622185c022810d003e0c74024847d13ee102c694811904ae141c0888b4b16920e1c1b2414d834e160417a82a500ea069c2348111026a18ec6fa86390c2e011408684510b0211f44fb83f3081634a40a68a6f173a2e9400f838100921b0c0d78214829b0a9403a8111026a18e430b83870d86079420f8a6703ea07e40f88a6314e229940a6883e883f34a41528075022204d431c86b70c7637d400f8049035e141c10a8b9b06cb108c1b287dd1436119a10ac1eb03ea07c410a862916f628345c442f58622397c30b8075054a11a452f8b5b003e2d8408b8387026a18ec31c8df50d8601240d7864304ae2d5c0fa81f1169e28345a841a7897618bc2f9860906220bd472f81a701da03c420f80f508a216041e9863116b62d8412b864387d62cfa12bc1290e1a032c127825904ae096c0078017199e128c1794641822e044c5a5463181da03c420f80f5048b263c1888e5f0c62049c073842d059a091411f864107d62e3c0c78b728c832e540c78b788c63049c073842d059a091411f8b43031e2d02317c5f30c120c4417a8e5f01e203d45348a5f131e18ae52e83eb14dd12ee228847c85eb114430e4245856209120d3c5f3034e08562a382bc834f03b4078841f0be611442c0862908a211f42c084690be6182420583d307b6069c07680f1083e03d4152898f0622397c1ed83d3081611a42c082f5097608545ce8b9907d62d1225dc26f09c2092c12a84bb0af5085610a86410c560e1c537818d170918ae0f5811500ea18ba17ac98f0622397c22884690b020bd417684a30a7609bc117857b04aa18ac08a821505fa18c4320cb4307d62e52318c075122618be3618639026d18ae5c68a67031a2dfa10aca69171e06345c041a781da03c420f80f500ea01145b0821512622d7408b82a5026e18e449281eb03ea07c45a98b4f16a2069c0dc4629856a091220fca11083d187e1968e5e8c131144304861d87b611f230ac2c907020c12307c01f0085182607a84510b02185c30489ff0812185469a860e8c2b18244ff84090a22183e02387348c1311441e9847c8bff102c23e45f9871a26122f9c45108fd17be07185e9801e005c17945d98226255406345d5829a080c0c045a987260b4c18745a58ac624a4255436f8a160dba292c38b0a49041628881048b1f))) (q (q (ReplayFast.packedGroup 6 0xc6c401810b06ee05dc56c81b515ae2b7c1598ad515c2002408a85d515b6042430086ec82ef293c18d837703ee2b7c1598ad515c22bb437f85d302ee1a7a0dac9cd1251057e0af8ada80bb1cfc29e8aef00ba2b642578ae5095a06d430c8ae706b635bc57141b5866a0cc457184ad0b520bdc574419f86622b8c52781f30e15017639f84ad12562b6c030853d15de07f4037805d15ca293c0afc17115d901760fe811d00b904fe6ae8182825b1a34382411d8d1e1e2a08dc8030412082c5708aef023e1b8200ecadf003a2b740fe806104a600245688ae9053e2af200ec1f104b201ec11d8061031e2b7c56b84d7028a046c00e811d008500761bb8051003a0094571830907ba2b9c1c08ae482370a9c08d411d86221fcc576411b80a201842fe86030cda18fc387810f8d2a1bf456940dd940a022c57480cf95be002611d8253049a09541258ad100122b82063c6cd15b1029e24784aa814b014436b40a3822e249202dc2071389014602d8ae500a21cf2047c38715d901761c78ae880b70144568805d00b62b6456f824115c2293c11d8061011e1b3456e82b30535023e0ff87f680b7131c00b830f071e2ba4401805115a20ddc576812100b61b0c2fe801707ce0c2c575832f15c6084c527405d80ba2bb40288ad106ee04841c78ae91006023c02d8dd280bb005c18380a71a66180c527805d15b2028c56e833515d2020410983dd15c5028e00a8061014607f4052405d949e029c6998603031a031c56e805d0145031e19a8331021e2ba2053c05115a2029c0898ad4814f0144568808f018d028e0288ad100b6005c05381fd03fe07ec56c8ae115b6047c0518de310060c0457440a780a22b4402d808f00c201bc0388ad50226374a052c28515de13340c140a39c1e1ed428f405180a2028c577820b15b208043668adc8147033c05380a500b624e449b811b15ba028c06e811d09722b9208ec3891cfa200c39f40dd80a2046c56e81fd15b2037457284af0eb90376028806d002e0c3a051c0a315a6014408d8add03f62b6c0fe8ad9027e033c036805b011e005c6f78daf033e037427184e908360d64573411b8d9a2b6456f825303f1033e05180cf15a501460fa8ad900a22b84527818d15be171456e40cf823a2bb2028c0a315a6023c067811b1b8601441ca81b515d9014606780a7014a24e449b84b7019e04b40518ad303ea2b6400b815f0236370c0478aed00a206d633b8ae680a32b4c1a984e309e2014456d415f95da0e1c32f8ae48237005c05280a7019e028c569811b00b604b428c8aed127224dc1be838715ca06d438081c8825b0184038880300de0e4457440cf81462b4c08d81f515b2016c047801500c22bbc0678071100601bc574838f071a2b945768ae7095e174c211812d0dba1a44292895309c606b456d412d90062ba4576838d15ce108c02e8dc30d720364233812d15a9033e57780cf01462b4c02d811b03ea2b640af8e3b0d76191c00b8aed046212bc57285a9061618b45738331122e2ba2118c5d303ea2b6402d801500c2149427181ad15b6090c28f415f87120e1438640cf80c2057c2cd80ce82bf2bbc0518ad3023609f40fa8ad9014e02940078015127224dc2bd8495091a06b456d813f046206640d7816f15ae057c57685df0ba62272118c05b011e19446f78dc31cfa03741c4838508362b9469c8ae683eb117c0fa41f980c2033a0fac0150301016e02d81e5002a060402d81f515de07e43c841f580b6079400a883e80b72b640f48add00c2079402d81f515c201bc0f78adb03ee2bbc00b8015127224dc0d68d45043e0a6c26e8231049e14cc57680a70cbe1e1c568405b95b2176c57481ef15b607a456e81f515c207dc577805b03ca023c00a8061127224dc57686b705460a840d6823b04622b5415282b309de11bc667825b0bb22b4235bc1f715de07bc56d81e5002a14d40d645db83ee2bbc03083910dc5093e2ed84ef0af5048e09186b7049e2b82385c37d10062002347c0190b520c2c3478ae68d93045c381468f86622462316c3350a810a161bf838915d20a7c5724009823e200c31686850bfa180433f895f018e00243708aef050a2b941bd86e50dda12b43644685900624e449b821315c60a1c021831106361a3c572462d823e200c00280010046031c56b862d1bb224a434284ad0dca2b942668aef0dc30dfc0fc8de28d7b1af457046d780c2032a132c07b008505c60b881f3822e2b520b8c1f3071205c44018e3b0c8e01841f58ad10e322b6413280ce82e3018449c83eb15a2032c0678231014e1b5c385817115ad043e1098ae280c31fa457480610ff21b82030ca4f021e2bbc0308ad9031a1c5a087c7e915d2200c3fc8ae500c22b64087806b03ee378c300821315c6130e16584c2884b109456e480381062b52400cdcd04251fe63f48ae900c22b640878a3715a204a45708aed15aa07d40418a4f06361c0a3f9c3870fe62b923f4c7e9149d1fde0c68adc8fe70e2c1c18aef15ce0b4c4ef47e980c22b640c6823c8103020456a47918dbe2b823c5c4c7030508f62a38adc80c301a4527823d0bf6061c56b86d700c22b4211eca4f021e12b426084c715de2b941c4806115a204a45708aed15aa07e42e9807b04791e1e1f58ae48eff11441f0477d8666197239fc54715d101860358939126e2b7c51b8ae5098e) (ReplayFast.packedGroup 6 0x15a421684ed0bb906de247824a833314342e640498a66165a014c029036e04f40248e5b03310f362288414876b152c2aa8d5a872f140c1ac42bf84ee0afa1c9c581070b1144320437f85f201521bdc68308010de6225810e86ef11342f2414b8a26052a1b5c4ff1c990d662d98be0864f0fe42ae8447064d0cd61ed8c66865b0a0433c432787f234fa187c18f153d081e27984f9040e0112079c0f30cad0c2e2748c9a81e703cc07a80ef15e50c164a4827e86031774151407980f2020c58842f79a160f82169c3ab0a910b3e12a857a8347143424b81a309e904ae09587be8587121c24d42b7880a100c40342b1889211143e342a78e8a0fe43a6407380f601cc58642a1890e25ea14fc5290bb90a6e1e6887c850b09a41b7839506a1030600b80130181098e2bb813e84bf1dd427e877884b7172c2e4851d095504be097878c8283050421941cf876a0fbc0e741fb822207ea0cfc58d033d055608881548247009409141cf8876073a12cc44b0abd094e284843e808336ac020424f80e6183a082c2210209093607783d0849714241b542458b9e27f2121c59f13f902b628880ac84831134265423d811219120e8c45103a108ee28883268463114c238416184ea0582113c509196508962878a7484270a4c5e140998a120262056c2750159082e0be8be68407235422e88d084030cb425341fb80ea19320fcc035059a0bca0fbc2b10b9907d64d68cca83e708240c341f1859636d2097c12f0ec907be3458d0683d714440a541e9801613820ecc57f134d075e2f1853f057507562c0864e8393121c258405f84ea017a0dac0b1059d067e245851709650606055843082ff075c122417d87fe0fe43b34177979a2f1c3b940bf80720f6c69e80be827f09841318209027d029e28580a682e3058c37585bf0d9619a42ad849c82bf0ff44e7414f822604ca0a4c4c10ae5050621680e8827314a4503412d8bda1782091c32307723814132412180621bd208fc4f9023b0e544c640cf82c6033c11c411b82360474540818b17d104760c7818914fd046e5f28a7d031a2f8a08ac5110b8d043e2db8d4c81bb14b40a440d18aa6346a067c957093d031e00b80130171029630b8776811f023c3c783f50ef5023e1fe83f90ee5021661b84f480c313ac24586d080bf088415b405d8aee15a412f40518e821d8c1408750801309dc15d400781060752002c03506110006000800515b207a40fb8424800b000402f8a4f00c2001457081eb0e662b7457480cf018d00060008007001202340288ae7011e0172028c38315d9001e000808f15ca0024033806500c2022c1428ae915de0de457382d312a10006003800115b2001636f80a5001201940c384c70e7a2b92000c0a515a200240388067149e063456e808b15d22b5408986c31bc617f46f0821300a22b8c00280011ba605ec37284c315c90146004807100ce293c109804315c60c9418d8aeb068e2b92003c0a515a200240388067149e2b8408f808515ba022c574805115b209040034051810a2b740288ae1018f293c7238ad70046002406e80a515a2022c574811f00e2393c2ea814f15b6131437686010d0902160288a4f031e06340428ad7028a2b62042c00900ca293c0c6818115b10146570808515b208ec0528ad1023e002403886c31bc618e46ec80c7014a2b4408f8009149e01440308ae901162b5456e8681054e043a063c009073602340678a4e810b08ec0528ad115c2047c004807100ce293c0c68add01162ba4003c6c31bc6374c2fe8e0f0002001c109804302fa2b8c18d84ad0fbe2b92040c3110cb9017657283350cb9007625f8920801300240638009149e03440f2820b04122bbc570808115d20dfc00e8ae5010a0174256871480bb0174527401d803a020457480d100da0f742638ae30c32076200ec00901a207940408ae902362b9408a801c8237067c576401d95c6293c00480d104062b6c1048ae1031e2b5c0408ae90586046c00e8a008237293c0288061095a1b940658de102362b42040c0810cea2b9208aca4f031e2b5c0a288388103293c040805d80120454500805c822b293c068820315b60824570801d803a2b52040c0d104162bbc101820915c20794004817f022a2b9c08e8ae30586020208ec1390bf1045657782c9010312b41c48081149e0144030818f15ae20e45718317060a37840658de3023e2b42068c0d1022a2b92068c0d115d201840a0411595da014403083eb025903460048a4f01a22b941bd8115095a130457781ed031e2b5c56f80851b92148c3898ae0822b002452785fb00bb063c56b400995ba002411e8ae900ba2b640fe80d1898e047202ec23d15d22b74030812100ba0dfc577820100dd017656e805d022a2b6c0f7823d15d2200c0918de31c1e147c11d812100a2018403781ff01a22b82091c12115ba018435e81ff00dd048608a8adb03de2b7c11e8ae910062b74004805d06ee0e4c1cb8aed15ce2bbc0af812302422b420afc4e9129d04565278adf03162b5c11e8ae910062b740048061128e05c44fd839705662b8c5768aef15aa2b8419081f7022a1c0a004c5470011034612080d08013002403084e715b22b941128a4f0a7a2bbc574818b15ae057c0b8c1fb133100265728a4f001214f42a38aef15d22bb40b8822715b50026110805d0a7a2bbc527854715d2)) (q (ReplayFast.packedGroup 6 0x26bc18b82150002157c0788b58886f1c8c3958721086e1cb22afcb6b062e2db204bc449012d075e2878493095505360b581d681e703cc0c5814c884f109c1a841498baa05241b745598ab22a52231c78508c61e72274c4511a690c5618a84e88613029c18482688ab7156c54e832318c5156e192831f152d1566628831b18a90c3e187899f1526063460e430f98960c3c6074543952630e418d8c308a0327040c58321185513f63a6874b0e5e1abc3a7430b953e31941908c74805b0c2c0c6802c861731ec1858c9e89d713ac54e8319153113ae18e832518d1127654f8c6b063631d2189cc99192e0c5c5534203893a080c22b88d8826f01ec09b41f583ea0c4c4de8ab689d313a4663445f8896117a189c9a906262ac2274cab9062e3332269c18b18a912d62dc844f03b102de17680b706ed125e1dd84968917112421d87a48913112421d87b8890b0d342cc844b0bba06041ca835308be120e00b80e288c316f4275833f1889116e2c48a2e8887101c23b86bf1a1d0e5e2fa845f188a15ac06f428b872e0a2a1f1c4450b2d0f3e40881e110110f1e222859a878b15641e7439782d20bda173c2df090a12aa163c4ff08b5035e16f80d6854f33542a38c9c8513172c2e4828884e311043ec402d956a2aec2748aa0801b00343a5800d04e20ff43c683ff0eda2fd42c585a30de2198437983f3046e02bc30385ad0f060e5c3c9400d84e2167c00682a7005a003413883ff09b61d0a016c00d04e216243a484fd0b620fcc48d847108760b7c2af400d801a09c4016859f0906097e2c585a30de2198435a400d805a09c4006858b0b461bc433086f309b60fcc6b38501046e02bc30383ff06b21da2083c643012f0d64390400d805a09c42c585a30de2198437983f3104e003411b8359015e181c3c0402d812e09c401681070b16168c3788661045208dc00689870c86167c4f4871f09a60f144b28726801b162c2d186f10cc208dc31582290c860032083c58b0b461bc4363845107e608a44e480af07c60b7c11581070b5a190c0adc3ff0e39041e3218724805b167c04b858b04e2168c3788661005a041c35883410b621dcc2218ba709b6097a016c5b105ce10d4016409784e21184245858b0b461bc4330827901da08a45518237001a025c2bf85130cb61d543b183c7144d025e2d88775078e00b627f8ba6801b00b42d186f10b62122448d815b0dd2025c163800d10b5122e2c585a30de219842d8823709fe2e9c1e384410ee511862c585a30de219841f9845505ce160411b80af13fe15c417c42e78b16168c37886610d8e16c41f98237015e0f8c2a7855b05d60b9a138c75f0e8209c42c585a10de2190c38d42718b3e16a413884610a86136c268858b0b421bdc36986f10cc21ad43fe848b02f612d417f87f48a8715fc31182f888c3170c23040b5816e02d426744618b52136c2cf84d10a1e09c42308c251902315c50281870ae6150a230c5a909b61182116c4550459170e0ac862a8b7f09e4116c4db045916ee0c68c948b531d6c2c585a10de21b1c57e459b888223ba2cbc35911cd157e10b87468abb16d40f545178a0e1ffa068c54b01a105460a2815087db0ff41f6411f823e13d207dc0fb0b85018628b8060847709d411d40d18b760342003c117000d054600881508ab713f4115847105be10d41f142b7900a0adc203880e8aab0fe43aa443394320ed45c140c388660d4c03580c306a912e63328b8714310f5e03584b883b715ec14383d703b5154e0ca8a188a3b112421d87da821b112428e409588a6043404e809485cf0ff43c442598812085c1db825909360b9c1a942f588920bd22a2c4450a8912ce22484450fa90bd622284b2829b053417a86531771151622487d28a7f215c201884a8a67143c2bf8d468a63110422288488a3f112428f452d889211143eb4525888a1f0228fc4410f61147622087e08a1b111422487ae89db111c05886a8845b08b4005449b8866181a096c50709fe202206fc49b01be04b2273c5550795138e225814085470a8c15d44d782ba2ab2266c5b10ffd132e1b782690a6a0d420fec92b03f90a5e14b85311315130e2298d46827f110422288ec825315a42bb856f0aea15fc09f809b019601a409484c28993019432241fd830607f40ee44c78b0e20b2262c27b03a9021649580848987124c0c1805c8983060c61b897481b707f406d434d8b320a642f042ab869a0aaa1a1c503068512fe22585cc82df0064009816e8977003c02a44b986ee17bc1aa44b79b060252219c3b7089a050404e8432896710ec3e744618b3e105a064c5810b720edc2bd40418192010217ec06f05fa118222dc64306b21f3a21bc585086e116c6a144b1889611f21a5c42d12fe0d2c1a78a4c895b09d4087449f87e612ea24ec4630405121e24387c685370a6c43143038b020c0a21ec7b7087a21d224bc4970bc1126e21485e0892f0904214449581d602521f6c43707d912361fe86d8890f0fe43e644718b123932233c08700ad117e2c78bf9086110fe4d98b0900ad0fbe13b844f12fe0fbc320854507560e9c0b58978849714a42e085dd0ad615a42cc842f0e0e092a212c4c90bb90fd62cc85e105322f521f7c5650ac219bc5ea43d18a5217741e885c10ad6166412587070b1d0f86176898907c10f7602c896f0066029a1e8c44b0aea) (ReplayFast.packedGroup 6 0xf7a01fc4410b4e1be436086f70d121bc434984430746352c1958375022e00fc03282d080970114028859f009501962c585a30df21b043788661046e1d4c07a847680a3035c1fe806509a2281428780d7030e08cc2d186f10cc20144410848f014e13cc2a381490a0e1fb20a4c6b5100e13ac40f40d7834a1cbc0d2806502921d4c113804508820e8c2688a050a1e162c2d086f70d121bc43308aa3174e133412380d6829306940328187008a1344502818b0e6a134450280450b1616843788661046e2a8c27d86f70d12119c1d1844309fe052412388290f5205ec07a8218848f15fc2db80a705be0f642a3832b0372134a0c5c4d109f615fc403881f104205ec2db848f014e13cc2a3818a834b061c28381a48433151c58f418b893a15641ec81b880cb061c2688065031601461f98219048e152c2c3858b0a3e0142123c5a30de2198435a8ac90a3e155c726418b8ea6091c11384410746169c37b8689030e019412384591432062c266424780ca061c0d242338b0e162c42b41a58b4e354c0d24065830e0194283848c8293169c37b868909fe0e8c06b87f10b16271c057860707da206206bc0a70292035a032c5070fea169c37b86890a0e089c37c86c109a2061c27f83a308ee08cc3f787f10f3e161c1ee8065031626fc07a8b168467169c37b8689008a1bc43308507044e0e8c27f86ef0cd613440c3858b138e2a8c057818b105205ec123827d05760a2416f8d068317029c0a4806505be0cac0c589a0844f061c3fd42198432101c3a942198f4e1fb4224858b138e2e9c05785b30c0e205a0d2c15d0d6a147c22c406582e6123c0538253084e14ec1d6835506de019407180150349061e26d818708a2198a0c3c4d10b3e09bc0c3875307fe309455c818f1939061e022859f04de188c287857f0bb60f7c1f4859d030e15cc14985e28347123c129850b0a520b4c0b585c08153031c0614051974e215c203884480931bcc1ac86f10b62190c13886da808b012400680a7053a0b7c2cf804504d6052419381c0808b00340a4859f04d6012402280a705d6179414e81c0808b167c00682690092029c14e82df0b1201142d086f10d46145c2928d3f0501011602480510b3e003424784d10b3a0324006859f029209ac05382e9091e011431880510432068c00d80a906a9086629e83de80a3012400680a70432167c134829d05be123c2db857f0b1201445c58d3d0466138c1e084bd04d6148419382f51a5218445948cbb06da0e7a028c00d014e0ba41428049044e0a742cf826d00a232f2113c00d0b3e09a420b800d008a167c28585b704da07540a48193838a0f7a024c4db0092064c006859f044e097a024c00d0b3e0124134c0a7067609ac0a48c8480930034024800d0326142c12f859f07a209ac295425f801a01140538269001a0684085c52902160b342904193801a064c226824a8327011400680a705d2132c0d0810b8a5216a4290404589a20112027c7a30d6a1eba022c00d09b6167c2bf80450326042c26482b704be013a113c3d116a9042e0c9800d014e081c0df850b091e042c1628226832701140c9853789b6153a262c5290215064e006850b0b6e1312022c59f001a09ac02284db0a16064c295c40f0ac5064e0c9800d0afe132613d8378840f14f40854193801a123c02281bf014e042c295898d0abd0116006850b0a6a003405382e90a16123c2bf81930b6e15e42b6820706a201b4033806b008a03720c9c59f001a14dc053826b091e16dc2bf84c9032514de00680a70a1614a4085853584f6102a273c4e70db50c2628580a7091e2e2c69e85e90a6e14d40d2830883270a7400680a712de2cc465e8193008e04aa264c3d3186505860b084c9035910fe26d800a878316741e0405780ae306421f460f858e141c5c889f309fe20622f7c831143117b6285848f1716021423a85d7882a0c3a085c5210a16109c2a4810b1319158e55c8c250316063c62b8c9d0a7a158a213c53b1a521482073c0e901ce005403481a5084d145e20a820b0bad13d627f851688eb174423a41c18382307a04cc017002a157c27a8d23013206922f4c36f0a420694036898c8bcb0ffc14d44e38b6e138a052c0a51431138e285848f09c5029631480a4839f0bfc0e745df868a1e122edc57509560f4c74344eb82f613aa2ecc3910bc506264d18a9903122aa22eac7a303c21e822e9c3ed06ba342229fc53f1431142628489348a7f14fc72645938b26164442e43b58b620ed4442434f8a52123c1b785210ba60d3c032809909b60eb22e9c91d037e069214ac29501c5173e17f876e89c70f0425543d787ae17a42714427884e157a2e3c06b01cd17162e484cf095509a626582cd04d1170e524847e8b730ddc303833b082d14d600980110a6e14d40d2835109f116b607381270bc10b1e1cf85a10966111437886f3058d0f0614383c081bb037427a45a986a2166e2f1806b027514fe2c3858b0a7d055e2478157061115c6337806e864f04ac14083270d59149629685710a4913ce30c871109e50f5e4ea83d71415165e2dc89968b0313c40d542819112219414088368ae30a0428644bf8b7212fa2afc509044e13ca2adc6230af50c2e28784aa805b00b44b542158ab60c2a079c3db017501e607989ae805329ec55f8acb14b62a945498a8700f203c4014400182a6)))) (q (q (q (ReplayFast.packedGroup 6 0x15c107859f00ba105c6b7804e80af143c2bf82b3056a102c1d0890304fe173421a80570b0a17ba02bc4f5073d006e00480270036151c102404f999a2ae43a9831b054d00a600482210012119c013803f009e00a4023859f00ae106405e850f0956169415682d7034e090c2d086f10d4606543e889430ba9017615c85c90956169402e40298b3e013c01f830b0ad20024159856f0afe15d406d857704ce0b5c23380570832009c2fb854700521d4c280821480af167c004854700a31054240404f809e002401f8027008e06543e884f50149013e0288d3d171602ec004821d0306013c2e58662809f143c16f8467004e00fc2bf82b9097e0a440748665009e0262028cd3d171602ec16f8009056a119c013803f0afe143c25f821d01d219940c1804f0132011e29e8a0680131344004404581520dda004c59f00120144013803f008a09d402b851304ea078c11d801103ae014c11e8a888037006c0234095861604a41444045807e25f4022405785220aea023c0470b0a131a022c009004e090c022801b008f065424584f51c9901161cc82408037141c121819509123932004c01b007e167c00582910011006e013811f0a1e167c00d803f0832009c0df81ab008a0a5c0c1830e808b009c02b80bd0089006e2cf8047003500f622980950929006e28780d7004e12ac249801b04ea074a00dc02701ae12ac24981ab017a006c00780590139006e06b803f004e25f405e84ab0922124c02b803d0035035e2cf80d7008f09dc02340d78a1e2e2c01380d704ea05840ee40d792de02ec5c58027035602762cf84150089026603c872c809f161427b86f10d46183a022c1b10ce22e4c536818f16ed009e02780a7004e0bac2a784d1004e00fc2cf80a7009e0bac09c848f05d20bb404e850b09e6011406b82210a7a039c04c862f082e02e40d386090ea6269421b40d7814e123c285809d058a13e4495804f014e0bac013859f082e0c3a04ec59f014e013c17683b7089a011401385b901720274217404f809e062c013c0a7007e009c06b85b70a1615fc27482eb0986359c09c8105021711240ad41058a0e28ec3b140d7804e167c046c4db0415009e027803f004e142c2db857f098613a41ee848f08a2198c1298421057a0a3403783ab0119009e01f8139014e013c2288027084e11fa013c03f091e013c2db80a705da0ba411784d10486168437886930a1615fc22881b909d2032412a80d7002a157c19f802708fd035e01f848f009e029c17682e9045e032412a83b70b6e134412185a10de21a4c285857f08a206e4261814102ae0cfc2788549004f0e6c06b85bd05be046c013837281af090c2d086f10d260b7c1b880270235013e01f804f091e029c2db857f015a00d44d58401044a09241288286809f167c05384db09a217b2025c50b0afe123c25f8475058a157a01fc04f0b3e00fc025800d00a309dc116404f8096029c01f84550b3e0114116843f04f20142025c03f009e00342cf81bf01ae013c025857f007e003413b850f0b2e214c26881050a622e8c29f404f814e05742cf803f009e142c247810a82bb00fc2cf844f0b7e013e2cf803f020a013a08fc1bf0475042e08f81a1014e0114085843e8293167c21f4105807e167c023827704f20034053843f07a21312025c03f0b3e012c22a84db001619242ae800d014e014612584c4809700fc2cf81bf0096014400680d7820a10fc10981ac80a309e426881bf030a143c053848f008a10fc13583df096a17ac085404b837e012c2bf803f0b3e013c006850f04ee165c5c3805109fe062c332891480a306fc025857f007e167c027800d0a1e09dc2cb8b870cca2e9c5c3858b1722208428385a30806206437883b30d4617c417383ca809f029c022843f069e1312025c50f007e167c0238277001a029c247855f08ea10fc1e882c4808f143c2bf865b087d011628585b7060609dc053850b0afe10fc26d85970a52109c57f8308807f012c268803f16ea013c2868045109a16c41b54045809600fc02787af0a1a13445ba81bf008a029c26d814912de21043f5850702ba011c51d894110a225a40c38848809f136c027804b02f9013e022804f09a2012c0df8221030a167c028404f83461344025803f16ea16843788661009e11242d08b910de6035a0d1c4d1009600fc5ba85a10de2198402280a7029208dc26b8670807f0fe402584d1037e0614022859f0346012c01f850d09a2069426d852f01620b843d641a5834a1bc42d085510b0e13b43d941a58cc21a8c0da83cb17821e7a0a4c275044202b408281a10c8a08f40318509054500fe2c5803f0b461bc43518229139202c42de8149014e136c16f8d3f080a1eda0a4c58b045200fc2d186f10cc2272405884d1009606fc0c280450b3e1ad40a481a3844201420a4c4ff0f5100fe025814909a206fc0c280450346136c152859f007e0884207830e807f135c2c585a10de219841a087a1007e1e9a0d1c04b0317167c26d8b54807f135c01f4149888a05220c3c1b7034608842e8414989a2012c0df8185008a052426d8a1b030e16d42c585a10de219841a086a3037e143c2bf84d70baa09d41108105061e27b41bd8548830f162c2d086f10cc20d0439641498b3e10140a484db090d05262c58a5081af1b9c032c5b1110900fe170803e8097136c025405184de) (ReplayFast.packedGroup 6 0x54252805d1ada0d5c1a8806d00ce01e202ec4d904de017400a84a9021a046c26c84db0016134430c805f001a02b43d580bb014e0a6c095896d0626039c0c68a8301e229da05dc53d03860dba056c05d00be00342db84d9021a13442bf806706a2192c2ce865480bb043426c805d00ce0d4416d822304de017c35680a7989a16ec557405d802a1294287805d1ada0d5c1a8806d00f301ac061405d802a136c254810d0236134430c84d9080209ac02e81f5108e238c456832d11b5017626d8623021a136400587ab0952143c2bf853b071a0eb44ed836f12ea34ec35689ed19722abc65f8bf3125a048c65e4015821a136426d800b0a1e000c06980a7131a019c3228015015a09ac35681c0802b143c06980a7021a136426d800b131a019c322805d0006046c05d8011002a02e403c872a8237136426d800b0236005c074411b8b8e0d42086c5c102360b3408e8a4b0bc614ec26c840104d6003426d810d03ea21ea08dc11b06a504762fa811b872a178a086c4d109b61862085c3811bc502ee05d85e8820b05b426d80fb828e351429c87c301f614a429381e881f71f0c0b685e30015039e5968a55062e2caa06ec77105fe1e5a05ac56b0169036e628838718b1035e26e8e6d03bd035628785a502a2060a064c7950f0a073c3cc40c3923a037205dcd1f09de160432c40b7837a35c42fd826100d2032a04cc2e5013102d62ba85790a9902a617181ef0541026617f85911a7e1a9436980990bb902762828164813314540e440958b6e0662014c5671465009e013802901d5023e1698549074e05aa032c0830d9101862c68060809f120c526404b950a1772024c40514e5011e229834b0ae100fe22883b704b202a41eb80448047006c011403d936617ca011c0030eb5006e281841c801309e425a400389a2136c01e801b000600242cf80230b6a07ac5aa85b503d606fc13c850f03fa106464440238a1e000c0238023009e12aa011c50f00ca00fc001803d0b32011c2cf822d0092034c00d82970352153c2cf800904e60bb4174803d1ade0f0c00d8003007e16642da80ed0afe08bc20b8c25157233446418ccd0946008c09e82c90af6076c24b8b9717ae024c0cb404981c202dc26785c501920ba4117404780ca006c2cf8b550092167c01e850f007e166400180090afe165c02584ab008e096a024c5a70092167c5aa84ff0971012e0328009000600f401f859902f217d416f857f0a1e165c14b804b0532113c09d84310a7614f407d404b837e00f401f8297030616640bc830d1316145429e801b00ca012c1e3813f08b60352025c01b0b3e2d542d386f70d121bc403284f500960262032c03f016a00f601e80028037000c00d83f5007d012637886a30cca0f3c28386f30de20f8c36d401b8292000e001808f0a6d000e04e8065000600242cf84db011e012420b801a811f00fc0048003011e143c2bf859f070a025417482ed0b3205e41a68451052e01bc06183ab07a611ea04ec09d09b6153c04e849f000502762d386fb0cf61be43608065007e023c2cc800909b60274047800309f6019401f80090afe167c1c2809504e6121417482ed09f6034c05d83d3018716642da857f045e128c2bd40bb99a20d9c1ae8b31047a335205ac599053d01262d380490b3e04340978a1904e626d204ec4ff025e1e3423b88ab05561f2a047c76300ca136c047809d021628ea04ec4ff07fe21e2047c08f00ca31c40ca83fb0e5902561398094811f019426d808f1476090c2d086f70da6112412187bd0f76274c3db408f89fe1d7a023c98f04e6011a032c003014e0bac032808f0a9d019600180a705d6142c004859f011e09cc032408f8006023c22880b50b3e0024139850b0b6e02740ea40b583220dba04ec92b0325023e0048003014e39cc047820700ba28341ef405d891e142c02e408f8a1614d2032c4170ac5017627c811d06dd012e35184e6800700fc02e809d000602ec3e84003816a0274032800308e213fc26d8bec8007027400184710b6239441da4003813a017405a803f0b32002404785a70df619ec001848509fe23bc15587d48007027405a85a70dee1a2401f804b00ba06fc14b8183035a166428980d30b5a13fc06183610005030e27f88f500060d7426d8d03119502d622280b48177121417a40b587f2027405a85890b421bc435183b1143216c472840b5813a02ea02ec5550486168437b86d3013a136c02e80b50966151429689d305610176222805d017714bc27f8e50816b0174052c4ff1109027602585130012167c26d8273082a082c2b1409990e6220c17f89a30651023e27f87c514e622c2025c04b0b3e02643e88413011e13d405280bd0b6239444b840998b3e023428780090afe026417a827b097d026602584f5007e28ec50c80990b6212143cd4099886628642d985b1143a2e0a02ec39f143616c45ed8a730fc9012e004859f0096142c26d827316aa14aa025c4db0012029c5c5827b0095015e4d181891519013e2ba80b506c9011e2ba856f04c5002626d80088037126c3038217059a030a004c0090a9e002424f859f0416002601f801b008e002200dc01b007b167c0054029897600f2013c45304ee12da00dc4d100120884004803f008e00242878029004e15fc02b804f086a188c0fb801a809f13d42a9401b804e002401f80290036)) (q (ReplayFast.packedGroup 6 0x148c62d406f824a00640f2806f0722316c0f6807c81032a5403d801f16fa01dc0038c5318b20e0c08b8423049a370c27285190c7204c4108807c806301dc0188bcb0102049454a8021800e314c62c8383022e007c5be8019004201ec02185fd0c0619fc33e80a30c7e0794099806f07220e3c62d8c510592185422b851b0691020662c807197560fac038403198b2001c629801f16fa108c018407f804209947028a1480ef007c5be80ed01ea08f458d4075952a0c8c03d80259b9a009201cc07b152900c60aa8a94800f2fac0188c55010600e46278c59022e11bc03a813301da2a54190800680eb00e4627863d0c02188454a403197d601dc3be8030807301fc58d806500ee01d401c407f80ee0cec01a801900a637ac16689e305e2052c0fc407798b20cfc62b8c53003e2df454a802100ee04ac62a407780320e3403b83ad0672315c00f8b7d189e0f241f28c511a5a181c5f5846d0ee501de62b83e5010e3142032cc55152a019412786050d42316437f8bea80eb0cbc32e406598aa1564040808a80732fac018ca950062314403d80390c0618fc03280ed18b20fac16b8baa80cb0e3400c8065067a0eb2032c469023604ca01cc07b003e2df4010804312da0b34694842b047e0402018c01f16fa2f2c04980ef02222a54010807b007218f431d86011b5e010c06c803112d900e654a807b003e2df40108bcb022203bc1c68019026611a41d683110086180400f8b7d0c661892018c41b1a5100ae1af82f1006a2c6a00fc02b003e313c03a803918a20e3c03b83070072314400f80310056019416a8627018101de1d4806480eb03fc62a4025804a099200fc01f18a200e601880c2803f2a5400f861f18a9007e03a8b1b003e00c462b806508d201fc1be8c58806300e40188077033a313a03bc075163601dc08f407d8a8e310a03bc0390062197203ac0190056183201cc031005600e40798c4e807301945f58c59022e2a5403d80db006231442348317004a010c301860107d618fc5d5813701360334065807d069a31346f182830ee100c6032802b081202f2015c9e313c201940158b1b003200c41bf402b80ca25fc01c8bcb01f22fac54a802b189e019422989e300ee315c1ed833700e901de076861f18a20c7412786030c7e0ee462c403997d62a540158c4f0072019423481fb0c7a1804127831112fe02fc62b831d18a2349c26881f080eb184c177403b98b607b4621402b805601d45f5402b80ca00ec5d5802b01da11a454a836918aa2fac089814f058218f4300824f0622151c03b8c42807703dc62b806501da11a462c8a9517d6045c099863d0c0200ec12740f781da2fac54a812318b1021e1d4865c80cb0474076808701f60c4407b8b1b0a8e2a5462180650c1503de08e80f7010d04062a383de81ef00c4446885513c2278c0a1408798b2021c07b8bab013604046338c4e81ef03dc1f38c56800f1bfc08b80830d361a7400386010c7e093c0848137163608446048df11885040607b8c5718aa31645f58a95024603b407f40f798aa03dc08e40ff80320da43068b1a81ef04bc62780870032278c1b48b1b01fe03dc0808115082504be19d80fa823b021c05e4115822a22a2082c4a712d903ee07d808702ee315a07dc411010f03ec62a810518ae021c097876b01f63154082811d18ad04be1928a94810f041462b80fb18aa04bc6278217010e0d6c6968c52825f041462b8331010d04ae1be846b00fd04762398bea820b03ec62a83db189e00641b48b1b0c1a2fac07680f717962a5408880830c42180c31f813308de316207dc01901f6041408e84a7075a0e4462c8241025625b41018aab082d04ae62c8c5107ca315a08ec0fb020a314c627811d02530d8c58d411d81f60cf410b811d003200c4306855d1445041600c838d075a041419e8c56823b182462c410581f60fcc10b8d2d010f021c62840fb8032080462883db0187315c043c3e518b101de0d781b3037630f407d8c0880e3187c6284065835e06cc0dd8c3d020a302202dc35b18a900ee04d8335189e0c440944019803200ec62a8c5908de2faa00ccc5900322c6c54a8beb00ee00ec62a86ff0d361804127401998b20064629803b18aa31641ad8c4f17d6021c621803b18aa01dc02d80651879016e01a808707be07344fc4019807631541be807700e20e945f5803b18aa001c0438c4300ce07b40f38c5b187a13c41a9801900b5001e003869881170d7c629407780763154033831100ee315c18f8319189e3974628407780ee019c0458347189d022e01d8c5506422a5203bc559007700ec29d8c5a807731645f5811701122c6c1c5808b1886030c62b803b189e01dc300833d023a04a64b6865d023f0d8c629411d849e2a52061c03b189e022c62181ed152a022458d801f17d601c419182650bfa31641c581170d8500ee0458c4303da2a540448b1b003e2fac038861f18a20e2401d8c57063a09942fe811b0d8500ee30f8c510712022c62181ed01122c6c5f58071066e047473e8df507be00ec25482f302de06bc10d8b7d07b6030a08ecbeb023704440898bcb131e2eaa020c27f00823724311410d84f2043a078c6a7078901960f3806481cf01ec42f40d38a661382061c4a905dd02b62cc800c814f150c20f832506322a3203cc4db0ea5017e27f87ca80bb09cc0fa40158a1e) (ReplayFast.packedGroup 6 0x1bbc35583f0802b12a402b4011803e1dfa003c00713262aca007c00b09a2114423f84db04ae00042a384d904de015402b400b89a2114423f84db04ae000431b847d07e600144ed84d90afe003c21f800b07aa0f6c090801100320154001801480332cb466483631981002e26c84d108a2003c26d847d000a002c00c800309522804015877e80330fcc00a400b89b21344228800f087e143c23f84db04ae000431b81d508fa00142bf800b00320a2425183d30071006644f817508a212a42fd81450e121dfc034828b1a222c540a987e30fce00d4030400b89b2114423e84db09a2003c21f817508fe095c00083f3000a000c12185a102b212a42fd87090de21bdc3bf80690cc21b4c688823913761eec394819f0e590006228847f0a8e14ec00289db09a2136c12b84d90a1e011c005830503aa003c21f801905121dfc2fd81450e120eec034828b01d6000200cc4d909b6006413784d100aa010a00cc4d108a2002c007804708fa0fcc00c82430006056450085a10de21984504802b8ad615e41dd80b68033136426884510016003c002847d07e6136c00ac89f0b2200ea008c59d07d1003e23f853b0b86178c2cc81f28017011c228847d08fe151c29d800513b6134426c850f002209bc1ef800b113e003c1ea80150726178c5078007005a05ec430401589a21364252826f0afe10fc2ce809f0ab5003e26884d90b26114423e84db07e600143bf856b0b8600ea005c00b09b21344228847f0a8e11f4008826f07be0fcc29d80050a1e00342c482bf13560af40478059073a10a400385a10172046437886f30f761cb425780148017136c26c84d108a211fc2a3847d002209bc1ef84a502b20fcc00289db0a1e003c0b4803700660f84020856b0b86002c06e82450076390401586f30b7a025a008c4d109b613640218019001e011c228800508fe276c26884db04ae136428784a502d200dc01983e1008215ac2e1800b0021007e02889e68033014c2528159008e114423e83f308fe151c29d800513b6134426d825709b215fc00f862303a2001c05a80af05ba08bc2ff8583137e227c43d8019031a0c4a00fc04708a2134423f84db04ae136400280550efe0bdc2b583bb02ce170c511843f002303a4000c01f0022000417f87ba803f227c00f800110f50156228800508fe276c26c850f0afe09cc4be843f129604841ce804109d1014e023845108fe151c26c850f03ae12ac26782f70ade15dc2b483df013607541338051855e09ca023c4d109b6136425480438006173c44f403b8ede118c064403984de280c16740358fc60d143ee40318bbe1e62015c5a1136e13f200ac9f11c7a13fc0834011887a04b451d887c8017136c287857f0016130c08183f501bd001600a8011000a2c0422584d909b6066a002c011000a00ac16c4011802a1364008800509b61344247850f09560214176820b0bad00ae002801502d2123c00184d909a2227c26d80110982094c186802b00f100be2f98050802b01e426c84db002a0f340c8857f021e0dbc01781cb1cfd00be247800509b6094c26c84d1061a000c44f836f125600ae17f8056802b11f4002850f089600540178521058a123c26c800509b61344129830d04e60c5200ac5cb09b2001449d82bb002a00ac017c53b090100ae24782530a1e0dbc1698910802b0a3c137400589b60014110853d002a179c1b74015838e088416d848f0a8e00542f98224800b071c247850f000a151c00a84ab059a17cc17840158a7a0dbc05d8e7e800b00440e3848f0a1e17ac2bf80150a7a11d41b781c5000a0de42cd802a802b123c28784ab017611d2002c4d109b2003c00881c7091e143c2f5857f000a0bb406a853d08ea0dbc0e28379005601ac06b825d002900ae247850f06a2263416d80bb0955009e13583de80430c04013856b008d007e17f87cc80330aa455d40138bba08342f0400797d6006462c811700263154032808308de2c6c0108c4f0c8a03b4099863d003e004c62a80651636008462780190c8a00d402a8279005e001c62989e3059600ac179845503b1007e00985590c02004c62a8083003e2df43438a94805f004c62a800718a6259c188801300ca2c6c62c8c5508de045c00f8b7d00322a54339807e8043001c629805b0027316408b800718a6007c5be8031189e00bc01d807100260c441998a9518a201ec02186010215004e010803b000e314c0188c4f003e2df40178c59022e0d8c58d801318a200e4085860105c2010c54a4013803227844f18541002622342538053124e28a2010c01f16fa00c4627802f18b2001c62980211796024c077842300de02ca010c039004201d45d5807108f211a401d801f16fa00c4627802f000e314c62c8383022e2a540738de301da180451f8043085a25b41de854080eb0084234801f16fa00c4627802f000e314c62c801901220d8c0768b1b07d631445308540804305cc038803b003e2df40188c4f005e001c6298c590706045c010807500722a546f18601008625b41c7830d09aa103a03acc4f000e314c00f801906ee0394007805302510086076803100322a54082802080e3315c0038c530062313c62c8383022e00ec03a406f93ba093201dc5470a7600ea018cc5900e200c454a8081179601ec03b800718a631641c181170c3e314417f806f01ce38ec22e86bb0a76))) (q (q (ReplayFast.packedGroup 5 0xbe424c875305c60bbc31a400f8ea61d5438d82e5088e02c40b18239019e03c4333400d8a0611040b8400b87ee0262004c43901f90016002853b0409001622585dd0ad610b45558205001600242588005067a10541e88a0a8017112c1c683910849002622580050496002422580a1040a00342ee83910016117a006c205089615ac21680c71499002e2f0801300150026102844b001215ac2ca8599085a163c337838d01f200a400683530022000400740118ad619bc118400f800a178c09d81ff041214440b78026801b00141e84009840a17741c880130bc2112c05080090017049c17e4009840a17741c8800507a2117a002c20507560004004816b07de00142e0803e800b00240b5844b07de08142e08004801300244be844b00da019c0358205071a17641c8802103010026225800907de002c216800d071a0812006c44b00120fbc005842d04ea003404a85610bba05fc278821f040a0224232400d88960024005842d04ea0d4c00b80e300c60534102400b8ad60efc14a85e08013112c2c78431009615941de8395095a0d4a003c40d0ec2001c26d875a800f001c1f985a70de2008c0ac80d10685001e20484db00361e22002c3a70752117c0028127144210542584005809e02aa000c001000a136426d84b1000e1052002c00509b210fa002c50f00020014070857f097e09dc004844b040a0e9c1fa8396800f00040028205048217e40224001800a136c000800b00220054003851d0f7a003447d88e1080a0062006ca3b014a012443c4007800a002c332801500221474000801d001a001c0078a73110900760058003002a00140ac897d1076162c551800f12b100665398888802b003c005800302b200542a88a3c802b002c2d880110002001427f82c680231364008843e800f004426c800b000612a400384d109b600142cc85dd0a7612041f9801500be2be43e4401592fa0bec02e40118b6a002c26884d909b6001422980d3015a170a005c4d909a2227c00382ff0015003e26c80010119002e26c84db10f5001e003800b0a8e136c26c802e8017002c26d84d10a1e095c2a4400b89b60072003c00109b2136c0028007090211f44ed853b0a8e114c005800309521c24007807300222ffc6798cf519e232ac6738117071607b419180248023082c6748363166d003e5618ac106c6295a005c77b0ede00c41708ac31956063c67384a91859001e26d84d9082a000626884d909b60014287857f08a211fc23e82570a76151c1f980010c6e0754005800704de003c00a877f00220ebc2b580c5131e09cc2e180d309d200f40a98019113e1f343f187dd14721f9a00cc2430b42) (ReplayFast.packedGroup 3 0x4d43aa4005801e1d64001859509be1d4c000875b000a1d5c21c84d500161d72007c011001e1d72008c4d50005003e001800f0eb602a426f8752801f1364001400789aa1d72001c00f0eb600043b08759001e1d6c0af86f10d46000c3aa81e100f1000e007875b000e1d8400181590eb2057c37886b30cc208e411a80af0aae181c3ab85d30099003e00d8760800f001c20b40098ea6003c00484d50e76058c24c816d09aa004412b847e80230bfc00885ab184100462c882ff014e30c454685470646015c16181750d8a1b3c34b400988a6114422582e30ce21cdc39c80090d4a1b2c15084d50e75003e09a857d001e)) (q (ReplayFast.packedGroup 2 0x16bc00640018006137c3a980030afa001c000875b05c6002421a8445089210ec3aa871b0eae043430d8731015e1282004c75300021d6c17180050ec616bc001809d0011001e3af800700021d6a003c0050ec6000c171861d04561114224843b0d8a1d5438d87570daa0edc2308006800b003c3ac8003000a) (ReplayFast.packedGroup 0 0x184d90eb600043ac80050ec6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26782 : (runProg 6 (evenMask 217) (s26782,get4 s26782 0) p26782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h29 h30 h38 h64 h68 h76 h80 h84 h90 h93 h102 h107 h111 h116 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z3993 u12 12) u29 29) u76 76) u93 93)
  have u67 := (R (R (R (R Z3994 u12 12) u29 29) u76 76) u93 93)
  have u5 := (R (R (R (R Z3995 u12 12) u29 29) u76 76) u93 93)
  have u69 := (R (R (R (R Z3996 u12 12) u29 29) u76 76) u93 93)
  have u20 := (R (R (R (R (R Z4754 u12 12) u29 29) u76 76) u84 84) u93 93)
  have u43 := (R (R (R (R (R Z4817 u12 12) u29 29) u76 76) u93 93) u107 107)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s26782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5233 u29 29) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1165 71),Z6476,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2253,(R Z7474 u80 80),Z2253,Z2253⟩,Z3353⟩,⟨⟨(R u7 Z342 7),(R (R Z5544 u29 29) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1560,(R (R Z6782 u68 68) u80 80),Z1560,Z1560⟩,⟨(R (R (R Z2505 u80 80) u111 111) u128 128),(R Z7646 u28 28),(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128)⟩,Z3645⟩,⟨⟨Z696,Z5822,Z696,Z696⟩,⟨(R u43 Z1776 43),Z6928,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R u62 Z2781 62),Z7845,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3873⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6192,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1990 7),Z7100,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4877 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5294,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u120 Z1223 120),(R (R Z6560 u28 28) u111 111),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2308,(R Z7524 u28 28),Z2308,Z2308⟩,Z3415⟩,⟨⟨(R u65 Z422 65),(R (R Z5580 u29 29) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1603 u93 93),(R (R Z6819 u28 28) u68 68),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R Z2586 u52 52) u58 58),Z7699,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3696⟩,⟨⟨(R u7 Z723 7),(R Z5988 u68 68),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,Z6976,Z1831,Z1831⟩,(R Z2849 u56 56),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨Z1053,Z6264,Z1053,Z1053⟩,⟨Z2035,(R Z7155 u111 111),Z2035,Z2035⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4925⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5444,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1358,(R Z6664 u111 111),Z1358,Z1358⟩,⟨(R u62 (R u38 Z2362 38) 62),Z7574,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3500⟩,⟨⟨(R Z491 u90 90),Z5645,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1659,(R Z6856 u68 68),Z1659,Z1659⟩,⟨(R u116 Z2646 116),(R Z7741 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3762⟩,⟨⟨(R u1 Z828 1),Z6047,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u38 Z1876 38),Z7039,(R u38 Z1876 38),(R u38 Z1876 38)⟩,(R u120 (R u116 Z2916 116) 120),(R (R (R (R Z4799 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨(R Z1102 u30 30),(R Z6332 u80 80),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2131 u107 107),(R Z7300 u80 80),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3197 126),Z4981⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5504,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1390,(R (R Z6733 u68 68) u80 80),Z1390,Z1390⟩,⟨(R u43 Z2412 43),Z7606,(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3564⟩,⟨⟨Z632,Z5704,Z632,Z632⟩,⟨(R u38 Z1723 38),Z6892,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7783,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3824⟩,⟨⟨(R u26 (R u20 Z878 20) 26),Z6120,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R u38 Z1930 38),(R Z7065 u111 111),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u121 Z2949 121),(R (R (R (R Z4824 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z1127,(R Z6410 u28 28),Z1127,Z1127⟩,⟨Z2187,Z7387,Z2187,Z2187⟩,(R (R Z3260 u111 111) u128 128),Z5038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5254,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1172 71),Z6500,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2279,(R Z7491 u28 28),Z2279,Z2279⟩,Z3373⟩,⟨⟨(R u71 Z364 71),(R (R Z5550 u29 29) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1577 u29 29),(R Z6795 u68 68),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u57 Z2512 57),Z7661,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3656⟩,⟨⟨(R Z702 u80 80),Z5848,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1814 u67 67),(R Z6937 u80 80),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u126 (R u120 Z2800 120) 126),Z3877⟩,⟨⟨(R u20 Z971 20),Z6208,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1996 7),Z7107,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 (R u43 Z3021 43) 57),(R (R Z4883 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5303,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6579,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2318,Z7535,Z2318,Z2318⟩,Z3425⟩,⟨⟨(R u65 Z430 65),Z5591,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6832 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2602 116),Z7708,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3715⟩,⟨⟨(R u71 Z748 71),(R Z6004 u68 68),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1842 u52 52),(R Z6992 u28 28),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u120 Z2853 120),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R (R Z1073 u69 69) u93 93),(R Z6284 u111 111),(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨(R u120 Z2073 120),(R Z7196 u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u116 Z3106 116),Z4933⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5466,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1368,Z6688,Z1368,Z1368⟩,⟨(R u62 (R u38 Z2368 38) 62),Z7583,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3512⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5665,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u1 Z1672 1),(R Z6873 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,(R Z7748 u28 28),Z2651,Z2651⟩,Z3778⟩,⟨⟨(R u65 Z845 65),Z6060,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1897 u5 5),Z7047,(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R (R u120 Z2928 120) u128 128),(R (R Z4807 u12 12) u76 76)⟩,⟨⟨Z1106,Z6352,Z1106,Z1106⟩,⟨Z2151,Z7316,Z2151,Z2151⟩,(R u126 Z3208 126),Z4997⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5514 u29 29) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6741 u68 68),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2454,Z7613,Z2454,Z2454⟩,Z3570⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5766,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1746,Z6896,Z1746,Z1746⟩,⟨Z2735,Z7799,Z2735,Z2735⟩,Z3835⟩,⟨⟨Z909,Z6140,Z909,Z909⟩,⟨(R u38 Z1937 38),(R Z7073 u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u121 Z2955 121),(R (R Z4841 u12 12) u76 76)⟩,⟨⟨(R u7 Z1135 7),Z6426,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2198 43),(R Z7412 u80 80),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3319,(R (R Z5208 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5273,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1187 20),Z6512,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R Z2290 u76 76) u107 107),Z7506,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3382⟩,⟨⟨(R u1 Z389 1),(R (R Z5564 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1586,(R Z6801 u68 68),Z1586,Z1586⟩,⟨(R u121 Z2541 121),(R Z7682 u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3666⟩,⟨⟨(R u7 Z707 7),(R Z5956 u68 68),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,(R Z6942 u80 80),Z1818,Z1818⟩,(R u126 (R u120 Z2813 120) 126),Z3881⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z6232,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u71 Z2013 71),Z7122,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 (R u43 Z3032 43) 57),(R (R Z4888 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5309,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1277 121),Z6600,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2345 u111 111),Z7548,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3443⟩,⟨⟨(R u26 Z459 26),Z5613,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1634,(R (R Z6840 u28 28) u68 68),Z1634,Z1634⟩,⟨(R Z2634 u52 52),Z7719,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3733⟩,⟨⟨(R Z779 u12 12),(R Z6016 u68 68),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u116 Z1847 116),(R Z6997 u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u120 Z2860 120),(R (R (R (R Z4770 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z1077,(R Z6304 u80 80),Z1077,Z1077⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7242,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R u62 (R u57 Z3129 57) 62),Z4959⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5472,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1374,(R Z6715 u68 68),Z1374,Z1374⟩,⟨(R u126 Z2386 126),(R Z7590 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3522⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z5680,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u65 Z1695 65),Z6884,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7755 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3787⟩,⟨⟨(R u65 Z853 65),Z6076,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1919 u69 69) u102 102),Z7056,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,(R u57 Z2941 57),(R (R (R (R Z4813 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z1113,Z6368,Z1113,Z1113⟩,⟨(R Z2162 u58 58),Z7347,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3229,Z5014⟩⟩,⟨⟨⟨Z334,(R (R Z5520 u29 29) u93 93),Z334,Z334⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6747 u68 68),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2469,(R Z7620 u111 111),Z2469,Z2469⟩,Z3609⟩,⟨⟨Z654,Z5772,Z654,Z654⟩,⟨(R Z1760 u102 102),Z6911,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2761,Z7819,Z2761,Z2761⟩,Z3859⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6155,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1946 38),(R Z7078 u80 80),(R u38 Z1946 38),(R u38 Z1946 38)⟩,(R u121 Z2959 121),(R (R Z4848 u12 12) u76 76)⟩,⟨⟨(R u7 Z1143 7),(R Z6440 u111 111),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2213 43),(R Z7438 u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3323,Z5218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5288,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1210,(R Z6536 u28 28),Z1210,Z1210⟩,⟨(R Z2294 u76 76),Z7516,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3388⟩,⟨⟨(R u1 Z398 1),(R (R Z5570 u29 29) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1598,(R Z6811 u68 68),Z1598,Z1598⟩,⟨Z2560,(R Z7690 u28 28),Z2560,Z2560⟩,Z3689⟩,⟨⟨(R u7 Z716 7),(R (R Z5972 u68 68) u80 80),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1823,Z6955,Z1823,Z1823⟩,Z2837,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R (R Z1044 u5 5) u29 29),Z6248,(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,⟨(R Z2024 u111 111),Z7138,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u121 Z3057 121),(R (R Z4899 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5423 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6636,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2354 62),Z7557,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3469⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5633,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6844 u28 28) u68 68),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2642 116),(R Z7733 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3754⟩,⟨⟨(R Z784 u12 12),Z6032,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u116 Z1856 116),Z7022,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2877,(R (R Z4776 u12 12) u76 76)⟩,⟨⟨Z1086,(R Z6316 u80 80),Z1086,Z1086⟩,⟨(R u121 Z2117 121),(R Z7294 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4971 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5492,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1384,(R Z6725 u68 68),Z1384,Z1384⟩,⟨Z2403,(R (R Z7594 u28 28) u111 111),Z2403,Z2403⟩,Z3531⟩,⟨⟨(R Z621 u5 5),Z5692,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u65 Z1703 65),Z6888,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7765 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3805⟩,⟨⟨Z864,Z6100,Z864,Z864⟩,⟨(R Z1923 u69 69),Z7060,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u57 Z2945 57),(R (R (R (R Z4819 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z1119,(R Z6392 u111 111),Z1119,Z1119⟩,⟨Z2173,Z7364,Z2173,Z2173⟩,(R Z3234 u64 64),Z5029⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5528 u29 29) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1546 126),(R Z6773 u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2491,Z7629,Z2491,Z2491⟩,Z3615⟩,⟨⟨Z684,Z5784,Z684,Z684⟩,⟨(R Z1764 u102 102),Z6923,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2770,(R Z7827 u111 111),Z2770,Z2770⟩,Z3863⟩,⟨⟨(R u20 Z922 20),(R Z6176 u80 80),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1981 7),(R Z7092 u111 111),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2963 121),(R (R Z4864 u12 12) u76 76)⟩,⟨⟨(R u7 Z1149 7),Z6460,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2245 43),(R Z7455 u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3337,(R (R Z5227 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5234 u29 29) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1167 71),(R Z6484 u111 111),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2254,(R Z7478 u80 80),Z2254,Z2254⟩,Z3355⟩,⟨⟨(R u7 Z343 7),(R (R Z5546 u29 29) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1562,(R (R (R Z6783 u28 28) u68 68) u80 80),Z1562,Z1562⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z7648 u28 28),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3647⟩,⟨⟨(R Z699 u80 80),Z5834,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1777,(R Z6932 u80 80),Z1777,Z1777⟩,(R u62 (R u38 Z2789 38) 62),Z3874⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6196 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1992 7),Z7101,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3018,(R (R Z4879 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5296,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u120 Z1224 120),(R Z6568 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2310,(R Z7525 u28 28),Z2310,Z2310⟩,Z3417⟩,⟨⟨(R u65 Z424 65),(R (R Z5582 u29 29) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1605 u93 93),(R Z6823 u68 68),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u116 Z2589 116),Z7701,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3708⟩,⟨⟨(R u7 Z725 7),(R (R Z5992 u28 28) u68 68),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1833,Z6978,Z1833,Z1833⟩,(R Z2850 u56 56),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z1056,Z6268,Z1056,Z1056⟩,⟨(R u38 Z2041 38),Z7158,(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4927⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z5447,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1359,Z6672,Z1359,Z1359⟩,⟨(R u62 Z2364 62),(R Z7578 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3501⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5646,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1663 1),(R Z6863 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2647 116),(R Z7742 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3763⟩,⟨⟨(R u1 Z830 1),Z6048,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u38 Z1877 38),Z7042,(R u38 Z1877 38),(R u38 Z1877 38)⟩,(R u120 (R u116 Z2917 116) 120),(R (R Z4801 u12 12) u76 76)⟩,⟨⟨Z1103,(R Z6336 u80 80),Z1103,Z1103⟩,⟨Z2136,(R Z7301 u80 80),Z2136,Z2136⟩,(R u126 Z3198 126),Z4983⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5509 u29 29) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1391,(R Z6735 u68 68),Z1391,Z1391⟩,⟨(R u43 Z2413 43),Z7607,(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3566⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z5707,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u38 Z1724 38),Z6893,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2719,Z7787,Z2719,Z2719⟩,Z3825⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z6124,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u38 Z1931 38),(R Z7068 u80 80),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u121 Z2951 121),(R (R (R (R Z4825 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z1128,(R Z6412 u28 28),Z1128,Z1128⟩,⟨Z2188,(R Z7398 u80 80),Z2188,Z2188⟩,(R (R Z3261 u111 111) u128 128),Z5052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5256,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1174 71),Z6508,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2280,Z7494,Z2280,Z2280⟩,Z3375⟩,⟨⟨(R u71 Z370 71),(R (R Z5559 u29 29) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1579 u29 29),(R (R Z6796 u28 28) u68 68),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u57 Z2518 57),Z7673,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3658⟩,⟨⟨Z703,Z5852,Z703,Z703⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6938 u80 80),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u126 Z2803 126),Z3878⟩,⟨⟨(R u20 Z973 20),Z6212,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1997 7),Z7112,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3022 57),(R (R Z4884 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5305,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z6580,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2339,Z7542,Z2339,Z2339⟩,Z3427⟩,⟨⟨(R u65 Z431 65),Z5594,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6833 u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2611,Z7712,Z2611,Z2611⟩,Z3716⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z6006 u68 68),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R Z1844 u52 52),(R Z6993 u28 28),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u120 Z2854 120),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R (R Z1074 u69 69) u93 93),Z6292,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R u120 Z2076 120),(R Z7217 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u116 Z3117 116),(R (R Z4952 u29 29) u93 93)⟩⟩,⟨⟨⟨Z284,Z5468,Z284,Z284⟩,⟨Z1369,Z6700,Z1369,Z1369⟩,⟨(R u126 Z2377 126),Z7584,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3517⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z5668,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1689 65),(R Z6874 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,(R Z7749 u28 28),Z2656,Z2656⟩,Z3780⟩,⟨⟨(R u65 Z847 65),(R Z6064 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1908,(R Z7050 u111 111),Z1908,Z1908⟩,(R u57 Z2938 57),(R (R Z4809 u12 12) u76 76)⟩,⟨⟨Z1107,Z6356,Z1107,Z1107⟩,⟨(R Z2157 u58 58),(R Z7322 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R u126 Z3209 126),Z4998⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5516 u29 29) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6742 u68 68),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2459,Z7614,Z2459,Z2459⟩,Z3572⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z5767,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1752,Z6897,Z1752,Z1752⟩,⟨Z2740,Z7804,Z2740,Z2740⟩,Z3840⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6144,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1939 38),(R Z7074 u80 80),(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u121 Z2956 121),(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R u7 Z1137 7),Z6427,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2207 43),(R (R Z7413 u28 28) u80 80),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3320,Z5212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5275,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1193 20),Z6516,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7508,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3384⟩,⟨⟨(R u1 Z392 1),(R (R Z5565 u29 29) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1588,(R Z6802 u68 68),Z1588,Z1588⟩,⟨(R u121 Z2542 121),Z7684,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3672⟩,⟨⟨(R u7 Z710 7),(R Z5960 u68 68),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1819,Z6948,Z1819,Z1819⟩,(R u126 Z2816 126),Z3882⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z6236 u80 80),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u71 Z2016 71),Z7124,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 (R u43 Z3034 43) 57),(R (R Z4890 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5312,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6612,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2346,Z7552,Z2346,Z2346⟩,Z3445⟩,⟨⟨(R Z462 u12 12),Z5625,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1637,(R (R Z6841 u28 28) u68 68),Z1637,Z1637⟩,⟨(R Z2635 u52 52),Z7722,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3735⟩,⟨⟨(R Z780 u12 12),(R (R Z6020 u68 68) u111 111),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1849,Z7003,Z1849,Z1849⟩,Z2862,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨Z1079,(R Z6308 u80 80),Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z7278,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z3130 57) 62),Z4961⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z5484,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1375,(R (R Z6716 u68 68) u80 80),Z1375,Z1375⟩,⟨(R u126 Z2390 126),(R Z7591 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3524⟩,⟨⟨Z599,Z5685,Z599,Z599⟩,⟨(R u65 Z1698 65),Z6885,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2695 116),(R Z7758 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3789⟩,⟨⟨(R u65 Z854 65),Z6080,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1920 u69 69) u102 102),Z7057,(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,(R u57 Z2942 57),(R (R (R (R Z4814 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z1114,Z6376,Z1114,Z1114⟩,⟨Z2164,(R Z7353 u28 28),Z2164,Z2164⟩,Z3231,Z5016⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5522 u29 29) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6758 u68 68),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2472,Z7622,Z2472,Z2472⟩,Z3610⟩,⟨⟨Z657,Z5773,Z657,Z657⟩,⟨(R Z1761 u102 102),Z6918,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2766,(R Z7820 u111 111),Z2766,Z2766⟩,Z3860⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6160 u111 111),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u38 Z1947 38),Z7088,(R u38 Z1947 38),(R u38 Z1947 38)⟩,(R u121 Z2960 121),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R u7 Z1145 7),Z6448,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,(R (R Z7444 u28 28) u80 80),Z2242,Z2242⟩,Z3326,(R (R Z5222 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5290,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u120 Z1212 120),(R Z6544 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2295,Z7517,Z2295,Z2295⟩,Z3390⟩,⟨⟨(R u65 Z415 65),(R (R Z5571 u29 29) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1600 u93 93),(R Z6812 u68 68),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z7691 u28 28),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3691⟩,⟨⟨(R u7 Z719 7),(R Z5976 u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,(R Z6961 u28 28),Z1825,Z1825⟩,Z2838,(R (R (R (R Z4737 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨(R Z1046 u5 5),Z6252,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2030,Z7139,Z2030,Z2030⟩,(R u121 Z3059 121),(R (R Z4900 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5427 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1341,(R Z6644 u111 111),Z1341,Z1341⟩,⟨(R u62 (R u38 Z2356 38) 62),Z7563,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3470⟩,⟨⟨(R Z488 u76 76),Z5634,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z6847 u28 28) u68 68),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 Z2643 116),(R Z7736 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3756⟩,⟨⟨Z811,Z6036,Z811,Z811⟩,⟨(R u116 Z1858 116),Z7026,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z4779 u12 12) u76 76)⟩,⟨⟨Z1088,(R Z6320 u80 80),Z1088,Z1088⟩,⟨(R u121 Z2119 121),(R (R Z7297 u28 28) u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 Z3181 62),(R (R Z4974 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5493,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1386,(R Z6727 u68 68),Z1386,Z1386⟩,⟨Z2404,(R Z7596 u28 28),Z2404,Z2404⟩,Z3546⟩,⟨⟨(R (R Z623 u5 5) u29 29),Z5700,(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,⟨(R u65 Z1704 65),Z6889,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7770,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3818⟩,⟨⟨(R u26 Z873 26),Z6108,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u38 Z1925 38),Z7061,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u57 Z2946 57),(R (R (R (R Z4820 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z1121,Z6400,Z1121,Z1121⟩,⟨Z2177,Z7371,Z2177,Z2177⟩,Z3255,Z5032⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5530 u29 29) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z6775 u68 68),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z7633 u28 28),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3619⟩,⟨⟨Z686,Z5785,Z686,Z686⟩,⟨Z1765,Z6924,Z1765,Z1765⟩,⟨Z2772,Z7829,Z2772,Z2772⟩,Z3864⟩,⟨⟨(R u20 Z926 20),Z6180,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1984 7),Z7096,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2964 121),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R u71 Z1158 71),Z6464,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2247 43),(R Z7457 u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3341,(R (R Z5228 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5248,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1169 71),Z6492,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2256,(R (R Z7483 u80 80) u111 111),Z2256,Z2256⟩,Z3359⟩,⟨⟨(R u7 Z344 7),(R (R Z5547 u29 29) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1563,(R (R Z6787 u68 68) u80 80),Z1563,Z1563⟩,⟨Z2507,Z7654,Z2507,Z2507⟩,Z3651⟩,⟨⟨(R Z700 u80 80),Z5837,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1788 u3 3),(R Z6933 u80 80),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u62 Z2790 62),Z3875⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6200,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1993 7),(R Z7104 u111 111),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3019 57),(R (R Z4881 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5297,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u120 Z1228 120),Z6572,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2313,(R Z7527 u28 28),Z2313,Z2313⟩,Z3422⟩,⟨⟨(R u65 Z427 65),(R (R Z5583 u29 29) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1606,(R Z6825 u68 68),Z1606,Z1606⟩,⟨(R u116 Z2590 116),Z7705,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3712⟩,⟨⟨(R u71 Z742 71),(R Z5996 u68 68),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1836,Z6986,Z1836,Z1836⟩,Z2851,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z6272,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R Z2055 u56 56),(R Z7160 u111 111),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4929⟩⟩,⟨⟨⟨Z247,Z5449,Z247,Z247⟩,⟨Z1360,Z6676,Z1360,Z1360⟩,⟨(R u62 (R u38 Z2365 38) 62),Z7581,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3503⟩,⟨⟨Z493,Z5648,Z493,Z493⟩,⟨(R u1 Z1666 1),(R Z6869 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2648 116),(R Z7743 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3775⟩,⟨⟨(R u65 Z840 65),Z6052,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1879 38),Z7044,(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u120 Z2920 120),(R (R Z4803 u12 12) u76 76)⟩,⟨⟨Z1104,(R (R Z6340 u80 80) u111 111),Z1104,Z1104⟩,⟨Z2140,(R Z7303 u80 80),Z2140,Z2140⟩,(R u126 Z3199 126),Z4987⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5511 u29 29) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1392,(R Z6736 u68 68),Z1392,Z1392⟩,⟨Z2415,Z7608,Z2415,Z2415⟩,Z3568⟩,⟨⟨(R Z647 u69 69),Z5761,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1726,Z6894,Z1726,Z1726⟩,⟨Z2723,(R Z7791 u111 111),Z2723,Z2723⟩,Z3830⟩,⟨⟨(R u26 Z882 26),Z6128,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u38 Z1933 38),(R Z7069 u80 80),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u121 Z2952 121),(R (R Z4834 u12 12) u76 76)⟩,⟨⟨Z1129,Z6416,Z1129,Z1129⟩,⟨(R u43 Z2194 43),(R Z7400 u80 80),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3317,Z5053⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5257,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1175 71),Z6510,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2282,Z7495,Z2282,Z2282⟩,Z3376⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R Z5561 u29 29) u93 93),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1584,(R Z6799 u68 68),Z1584,Z1584⟩,⟨(R u121 Z2535 121),Z7674,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3661⟩,⟨⟨(R Z704 u80 80),Z5868,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z6939 u80 80),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u126 Z2807 126),Z3879⟩,⟨⟨(R u20 Z976 20),Z6216,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2007 71),Z7119,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3029 57),(R (R Z4885 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5306,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6584,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R Z2342 u111 111),Z7546,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3430⟩,⟨⟨Z436,Z5596,Z436,Z436⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6835 u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z7714,Z2613,Z2613⟩,Z3719⟩,⟨⟨Z773,(R Z6008 u68 68),Z773,Z773⟩,⟨Z1845,(R Z6994 u28 28),Z1845,Z1845⟩,(R u120 Z2855 120),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R (R Z1075 u69 69) u93 93),(R Z6296 u80 80),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R Z2078 u102 102),Z7221,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3124,Z4954⟩⟩,⟨⟨⟨Z287,Z5469,Z287,Z287⟩,⟨Z1372,(R Z6708 u111 111),Z1372,Z1372⟩,⟨(R u126 Z2380 126),(R Z7588 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3519⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5670,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1692 65),(R (R Z6878 u68 68) u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R Z7750 u28 28),Z2658,Z2658⟩,Z3782⟩,⟨⟨(R u65 Z849 65),Z6068,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1909,Z7054,Z1909,Z1909⟩,(R u57 Z2939 57),(R (R Z4811 u12 12) u76 76)⟩,⟨⟨Z1108,Z6360,Z1108,Z1108⟩,⟨(R Z2159 u58 58),Z7326,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R (R u126 Z3210 126) u128 128),Z5000⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5517 u29 29) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6744 u68 68),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2461,Z7618,Z2461,Z2461⟩,Z3606⟩,⟨⟨Z652,Z5769,Z652,Z652⟩,⟨Z1758,(R Z6898 u111 111),Z1758,Z1758⟩,⟨Z2757,Z7808,Z2757,Z2757⟩,Z3854⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6148,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z1940 38),(R Z7075 u80 80),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u121 Z2957 121),(R (R Z4845 u12 12) u76 76)⟩,⟨⟨(R u7 Z1139 7),Z6428,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2208 43),(R Z7417 u80 80),(R u43 Z2208 43),(R u43 Z2208 43)⟩,Z3321,Z5215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5276,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1194 20),(R Z6524 u111 111),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7512 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3385⟩,⟨⟨(R u1 Z395 1),(R (R Z5567 u29 29) u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1589,(R (R Z6808 u28 28) u68 68),Z1589,Z1589⟩,⟨(R u121 Z2544 121),(R Z7688 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3675⟩,⟨⟨(R u7 Z713 7),(R Z5964 u68 68),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1820,Z6953,Z1820,Z1820⟩,Z2825,Z3883⟩,⟨⟨Z1023,Z6240,Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R Z7125 u111 111),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3045 121),(R (R Z4896 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5419 u29 29) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6620 u111 111),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2348,Z7553,Z2348,Z2348⟩,Z3446⟩,⟨⟨Z473,Z5630,Z473,Z473⟩,⟨Z1643,(R (R Z6842 u28 28) u68 68),Z1643,Z1643⟩,⟨(R Z2637 u52 52),(R Z7727 u111 111),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3737⟩,⟨⟨Z782,(R Z6028 u68 68),Z782,Z782⟩,⟨(R u116 Z1850 116),Z7012,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2865,(R (R Z4772 u12 12) u76 76)⟩,⟨⟨Z1080,(R (R Z6311 u28 28) u80 80),Z1080,Z1080⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7282,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4966 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z5487,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1376,(R (R Z6721 u28 28) u68 68),Z1376,Z1376⟩,⟨(R u126 Z2393 126),(R Z7592 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3525⟩,⟨⟨Z606,Z5686,Z606,Z606⟩,⟨(R u65 Z1700 65),(R Z6886 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7759 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3801⟩,⟨⟨(R u65 Z856 65),Z6084,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1921 u69 69) u102 102),(R Z7058 u28 28),(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,(R u57 Z2943 57),(R (R (R (R Z4816 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z1116,Z6380,Z1116,Z1116⟩,⟨Z2166,(R Z7356 u28 28),Z2166,Z2166⟩,(R Z3232 u64 64),Z5017⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5524 u29 29) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1541 126),(R (R Z6764 u68 68) u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2475 u64 64),Z7623,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3611⟩,⟨⟨Z663,Z5779,Z663,Z663⟩,⟨Z1762,Z6919,Z1762,Z1762⟩,⟨Z2767,Z7822,Z2767,Z2767⟩,Z3861⟩,⟨⟨Z917,Z6168,Z917,Z917⟩,⟨(R u38 Z1950 38),Z7089,(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R u121 Z2961 121),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R u7 Z1146 7),Z6452,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2243 43),(R (R Z7447 u28 28) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3328,(R (R Z5223 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5291,Z35,Z35⟩,⟨(R u120 Z1217 120),(R Z6548 u28 28),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2297,Z7518,Z2297,Z2297⟩,Z3412⟩,⟨⟨(R u65 Z418 65),(R (R Z5576 u29 29) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1601 u93 93),(R Z6813 u68 68),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z7693 u28 28),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3692⟩,⟨⟨(R u7 Z720 7),(R Z5980 u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1827,Z6965,Z1827,Z1827⟩,Z2842,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R (R Z1047 u5 5) u29 29),(R Z6256 u28 28),(R (R Z1047 u5 5) u29 29),(R (R Z1047 u5 5) u29 29)⟩,⟨(R u38 Z2031 38),(R Z7142 u111 111),(R u38 Z2031 38),(R u38 Z2031 38)⟩,(R Z3069 u107 107),(R (R Z4903 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5429 u29 29) u93 93),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1352,Z6652,Z1352,Z1352⟩,⟨(R u62 Z2358 62),(R Z7568 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3471⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5636,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6850 u68 68),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2644 116),(R Z7737 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3759⟩,⟨⟨(R u1 Z817 1),Z6040,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1861 116),Z7033,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R Z1097 u30 30),(R Z6324 u80 80),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2126 121),(R Z7298 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 Z3191 62),(R (R Z4975 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5501,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1388,(R Z6731 u68 68),Z1388,Z1388⟩,⟨(R u43 Z2407 43),Z7599,(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3550⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z5701,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,⟨Z1706,Z6890,Z1706,Z1706⟩,⟨(R u116 Z2706 116),Z7778,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3822⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z6112 u80 80),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u38 Z1927 38),Z7062,(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u57 Z2947 57),(R (R (R (R Z4821 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z1124,Z6404,Z1124,Z1124⟩,⟨Z2183,Z7377,Z2183,Z2183⟩,(R (R Z3258 u111 111) u128 128),Z5034⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5531 u29 29) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1553,(R (R Z6779 u68 68) u80 80),Z1553,Z1553⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z7637,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,Z3620⟩,⟨⟨Z687,Z5788,Z687,Z687⟩,⟨(R u43 Z1770 43),Z6925,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u62 Z2777 62),(R Z7831 u111 111),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3866⟩,⟨⟨(R Z943 u3 3),Z6184,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u7 Z1986 7),(R Z7097 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4867 u12 12) u76 76)⟩,⟨⟨(R u71 Z1161 71),Z6468,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2248 43),(R Z7464 u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3351,(R (R Z5230 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5251,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1171 71),(R Z6496 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2259,(R Z7485 u80 80),Z2259,Z2259⟩,Z3372⟩,⟨⟨(R u71 Z363 71),(R (R Z5549 u29 29) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1574 u29 29),(R (R Z6789 u68 68) u80 80),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u57 Z2509 57),Z7656,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3654⟩,⟨⟨(R Z701 u80 80),Z5845,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R Z6936 u28 28) u80 80),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u62 (R u38 Z2792 38) 62),Z3876⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6204,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1995 7),Z7106,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3020 57),(R (R Z4882 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5299,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1229 u84 84),Z6576,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2316,Z7533,Z2316,Z2316⟩,Z3424⟩,⟨⟨(R u65 Z428 65),(R (R Z5586 u29 29) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1614,(R (R Z6829 u28 28) u68 68),Z1614,Z1614⟩,⟨(R u116 Z2599 116),Z7706,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3713⟩,⟨⟨(R u71 Z745 71),(R Z6000 u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1839 u52 52),Z6988,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u120 Z2852 120),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R Z1072 u69 69),Z6276,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u120 Z2064 120),Z7182,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4930⟩⟩,⟨⟨⟨(R u38 Z267 38),Z5452,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1363 u28 28),(R Z6680 u111 111),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2367 62),Z7582,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3505⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5652,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u1 Z1668 1),(R (R Z6871 u68 68) u111 111),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2649 116),(R Z7744 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3776⟩,⟨⟨(R u65 Z843 65),Z6056,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,Z7046,Z1888,Z1888⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z4805 u12 12) u76 76)⟩,⟨⟨Z1105,(R Z6348 u80 80),Z1105,Z1105⟩,⟨Z2149,Z7314,Z2149,Z2149⟩,(R u126 Z3207 126),Z4992⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5513 u29 29) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1393,(R Z6739 u68 68),Z1393,Z1393⟩,⟨Z2425,Z7612,Z2425,Z2425⟩,Z3569⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z5764,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1740,Z6895,Z1740,Z1740⟩,⟨Z2732,Z7797,Z2732,Z2732⟩,Z3833⟩,⟨⟨Z897,Z6136,Z897,Z897⟩,⟨(R u38 Z1934 38),(R (R Z7072 u28 28) u80 80),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u121 Z2954 121),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R u7 Z1132 7),Z6424,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2196 43),(R Z7405 u80 80),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3318,Z5056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5270,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1182,Z6511,Z1182,Z1182⟩,⟨(R Z2289 u107 107),Z7497,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3378⟩,⟨⟨Z387,(R (R Z5562 u29 29) u93 93),Z387,Z387⟩,⟨Z1585,(R Z6800 u68 68),Z1585,Z1585⟩,⟨(R u121 Z2538 121),(R Z7675 u111 111),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3663⟩,⟨⟨Z705,Z5871,Z705,Z705⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z6940 u80 80),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u126 (R u120 Z2809 120) 126),Z3880⟩,⟨⟨(R u20 Z982 20),(R Z6224 u111 111),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2010 71),Z7121,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 (R u43 Z3030 43) 57),(R (R Z4887 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5308,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1276 121),(R Z6592 u111 111),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2344 u111 111),Z7547,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3441⟩,⟨⟨Z440,Z5597,Z440,Z440⟩,⟨Z1633,(R (R Z6839 u28 28) u68 68),Z1633,Z1633⟩,⟨Z2632,Z7718,Z2632,Z2632⟩,Z3722⟩,⟨⟨Z774,(R Z6012 u68 68),Z774,Z774⟩,⟨Z1846,(R Z6995 u28 28),Z1846,Z1846⟩,(R u120 Z2859 120),(R (R Z4769 u12 12) u76 76)⟩,⟨⟨Z1076,(R Z6300 u80 80),Z1076,Z1076⟩,⟨Z2083,Z7232,Z2083,Z2083⟩,(R u62 (R u57 Z3125 57) 62),Z4956⟩⟩,⟨⟨⟨Z290,Z5471,Z290,Z290⟩,⟨Z1373,(R Z6713 u68 68),Z1373,Z1373⟩,⟨(R u126 Z2384 126),(R Z7589 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3521⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z5671,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1694 65),(R Z6880 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,(R Z7754 u28 28),Z2665,Z2665⟩,Z3784⟩,⟨⟨(R u65 Z851 65),Z6072,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1911,Z7055,Z1911,Z1911⟩,(R u57 Z2940 57),(R (R Z4812 u12 12) u76 76)⟩,⟨⟨Z1110,(R Z6364 u28 28),Z1110,Z1110⟩,⟨(R Z2161 u58 58),Z7337,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3211,Z5013⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5519 u29 29) u93 93),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z6745 u68 68) u111 111),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2463,Z7619,Z2463,Z2463⟩,Z3608⟩,⟨⟨Z653,Z5770,Z653,Z653⟩,⟨(R Z1759 u102 102),Z6900,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2758,Z7814,Z2758,Z2758⟩,Z3858⟩,⟨⟨(R Z913 u84 84),Z6152,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1945 38),(R Z7076 u80 80),(R u38 Z1945 38),(R u38 Z1945 38)⟩,(R u121 Z2958 121),(R (R Z4847 u12 12) u76 76)⟩,⟨⟨(R u7 Z1141 7),Z6432,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2210 43),(R Z7428 u80 80),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3322,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5285,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1206 u56 56),Z6532,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7515,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3386⟩,⟨⟨(R u1 Z396 1),(R (R Z5568 u29 29) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1597,(R Z6810 u68 68),Z1597,Z1597⟩,⟨(R u121 Z2551 121),(R Z7689 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3677⟩,⟨⟨(R u7 Z714 7),(R Z5968 u68 68),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1822,Z6954,Z1822,Z1822⟩,Z2836,Z3885⟩,⟨⟨Z1027,Z6244,Z1027,Z1027⟩,⟨(R u71 Z2022 71),(R Z7133 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3055 121),(R (R Z4897 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5421 u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6632,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2351 62),Z7556,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3447⟩,⟨⟨Z484,Z5631,Z484,Z484⟩,⟨(R Z1654 u128 128),(R (R Z6843 u28 28) u68 68),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2640 116),Z7729,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3750⟩,⟨⟨(R Z783 u12 12),Z6030,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1855,Z7018,Z1855,Z1855⟩,Z2866,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z1082,(R (R Z6312 u28 28) u80 80),Z1082,Z1082⟩,⟨(R u121 Z2115 121),(R Z7293 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4967 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z5489,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1379,(R Z6724 u68 68),Z1379,Z1379⟩,⟨(R u43 Z2402 43),(R Z7593 u28 28),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3528⟩,⟨⟨(R (R Z620 u5 5) u29 29),Z5691,(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,⟨(R u65 Z1701 65),Z6887,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z7763 u28 28) u111 111),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3803⟩,⟨⟨Z859,(R Z6092 u111 111),Z859,Z859⟩,⟨(R (R Z1922 u69 69) u102 102),Z7059,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,(R u57 Z2944 57),(R (R (R (R Z4818 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z1118,Z6384,Z1118,Z1118⟩,⟨Z2171,(R Z7358 u28 28),Z2171,Z2171⟩,(R Z3233 u64 64),Z5020⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5525 u29 29) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1542 126),(R (R Z6769 u28 28) u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2480 u64 64),(R Z7627 u111 111),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3613⟩,⟨⟨Z683,Z5781,Z683,Z683⟩,⟨(R Z1763 u102 102),(R Z6922 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2769,(R Z7824 u111 111),Z2769,Z2769⟩,Z3862⟩,⟨⟨(R u20 Z919 20),Z6172,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1977,Z7091,Z1977,Z1977⟩,(R u121 Z2962 121),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R u7 Z1148 7),(R Z6456 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2244 43),(R (R Z7449 u28 28) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3333,(R (R Z5225 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5293,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1222,(R Z6552 u28 28),Z1222,Z1222⟩,⟨Z2299,(R Z7522 u28 28),Z2299,Z2299⟩,Z3413⟩,⟨⟨(R u65 Z421 65),(R (R Z5579 u29 29) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1602 u93 93),(R Z6814 u68 68),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7696 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3694⟩,⟨⟨(R u7 Z722 7),(R Z5984 u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1829,Z6966,Z1829,Z1829⟩,(R Z2848 u56 56),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R (R Z1049 u5 5) u29 29),Z6260,(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩,⟨(R u38 Z2032 38),Z7152,(R u38 Z2032 38),(R u38 Z2032 38)⟩,Z3071,Z4922⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z5430 u29 29) u93 93),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1353,Z6656,Z1353,Z1353⟩,⟨(R u62 Z2360 62),Z7572,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3472⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5637,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6852 u68 68),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 Z2645 116),(R (R Z7738 u28 28) u111 111),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3760⟩,⟨⟨(R u1 Z823 1),(R Z6044 u80 80),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z7037,Z1871,Z1871⟩,(R u120 Z2914 120),(R (R Z4783 u12 12) u76 76)⟩,⟨⟨(R Z1098 u30 30),(R Z6328 u80 80),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2128 121),(R Z7299 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z4978 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5502,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1389,(R Z6732 u68 68),Z1389,Z1389⟩,⟨(R u43 Z2408 43),Z7601,(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3563⟩,⟨⟨Z629,Z5703,Z629,Z629⟩,⟨Z1712,(R Z6891 u28 28),Z1712,Z1712⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7782,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3823⟩,⟨⟨(R u20 Z877 20),Z6116,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u38 Z1928 38),Z7064,(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R (R u57 Z2948 57) u58 58),(R (R (R (R Z4822 u12 12) u29 29) u76 76) u93 93)⟩,⟨⟨Z1126,Z6408,Z1126,Z1126⟩,⟨Z2185,Z7383,Z2185,Z2185⟩,(R Z3259 u128 128),Z5035⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5543 u29 29) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1558,(R (R Z6780 u68 68) u80 80),Z1558,Z1558⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),Z7639,(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,Z3642⟩,⟨⟨Z695,Z5821,Z695,Z695⟩,⟨(R u43 Z1773 43),Z6926,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z7839,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3868⟩,⟨⟨Z956,Z6188,Z956,Z956⟩,⟨(R u7 Z1987 7),Z7098,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R u71 Z1163 71),Z6472,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2250 43),(R Z7468 u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3352,(R (R Z5231 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26782 ok26782)
