import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s32617 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105557411430411) (lf 90117) (lf 90117)) (node (lf 6778331173) (lf 85768350007324) (lf 6778331173) (lf 6778331173)) (node (lf 5436432453) (lf 1117019159478976598) (lf 5436432453) (lf 5436432453)) (node (lf 1859795) (lf 7453178242589612261398) (lf 1859795) (lf 1859795))) (node (node (lf 79174032212100) (lf 981879286095626284) (lf 79174032212100) (lf 79174032212100)) (node (lf 846773498580123788) (lf 136347495497768) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 119311307415701) (lf 6493884492663606050824) (lf 119311307415701) (lf 119311307415701)) (node (lf 3547567) (lf 8781559990880253329434) (lf 3547567) (lf 3547567))) (node (node (lf 1543675923) (lf 119856096346202) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 8412697176895033917484) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810525) (lf 999900281473581064) (lf 1810525) (lf 1810525)) (node (lf 3309873) (lf 7969786166841337839658) (lf 3309873) (lf 3309873))) (node (node (lf 1286173) (lf 6443040792) (lf 1286173) (lf 1286173)) (node (lf 6644359235) (lf 981890278326222912) (lf 6644359235) (lf 6644359235)) (node (lf 56631493189671) (lf 972878683977744396) (lf 56631493189671) (lf 56631493189671)) (node (lf 3318163) (lf 8191264200311683235902) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 125351036649483) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 8412697168098940895260) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449747535) (lf 1144040757645852768) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 7969759134248457289750) (lf 7986798647) (lf 7986798647))) (node (node (lf 3020005381) (lf 100064887046198) (lf 3020005381) (lf 3020005381)) (node (lf 12819243183) (lf 1026940568519524392) (lf 12819243183) (lf 12819243183)) (node (lf 103367511405016791359471638) (lf 7674512142180183867400) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260687) (lf 891813892295540772) (lf 3260687) (lf 3260687))) (node (node (lf 5704425491) (lf 139647037456480) (lf 5704425491) (lf 5704425491)) (node (lf 21072691226) (lf 8486367065097252634678) (lf 21072691226) (lf 21072691226)) (node (lf 53332690034775) (lf 7674755336560062316552) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522875) (lf 891813893100847152) (lf 3522875) (lf 3522875))) (node (node (lf 12684861581) (lf 136347495612440) (lf 12684861581) (lf 12684861581)) (node (lf 6778593349) (lf 1117009263874179144) (lf 6778593349) (lf 6778593349)) (node (lf 2040039) (lf 828744804740546580) (lf 2040039) (lf 2040039)) (lf 3244399))) (node (node (node (lf 2483134469) (lf 85770967367708) (lf 2483134469) (lf 2483134469)) (node (lf 1333091880732508168) (lf 94563771711528) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 16040845519) (lf 1103489670241091596) (lf 16040845519) (lf 16040845519)) (node (lf 1121531563521802424) (lf 7453367393773962166294) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187975) (lf 126450682888203) (lf 1187975) (lf 1187975)) (node (lf 11215908654132547092496) (lf 8043600165833586163756) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 48933972287513) (lf 7969687068957837836296) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195163) (lf 7969930278730879074340) (lf 3195163) (lf 3195163))) (node (node (lf 30238650343447) (lf 94560953106456) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341855) (lf 1026920777310191670) (lf 8523341855) (lf 8523341855)) (node (lf 139652943691934) (lf 7453151215494289850380) (lf 139652943691934) (lf 139652943691934)) (node (lf 3293511) (lf 8781560002974881234992) (lf 3293511) (lf 3293511))) (node (node (lf 14966579355) (lf 1144050653250650136) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 1117018059967332424) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438291535) (lf 828753600833699860) (lf 69826438291535) (lf 69826438291535)) (lf 3449251))) (node (node (node (lf 319495) (lf 9060401192) (lf 319495) (lf 319495)) (node (lf 59926672416805) (lf 1144014369366392872) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916691) (lf 1103492971191943216) (lf 14295916691) (lf 14295916691)) (node (lf 140204243271902) (lf 7305676349792728727578) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 3288473613) (lf 119852807929867) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 1035922479140896812) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287955625001034) (lf 7453232278088559411208) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3375401) (lf 999900283486847014) (lf 3375401) (lf 3375401))) (node (node (lf 1261056275853262868) (lf 1026915279751708696) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 175926223028272) (lf 954868679756546112) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859779) (lf 828747003226963980) (lf 1859779) (lf 1859779)) (node (lf 3391829) (lf 936857586492899398) (lf 3391829) (lf 3391829))) (node (node (lf 2886000675) (lf 8412490002516081475612) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 8486529211176512684116) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773452463) (lf 972878684514615316) (lf 140203773452463) (lf 140203773452463)) (lf 3441023)))) (node (node (node (node (lf 155659) (lf 116557561364504) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 954848889352650780) (lf 125905692565637) (lf 125905692565637)) (node (lf 5033730061) (lf 1035947767908532314) (lf 5033730061) (lf 5033730061)) (node (lf 2040053) (lf 828752501456273430) (lf 2040053) (lf 2040053))) (node (node (lf 9664798852) (lf 1035922479140667403) (lf 9664798852) (lf 9664798852)) (node (lf 3288719403) (lf 116554675683368) (lf 3288719403) (lf 3288719403)) (node (lf 9002984002601856041108) (lf 7674476113383164837896) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227913) (lf 7969741127546529169444) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 1117012562409111563) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 1035922479141093420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869853) (lf 7674701293364533772296) (lf 6241869853) (lf 6241869853)) (node (lf 3473717) (lf 999900283755282474) (lf 3473717) (lf 3473717))) (node (node (lf 10478164980977407000588) (lf 139646433034264) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13624713411) (lf 1026926274868412480) (lf 13624713411) (lf 13624713411)) (node (lf 15504007367) (lf 7969876222341210996748) (lf 15504007367) (lf 15504007367)) (node (lf 3440993) (lf 7969885260326791331908) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335435) (lf 136347495104523) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 1035913683048071196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 9372063008604333998182) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 7453277321781414592534) (lf 16712130743) (lf 16712130743))) (node (node (lf 95118293049477) (lf 1035927976698888203) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 125351037239336) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882133) (lf 6051207670890045292552) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195157) (lf 999900283352629284) (lf 3195157) (lf 3195157))) (node (node (lf 1946329093) (lf 1117018061242564708) (lf 1946329093) (lf 1946329093)) (node (lf 12953559197) (lf 100062001168438) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701911) (lf 8191327221019652587528) (lf 69825498701911) (lf 69825498701911)) (node (lf 3350935) (lf 999900284157935664) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 1035947767908483096) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 126450683002952) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040878251) (lf 8191029990041315360788) (lf 16040878251) (lf 16040878251)) (lf 3342703))) (node (node (node (lf 10000343173) (lf 981870490002604060) (lf 10000343173) (lf 10000343173)) (node (lf 3020251171) (lf 1035922479140667432) (lf 3020251171) (lf 3020251171)) (node (lf 6510223433) (lf 1103492969715548186) (lf 6510223433) (lf 6510223433)) (node (lf 1810621) (lf 7674737329858134196246) (lf 1810621) (lf 1810621))) (node (node (lf 1302667) (lf 116557292945492) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 864785691287486508) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769369) (lf 828752500516749320) (lf 66526963769369) (lf 66526963769369)) (node (lf 3375389) (lf 7453250308979743342630) (lf 3375389) (lf 3375389))) (node (node (lf 84023517438318590189256710) (lf 116553870016536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200686117023) (lf 981884780768084022) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457348696) (lf 8781316788803793485836) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457353) (lf 891817192172601406) (lf 3457353) (lf 3457353))) (node (node (lf 12953313437) (lf 954848888546983964) (lf 12953313437) (lf 12953313437)) (node (lf 98531217785703672605851654) (lf 1144050653250650184) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503584176538181550126) (lf 7969741118750436147220) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3187075))) (node (node (node (lf 1368199) (lf 9060483112) (lf 1368199) (lf 1368199)) (node (lf 11068532857727317475340) (lf 981890277923356712) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1744981) (lf 134704134553680) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 7969786158045244817434) (lf 3162371) (lf 3162371))) (node (node (lf 5436219409) (lf 9328918614) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091763) (lf 954857685445673004) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765570287405265141786) (lf 7453250292487068925960) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162411) (lf 7969849215037097885734) (lf 3162411) (lf 3162411))) (node (node (lf 2080612379) (lf 981884780365135896) (lf 2080612379) (lf 2080612379)) (node (lf 12953575613) (lf 1035933474257174592) (lf 12953575613) (lf 12953575613)) (node (lf 59930162274341) (lf 7453223273088327909388) (lf 59930162274341) (lf 59930162274341)) (node (lf 3539285) (lf 936859785516154954) (lf 3539285) (lf 3539285))) (node (node (lf 12013838499) (lf 7822239228152575868956) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 9372062998708729348180) (lf 48933166948361) (lf 48933166948361)) (node (lf 1712305) (lf 7305793440084505690132) (lf 1712305) (lf 1712305)) (lf 9060024331)))) (node (node (node (node (lf 548883) (lf 119852807421959) (lf 548883) (lf 548883)) (node (lf 125355399856260) (lf 9371900838335818137628) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249052440094292082700) (lf 9371972930014716657754) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 8523817079) (lf 6494001593950499291158) (lf 8523817079) (lf 8523817079))) (node (node (lf 352267) (lf 100064618414134) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 1144030862041055272) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 6124985639985762959368) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 828759099465662500) (lf 3178765) (lf 3178765))) (node (node (lf 12013723795) (lf 1144034161448697946) (lf 12013723795) (lf 12013723795)) (node (lf 12886417590) (lf 9150611975841031946284) (lf 12886417590) (lf 12886417590)) (node (lf 761941) (lf 7674728314962298044424) (lf 761941) (lf 761941)) (node (lf 3408183) (lf 7453376411968333201450) (lf 3408183) (lf 3408183))) (node (node (lf 12684861595) (lf 1026937269984591896) (lf 12684861595) (lf 12684861595)) (node (lf 14161600707) (lf 9150620994035402981440) (lf 14161600707) (lf 14161600707)) (node (lf 16040911015) (lf 7969903243938975268876) (lf 16040911015) (lf 16040911015)) (node (lf 3342691) (lf 8781623064364780814404) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1597603) (lf 774704900767711243) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652230) (lf 9150611967044938924060) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448519) (lf 134702523547656) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 891813891356016662) (lf 2039929) (lf 2039929))) (node (node (lf 774704907479523466) (lf 105562176749632) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8781505959783715651750) (lf 1035953265466703912) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348761) (lf 828744803935240200) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227927) (lf 7305793448880598712356) (lf 3227927) (lf 3227927))) (node (node (lf 117108525670547) (lf 1144040757645852683) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592311) (lf 1144014369366540342) (lf 4362592311) (lf 4362592311)) (node (lf 69825364451415) (lf 6051198665889813790732) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506497) (lf 7969849220534656024624) (lf 3506497) (lf 3506497))) (node (node (lf 6375596055) (lf 126450683084824) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276495052932) (lf 1026940568519524424) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15973761194) (lf 6493992585651732906004) (lf 15973761194) (lf 15973761194)) (lf 3424627))) (node (node (node (lf 11074117765) (lf 1116978477548142603) (lf 11074117765) (lf 11074117765)) (node (lf 783720904639398026) (lf 100060390408232) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 1103500666968145956) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640414) (lf 7969930271034297679894) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1433735) (lf 116557561462868) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 8412580083304722071596) (lf 12282388643) (lf 12282388643)) (node (lf 16644776148) (lf 7453223270889304653832) (lf 16644776148) (lf 16644776148)) (node (lf 3195173) (lf 7453277330577507614758) (lf 3195173) (lf 3195173))) (node (node (lf 100065692762246) (lf 125351036780568) (lf 100065692762246) (lf 100065692762246)) (node (lf 1144019871287656622) (lf 1026920777310273590) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6913040483) (lf 6493929530858903093260) (lf 6913040483) (lf 6913040483)) (node (lf 3391821) (lf 999903583229689918) (lf 3391821) (lf 3391821))) (node (node (lf 12886196380) (lf 1026906483658653724) (lf 12886196380) (lf 12886196380)) (node (lf 1035941177349128326) (lf 1035944469373567060) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958095) (lf 828759098391920660) (lf 1958095) (lf 1958095)) (lf 3416479))) (node (node (node (lf 40133852209157) (lf 126453166161960) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292621) (lf 1116998268757737512) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544182333624451366932) (lf 1103496271069052996) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3252619) (lf 936849887898239002) (lf 3252619) (lf 3252619))) (node (node (lf 14026940557) (lf 126452897726550) (lf 14026940557) (lf 14026940557)) (node (lf 135802505339063) (lf 9371900847131911159852) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066907) (lf 7453277314084833198088) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326251) (lf 7674737338654227218470) (lf 3326251) (lf 3326251))) (node (node (lf 6107127827) (lf 105557948629016) (lf 6107127827) (lf 6107127827)) (node (lf 106115557171377) (lf 8412670166292385923136) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134568224772871192612) (lf 828755799320117260) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3490135) (lf 1071971072872398928) (lf 3490135) (lf 3490135))) (node (node (lf 15235080355) (lf 8486322014807327686684) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 1117012562409111638) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 7674737328758622568468) (lf 811091) (lf 811091)) (lf 85763786211339)))) (node (node (node (node (lf 1138821) (lf 9060483096) (lf 1138821) (lf 1138821)) (node (lf 30239321546787) (lf 1035913683047989276) (lf 30239321546787) (lf 30239321546787)) (node (lf 1695823) (lf 1035953265466703968) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 7969741119849947774998) (lf 8523800679) (lf 8523800679))) (node (node (lf 1400971) (lf 100064886964278) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 126450683002920) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 7010429355525432049672) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 7674638258362913259556) (lf 3293453) (lf 3293453))) (node (node (lf 7748434236364146507923) (lf 126450683084811) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 9372062976718496792620) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 7674737322161552801800) (lf 14832853149) (lf 14832853149)) (node (lf 3391803) (lf 8191264189316566958122) (lf 3391803) (lf 3391803))) (node (node (lf 121506572230797) (lf 119852807929880) (lf 121506572230797) (lf 121506572230797)) (node (lf 8338874188302428700867) (lf 981901273039798344) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 5682272796012252938260) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457381) (lf 8781623065464292442182) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1409359877) (lf 864776894657298443) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 819749693805658152) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972619) (lf 1103496267042521096) (lf 14966972619) (lf 14966972619)) (node (lf 25233924184) (lf 999900282413105174) (lf 25233924184) (lf 25233924184))) (node (node (lf 253963) (lf 9328836680) (lf 253963) (lf 253963)) (node (lf 91880723694654925561987088) (lf 1144040757645852712) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287332425) (lf 7969669054559328321544) (lf 53332287332425) (lf 53332287332425)) (node (lf 3408153) (lf 7674737337554715590692) (lf 3408153) (lf 3408153))) (node (node (lf 116558232961156) (lf 981870486713761816) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956063) (lf 8412670160794827784246) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699612319) (lf 828743704692031500) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162439) (lf 7674737344151785357360) (lf 3162439) (lf 3162439))) (node (node (lf 1564831) (lf 1117018059967332376) (lf 1564831) (lf 1564831)) (node (lf 47833655337027) (lf 126450683084872) (lf 47833655337027) (lf 47833655337027)) (node (lf 893029) (lf 7453223277486374420500) (lf 893029) (lf 893029)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 105557411561483) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 100062001020968) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 1103496269055787046) (lf 6107619411) (lf 6107619411)) (node (lf 140204310388959) (lf 6272640667264605274138) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1695919) (lf 1035944469373550603) (lf 1695919) (lf 1695919)) (node (lf 2523156) (lf 94563771940908) (lf 2523156) (lf 2523156)) (node (lf 1794139) (lf 828753600028393480) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 891813892429758502) (lf 3227943) (lf 3227943))) (node (node (lf 48929945346069) (lf 94562832187416) (lf 48929945346069) (lf 48929945346069)) (node (lf 1144019320927797406) (lf 8486529194683838267446) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1876195) (lf 7453160222693544607756) (lf 1876195) (lf 1876195)) (node (lf 3539277) (lf 972885284000301124) (lf 3539277) (lf 3539277))) (node (node (lf 1335331) (lf 6715389547731715719196) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 1026937269984690260) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718383) (lf 855785094202769428) (lf 17114718383) (lf 17114718383)) (lf 3539325))) (node (node (node (lf 79791760533807327459983364) (lf 819749699509993516) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 119852807815208) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530389) (lf 1103500669920936016) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326211) (lf 7453367395972985421850) (lf 3326211) (lf 3326211))) (node (node (lf 1450129) (lf 139647037456470) (lf 1450129) (lf 1450129)) (node (lf 105015642841255) (lf 1035922479141011500) (lf 105015642841255) (lf 105015642841255)) (node (lf 999920078253867162) (lf 891813890416492552) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522861) (lf 7969930279830390702118) (lf 3522861) (lf 3522861))) (node (node (lf 711654513434574986) (lf 1035933474257109016) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1597507) (lf 105559559422016) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 7453277316283856453644) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440987) (lf 7453376422963449479230) (lf 3440987) (lf 3440987))) (node (node (lf 2751766563) (lf 9150449837458353291292) (lf 2751766563) (lf 2751766563)) (node (lf 13893198019) (lf 136347495694422) (lf 13893198019) (lf 13893198019)) (node (lf 2007219) (lf 7969930269934786052116) (lf 2007219) (lf 2007219)) (lf 94560952975371))))) (node (node (node (node (node (lf 155653) (lf 9060286488) (lf 155653) (lf 155653)) (node (lf 6778363941) (lf 1026906483658915868) (lf 6778363941) (lf 6778363941)) (node (lf 7315529803) (lf 1144040757645852758) (lf 7315529803) (lf 7315529803)) (node (lf 1859763) (lf 6125057705276382412822) (lf 1859763) (lf 1859763))) (node (node (lf 79174032212100) (lf 94564442800139) (lf 79174032212100) (lf 79174032212100)) (node (lf 846771849111306380) (lf 139646433034280) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510330671253) (lf 828739306377019400) (lf 121510330671253) (lf 121510330671253)) (node (lf 3383707) (lf 828753601907441700) (lf 3383707) (lf 3383707))) (node (node (lf 1812111379) (lf 1026940568519524363) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 8486484153190006341676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321755) (lf 1071957875511640072) (lf 6510321755) (lf 6510321755)) (node (lf 3375413) (lf 909828291207708714) (lf 3375413) (lf 3375413))) (node (node (lf 15944730714125) (lf 125351037042712) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644392003) (lf 8412697187890150195264) (lf 6644392003) (lf 6644392003)) (node (lf 61029808136231) (lf 999900281742016524) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342687) (lf 8781560010671462629438) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335431) (lf 126452897726488) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 9150566931048665137180) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214727) (lf 1144050653250650208) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 8191120063133374562326) (lf 7986667575) (lf 7986667575))) (node (node (lf 3020136461) (lf 1026920779659116598) (lf 3020136461) (lf 3020136461)) (node (lf 16040468655) (lf 1035947767908483112) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 7969660047360073564168) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 909828290805055524) (lf 3293455) (lf 3293455))) (node (node (lf 1946361877) (lf 139647305891936) (lf 1946361877) (lf 1946361877)) (node (lf 172627486654490) (lf 954863182198407222) (lf 172627486654490) (lf 172627486654490)) (node (lf 53332690034767) (lf 7969903241739952013320) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162431) (lf 909828291610361904) (lf 3162431) (lf 3162431))) (node (node (lf 14832345229) (lf 139646433148952) (lf 14832345229) (lf 14832345229)) (node (lf 55531042054213) (lf 119852807929928) (lf 55531042054213) (lf 55531042054213)) (node (lf 2040037) (lf 7010438369321756573716) (lf 2040037) (lf 2040037)) (lf 3260783))) (node (node (node (lf 4630618117) (lf 85767678558219) (lf 4630618117) (lf 4630618117)) (node (lf 1333091880732491784) (lf 981879282806915112) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1712209) (lf 1103496267310956556) (lf 1712209) (lf 1712209)) (node (lf 893021) (lf 7674728322658879438870) (lf 893021) (lf 893021))) (node (node (lf 1302673) (lf 136348502523976) (lf 1302673) (lf 1302673)) (node (lf 11879702701) (lf 819749696624312364) (lf 11879702701) (lf 11879702701)) (node (lf 66526426865689) (lf 6125057697579801018376) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244315) (lf 8191327236412815376420) (lf 3244315) (lf 3244315))) (node (node (lf 47830836387863) (lf 100059182333976) (lf 47830836387863) (lf 47830836387863)) (node (lf 96114251527134608588390430) (lf 1035927976699150390) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1144036915530023070) (lf 7674512144379207122956) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3342663) (lf 7969930285327948841008) (lf 3342663) (lf 3342663))) (node (node (lf 12819095703) (lf 774704900767809564) (lf 12819095703) (lf 12819095703)) (node (lf 56630151012419) (lf 1144039658134208584) (lf 56630151012419) (lf 56630151012419)) (node (lf 69826438291503) (lf 7305658332095684329492) (lf 69826438291503) (lf 69826438291503)) (lf 3473785))) (node (node (node (lf 581639) (lf 5771689995) (lf 581639) (lf 581639)) (node (lf 59926672416781) (lf 105557948629032) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698569923) (lf 1103500667773452336) (lf 14698569923) (lf 14698569923)) (node (lf 140204243271870) (lf 7453250302382673575962) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 5435957261) (lf 119856096297046) (lf 5435957261) (lf 5435957261)) (node (lf 1396180759832092710) (lf 1116987273641525292) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 12765570287955625000986) (lf 7674593206973476683784) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3408169) (lf 1071957877524906022) (lf 3408169) (lf 3408169))) (node (node (lf 10330573011789929414664) (lf 1116987273641295896) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 21475369008) (lf 105558888218688) (lf 21475369008) (lf 21475369008)) (node (lf 1859747) (lf 7010456379322219577356) (lf 1859747) (lf 1859747)) (node (lf 3424597) (lf 972886383511928902) (lf 3424597) (lf 3424597))) (node (node (lf 6644097059) (lf 8486276978811053899804) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964745) (lf 9150611997831264501844) (lf 48933166964745) (lf 48933166964745)) (node (lf 1958097) (lf 999900282278887444) (lf 1958097) (lf 1958097)) (lf 3506559)))) (node (node (node (node (lf 286731) (lf 9060401176) (lf 286731) (lf 286731)) (node (lf 94569074278532) (lf 8412670146501176623132) (lf 94569074278532) (lf 94569074278532)) (node (lf 7315529797) (lf 1117012562409160794) (lf 7315529797) (lf 7315529797)) (node (lf 2007269) (lf 7305649325995941199894) (lf 2007269) (lf 2007269))) (node (node (lf 1138699) (lf 1116987273641295883) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 1026937269984591912) (lf 3288719399) (lf 3288719399)) (node (lf 9003002017000365523092) (lf 7969624018563054534664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260681) (lf 828755800930730020) (lf 3260681) (lf 3260681))) (node (node (lf 12013707411) (lf 1117012563684425818) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1116987273641721900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321749) (lf 7969849198544423469064) (lf 6510321749) (lf 6510321749)) (node (lf 3506485) (lf 7453340383171314171946) (lf 3506485) (lf 3506485))) (node (node (lf 1279072873654419468) (lf 116554004594712) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 14161584323) (lf 1116998268757999680) (lf 14161584323) (lf 14161584323)) (node (lf 15504007335) (lf 7674737324360576057356) (lf 15504007335) (lf 15504007335)) (node (lf 3490145) (lf 8781541999571487998020) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597579) (lf 139647305891864) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 1116978477548699676) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 1103458883646619656) (lf 7449731143) (lf 7449731143)) (node (lf 17114783975) (lf 7969786155846221561878) (lf 17114783975) (lf 17114783975))) (node (node (lf 6346382602072256233604) (lf 1116992772206690358) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 126450683084840) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603545) (lf 6124994647185017716744) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277077) (lf 1071957877390688292) (lf 3277077) (lf 3277077))) (node (node (lf 5704491029) (lf 1144039658134208519) (lf 5704491029) (lf 5704491029)) (node (lf 12684992669) (lf 1026920777310076982) (lf 12684992669) (lf 12684992669)) (node (lf 53332690001951) (lf 8781623031379431981064) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375425) (lf 1071957878195994672) (lf 3375425) (lf 3375425))) (node (node (lf 4228112411) (lf 1117012562409111576) (lf 4228112411) (lf 4228112411)) (node (lf 125358554259650) (lf 136347495612488) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040681643) (lf 7453178241490100633620) (lf 16040681643) (lf 16040681643)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 85768349646859) (lf 11074084997) (lf 11074084997)) (node (lf 10994466657705893576714) (lf 1116987273641295912) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 53331750363153) (lf 134702523777060) (lf 53331750363153) (lf 53331750363153)) (node (lf 16376365244) (lf 7969885235038023893014) (lf 16376365244) (lf 16376365244))) (node (node (lf 1433739) (lf 116557561380948) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 864785692227010604) (lf 11879686289) (lf 11879686289)) (node (lf 66526426767385) (lf 7010501413119470108680) (lf 66526426767385) (lf 66526426767385)) (node (lf 3440925) (lf 7969759143044550311974) (lf 3440925) (lf 3440925))) (node (node (lf 84023517546408279781031942) (lf 5771690008) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200551833775) (lf 8412697182392592056374) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401457315920) (lf 5682272791614206427148) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490121) (lf 909831590682116158) (lf 3490121) (lf 3490121))) (node (node (lf 12953297041) (lf 85767678656540) (lf 12953297041) (lf 12953297041)) (node (lf 98531217821735768226848774) (lf 981901273039814740) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13503584176538181550126) (lf 6494019607249497178132) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3219847))) (node (node (node (lf 1630343) (lf 6442778635) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786243596) (lf 105559559241768) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 46734814781461) (lf 134704671424600) (lf 46734814781461) (lf 46734814781461)) (node (lf 3187075) (lf 882806692369694746) (lf 3187075) (lf 3187075))) (node (node (lf 9731940489) (lf 125351037157383) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 8412670155297269645356) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350219) (lf 7969759126551875895304) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195179) (lf 7305793449980110340134) (lf 3195179) (lf 3195179))) (node (node (lf 6107144219) (lf 1026920777309929496) (lf 6107144219) (lf 6107144219)) (node (lf 106115691389105) (lf 1116998268757803072) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603340847750594628) (lf 7969732107153134878732) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3359063) (lf 1071967774337515594) (lf 3359063) (lf 3359063))) (node (node (lf 15235063971) (lf 819740899860201500) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852041) (lf 119853210615894) (lf 48933703852041) (lf 48933703852041)) (node (lf 15973613744) (lf 7453367392674450538516) (lf 15973613744) (lf 15973613744)) (lf 100064618266635)))) (node (node (node (node (lf 548899) (lf 119855827861528) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 981870486714236956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124504285802479628) (lf 9150621008329054142554) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 8121147495) (lf 828753600967917590) (lf 8121147495) (lf 8121147495))) (node (node (lf 614411) (lf 954863185621057590) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 119852807929896) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 6272559592575707807752) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 7231916400593078714404) (lf 3195149) (lf 3195149))) (node (node (lf 14161207443) (lf 125351037239307) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 9371972904725949218860) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241820701) (lf 7969876220142187741192) (lf 6241820701) (lf 6241820701)) (node (lf 3424567) (lf 7969885246033140170794) (lf 3424567) (lf 3424567))) (node (node (lf 14832345243) (lf 1035944469373550616) (lf 14832345243) (lf 14832345243)) (node (lf 15235342531) (lf 9371981922920320254016) (lf 15235342531) (lf 15235342531)) (node (lf 16577781959) (lf 8191264172823892541452) (lf 16577781959) (lf 16577781959)) (node (lf 3375461) (lf 7969930297422576746566) (lf 3375461) (lf 3375461)))) (node (node (node (lf 7158066364012550996100) (lf 774704907143184412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 9371972895929856196636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966989007) (lf 1103489669972656136) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161176) (lf 909828289865531414) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 774704907278172292) (lf 105559559241739) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1450033) (lf 1117018059967332392) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 7010438362724686807048) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277079) (lf 7674728330355460833316) (lf 3277079) (lf 3277079))) (node (node (lf 117108525670533) (lf 774704900767711256) (lf 117108525670533) (lf 117108525670533)) (node (lf 8523358271) (lf 954863182332723254) (lf 8523358271) (lf 8523358271)) (node (lf 69825364451407) (lf 6124985642184786214924) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522881) (lf 7305793455477668479024) (lf 3522881) (lf 3522881))) (node (node (lf 6375858207) (lf 136347495694360) (lf 6375858207) (lf 6375858207)) (node (lf 125358554259588) (lf 1117012562409111624) (lf 125358554259588) (lf 125358554259588)) (node (lf 15973564586) (lf 828752501322055700) (lf 15973564586) (lf 15973564586)) (lf 3473779))) (node (node (node (lf 13221601413) (lf 1144000075715018763) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 954863182198259752) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 134702523793446) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640382) (lf 8191327228716233981974) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1695879) (lf 1026937269984591883) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 8486367059599694495788) (lf 12282388627) (lf 12282388627)) (node (lf 16644776148) (lf 7674584199774221926408) (lf 16644776148) (lf 16644776148)) (node (lf 3227941) (lf 7969786164642314584102) (lf 3227941) (lf 3227941))) (node (node (lf 100066162565254) (lf 126450682626072) (lf 100066162565254) (lf 100066162565254)) (node (lf 1144019871287656606) (lf 1035927976699232310) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6913024067) (lf 828744804203675660) (lf 6913024067) (lf 6913024067)) (node (lf 3440973) (lf 891820490707484740) (lf 3440973) (lf 3440973))) (node (node (lf 105563720745104) (lf 1035913683047612444) (lf 105563720745104) (lf 105563720745104)) (node (lf 126457193447558) (lf 1117009263874195540) (lf 126457193447558) (lf 126457193447558)) (node (lf 1958063) (lf 7305703368091958116372) (lf 1958063) (lf 1958063)) (lf 3441021))) (node (node (node (lf 40133852274697) (lf 136348502523944) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915460059301) (lf 1144019866924613672) (lf 103915460059301) (lf 103915460059301)) (node (lf 12544200348022960848916) (lf 1103500669115629636) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3260675) (lf 972878684917268506) (lf 3260675) (lf 3260675))) (node (node (lf 1187977) (lf 126450683002891) (lf 1187977) (lf 1187977)) (node (lf 101717107859607) (lf 981879282807259180) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 7969786148149640167432) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391789) (lf 7969885243834116915238) (lf 3391789) (lf 3391789))) (node (node (lf 85232590831888008332066826) (lf 105558888153112) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559217) (lf 8486457142587358347328) (lf 12953559217) (lf 12953559217)) (node (lf 1603340847750348836) (lf 7453250294686092181516) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3539287) (lf 999917876880851032) (lf 3539287) (lf 3539287))) (node (node (lf 12013887651) (lf 864776895194464284) (lf 12013887651) (lf 12013887651)) (node (lf 6107553867) (lf 1144034160575987798) (lf 6107553867) (lf 6107553867)) (node (lf 203417570787410) (lf 7969885233938512265236) (lf 203417570787410) (lf 203417570787410)) (lf 85771235328024)))) (node (node (node (node (lf 1204357) (lf 6442647563) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 1116978477548617756) (lf 56627600613411) (lf 56627600613411)) (node (lf 5436465227) (lf 1117018059967332448) (lf 5436465227) (lf 5436465227)) (node (lf 8523800663) (lf 6494019608349008805910) (lf 8523800663) (lf 8523800663))) (node (node (lf 1663115) (lf 981884783385329718) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 136347495612456) (lf 7449600047) (lf 7449600047)) (node (lf 65426780905495) (lf 7231790284410349322248) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162383) (lf 7969786163542802956324) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 136348502524000) (lf 1220629) (lf 1220629)) (node (lf 16644571321) (lf 864791189785149494) (lf 16644571321) (lf 16644571321)) (node (lf 14832803997) (lf 7969885227341442498568) (lf 14832803997) (lf 14832803997)) (node (lf 3440955) (lf 8781559999676346351658) (lf 3440955) (lf 3440955))) (node (node (lf 10537312397) (lf 6443155480) (lf 10537312397) (lf 10537312397)) (node (lf 1613893) (lf 116554675683400) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 6051207677487115059220) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506533) (lf 8191327260602071187536) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483101701) (lf 85770967253020) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 864785690750451752) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 1103500665089097736) (lf 16040714443) (lf 16040714443)) (node (lf 16712130777) (lf 7305766419586253045782) (lf 16712130777) (lf 16712130777))) (node (node (lf 647199) (lf 119855827861576) (lf 647199) (lf 647199)) (node (lf 11215841098488869093392) (lf 1144050653250650152) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769429) (lf 8191029983444245594120) (lf 66526963769429) (lf 66526963769429)) (node (lf 3424537) (lf 7969885242734605287460) (lf 3424537) (lf 3424537))) (node (node (lf 954848892909928580) (lf 1026906483658555416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228309039) (lf 8486457137089800208438) (lf 4228309039) (lf 4228309039)) (node (lf 139652943790286) (lf 7010429357724455305228) (lf 139652943790286) (lf 139652943790286)) (node (lf 3211591) (lf 7969885249331675054128) (lf 3211591) (lf 3211591))) (node (node (lf 1826975) (lf 1144039658134208536) (lf 1826975) (lf 1826975)) (node (lf 56629748359235) (lf 136347495694408) (lf 56629748359235) (lf 56629748359235)) (node (lf 7315693613) (lf 7674584206371291693076) (lf 7315693613) (lf 7315693613)) (lf 3375481))) (node (node (node (lf 1105927) (lf 9060286504) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 1026920777309929512) (lf 59926403964965) (lf 59926403964965)) (node (lf 6107586627) (lf 1103500667102363686) (lf 6107586627) (lf 6107586627)) (node (lf 140204310388927) (lf 828753601236353050) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7600842271574581133446) (lf 1117009263874179083) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 20669825044) (lf 981879282807144492) (lf 20669825044) (lf 20669825044)) (node (lf 52232909905947) (lf 7010510420318724866056) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260711) (lf 909828290939273254) (lf 3260711) (lf 3260711))) (node (node (lf 48929945346057) (lf 954857684640038936) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581121) (lf 9371972910223507357750) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 7674521151578461880332) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 999906881764573252) (lf 3178833) (lf 3178833))) (node (node (lf 2617548835) (lf 774704902646890524) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964805) (lf 1035944469373648980) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114718439) (lf 891813891221798932) (lf 17114718439) (lf 17114718439)) (lf 3359103))) (node (node (node (lf 79791760605864921497911300) (lf 864785690750451723) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915728511117) (lf 6443040808) (lf 103915728511117) (lf 103915728511117)) (node (lf 117112149942421) (lf 5460866824533992112136) (lf 117112149942421) (lf 117112149942421)) (node (lf 3350935) (lf 7453376403172240179226) (lf 3350935) (lf 3350935))) (node (node (lf 1712273) (lf 139646433148939) (lf 1712273) (lf 1712273)) (node (lf 105015642841239) (lf 1116987273641639980) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253801626) (lf 909828288926007304) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178801) (lf 8191327237512327004198) (lf 3178801) (lf 3178801))) (node (node (lf 8043492070650799079562) (lf 1116998268757737496) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 1026926274868330560) (lf 4765294659) (lf 4765294659)) (node (lf 15369543845) (lf 882806691430170636) (lf 15369543845) (lf 15369543845)) (node (lf 3473755) (lf 7674737351848366751806) (lf 3473755) (lf 3473755))) (node (node (lf 3020234789) (lf 954848888547246108) (lf 3020234789) (lf 3020234789)) (node (lf 14698537163) (lf 1035953265466703958) (lf 14698537163) (lf 14698537163)) (node (lf 2023651) (lf 8191327227616722354196) (lf 2023651) (lf 2023651)) (lf 94567328481304))))) (node (node (node (node (node (lf 286725) (lf 116557292929048) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 1035913683047874588) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436432397) (lf 1144050653250650198) (lf 5436432397) (lf 5436432397)) (node (lf 1728691) (lf 6272631657866327261206) (lf 1728691) (lf 1728691))) (node (node (lf 79174032212100) (lf 94567328907308) (lf 79174032212100) (lf 79174032212100)) (node (lf 846773498580074636) (lf 116554004594728) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9003002018649834406084) (lf 7231754255613330292744) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178761) (lf 7305658340891777351716) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 1035947770123173978) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 9150566939844758159404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869909) (lf 7305766411889671651336) (lf 6241869909) (lf 6241869909)) (node (lf 3391797) (lf 936849888971980842) (lf 3391797) (lf 3391797))) (node (node (lf 1279072873654468628) (lf 126450682888216) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 97322144410151951708749891) (lf 8486484164185122619456) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13208400242012120989734) (lf 7453340366678639755276) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3375457) (lf 7969930293024530235454) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597575) (lf 126450682494987) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 9371927859933582409756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 9150621013826612281444) (lf 6375989323) (lf 6375989323)) (node (lf 17114800375) (lf 828759098526138390) (lf 17114800375) (lf 17114800375))) (node (node (lf 80999653353768227677749252) (lf 1026920779927552054) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 1117012562409111592) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 8781316786604770230280) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326223) (lf 936849888569327652) (lf 3326223) (lf 3326223))) (node (node (lf 1677893637) (lf 1035953265466703883) (lf 1677893637) (lf 1677893637)) (node (lf 21072527386) (lf 100061330079798) (lf 21072527386) (lf 21072527386)) (node (lf 69825498701915) (lf 7969930263337716285448) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244351) (lf 936849889374634032) (lf 3244351) (lf 3244351))) (node (node (lf 8117414155484147122316) (lf 119853210615832) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6778691653) (lf 6443155528) (lf 6778691653) (lf 6778691653)) (node (lf 16644882660) (lf 7305586274501646270484) (lf 16644882660) (lf 16644882660)) (lf 3285391))) (node (node (node (lf 2483200005) (lf 85771235803164) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 94564442800168) (lf 1400875) (lf 1400875)) (node (lf 5436465225) (lf 1103490770423824406) (lf 5436465225) (lf 5436465225)) (node (lf 25502253148) (lf 7969876227838769135638) (lf 25502253148) (lf 25502253148))) (node (node (lf 1433745) (lf 136348770959432) (lf 1433745) (lf 1433745)) (node (lf 12953460911) (lf 8412535047308448284716) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769417) (lf 6272631650169745866760) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277083) (lf 8781623046772594769956) (lf 3277083) (lf 3277083))) (node (node (lf 47832447000599) (lf 105557411561496) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200686117047) (lf 1116992771199778870) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690018385) (lf 7969660049559096819724) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408201) (lf 8191327243009885143088) (lf 3408201) (lf 3408201))) (node (node (lf 14966579351) (lf 819740897712603164) (lf 14966579351) (lf 14966579351)) (node (lf 56630687883331) (lf 1117019159478976584) (lf 56630687883331) (lf 56630687883331)) (node (lf 1648378493358686254) (lf 7453232284685629177876) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3506553))) (node (node (node (lf 1122439) (lf 119855827861544) (lf 1122439) (lf 1122439)) (node (lf 59926403915789) (lf 954868679756480552) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569875) (lf 134703329247300) (lf 14698569875) (lf 14698569875)) (node (lf 140204243140798) (lf 8781415875692177211418) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 3288473609) (lf 9060483158) (lf 3288473609) (lf 3288473609)) (node (lf 1396180759832092694) (lf 1144008871808401452) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 12765570287955624935450) (lf 7969741112153366380552) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3424553) (lf 7305766428382346068006) (lf 3424553) (lf 3424553))) (node (node (lf 1261056275853246472) (lf 100060390408216) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 106115691421881) (lf 105559559307328) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876069) (lf 7453178237092054122508) (lf 1876069) (lf 1876069)) (node (lf 3473749) (lf 999907981276201030) (lf 3473749) (lf 3473749))) (node (node (lf 11208532131) (lf 9150359765465805717532) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852101) (lf 9371972926716181774420) (lf 48933703852101) (lf 48933703852101)) (node (lf 1958065) (lf 7453340371076686266388) (lf 1958065) (lf 1958065)) (lf 3539327)))) (node (node (node (node (lf 548875) (lf 5771558923) (lf 548875) (lf 548875)) (node (lf 125355869642914) (lf 8486457122796149047324) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436383245) (lf 8486529214475047567450) (lf 5436383245) (lf 5436383245)) (node (lf 2007253) (lf 7453223278585886048278) (lf 2007253) (lf 2007253))) (node (node (lf 106507) (lf 1116987274916986924) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 1035944469373550632) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834291348) (lf 5534689829625983565832) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293449) (lf 7453250307880231714852) (lf 3293449) (lf 3293449))) (node (node (lf 14161191059) (lf 1144034161180262490) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1144008871808598060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794717) (lf 7305793433487435923464) (lf 794717) (lf 794717)) (node (lf 3522869) (lf 7969849217236121141290) (lf 3522869) (lf 3522869))) (node (node (lf 10537361557) (lf 981901273039798296) (lf 10537361557) (lf 10537361557)) (node (lf 15235326147) (lf 8486529200181396406336) (lf 15235326147) (lf 15235326147)) (node (lf 16577847527) (lf 7969885229540465754124) (lf 16577847527) (lf 16577847527)) (node (lf 3514795) (lf 7969903274725300846660) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 85764591550471) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 1144000075715575836) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 1103472077786349576) (lf 7449862223) (lf 7449862223)) (node (lf 17114783927) (lf 855785094336987158) (lf 17114783927) (lf 17114783927))) (node (node (lf 702640716170477700) (lf 105562176553024) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452263) (lf 136347495694376) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348809) (lf 6272568599774962565128) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162391) (lf 7453340379872779288612) (lf 3162391) (lf 3162391))) (node (node (lf 5704425477) (lf 1117019160485757030) (lf 5704425477) (lf 5704425477)) (node (lf 105565801250972) (lf 1035927976699035702) (lf 105565801250972) (lf 105565801250972)) (node (lf 69825498701855) (lf 5534689831825006821388) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408193) (lf 7305766433879904206896) (lf 3408193) (lf 3408193))) (node (node (lf 6375596059) (lf 1144034160575987736) (lf 6375596059) (lf 6375596059)) (node (lf 116561454579844) (lf 139646433149000) (lf 116561454579844) (lf 116561454579844)) (node (lf 15235375275) (lf 6125057704176870785044) (lf 15235375275) (lf 15235375275)) (lf 3359091))) (node (node (node (lf 13221568645) (lf 1026906486276390940) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 1144008871808172072) (lf 11745468587) (lf 11745468587)) (node (lf 12396644407632502259728) (lf 1103489671851704356) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2089087) (lf 7674755344256643710998) (lf 2089087) (lf 2089087))) (node (node (lf 1695883) (lf 981901273039798283) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 8043645201829859950636) (lf 12953460881) (lf 12953460881)) (node (lf 16644776148) (lf 7231862342004387381256) (lf 16644776148) (lf 16644776148)) (node (lf 3490077) (lf 828759099599880230) (lf 3490077) (lf 3490077))) (node (node (lf 819742003734659206) (lf 119852807553048) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200551833759) (lf 9150566945342316298294) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401323098192) (lf 6051207673089068548108) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195211) (lf 936853188446388286) (lf 3195211) (lf 3195211))) (node (node (lf 105563720745104) (lf 981870486713860124) (lf 105563720745104) (lf 105563720745104)) (node (lf 98531217821735768159698950) (lf 116554675699796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958119) (lf 7453250299084138692628) (lf 1958119) (lf 1958119)) (lf 3375485))) (node (node (node (lf 1122313) (lf 9328918568) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 1026926274868150312) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544200349672429731908) (lf 1103492972131467326) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3195139) (lf 891813891624452122) (lf 3195139) (lf 3195139))) (node (node (lf 1187981) (lf 125351037157387) (lf 1187981) (lf 1187981)) (node (lf 105015777091751) (lf 8486457131592242069548) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350171) (lf 828759097586614280) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244331) (lf 7674728331454972461094) (lf 3244331) (lf 3244331))) (node (node (lf 2080595987) (lf 1035927976698888216) (lf 2080595987) (lf 2080595987)) (node (lf 12953575609) (lf 954868679890862144) (lf 12953575609) (lf 12953575609)) (node (lf 1603340847750594596) (lf 828753600296828940) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3408215) (lf 972891881070067792) (lf 3408215) (lf 3408215))) (node (node (lf 11476983971) (lf 819740900531290140) (lf 11476983971) (lf 11476983971)) (node (lf 12101460473106039095364) (lf 1026940568519524438) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 974947) (lf 7674728321559367811092) (lf 974947) (lf 974947)) (lf 9060401163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807421963) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 85768350122012) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249124504285399777292) (lf 9371981937213971415130) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 8121147479) (lf 7305658333195195957270) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155211) (lf 954863185889493046) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 6443155496) (lf 7449468971) (lf 7449468971)) (node (lf 52232641470535) (lf 6493920521460625080328) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244301) (lf 7305703376888051138596) (lf 3244301) (lf 3244301))) (node (node (lf 12013756563) (lf 125353654517856) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 9150620983040286703660) (lf 136352328261814) (lf 136352328261814)) (node (lf 761885) (lf 8781532959386884407304) (lf 761885) (lf 761885)) (node (lf 3522871) (lf 7674755355251759988778) (lf 3522871) (lf 3522871))) (node (node (lf 103914386186389) (lf 1117009263874179096) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161633475) (lf 9372062987713613070400) (lf 14161633475) (lf 14161633475)) (node (lf 15503777959) (lf 8781559983183671934988) (lf 15503777959) (lf 15503777959)) (node (lf 3391845) (lf 8191291226307494019142) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1089541) (lf 819740903148535836) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 9150620974244193681436) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040730831) (lf 1103490769484300296) (lf 16040730831) (lf 16040730831)) (node (lf 25233924214) (lf 936849887629803542) (lf 25233924214) (lf 25233924214))) (node (node (lf 253969) (lf 116557292929096) (lf 253969) (lf 253969)) (node (lf 26941189365801) (lf 1144039658134208552) (lf 26941189365801) (lf 26941189365801)) (node (lf 48934106505241) (lf 7305586267904576503816) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293463) (lf 7969876235535350530084) (lf 3293463) (lf 3293463))) (node (node (lf 85771907383428) (lf 85766739034136) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823350956087) (lf 8043735279319965663286) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658223678075989245982) (lf 6272559594774731063308) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3547567) (lf 7969876242132420296752) (lf 3547567) (lf 3547567))) (node (node (lf 1302683) (lf 139646433230872) (lf 1302683) (lf 1302683)) (node (lf 1630279) (lf 1144034160575987784) (lf 1630279) (lf 1630279)) (node (lf 15168258218) (lf 7010501419716539875348) (lf 15168258218) (lf 15168258218)) (lf 3506547))) (node (node (node (lf 11074183301) (lf 100064618266664) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 100061329932328) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 1103490771497566246) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563509310) (lf 828752501724708890) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1433759) (lf 1026937272601968724) (lf 1433759) (lf 1433759)) (node (lf 100067571941522) (lf 9150449846254446313516) (lf 100067571941522) (lf 100067571941522)) (node (lf 2031833) (lf 7969732104954111623176) (lf 2031833) (lf 2031833)) (node (lf 3162407) (lf 855785095410728998) (lf 3162407) (lf 3162407))) (node (node (lf 819742003734659206) (lf 136347495235608) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1144019871287591070) (lf 1116992771199860790) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 13060754226330580041762) (lf 7231799293808627335180) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3457357) (lf 909834889216999492) (lf 3457357) (lf 3457357))) (node (node (lf 12886196368) (lf 1116978477548240924) (lf 12886196368) (lf 12886196368)) (node (lf 126457663250566) (lf 981901273442500692) (lf 126457663250566) (lf 126457663250566)) (node (lf 17114718439) (lf 7453277320681902964756) (lf 17114718439) (lf 17114718439)) (lf 3473789))) (node (node (node (lf 40134926082057) (lf 136347495235595) (lf 40134926082057) (lf 40134926082057)) (node (lf 95119232770189) (lf 116553870278696) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544200349672429617172) (lf 1103496271203270726) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3293443) (lf 999900282681540634) (lf 3293443) (lf 3293443))) (node (node (lf 11879456905) (lf 136348502523990) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669479) (lf 94564443144236) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 855785093397463048) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440941) (lf 7674755353052736733222) (lf 3440941) (lf 3440941))) (node (node (lf 120407194837147) (lf 981890277923356696) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526449) (lf 9150539929242110165056) (lf 12953526449) (lf 12953526449)) (node (lf 15369789637) (lf 7969759128750899150860) (lf 15369789637) (lf 15369789637)) (node (lf 3359067) (lf 1071975470918910040) (lf 3359067) (lf 3359067))) (node (node (lf 15235113123) (lf 864776896133988380) (lf 15235113123) (lf 15235113123)) (node (lf 6107521091) (lf 125351037239382) (lf 6107521091) (lf 6107521091)) (node (lf 2023669) (lf 8191246162823429537812) (lf 2023669) (lf 2023669)) (lf 9060024344)))) (node (node (node (node (lf 1335429) (lf 9328918552) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 1144000075715493916) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465223) (lf 1144039658134208608) (lf 5436465223) (lf 5436465223)) (node (lf 8523800631) (lf 7305676347593705472022) (lf 8523800631) (lf 8523800631))) (node (node (lf 1155085) (lf 981884783653765174) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 139646433148968) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151174) (lf 7305577260705321746440) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211535) (lf 855785095276511268) (lf 3211535) (lf 3211535))) (node (node (lf 1677893651) (lf 136347495694347) (lf 1677893651) (lf 1677893651)) (node (lf 4228210715) (lf 8043645207327418089526) (lf 4228210715) (lf 4228210715)) (node (lf 121510666338460) (lf 8191246156226359771144) (lf 121510666338460) (lf 121510666338460)) (node (lf 3473723) (lf 855785096081817648) (lf 3473723) (lf 3473723))) (node (node (lf 12684861589) (lf 125351037157400) (lf 12684861589) (lf 12684861589)) (node (lf 5704818755) (lf 1026937269984591944) (lf 5704818755) (lf 5704818755)) (node (lf 1892581) (lf 6124994653782087483412) (lf 1892581) (lf 1892581)) (node (lf 3457383) (lf 8781623070961850581072) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630585349) (lf 954848888546885643) (lf 4630585349) (lf 4630585349)) (node (lf 1333091880732508196) (lf 94562832187432) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14966972615) (lf 1103463281961631756) (lf 14966972615) (lf 14966972615)) (node (lf 16712130745) (lf 7453340372176197894166) (lf 16712130745) (lf 16712130745))) (node (node (lf 81605370723245044590002182) (lf 9060483144) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 819749695013699628) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332377) (lf 828747002958528520) (lf 53332287332377) (lf 53332287332377)) (node (lf 3490073) (lf 7674755351953225105444) (lf 3490073) (lf 3490073))) (node (node (lf 116558702747780) (lf 1035913683047514136) (lf 116558702747780) (lf 116558702747780)) (node (lf 4228309023) (lf 981884780365398070) (lf 4228309023) (lf 4228309023)) (node (lf 122610177917086) (lf 7231790286609372577804) (lf 122610177917086) (lf 122610177917086)) (node (lf 3227975) (lf 7674755358550294872112) (lf 3227975) (lf 3227975))) (node (node (lf 10671579287) (lf 1117019159478976536) (lf 10671579287) (lf 10671579287)) (node (lf 47834058006599) (lf 139646433230920) (lf 47834058006599) (lf 47834058006599)) (node (lf 892973) (lf 7969732111551181389844) (lf 892973) (lf 892973)) (lf 3408249))) (node (node (node (lf 73735) (lf 116557292929064) (lf 73735) (lf 73735)) (node (lf 59926403964941) (lf 1035927976698888232) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698586323) (lf 1103489672254357546) (lf 14698586323) (lf 14698586323)) (node (lf 140204310257855) (lf 7453232287984164061210) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1187857) (lf 1117009265149542484) (lf 1187857) (lf 1187857)) (node (lf 20669825044) (lf 94564443029548) (lf 20669825044) (lf 20669825044)) (node (lf 52232909840411) (lf 7231871349203642138632) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 936849888703545382) (lf 3309863) (lf 3309863))) (node (node (lf 48929945329673) (lf 94563771711512) (lf 48929945329673) (lf 48929945329673)) (node (lf 175926223028272) (lf 9150620988537844842550) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 7969669056758351577100) (lf 15369789603) (lf 15369789603)) (node (lf 3342673) (lf 1071964475802632260) (lf 3342673) (lf 3342673))) (node (node (lf 2885984291) (lf 7822194192156302082076) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 1117009263874277460) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718415) (lf 909828289731313684) (lf 17114718415) (lf 17114718415)) (lf 3383707))) (node (node (node (lf 79791760605869319544422404) (lf 954857688331354156) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 846773498580123812) (lf 125351037042728) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121510599237829) (lf 6051162634893771505672) (lf 121510599237829) (lf 121510599237829)) (node (lf 3449251) (lf 7674755346455666966554) (lf 3449251) (lf 3449251))) (node (node (lf 14027202705) (lf 139647305891926) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 1144008871808516140) (lf 105015642742935) (lf 105015642742935)) (node (lf 990912328639266970) (lf 936849886690279432) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211569) (lf 828759099868315690) (lf 3211569) (lf 3211569))) (node (node (lf 981871590655615114) (lf 116553870278680) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5033730115) (lf 1035933474257289280) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 909828289194442764) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490139) (lf 7969885257028256448574) (lf 3490139) (lf 3490139))) (node (node (lf 55528357437477) (lf 85767678918684) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698504387) (lf 1117018059967332438) (lf 14698504387) (lf 14698504387)) (node (lf 2023635) (lf 828747003898052630) (lf 2023635) (lf 2023635)) (lf 100064618266648))))) (node (node (node (node (node (lf 548869) (lf 116553869885451) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 1116978477548503068) (lf 125905692565667) (lf 125905692565667)) (node (lf 7315480645) (lf 1026940568519573594) (lf 7315480645) (lf 7315480645)) (node (lf 1108019663920054450) (lf 6493992586751244533782) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 9664798854) (lf 1035922481355735084) (lf 9664798854) (lf 9664798854)) (node (lf 1433647) (lf 981901273039798312) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 7453115184498247565320) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211529) (lf 7453232293481722200100) (lf 3211529) (lf 3211529))) (node (node (lf 10134659219) (lf 1035947767908483083) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1026915279752134700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761947) (lf 7453340364479616499720) (lf 761947) (lf 761947)) (node (lf 3424565) (lf 972878685991010346) (lf 3424565) (lf 3424565))) (node (node (lf 1279072873654468620) (lf 136347495497752) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13356277955) (lf 9150566950839874437184) (lf 13356277955) (lf 13356277955)) (node (lf 16040911075) (lf 7674728317161321299980) (lf 16040911075) (lf 16040911075)) (node (lf 3408225) (lf 7674737355146901635140) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1204363) (lf 136348502523928) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 1026906483659112476) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731147) (lf 9371981942711529554020) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 7305703369191469744150) (lf 16712130791) (lf 16712130791))) (node (node (lf 95118293082253) (lf 1035927978913873974) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 1144034160575987752) (lf 12819226795) (lf 12819226795)) (node (lf 48934106603593) (lf 5682272789415183171592) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178773) (lf 972878685588357156) (lf 3178773) (lf 3178773))) (node (node (lf 5704458261) (lf 1117018059967332363) (lf 5704458261) (lf 5704458261)) (node (lf 12953559213) (lf 981884780365283382) (lf 12953559213) (lf 12953559213)) (node (lf 53332690001999) (lf 8191291192222633558024) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309887) (lf 972878686393663536) (lf 3309887) (lf 3309887))) (node (node (lf 1302559) (lf 1026940568519524376) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 125351037157448) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040878283) (lf 7969669061156398088212) (lf 16040878283) (lf 16040878283)) (lf 3309935))) (node (node (node (lf 9463472261) (lf 981870486713761803) (lf 9463472261) (lf 9463472261)) (node (lf 3154485291) (lf 1026915279751708712) (lf 3154485291) (lf 3154485291)) (node (lf 53331750412361) (lf 1103492969447112726) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007229) (lf 7453376400973216923670) (lf 2007229) (lf 2007229))) (node (node (lf 1695889) (lf 139647037456456) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 8486322023603420708908) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287234073) (lf 6493992579054663139336) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293467) (lf 828755801064947750) (lf 3293467) (lf 3293467))) (node (node (lf 84022336846697872777953286) (lf 4832165912) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200686117039) (lf 1144014369366655030) (lf 140200686117039) (lf 140200686117039)) (node (lf 12986944728738600517712) (lf 8191020978444014092300) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424585) (lf 882809992917844030) (lf 3424585) (lf 3424585))) (node (node (lf 14966841503) (lf 85766739132444) (lf 14966841503) (lf 14966841503)) (node (lf 98530627489893313900199942) (lf 1144040757645852744) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1648386740299874350) (lf 7674593213570546450452) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3539321))) (node (node (node (lf 1237127) (lf 119856096297000) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786292772) (lf 105558888153128) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 981901281160872082) (lf 134703731900490) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140203706269886) (lf 7453277323980437848090) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 5435957257) (lf 6443155467) (lf 5435957257) (lf 5435957257)) (node (lf 1396180759362191382) (lf 954857684774584364) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 12765561280206010400794) (lf 6494019600652427411464) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3457321) (lf 7453340380972290916390) (lf 3457321) (lf 3457321))) (node (node (lf 1269787) (lf 100061329932312) (lf 1269787) (lf 1269787)) (node (lf 106115691421873) (lf 1026926274868215872) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930162520101) (lf 828752500785184780) (lf 59930162520101) (lf 59930162520101)) (node (lf 3490133) (lf 1071965575314260038) (lf 3490133) (lf 3490133))) (node (node (lf 11476967587) (lf 819740898920677404) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 9150621005030519259220) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040730801) (lf 7969849205141493235732) (lf 16040730801) (lf 16040730801)) (lf 9059893259)))) (node (node (node (node (lf 286739) (lf 9328836632) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 9150539909450900865052) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124504285802479684) (lf 9150612001129799385178) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 2023543) (lf 7969732112650693017622) (lf 2023543) (lf 2023543))) (node (node (lf 221195) (lf 1144008871808172043) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 1117009263874179112) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 6051198663690790535176) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326217) (lf 7969759141945038684196) (lf 3326217) (lf 3326217))) (node (node (lf 10403111059) (lf 1144034160575987723) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184567) (lf 8486529189186280128556) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321693) (lf 7453367386077380771848) (lf 6510321693) (lf 6510321693)) (node (lf 3359031) (lf 7453367404769078444074) (lf 3359031) (lf 3359031))) (node (node (lf 10537361549) (lf 116554675683352) (lf 10537361549) (lf 10537361549)) (node (lf 13624729795) (lf 9371972915721065496640) (lf 13624729795) (lf 13624729795)) (node (lf 16040911047) (lf 7674755338759085572108) (lf 16040911047) (lf 16040911047)) (node (lf 3539297) (lf 7969930296323065118788) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597587) (lf 85764591550475) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 8486529180390187106332) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448523) (lf 1103478674856214536) (lf 14027448523) (lf 14027448523)) (node (lf 16577781943) (lf 882806692101259286) (lf 16577781943) (lf 16577781943))) (node (node (lf 774698310208405636) (lf 105558888153099) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583343) (lf 139646433230888) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769431) (lf 6493929528659879837704) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211543) (lf 7969849213937586257956) (lf 3211543) (lf 3211543))) (node (node (lf 83418980732527781374738436) (lf 1117019159478976523) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564735) (lf 1116992771199664182) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 5682263784414951669772) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440961) (lf 7453340386469849055280) (lf 3440961) (lf 3440961))) (node (node (lf 4228112407) (lf 125351037239320) (lf 4228112407) (lf 4228112407)) (node (lf 125357547602052) (lf 119853210615880) (lf 125357547602052) (lf 125357547602052)) (node (lf 15973761226) (lf 6272631656766815633428) (lf 15973761226) (lf 15973761226)) (lf 3391859))) (node (node (node (lf 10000375941) (lf 1035913683047514123) (lf 10000375941) (lf 10000375941)) (node (lf 11611234467) (lf 864791188308672552) (lf 11611234467) (lf 11611234467)) (node (lf 14027440272) (lf 1103496268921569316) (lf 14027440272) (lf 14027440272)) (node (lf 69826438225983) (lf 7969903249436533407766) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302663) (lf 981901276328181844) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 864785692898099244) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1777876) (lf 7305649318299359805448) (lf 1777876) (lf 1777876)) (node (lf 3522845) (lf 7305703377987562766374) (lf 3522845) (lf 3522845))) (node (node (lf 86871553228934) (lf 6442778648) (lf 86871553228934) (lf 86871553228934)) (node (lf 864796144030826654) (lf 9371927874227233570870) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1859683) (lf 6272568601973985820684) (lf 1859683) (lf 1859683)) (node (lf 3342667) (lf 972881985465417790) (lf 3342667) (lf 3342667))) (node (node (lf 10604478608) (lf 85768349745180) (lf 10604478608) (lf 10604478608)) (node (lf 113263053914246) (lf 1026937269984608340) (lf 113263053914246) (lf 113263053914246)) (node (lf 2089199) (lf 7969759133148945661972) (lf 2089199) (lf 2089199)) (lf 3391869))) (node (node (node (lf 22541666164741) (lf 126450682626059) (lf 22541666164741) (lf 22541666164741)) (node (lf 103915728511147) (lf 1035933474257109032) (lf 103915728511147) (lf 103915728511147)) (node (lf 12544200349672429731860) (lf 1103490773510832196) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3227907) (lf 909828290133966874) (lf 3227907) (lf 3227907))) (node (node (lf 11879456909) (lf 125353654517846) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 9150539918246993887276) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066955) (lf 7305703361494888349704) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309867) (lf 7969876236634862157862) (lf 3309867) (lf 3309867))) (node (node (lf 6107160603) (lf 1116992771199516696) (lf 6107160603) (lf 6107160603)) (node (lf 12953575601) (lf 954868680561950784) (lf 12953575601) (lf 12953575601)) (node (lf 1603336999258325028) (lf 7453232280287582666764) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424599) (lf 999913478834339920) (lf 3424599) (lf 3424599))) (node (node (lf 12013854883) (lf 8412535038512355262492) (lf 12013854883) (lf 12013854883)) (node (lf 12101460473106039095304) (lf 1035947767908483158) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 974931) (lf 7969876226739257507860) (lf 974931) (lf 974931)) (lf 136348770959367)))) (node (node (node (node (lf 1106053) (lf 119856096296984) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1026906483659030556) (lf 1368103) (lf 1368103)) (node (lf 12249124504285802430476) (lf 9372063002007264231514) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 8121147447) (lf 7453232285785140805654) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269899) (lf 100064618528822) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 125351037157416) (lf 4228243495) (lf 4228243495)) (node (lf 47834326425623) (lf 828743704423596040) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260685) (lf 7453277329477995986980) (lf 3260685) (lf 3260685))) (node (node (lf 14161240211) (lf 126452897726560) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 9371981911925203976236) (lf 16644513974) (lf 16644513974)) (node (lf 14832853205) (lf 7453376393276635529224) (lf 14832853205) (lf 14832853205)) (node (lf 3359035) (lf 7969903260431649685546) (lf 3359035) (lf 3359035))) (node (node (lf 103914386186381) (lf 1144030862041055256) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235375299) (lf 116554004594760) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 7969930265536739541004) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424613) (lf 8191327255104513048646) (lf 3424613) (lf 3424613)))) (node (node (node (lf 872488965) (lf 819740903416971292) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 9372062967922403770396) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198023) (lf 1103492968507588616) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161176) (lf 972878684648833046) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 385041) (lf 9060401224) (lf 385041) (lf 385041)) (node (lf 35737416605737) (lf 1117019159478976552) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426882073) (lf 7453160220494521352200) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326231) (lf 8191237164420267802660) (lf 3326231) (lf 3326231))) (node (node (lf 116558702747794) (lf 85767678558232) (lf 116558702747794) (lf 116558702747794)) (node (lf 69823350956079) (lf 954863183003811894) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202699612367) (lf 6493920523659648335884) (lf 140202699612367) (lf 140202699612367)) (node (lf 3457347) (lf 7453376415266868084784) (lf 3457347) (lf 3457347))) (node (node (lf 1302679) (lf 1035953265466703896) (lf 1302679) (lf 1302679)) (node (lf 43435608825923) (lf 125351037239368) (lf 43435608825923) (lf 43435608825923)) (node (lf 130857051963562) (lf 7305649324896429572116) (lf 130857051963562) (lf 130857051963562)) (lf 3539315))) (node (node (node (lf 13221666949) (lf 100059182333963) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 981884780365135912) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933443) (lf 1103492970520854566) (lf 5704933443) (lf 5704933443)) (node (lf 1720444884026638398) (lf 7453223280784909303834) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1695903) (lf 1035944471588290644) (lf 1695903) (lf 1695903)) (node (lf 2523172) (lf 954857684640268332) (lf 2523172) (lf 2523172)) (node (lf 16644776148) (lf 8191093033839028895752) (lf 16644776148) (lf 16644776148)) (node (lf 3211559) (lf 882806693175001126) (lf 3211559) (lf 3211559))) (node (node (lf 13745439023113) (lf 139646432772120) (lf 13745439023113) (lf 13745439023113)) (node (lf 9371810785588483047582) (lf 1144014369366736950) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15504023779) (lf 7305586270103599759372) (lf 15504023779) (lf 15504023779)) (node (lf 3490125) (lf 936856486981271620) (lf 3490125) (lf 3490125))) (node (node (lf 12886179984) (lf 1144000075715117084) (lf 12886179984) (lf 12886179984)) (node (lf 1035941177349128326) (lf 8412697198885266473044) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114718415) (lf 7969786154746709934100) (lf 17114718415) (lf 17114718415)) (lf 3506557))) (node (node (node (lf 79790579942186610048679940) (lf 139646432772107) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103915728511141) (lf 5771952168) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311307530437) (lf 1103500669249847366) (lf 119311307530437) (lf 119311307530437)) (node (lf 3318163) (lf 7453340374375221149722) (lf 3318163) (lf 3318163))) (node (node (lf 14026940553) (lf 136347495612427) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669463) (lf 1026915279752052780) (lf 135802102669463) (lf 135802102669463)) (node (lf 999920078253867210) (lf 882806691161735176) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3457325) (lf 7969903258232626429990) (lf 3457325) (lf 3457325))) (node (node (lf 120407060603027) (lf 1026926274868150296) (lf 120407060603027) (lf 120407060603027)) (node (lf 869299194305118384) (lf 981890277923536960) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789605) (lf 828759097855049740) (lf 15369789605) (lf 15369789605)) (node (lf 3391835) (lf 7453367415764194721854) (lf 3391835) (lf 3391835))) (node (node (lf 1351717) (lf 8412580074508629049372) (lf 1351717) (lf 1351717)) (node (lf 12175256455500754599946) (lf 126450683084886) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007267) (lf 7674755343157132083220) (lf 2007267) (lf 2007267)) (lf 9328459800)))) (node (node (node (node (lf 1597573) (lf 125353386082328) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 981870487116922908) (lf 56628540153895) (lf 56628540153895)) (node (lf 6376005711) (lf 1117019159478976608) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 7453250300183650320406) (lf 7986798679) (lf 7986798679))) (node (node (lf 3020038157) (lf 100064618610742) (lf 3020038157) (lf 3020038157)) (node (lf 11879702695) (lf 119853210615848) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151126) (lf 7453151213295266594824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244303) (lf 882806693040783396) (lf 3244303) (lf 3244303))) (node (node (lf 1946329107) (lf 136348770959456) (lf 1946329107) (lf 1946329107)) (node (lf 21072691242) (lf 8412580088802280210486) (lf 21072691242) (lf 21072691242)) (node (lf 1826911) (lf 8781541966586139164680) (lf 1826911) (lf 1826911)) (node (lf 3506491) (lf 882806693846089776) (lf 3506491) (lf 3506491))) (node (node (lf 14832345237) (lf 126450683002904) (lf 14832345237) (lf 14832345237)) (node (lf 5704851525) (lf 1035944469373550664) (lf 5704851525) (lf 5704851525)) (node (lf 16711999717) (lf 6272568606372032331796) (lf 16711999717) (lf 16711999717)) (lf 3162479))) (node (node (node (lf 1409392645) (lf 954848892238331932) (lf 1409392645) (lf 1409392645)) (node (lf 1333088032240467976) (lf 954857684640038952) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16040714439) (lf 1103472078054785036) (lf 16040714439) (lf 16040714439)) (node (lf 16711884985) (lf 7969849206241004863510) (lf 16711884985) (lf 16711884985))) (node (node (lf 1187979) (lf 126452897726536) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681310224) (lf 7822239236948668891180) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526426865737) (lf 7453178234893030866952) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162395) (lf 8781559996377811468324) (lf 3162395) (lf 3162395))) (node (node (lf 1237015) (lf 1116978477548142616) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 100062001283126) (lf 8523341879) (lf 8523341879)) (node (lf 139652943790238) (lf 7305577262904345001996) (lf 139652943790238) (lf 139652943790238)) (node (lf 3260743) (lf 7969903263730184568880) (lf 3260743) (lf 3260743))) (node (node (lf 12819095707) (lf 1144040757645852696) (lf 12819095707) (lf 12819095707)) (node (lf 56630151028807) (lf 1035953265466703944) (lf 56630151028807) (lf 56630151028807)) (node (lf 1957999) (lf 6494001592850987663380) (lf 1957999) (lf 1957999)) (lf 3424633))) (node (node (node (lf 188423) (lf 116557561364520) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 1116992771199516712) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 1103489672657010736) (lf 14295916739) (lf 14295916739)) (node (lf 140203773386943) (lf 828755800259641370) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1140957193) (lf 119855827861590) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 1026915279751938092) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 7305658325498614562824) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326247) (lf 972878685722574886) (lf 3326247) (lf 3326247))) (node (node (lf 1261021641035644936) (lf 981879282806915096) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 21475369022) (lf 9371981917422762115126) (lf 21475369022) (lf 21475369022)) (node (lf 1892579) (lf 6125012663782550487052) (lf 1892579) (lf 1892579)) (node (lf 3375445) (lf 909835988728627270) (lf 3375445) (lf 3375445))) (node (node (lf 6644080675) (lf 774704904257503260) (lf 6644080675) (lf 6644080675)) (node (lf 48933703852103) (lf 1144030862041153620) (lf 48933703852103) (lf 48933703852103)) (node (lf 17114718383) (lf 936849887495585812) (lf 17114718383) (lf 17114718383)) (lf 3408255))) (node (node (node (lf 79791760605869320014209030) (lf 94567328825388) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 792728653582860428) (lf 126450682888232) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237781) (lf 6272523563778688778248) (lf 121510599237781) (lf 121510599237781)) (node (lf 3514795) (lf 8191264180520473935898) (lf 3514795) (lf 3514795))) (node (node (lf 1204243) (lf 119853210615819) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 981879283209945132) (lf 135802505322663) (lf 135802505322663)) (node (lf 999919527894007962) (lf 972878683709308936) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244337) (lf 7453277332776530870314) (lf 3244337) (lf 3244337))) (node (node (lf 981871590588432522) (lf 5771952152) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033746499) (lf 1116998268757917760) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 936849886958714892) (lf 1892455) (lf 1892455)) (node (lf 3539291) (lf 7674755366246876266558) (lf 3539291) (lf 3539291))) (node (node (lf 2751766533) (lf 981870486714122268) (lf 2751766533) (lf 2751766533)) (node (lf 981897982089117834) (lf 1144039658134208598) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023603) (lf 7305604289999667413014) (lf 2023603) (lf 2023603)) (lf 100064886702104))))))
set_option maxRecDepth 524288 in
private def p32617 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x88c0078005211542ce02e868d0d6a42ca852d0a5044d2d3e1998b4ea28f1f2437d82bea28b094c1675091802a02f4848866ca2871e043775141820e44fa0a8c06702a144fe03381c5029d44f60f38280a277041c8405139820e44de03381b7029d1d0e3948742a26b410c899d05905ad19ee33d80bca263079c105512f8d3a02f2896c0ef059d426e0f2909aa25705ac4d3512980ba037c0528079224f437c34a5125820a051a891c50308b2148427151218a42307288fc2a106a9447615b8362a2370ccc1ae51198fbe1c663e88718a22f0b6438687350f8e410a88ac63f0635444e0358431079f0e1c1e751118dde1e0434c510f81de09e416750c3812a03bc13c90c2a21b1efc397510b86664362884c06501e6021a883c7bd2085441614f822aa20718d4880c6450f7a1f443e746e78f561b9a87fc067020e054287ed0110a91410e30886348eef1f443bb4717a0861c5a87dc33321f30d7c7fc872ca0ab41542a447bf8f821efa87bc6a301791d863e887609ff31f4438c83208dd31ba47fc82b8a1830784860907ea1eb186c2948654a1e703b483b47db8fba1f6c82e50f1886a036a840c06703864202877c36d01e60732876c7c90dd143ae02581d6a1d3019407b8086a1cf07842c18228a1cb1ee436c50e3838643861778152a1bf1ee4344415380ce054a864c0610472432286ec35b057d436e02f80bd214e052a86cc2d720760c8286bc7dd0e2d435607d81d4a1a7035c1ac50d185ae433e82c8634a15b02540574693a15a1a4a866c6eb215b42b415d50cb8092075a864c03900ed431e3e58692a0f741ec15d50c58d3605bc05e50c380a202aa85bc09100c2078485b90c1849642fe36b90bd8f961baa852d0a50db1427e03090b68cf71a6c3e486908cef1d0c05e867b0d4919ae36a86dd0cd619dc3428741213d1cf634f80bc8ce302f434d869f0cd619c4342873d213f427c03d50bb8f721cf285cc6d5216f078411250b586fe12641e650b380ee000c0a350b180963f42857c0a505721a4c856c7cb0df942ae04d842f01b5428e85180bca1531ee435850a78d6242963dc869ea1471a847f68146a14302f435182bd0e0319dc380509f800e0f2283bc095033641da356c7c90d59427603b9079817a41e4342509b855601a4176822a8d8b1e943625099812a02b2843d0870da9425e0d48146a12b1f2436a50938f961b0239cc7c90e7142463e5869ca11f0dbc1aa5085a10a1a8a0bec09702f9423606182ce810303ac040414d820e0532359c6b30f4a1b6a845c14700ee422635690878f921a12354c7cb0d51421611190838cee1b72840c2ef0299085636e80bd0cee1a8a106c20d003a085283fc1e1044541f615c907b817a1bec83cc7c90d3541de02780aaa0eb030c839c0c506b141c630886531f773eec319506f80d60e1c1e9506d803e41ae018820aa0d3013404146838ca61f6c34187cd8f9a19120bfc09702fd3ef62598afc86a718447de435186a603541a8506781ae0d5238ac5d50cc51a063408714a07740ec38b41ef83de07c4303467f88de1d9c31b867f0f8940de2869036a0cb183432550638a1e1522830c6130c65417e0b58184a0bb184432a502ba0561c5a82dc2d920b31ef4382c7d10e09415e3de8636a0ab1e2433ec67d0f7e18ca829c7bf0cfa1cbc1ae505181f6074a827c4430bd541363148609061e1902825c78b0cfe1cc41af504983d200ca823c1e700a2083a822c61d0ca9410e341872b06bd4106395870f8fba1c3a81fc5470ec21f443c347078e0e0d7c33e872ea07b1f6c81dc7dd0e0540e616c8fe58c8a3f9438350378892151a81ac14505c940ce10f82e28f631ec42f947638f821d8a3bac7750fba1b22818c6250cc51af633f86bca05f1df43c6871e8ebf1d7c816c7dd0ee940ae3ee87baa05303e416750278cfa1c4c172502589c617cc3bc87c10f61408e24e875f0ed71f743b550218d96407e3e08706a03b0b3416280daa037188c2588145093d4066194864aa02f0a9c12850158c66404e2a390118f7e1f043c4500f8c3a0cd4171500d894e402e229846ca013006c01783aca00f015c1d9500583ce09cc1285003821604d27e7c38f1f9d400608381349fff04d401682109ffb0aec7fdc6d51ff31f2437d4ff78186031c29e4ff5864e192a7f9c0c701ae073a7f8c06b079d3fbe39f8fed8f4a1aca7f5c3d10b2716242c986069fd315cc7f3c6450f2e3f963e087d283d307a40f586069fc701ac21b83ce9fc3189429d4fdf8c7e135a7eec0f3036e07327edc44101b537d62198fd89b5337ec6d484931be93f660dd853c9faf06dc0e741d781e63f420e8c1d7018607427eac6090c4a19027e9c06501ea02127e8c06501093f3e04d843707fd3f360dd81ce9f93026c1c48fc89f9710c429fc06b070e0f4229dc53f01ae14ea041c06501ee020a7e4c42f07fd3f1e322835d0f9e1f443964fc58c2e132431b4fc383da09423cac7d10f293f0632286f70f561f527dfc50309c53ef631a86531f771eec7dcc7dd0fb53ede30a84b70c6d3ed608b817a9f67131431c4fb18c2e18da7d7c45f08c200ca7d6c331063d3eae0f682a504653ea6281852108b213827d3c4ad08923e7a7d2cfa516cb12bc2598b649f4b2d8c2628b789f473e8c59284c5167d3e8e25784b316513e865bf8b8b095a2daa7cfc3c107d9) (ReplayFast.packedGroup 6 0x1d2a366c78d0d990e163d583848f331eac3ce47558f561d523a4c7ab0e911ca63d587988cf31f7433c45558e5215523d3c7290f511e0e39487828ebb1ca43ae47818f021e9a336c7cb0cd91b463e586d08c8b1f6432247b78fae19123dac7cf0c891ece3ea86448f5b1f4c32245f38f6e17ca3c8c7b50be51cde3d985f28cf31eb42f945558f2215521c2c7370709005633c80148ceb19d400a46738ce60052337c66f002919b633680148cd319a400a50b780c245e284bc10500be425a845c43122a941fe0349104a0ef06e487750178132405a801c0552005401604c900487ff026c1ff40b3812a02ca115c069045508ce0348232845f01a4117422d80d208b2118c0690461094604c82509f8702647e144878c1a121a0aac06702a9021e03280868157025405540b1812a02c20a7c067029d15f6305857c891b183424644898c1a1222242c60d0909122e306848a8c8318243204fb5812e3ed20bdc09702f505e604b817887a701ac1e943d580d60f527f1c38f1fc53ff607b90b09f5701340eb4b5780d23eaa374c6e904952c76129820a8e4f327c0c18c86829b019c0a647258ac200ca391c7090def1eac37b46ef81ca4322375c32704f902f605e86d9836e054a36ac24b0dd61bbc3e587810dfa1a6415c80a506b645f2299c25704aa35a2040c04700ce020205ec0bd0a663b9c7978e771e161afe8c78d850d7e1b068758eac8d7f0a2c04781e104ae092c37587cb0dfa0384351c235057514ce29987231ccd14ce146918f0d4614cc70f8d7305c21a26344869da1d63a32344c0e100c2076c11a825f1ffa088a299c533063a3802299c2e103c20244030828d063a359412b824b0dda1ee436c907f046a0f5e0eb804b1cad0d0e0d5806105c2449205ec3430a663b9c7978e771e16341c71e828b0472023c0f080e5017a055c6f280ed0d1102f605e80e503c2023c11c828b0d3a0f5a056c09501da02b234ec69d03363792358c3870af60eba057c09504a602ba34ec10501ca078404782390516018401c90c90d0a1f2433486d5218a0054112841906f20f0c7bc806b079d0f5e860809504a609548b38eac879f01841e783d70d0a15fc3e490b8879f01dc01e83cf1eed02f607281e1011e08e414580ed017a055c6f28689833641dc129824b0dd61f2c37e82b907a30d6c0e840bd820a06a407281e1011e08e414580610d7e42dc125857f0dda1bac37787b90f961e0434486b10d3a1b1c864807700fe052405e81731bca00d41de8419030204d47bc8021005e0f4235fc0ed01ca023c04a825304aa43cc7568de500a24324055868503021f2435f81728a671a8c1a18533052e01843608cbf1cce398c70080e5047202440f081af20fe1b7436c81570f7236ac37690f304a6092a360c31d03560a5c04a8eff1c3e33a411c80e50dba03b40ab8dcd0336422a1a1d14723520d0a351cec9063a3972299c2e1234a38021a1d147163a451c36091a706861c8a297c379078615fc20c8f370a4701ac1eb4343863a0a5c0d5808f09b2387c674823901ca0d0c2978f031e32148c33286250629148e072852286870a5c0d5808f09b20d6c1a18f190a5f06ec8d8853c8687041414b80610356023c29983430e4a1c9c3dc87810d621a8c0a5852f017914ce14b85330a62458a291c2972346458c299852316ad468e298852116ad451e7738f2f1cee3c2c6838d850516023c0f0823901ca095c860d0cd04951b068d486c1163b397465f8e671aca398c03082970472023412b90c08d8346a48d386c10e470c7477f46c1852e06ac04786c106b646b411c80e5063a468c36e8157163a46c48d9864d0686451c39151b58c7e13528d9c1bb0a8146c60308419087a11048528f110b063c6a8d7cff30a812c766e68a5709fe13ec232845d033e04da360cb1d052e01840d5808f235e468c082831d19d235cc0728037037607440ea818101f605cc78a86c30d821ee43e586890d3a01ec22280bca35f08e48d6c31d19d12c7658e91ab8b9e199a8d4d1a91cba0b8470051a9a34a469e18e8ec8a34b0b848d1c31d1c3d46863248376969f3c8c11c8cfa963b16d430084ff169e2c723a7c7290e9d467e3e486bea33b0234070825f008202928cdc0970382461a8ccc1e5055a460e0349182a32f06dc06d519583ca08428c9c0c3018e150a8c8c4330bd51a8635080bca31f011c0328080a31b012c7e9518b808e3f4a8c4c0fd0862036a8c3c0fd0f4b10cc06d4089809a0222355c7a50d55461612982baa307164411651818122436a8bfc7390d0919de02e80930cee45628bec181039945560349154a2f70dfc1fb50a5a14a02f28bcc29120fd45de39d874d8f961d328bac099053a036a8b9c0f901b51a6e02e80bd0d361f24342807b000a45428b8c2cb01b545be2bd916d80b20eba8b5c3750399429e05e90a7029145a6034829f01b5458e0d5808f22c5459e02880b2a2cb0b8436e5163820a458617090daa2bf02f435187810f4e17228aed0df0dd9456620d805d06fe45628adc05d22b30f841e4469f8d3e02f2842d0850179455e07882848d3f1a7c86f807aa2ab16541ea46a58d4a02f2338c05d0ce1454e34d80bca2a30854112514f8c7e0c523d7c7d10f5e17ca8a6c38709020eb28a5c0550269452602e8237007601da859d0df0dfd422e02780ac8dbb017485987810dba)) (q (ReplayFast.packedGroup 6 0xfac16f914f1b2147160f090950446470e16f834ea34b03943778077006e350236ac6d30dd20e3436a80bc9def35f412b80371ded1b560dc81e10daa46946be51c18cbe365236ac0e50512024412b80370da946fe0c080a4a36313648d851bd8cbe0d628d8c18102e542be02890988da71ba41c680bd2362039463386d3215e3a8a8ddc1e90425311e623864aa36f10fc29f51a981ca0a2412a90c08dd30e3405e91b70dd203846438d7d03c20a241b690eb0a66092c376915ba1ca46a2374c1e1051202448ad8c8704ae1ba28dcc65f06a946de05e918f19f646c607691a4a35b0abc33051a984460b7c18846e984961ba4376835b21ca088c16f831119f5469e1bd83c8a34b06e48d1c36d03a946261b68310a2f7066c84c515598ce192a64fc04721311c9e643872722aa327a8add0eb22b545e66be916784ae44128b1c03f030602928adc1e10a6644128aac03f01491b4e0f0828904aa1b4a055c1a1015545460d081a322a1454e32f8540a2a330dc32551478cbe0abc1ab51299fce15c2892c0ed2159444685b86b3212d441614486d2a1df39047268fcb1c8d439e2bd83b08ee31dc43c8500381e24262178c7b9200604d42bb810d0c0e0bc431e8316a19b0d6c1a750c981e242b2862c387076143060ee803b1def092c8ae80769deb01040ee8e87814a44441254e1785de0c421c6c289017a0e346b7825701c23a1c6708edb06da35bc01b805d03720244860913b1c2e0c4418d81a905be18fc77b815b212e1abc7f690c70d161a840528079030211140e680fb1de943061b68d6f006e37140c180a50d2a42a418890b985be0bbc70b8157212d3a1e8658dc5030600fc052869121da092c0ee90eb1d0d42d607d81cea0031914399835e871b0e348008e8718ae42ba800c23b231e33821c6d001017a42d476d438b871a0e2c30350b585be0bbc7d08e171b8a463c67080e502ae00e4844c0772112425a800cc57231e3384800823b1d0e42be05690a58342068c32540ad80a202b2800d18f19c2039405e9001214a3e846e250a583720cbc85281531c2d429601c81030352055c03b86850d5a051c0a4862305ae41e6171870f0e0540060728fff851209540ee86d3a19a092a185c6d30dd902f605e830a8d7f01548019001061901260248fd08d131edc1dfc78b0a8d0ef6145823505630384020825f0fb102f63ee86bf017a08d411c8e8d21d633a205ec0bd0fba1afc73182b11ae60ef478582df0d120efc6744feba0f21bba1dfc03701c206ac047828b00c20efc841868d21ee01ec20c84451e2a3cbe07d844e963b103c349c7570f6d0efe0d5828b05be088c113800f03b63a3434983be8db7041c0a743bf806e0384047828b00c20efc89790c721261b6a1dfc03701c20efc3428687233e431c36dc173014a098c283869d8f5a407c16b43bf877e01ea349c18103063cbc6e646898d3a0384145804103b6097c11186d7212a431c37d80a5057206041ad8fdc877b3c2c16f83031c3e1a24674823905be038414581ab011e04143448ce90dba055c6e68037077a076c746805502b63c5c0ec8b1d006e038436d835b03a2060434980a48db700dc07087d9030242bc0e843bd80c2088c36d90831fda1a3487b814b083201ec33a83bd06f23ffa344c28b0d111afe3ee828b056202f416f81e10d7e359412b824b0dda439411182350472395c8758cbe9e5f041c8a546bf83c20a2c79786ed21ca088c11c831d0d7e341a797c24b063a095c6c242b185620c2e77f8f2f063a399a158d18f0fba02f41858e6319d20a2c11c80e51fd606dc03380ed1e1606ac04782df1f42373408190a503b63a3402880ad03020ac40ae8f031e2e0754857c30f09a90efe20c857f077e0f5478842b18072040c07680e51e1606ac047828b012a018437786850d0e467c3c686a902e6106409780db08aa141415890af0e060b5a857d02d09c2107c2f18f14a14b3e846e6803901ca08e4145806104461b5c841868d21ee106403d866d06f20edc7ffcff11e213fae78581ab05be387c36e81571f4b37347d0c04f033602b2185c7dd231e02f40f0828b05be03b47d08d07047242dc36b90bd0496094c12a830b1d593e8616f8fa104720c7465f4fa181da078414590b70dae42f4125831d04a6095472b830b80a242b2181c3030bfe0c2a3eece5d234e3b9a374c2890dd11f6604690ae8faf01848a847d580c242923e9c06b1fd519de21186768cd7018c33547d1812645ea3e7c29722c51f2e03190e68f93109485a47c1811a44a23dcc0551ffd1ed67d28fa0810b01ac04247b180d646223d5c41d22b51ea602a820a80f7017403d407780ba01da03ec05d00f901e602e807880ff017403f422380c2088a125c091049505ce04781728793018c1e440a5811a02921e3c063078d0f3603183cc8797018c1e5422980c208a2112c0610449089e03082268297017c0a5414980be05220a3c05f028d0fde04983f68f3f1f043d8476f8f821dba3a3c7c10e8d1c4e3e087128dcb1f0437246bb8f821aea3cbc7c10f2d1e763e887b48ea31f443a846f38fa21bca337c7b90cdd1b4e3dc86d28f1b1f248a946698f9219a239ac7c90f3d1cce39a87328e431cd4390470d8e6a1c3237cc7350df11b3e39a86ce8f171e343c5477d8f1a1df23b8c78d0ee11d9e3c687668eaf1e343ab474b8f1a) (ReplayFast.packedGroup 6 0x1dc3428687212a19a435490b7213e154c3108169025e115c2f9868105c90e1602087dd01020f5c14881e1012201841e1831d1b0a00dc03b86850d0e42543c686a9216e427c16f8621070a43fc6f24385a33e0e121e1c0410fba02041eb831d052209e4033829103c2024403090f31bca040c01c80770d0a42543c68669213e10641bc83c3079e3de21c2c103030619a40b9812f0aa60f0c22d839d07090f5e1eb8cb698af38a475643d78522315c36e82e11e960b7c18883d7196f0c7471e43d785221b7417083751e9509e6129827921823ab2040c7dd00820f5c0408cb7197d41de2ee8660996f03d41508cb69deb10b420f8e810bce39f265bc36f1cde41dc0eb8ef501520b3a040c0f901021b0465b90e319f53f7685e8421225d14be297912e8103020404e8ef506de0a8414881e121960b3c129824b22861a648b18ddc9deb0dbc15090eb1de93c660e182a106d60bbc1a74ec98b9e16ca040cec9010235f40eb801b21013b26360918f1ab11b060dc836f05420a440f0834f05be425c357852f859e42f4129824a87af1f7402086c11cee32fc14883d70302463c6b2852f231a395a1ebd18f1aca0f5c7008fdd1adf0dd473743d785c206bc1eb90cb1b550f5e14881e10202051c35790bd049609641eb46c18fba35bc7648d07052214bc18e86c09d93060c683831d2196379274bc31d1e9535be6b78d07863a341a6e2c067232d35be8c78ce1863a361262bc1ab035238f2358c0590d611f760208e971d9235bc3ee8ce11e32067c0ce8c570c95338672e8ce11b8a441406f81b906de03e41508037059e094c052869521520d3c85c8edaa20b060478cc0f91e313f6e14a873c9f4b03642274ee7863a3b9a764cc57214a010476d8ec901de39741ba831d1dfe3b9a79bc01721313c8e0e3834e9e3703bc714c0511c513c661b78eff8372073274bce5d00823a5c76d80f51d920dd4875831d1dce0a8477ad077059e3b4619582829d2f462c0204e678542071c8c34e2984f242b2678c1c719e10c2e0ee824b06160812021c37b078d010602080431e4537562bf8522808701040218f029af314443224737887a148a1c2c3850e6d33c61578fda98c310f41ea46d38ab216d2021c041008639ba178c387017b10f47f84041817a1b4c02082f11da114be12c8ef485e33bfc7338d7906da3c6467880df006e3c6c6ea913b1c5206a4178852f02b63cda178cc61046e3a5c02a82f11e7f067479ec19f0c953c6e0dc8f1b02ae3cf278dc29103c201841b681b91e363cf68708e289e37040c04781a91e363cde88a8f3e9e3700dc06f8f1b21aa3cf278dc3eb1e6d3a1e01b80df1d0d3c661b681b91e2303cc0ea4e17a0760c7a1c6d13b1a8101061c6828b0da602f40208e631aca078412b80e11c2e32fc11c91049c2f43ac83b8e5703023bd2020c38d0516018436980bd008635cc07081b9008233a411c8e171e22438470f4f1186da06e404781a902ae056c6e68f1721aa35cc01b8f151e321e34342807b07ce0f847878f1100ae453278cc1b90832108420f8f1b22a63c6270bc04119d208e41b680e105163e9470b8e1e9f4b00dc03b868506da06e40478061035242243c682df1f4a435478a4fa58842107c78d91471e3101061b680e1051643ac83b8e8d0302076c12f8235008202948ad8694871b39741c68ec88da702f43698fa4a2f310c47f84f4185ae1c14396835c8a5f023c082829103c2018403b8685212a1e34334852f213d3cde03c86850f1a19a420c841d08420de479b8f410b1e148a8b3c6b304513fae0a486739fda19ca7d2c36d0372318485280ed03992d3e218844e8da7463c05e86d31d9233a47d28b4f1e2a03c401c8e630206039411c808f0516018404a81b906da438c70f81a902ae422437782df0d0a467c3c68feb1e3610b478c8df52362074a7f5c419055e036c1ab806b0cbe3c442148f18969f0394731808f0516018404a80ed169e438c70f81a902ae3faa5a7cb4f083a01ac78851518b46083286cc3871fe13bde1098d9380620eba68bc78d0d4a1a143a18d928da7345c8c786d30472010c65f4d9380f635a600383c69a47182432546d3a31e02f419786d3197e06e47d08dab21c238040ab91a921b1345e1c68e5c99a312640a54b4f883e2d3c0e38f18969f106421080db055e3c6a393c18102751ba68d6834e8a67197c1a84043871a02f436986e9047208d40f080610512024439390cb186e33445a78c8700aa0db4299913b05e20384188831b049632dc0c082df0c7e1bb485e91430352041469190a921ca1a64897814b0452029420c84930afe010c68b853f1a1d1c9e14487271afa377412b80e1030600fc7434727851214cc12591430d321c9c07480e11b26321c7fe8d688e4f1c9c0eb90eb20ee00d48df8d688a67095c29990eb190d364e69090eb1d791ba6374918f169d1ba611c86e89b23008c10546e986da03b40dc918f22a2073236ac51520011b4e36986e9071a02f436a80c501f603940f08d9122f23bdc07281e105120db489d9167037201840488d8f1ab206a41aa834f05be42dc84190f7083e10848e08d929def07848d28ef71af946960dc81e11dee35040ab90e11ab13bde07291669b2303940f082891b223bda888c077006e35f26c8c1b901ca0a241b691c50d0a01dc03f91a5006e44ec6ac8d8f2222))) (q (q (ReplayFast.packedGroup 6 0x67418e8c6d0c95251616782531d0e31224a1c3751d2d19ee07c867a8fbb0dbc0ea47b18f62055c65b438d81f207521a1c0f9071a0d0a22dc45b1c650d0e1a18e9688b7055c6ee434381f20dd41a180f9063a37940ab845b1c791ec618e8de48e47146c32546c18c5a19821c9c041072639bc020839301f20e3474b439387260cf465f439386ea03e419e839303a919a620f852e872706e4683416987260e4430340819db6010472e837501f20d0c773407d8082020403e866919d2039c0b446bfa10e0892334c669010105b60d1909880fb0204020816d01ce01f435f467b809e45ea03ec08102da037c073804100fa17a46c7407d9f4201f205bc37503a101f6040816d01ce1f74020867b00fa08dc2f48dd480fb039c06e87231bba3da415081b9012a1ec405b836f238a1a1401c807d02061a9c06e894303021b040978e3318ce3d7c234834f07ba0c0417d89451ea9250e0dc836f01ba074a391c9430e452516029838b0759250e2f385b28e47438c3608e4c8cf702040b6867b00810dce1b9864a8cf7039c2f4867a8ddb10c4291467b863a3dfa0b6c08102da32fc334c0dd010d05b6040804102da03741c6c36f068706e40ea421d8f3e1de4270416d810203740438d0681031f740208081071a05b410e8f0284f30a8407c8d94843b0a841b58343046e3a3488785e91ae63c5401b821d1b9a01544a1840d1e1e15ec106821104a600c43e083eb0762120478b421d8dda0d0c11b8e8d06d60a848878d730bd23c547318183081a3c3c2bd810304f2023c03081a9212e087433d825304190d0e1b582a11cc619a46e6913b1c3e1c8c6b980370685250e1b5818101f23bfa391cdcd2276387c1b582a1221e3a3401d83428cd3398c1b582a10cd21bb678c8e1e8cd300e41a1d08905be06e41a7416d81023c0c0408e631e1606ac3ee8297071a023c030804102da08dc7468f1b1ae61bb433483432272387a334c0371fda1a2c350866900f11bb67468f1b1ae6398c6e68103030609e41a18e1f01f2116a33dc0370f820294222867a8cd311140b4445b86ea0f5e0db81d484f300dc3578fed218e1aa434580a5025e01e4129839f041a15ec787416d9cc63c2c0d5829722ca387c3348d73006e01dc34390c704f202942de82970566116c19883d702d909e60c080f904f119a678582971cc606ac8b28e1f06ea251419883331286255c17b83d71d1a443c151866287af076c8a483c3a10e088a1c6c041010233a419ec0f5010d05b616b872304cd05a62f48f1481031f7402081e1052202040b482a102da0cf46b2838d046e395c737836b1aca00dc07c82cf0bd2094c1eb824b22ba01e21c6c03700ee1a1473781e1052243b4125825305420dac84691c4867b05b4150833d046e395c737836b221d0cf60b68e6f05420a441b5910f1cae452419e8685034e471219ec2a10522024403091490d0a1e348e28ef5038e39fa0b6c2a1052207840b681a703520e3411b833d078635f407c836f059e094c8be8e8687870dac0b681a9071a08dc19e81a7054203e4167825321c20784148824b0dda439486f83c2867b315c19e438d9b0a0e340b681a705420a441b786689b0b0e340b68d850679375678d8ebc9b0b069c150829122921a141b791c4871b05b40d481a705420a441b591c50d0a452403b80370072315c1c68d5898af0dac150910f21c638320b6c29103c201840b68c5701f20a840488d8521ee450c12582531b2b0dbc1674d858bd217947b484211ed5315e07c836b054202441678253049642f48978c491d0e06041b58efe989317a42f28d8f08423652358cfe505b519a68e2868522210e1603381c301b505b6150829106de06e41c28685238a08dc0b6438586de0a848a4816c867b3c6c751416d81de0a440f0809100c2443c16782530bd217941258ebd1fba3afa0b4c04102d20cf40d380f902da39ba19ec08102d201043ee833d07090f5e73e83e107ce39ec3588e78876f00b409a43859cee19a473782371cae359401b8c490522024403083b7070a01e4342878d0bd2179473e84211d010ede1ba83d6870b19a4737837501f208dc72b8d65006e0a440f08dab076e380413c81811d0e094c1c243b785220784048806105c204040a386af0d6a3fb433690830d420de41db82290832375473d46699aca00dc03b8685212a42dc1988e6f08b70dd44a2433d9cee03bc22d8669067a1a148a480771cae00e4861819b1b550cf684a833d216d1afe2f48e7c86e30dc4325445b9cde03bc22d8669846e38a472b445b81de39dc14891651c0206dc13c819b1b5600e403b8685212a42dc1e7c2df02a505a602080f9008205a40d381ab1e9605b61ba81d482d302043ee8169046e0a440f08061008205b418e8ead1e9636146368375079e37941ebc31b062218a479f86be879f00dc048810303063a1c12982cf0bca17a406c8f831efe108487b873d0f02437c33785c500f20de41dd857f0a463de21e1ce331ab200dc18d831100f218fc16f8e4f04520fac1f183e90afe43ba1c2c20d0b460c6a13cc1b722d505b618e8c5682d302043ee829103c20244030804107ae04fc1c281ab04f2361401b80770d0a1a1c84a90ed0d5242dc12582df02d205b412c90ff0cd23ab46f28379025e11a41ce8f7700b2439a13cc1ab05220784048806104f243cc6f281030072) (ReplayFast.packedGroup 6 0x11bc22a889ca39b182439151cb812a025c08d8127034a146c44a51b18136025c28b91b09b3f367c091812b1011367e3f98127107d366631181451b320b920afc15f19320b846484d999b3e0c746cc50358c4640d2407c4bd101d472606480bf039d471e22984ab08dd471623791c185b246fe3868768a363117427e51ad8192009c0aa45878b0e181a8d4c7b30e5215aa8d2c911067e22728cbc019005208428c5d1770c69461e04d80991d9145ee30b917aa04f409c3f0517b85ca18dc8bbc6810f8d229604d80990b761b4c4525171904a11b28b5c5cf0bd5458e15281ed0459457614f913aa2b72a2c1d08a74893b17b42f8849c84cb1c143ce826505b945563e69153a1ae0c7a8a6c1f303ea181a8a3c091051243da89dc1e504594446864832b2131443e211837f079a45dc1fb510581f20dd416750ef884e0dfc2c183cca1c7160c1e550e1812610943c650c381de09c485650c1837e05e285cc6190ca5429e07c90898372036a843c0f9210306ec06d4fef9eb20f9c7b64fdd887e0f527dac29d04da3e0e0f382509f0306e4150836f069d3cb61ba836d1e593dfe1af8f798e5a3dde38282d68fb71f6c3dd4f6b880a100469e4f4ba2023ec279fcd4502b634b279ac3ff0b6d3cce07d80ed1a853c6e1f583e71c893c0e02a81389dcf0a841a74ebd85420b3a756c78b0f6d3a5e04c82a701b5380602f90a69bcb01642bd82109b5701640194d8f8c5e181a6b7c28903ba09541254c67837a043c0aa438f886e0e3a498c1bf054e0d3a497d01f0e5d24967dc8650923315442b6488988a61294237484f8a920ece3c587e2827b04240bc4137827a006c09b413f87662224366808d027e379442743b387661edc444cebd027f222409f49078b723c0a444c889120e319c498808f0126128c48c85030a4a39e4479c7770f0e1522460c45d09092226444851911812226773892f011e0234048832b11120c9438e86f70b7a09a4101892491b30aa480248c19dce348c497438f871e148a454c6cf031104fe74b813e90df1824372c32b0c950ece77386e5125d0eae1d5801f07651dee0298389075904fe460813f11b21dec773892f0c121444325886f1b56023c0468e3306563802437c8c1027e23642888d8e904b1d9c3db477b92321404049808d09721dec6b7884f08920e7c20887530ec604ac23a477b8a02024c046877b0eaa11241cf8410827f3b9c4978c671262023c049808d1e1e241c09f85011232112473c877b0eaa104c372c5b9124904fe787890718ce24c424384511d5a23cc3bc877d0c3614c4372876f0fc63c6c24f8655027e18142fe8ee7125e0cbc412814511520c34437821700ea08fc10089258b46249278dc4b510493c5e2928f158a061522787c51708ba121a785c7610f2a15ac2f8846c9e070e9420a4ead98ce24c4047809308a21174756890689d314c42744eff88ba122a191c33306453b9e7738e810f793bd60fb82d69dcf319c82189309d7f0cd41724ebd8a2a213a756c4e90a6223ca74bc11b1d1b38cc38d901f05b119fe254867e9d0f15642d74e818e3238ca73fc6cd0f6d39f63b085291cf71e1c2a34e798a4a139273bc6110c6d39be15383549cbb1efc23785ef0c6d156e2ae855b006532de2878cb69caf117427b4e4f858645c271ec77f0e4238ce04780910649319e63389189c53173c3304c578a0a315a70fc5d901b53836886835e9c031c7c42786cd1b9b04ac0c446f98eb21be41344d95895232fa633cd950c863734633871f0efa35bc427808d0d9a379604781869adf023c049851b0a323792633cc67011e02442e78d6f0cc537964838c5711b13776197835e9b9b37344278d950c86023c0488cb7064a375686b86c89b9b36546e685b9124937366ca860b0c960cac6d5c5bd11113656047808d0122363c280850f0a16213c46c860d0c960cac44483250e3a1bdc13481fb10dd363e04780911b0b1f3486b83249adf0cbc1914d07859217aa674c32f19c3173c3314cbfa20218da65bc08f011a061a633c8f30c4a24bc257860f18cd31b6891867d8cfa1de2633c08f01220c9433e871a98af11542734c4980c21d0485d90830e7a002c1124c478126109c3c64957812a03b406d49458036082a4a1c05321311f7602a82108f930f248bf807a8f6306ec07d87a48e4b017c24c87c91fde052a33dc55f0b5d19a622d8f3b07d23cca22dc3dd07c63cd21c9c4f11f69020607a808880fb06bc17081468083010403e80811e060cf46748375072644e418d8e1f0c7e056c78b4393867a33a46e6815d1e2e0dd488a40b780a642b2040c07d0082020406e839301be02dc73780b708b619ec6be445b816e116c74b83d7836e1f7205bc3750cd2359405b8dab02ae0f5c700466986ea19a405b81d50372338205bc19b016d19a61eb81d503721ec22ccc1c3029d165e2b187248a5f136429e4343886615020e6c5970b32181a040c081008207346b7838d01f203540dc81b7037639dc7008e7f1dea0a440f08061012206bc29741cd808217a4020807d01020e4c1a180f90cd20dbc0dc81cd033e06748aa834301f20dbc0dc81cd033a067c150829103c20184048913b188e06a429781b906de0a8407c81cd0686066c0c0829103c22512334c94301f20a440f080610122255c06a81a703760c747bf86691f01255e07c81cd033e)) (q (ReplayFast.packedGroup 6 0x1222485c43f0a4524062af85b691fb165489d48e981ae031c0ea48e387120ffa46ec62d0cc513c6278817e91b3017c0d890f691ab13cc7e748d1852208a2465c11302a9231611288a5914a1b7a45cc24b0de222963d385c4902f205c2e248a19c1a18e244ec195027922662af85ef0cf616c41f8824509c240bc18f4895912a24ec0938a0a912b048c0958990805301a4116802901b522363de87950ad52206284816b204921fe27187758eea061a43cc5d50c561982422c5bd081d1fbe2dc87ee906f0e8c40e84710be215c46cd82d8903b1da438682da901f17bc8e247ff8c5a0d1433247ef874215aa3d9c1b91d2d11ae2f8846b0ae11afe2ac86d311b216ba20bc5510b7215ac20787570f350fd62ac824d0b610fce2de80a304bb1ecc3aa841684930cd41af424780a602ca0b8cf5d1a060f747b340a199b23b5c1ee8ed88033358c00c409f8d7e01ea045c4c50a1e32fa020c4011dad006612e804102be0fd48d8890b111a1fbc04d80950116006404c8029012e1b4c4948213040639546b38ea31d1605bc0b880a1013e091c12483f28e2b18ac38a43f584ba01040af83f48fe7097c6b843f591ba247c06680bf005600641fa88c48083057c3ff80410fe621fc47488cb0b7a203c28587fa8fe7033406480950132025c8d8887f0a7a360c73a8f09063a095c7a8836f1e5101063ff80cd017e025401580190a3e01048d8887910fe23a442288cb075a113c45c80a3073e11246c340418ffe057c3f988e3103a026c04b80990082137404a8d6110fe028c42247f390be146c0af87ff106e1fca42fc3291a4520de31288e311d2149447e47ff82be472419487ff0a3e21e442f883690f3026c04b851909f520ae4158d5b08023552415c4050812390a3ffd1c90652057c3ff882b10bf189432091cd099d212604a80270032025c8d8851910bd20ae0af91ad019a032c06483590a82026404b8e751ea20cfc18e882b028a388a41bc837120214a448848378a4214c4491481d819600a411547ff8136025c43c88a511421ffc44e91b1112a142c3db876711322074444851f09f614640958836903b229428584a50ff51ffe4508879114a140c44c85210ffe12c43fdcead0a911fce267864087eb113c1d68449073e3d5a12ec15f0ff61fcc40e825d114a20dc1fa88950a26226441fc6151b290fd68d8889d02d6025404b80a31ac109768d6815f0ff61fcc40e883f109209742de85150c8a1c341fa82d884bb032c04a80990052025c284816b1cbe35846fe825d0c8a1c8419082e10456396a424d1b11092220430b8507220520fe3fd87f3103a20fc04d809911a2144c3698915119f16ec426c6450e1a233a41fc83f11021444322870d01360264369884c903b202446888a10c2e207426188d50a02146448084550136026436985b5122a153c1d287918f2223be3b3846c91ab0ca404a80270032025c42fc139034920ce3b387908fef183439147f38ff620cc42f87f30fed213642688cf84060b5a440c09b013222023f9d1b10136026440488490fe6140c7e287bd0f3a22062dd86d31099202628d832920c91fde42f809b012e1fdc280850b0a0620244678fc509f613f43dd88cb0a3e11443b5901a8fef1fdc25d88808fef026c04c87f70b761b4c46a48819f621ef4436c5bd0f39217e41b832910bd20ce3fd850f106621b445288950f9a46c4816889d02d6448c44c486d9066143c3fd88810b761e743de886d1f6212bc465486d8ff6143c44085bb0f3a1ef43228721236221b4190816b1f6212bc471486da3620cbc436816b11dd21b619791b110da23be8d280cd019214f48d5486d867e0cbc8d891ad0ff6143c44085bb0f9a40b406680cb019202540148097224623f429e86650c5608cc051886c910b14f433348818c2e143c04d80990b7a1e743de8637095e1b4c47748338ff6057c419487d8b7e194a419c50f097620cc3b38469030202540138019025604ec23785ef0c6e34e413287bc90671f143db8fb111491fee8d6887910fa21e40af91ad0ff6146c8e447fba362220404b87fb110a20cc0b58dfd028a21fa442c095012e0ca40d288850236416c7e24d998e0a0b6243ec7fb004e006404c809710fa04e409382d90e061c3c6cc887e9b730b6438687c70c6d36d604a8019013200a410882829b3f15b46cdc7290e11358e193809501320b241404d5f82460b6242fc8a511421ffc8e582d910be1c3444a86452362140c44e4d4b884e457a40bc78121ed0fd66cf91b10246205a1f9c3f307ea4242454c33f06a521b66a58d5f05c2358a433c8a90c89057e0af831690bf142c25d87b70f5a1d9c72e47f79012225446891011f89057e8d680cb005208ac8e48329239e0ca41b683750c121c8c04a80270032026401480970272069428085190502082c0af8867119e205c440812703f6366c6d682e11b69057e05f80191fa21fdc3858db90d7a1d9c40e886d11a22214093845503f6057c237815b1b351fde16c82d710be049c3fb81fb0ff5217e42f81fb10f936e63868db923ae049c8ea887ca3af1c343fd91d58b7a19126dcc70b0ece026c04a91d50fee20243fd845503f611cc6dc84091a61475638587670e061c3c04c80971b32232c8e9c4bd23a3115423751cf812a009c00c80970ffe22848e582d90e161d9c8e68139112a069425e850b0a32) (q (ReplayFast.packedGroup 6 0x9400b8dbb1b8632749008df110760ebc2bd92051b6d481e888864aa4031aec6dd806500d632740348dc30bd2371c6e94dbba4021aec6ca8dba9b8f08e44344dbb87ba0f846f68dc723da36ea6e3c0691b8e481611b8868a40301943f1881909aa328a8ffc1e30cf147ce31986790f754216249880a9943328c1ef8ca0925b1cfc85d8fed0e7a00240a446bb925a11243f190850a961e243df86bb02ca3ecc41350138042005c325813506520c6a496cf51089247cc1f19013125947f60fb82dca3f31d3436b51658aa215aa721c29722c9365e0348ef9051608dc06780c1039e07540c0819b06b60ac46cb492da3e60f8c1ee8e4308921f8c034802323fe24b48fc920123fa480e2bd87dca4033e3c2f18f90a3ff01a4011859d0fba47f643991fba3f608dc11d8ef90bd23b4a8fdce891d8208e42f48e9aa3f30f8c06980c100d2160c2278ef8a3e71f8c84284490fc601ac0348f931de617a479d823923e547de2278f92a3eb1c1416e4e438892034c060806b1c86113c6f84e4388920f741f18d951bda47d48fb8e431b7547de0348dc7046e1f8c8f951f580d2371c3f1857b1b7608dc8f9c873202718e42869012a3e33d848f7c3dd1ead439e012801721cd3a8e73a8ea2815f02bc15d51ed8af6390a79bc0c11e6d47ae012801723c70ebc8efc60b0c9547763f4878ca3b718443285085898a12b447a489d86664172225c4770999111e1ec83e107be01942238f511a25111e3f1889d099a009400b889d076215ec2ce83e107be111c22587e300ca47ac66a91df00ca01a46728855210a197c8f188d7125a18e43e2878b0fe94216034806519ca076c0338cb900b6342c33181af05c20a5c2f28cf3046a1fa4842489d87c20f7c223844b01a6033c03380650c1a3d448f58cb923be193429e8f0f0a2e192c44e8cc1011e06a42e7806900ca339402d8d2b23c60a648af485580d201946728067197218b432c862b0cba478c42a8d0aa39f080416b5091a0b618e27a8c7e309a93c263f68e009c47216c67c47e38fc647626fec70705b1208e3b087870feb142c2a447c9802600143e447e3904618fc3f1806b002e008c2d085a30fea3d4440f821104023a8245fc06519ed20ee035883b07c20f9c6f4483b80d6019464e83d919351f8e45f8067104618fc0348f0906060cbc6fe84a31c46182406980cf0a82424445e88b7118e43d43f1878b20c620ec8e2c3290e454246848806507c23402784c8230c7e388c45f8f09238a0f841f3806b00ce38c47a981570902376a8e2c823117e18fc30480d3019e019c44888b7028a38e429e85172032033c06081ce9e13208c31f806900ca33648e288911e1222da8e2c8230c7e01ac03291db1e12168445383c119f13c260a288230c7e019c0328cb0917f133c411485da3ba217242dc3e107ce3d4a42ac2e1114d208e41188030b46216c8ec8855103201a400b8023238a084445f8e8906ea08ec76948bf846e08e41ba8e9a90b7208c42d48a3824e11d242ac8231032033c06080651a52473c0ea806700ca32e48268f09209a01a40328ce500ce32e400b8023117e084466a823519e60dac68582e10402228a411c0651032388c0348067002e008c8f591cf23be476482688231972339478485a30422335411a8cf306d617948184823a09a01ac034806707c2392c779836d10463df403a82e110a9208e2d08822a3d701ac0328d2907c23e5a110d1490d0a08843c64e038926380a8f4c06b00d2019466f8e859d0a08ec76751e780d601a403283df07d6337a45fc59f117d479611a823719e5478e03580651a56160c68d51e1a1660aea8efc0d3019e1502711ce2323b1475e11c815d1b613ca665781591929388e8eb8f2900d2019c032801700460c3c711881919ca38642d182111d120dd4769823b1e11388e71188199032477c47284c7116d477e25884b51179206640c8803095a202a8eec8d7043e224a711d1d7061e3ca40338065002e008c8ee8cb91a4a3c242f48cf3046a388c66a51dda3ae3ca46ca80671ca20c3c784823906ea3d0a411c7f510461ff265dc06b00ce01946948cbb092634728edc861112e087c2d088f0a3b3033c06081d4a3af3ca403291cf1a023ca48e7806700d63dcc7b28e3907c6124c45b51d591e2225c10f8860a39f034c06791cea38b034c0678067238a47540ad91cf1c71475606980cf1ee6473e32086250a81471606980cf00ca190431285411a013ca606980cf1e5215048e251cd84521acc0a551cb8042005c09c51c982ae38d28e2c63f01a603042278f6ea35b033c06091a583aa0ca40e749259a0238e40ab8de28f0b24943c2509180d63d92832c35d205f1ccc3f24f298c7e3ca2411c21f10454096325851b07593f1613682ce9ecf14643254f2981a603042d1844f019e030479481d49ea3208c40183c110153ca60328cfd00d23b740338e35002e008c6fe8f09047208dc7928ea50592083a784c7f510c2051442a4ea380d2019466c8ecd04763a0a73ac239046e3a4245fc891043e22fa72fc2390fe93976035806519f2395611c8f209c87005c01182109c47168c1084dfd80d2019c1a283029b2b034c6c3c0c1089d360e09388889ab70a2c3eb466b8cd608926aad04106bd06f60de814e9253076c491c2990449247e09c8135122b146c2424911803e009401580311f5e) (ReplayFast.packedGroup 6 0x3447908da505161bbc8ee868481a3008c41d83bd00ce01ac7188157020236547b080e702da3d940d8841f040a034406780c106de074c0c083612386051a1b0c83b004601ac1de803900ce38c40ab8d951ec2039c08080691db21abc7f686a90d1604bc8a4846921ce3a82102c06700d638c40348ed900b60c0c7a4829705c21fac851416d804601ac0338e3102da36547b084a300d23b6428f87e30892246c1028361065e0b84181889e86c301ac7908f4906de22c41b0910d0c71081641d806b004636547b0844900d2371c76c416d907601ac0118d952445008e41d83bd01a603040358df1004605b479d83eb089e3ce20b6c0231bd20ef441d803902da055c0808205015e479c37786870d5211160608025002e42641d681811ba508160b68157007201ac22291e704721bbc34386d123da36ec1028d8b07d63632102c1db004a005c12f8204888b046c0128017075a0ebc2f18f0f062b15d47e485ae82db039401c806b00d2019c70a8e4b04720fac0ae8e4900ee1a3438080af1aae019c03580691c2a0a2c0128017075e15ec15d825f1c1502be7a880c1002e05b490340239bd20ef441d8df100d6019c31f91ed1b2211140ab80731c4e382c4728e3b015e355c79b8023031e040c6ff40af80ce01ac03481571c2a00e409181db05160ac43f3835b0d2a439411182df0629008e033806b00d238541458d951c92030400b8f3700461b1c38080ae8047019c03580691c2a0a2c06980d100b6008c0c0818f1bfe023c0d5831d02e6387426c88e304a2391c129841b20fa0d6c8ec47e784be0292222c83b077a37c40358de923da364401c80671cba039c03b86850d5a111472f8e27020201f479691d8888b01ac8f68df1007201a4767806700d601a470a80e70fce016c6c880770d0a2394772828d035e11143c64e5d877a20ec0358d951be201a47788e5f1e7137a641d806b1b2a46d46f44df985be453a6f8c11b06ea17942f4911501a601ac01280171bd20eb41d78f0f0aea0ffc2d74de99bd20fac1f48f869bd33e241f38f929ba711a40974da580d601a472e8ed89b2f0ccc9064d91a42601ac8f48d87846e3a52690c0171b213296275864a994319341ab403f807e060c0974c8d819e00840c88178907701940358cf900ca01ac40c845ba36a346a1dec0d30182113c22d883b00d601941de8cf919ee0f6467e43bda36a0ef222dc0d31b0e32841f38c8d107601ac6f8921f2416116c3254ca1991a20ec1de806b1ea637a46378ca0993b12644054c8d87c20f7441d83bd191a348464e8ca18c7e134c23f9012993b0f8441d80d3018201ac22791f0993717a478f4c8d9b2a37b241dc83b077a009400b8fdf235a11f48f14c5583b6088a622c18f213120ee6ca83bd188a20ec6ef4c45988a01941de83e11076325a622c3bd00d620ec6ed48f1804a005c23e83ac90c3218467c83e91ea521861f183db19ed1fb630a8636877b36541de8ca108b7033c060819f039d0ef622d806900ce01940118df911e2482465083bd10c210a440c8cf31a4a32e467280e905160f6424c8d130fda480c46c8cd52106076c11a822305c2342c472c0cf0182468a430c06b00ca019c68c8d1b196a151424888e4877b01ac0338c4523ce0ef41f58e491e72124443043bd80d6479c0118f931e760f9c7c49203077a36ea622c02307ba0f8c1f08f8f1e86480c6cb8ec091e3019c4788c4507ba0f8c90a8c55241e369a62ac45b188a12646fc88f107ba0f8c62a921710c2375a62ad21500d2483c6e44c4580d601a46228dc318aa483a622c06b00ce3234622920f1b4932366fc88f100d632346e991eb0cd13236478823908b632340358df318ee483a001c0e504720a2c3c68e010d0a000c03b486184722182646c49110c123c6478920b1a42192a478c45b00d6019c0328c9d191a328c24c83db193601940348c9100d6327401280170bc60ebc652859d11e137e68fb85e9194301ac6508df91be60fac6f84df987c60f846fc4ca180d601946508c9ca3ef482c8fb48f18b0623c2904c06b2412488e91183e3244b0f847b652239ec648861f58f60a3ef01ac3258f5123ee17a490f83e107ba0f8c7c7521f98ea0f9c6375217a416485a90ec1e10fad08161028565075d486e2dd820305ba48666cd8572a42f0f741f1864b242b3d44639509f8522427a909c2b3047247a2908c2451f59483e905864aa41b1f6c82151eba3d6482e0108017033a04d2904c06b00ca33e467f83df19f9481612f907aa403439411251f780d6019461d8c3507b630ca8e8c2351ab5472e86782d89ea3009400b860d0c160ec2690c021002e183409c4c899a42102464448558a0a474241dc4812395116e7a8845a8d7708dc752445ba3ee1aec41d885507c20f8c904845a90ab47dc35d80d3019e01949028d292402245c2a0885500d601a42af85d50b3548061e088e488b70f741f080691f1e3bbc2f48dc708b547de7a8806b00ca47dc9028d1aa3ef480406980c100d648147c483e723ed480635d87e31236480441d43bd819e030403581cf03aa06040cd835b077a3632904c0690046480c8fd8868a40b1aec3f1920512354806900920589662392900c0d30182113c0128017075a12048f3806b00ca008c68d9203240a36ea8f3c06b00d23bcc8f38ef09b773aec1f58eb890771aec035806900ca))))) (q (q (q (ReplayFast.packedGroup 6 0x49462988bf4a49f049c407524d8b721e72925c1fb151549268e08474a48f080452652458a521942921c201147d490625f84bb140148fe8e08888876714a41d9523d895212fc5d2523b824e24d291cd1331f6148de8e08c68a46b189433052338aa248c66cf82d6a45f1884881522d888616fc2f54fc184061ac21cbc031003e0e5a222c0a3082909a67e08268872f0e5c1c48444a4570eb42be52298976489e095880e9413144428a850d1411104e2218412a4470e9437752178976203e4078db8a42b0cd46fe5213825640e2907c6130c69482e30991ca9f8710bc7e152098c22481e2dc9102882f112420b520382560b62411c52910462222412c82508e91fee29487faa3ef11542298beca3e3008c45e51ed9fce15b26eacdd51c6547ae13785eaa3d3416c31b51e781363ebc2428487071204c40194d87813600cc09a8d86a3c747745db84cb135d477626284c91305474e2948beca3a30c9c69151c9821204d28e3c3311e41470e01188c69187008c461517d866a3c826ffc6151bfd45260df835480fb01f41b14e7b8eee39ea88ac02f003e04e2888c11b05b1443609382d8a20f0c6c62550e78c3a0cd432950e38666410c815831ea14f1d9c3cd50858c56166a784cf090fc140f681e8652a0bf44cc31c4bcb8a4a14a45e54e5d897a397282dd1f50f794096312907697ef14c45fb50139fde33fa802c01f04213f0e21d85ea8cff114c33f42c7858e0a127ddc0d503a93d46192903b05ad1f6e3ed8636876743d41d987f49e730e8c8064f37878237ca33fc6150cfd3cb682d8fb09e4338347d84f1f841215f2784c7bf20853b960da80da9d9f1e748834ead82563a8e40e84749d0b2f3c2568b9c9cf318943324e5f897212ec2528baa9cbb12e4252897e9c9306d40e94e4783ce0842433c12b10cd38ee3088cbe9c4f440431c4e1d8a521aa2705c615197d37fe2578cbe90ff142443f43f38a2a0fca450c4c911411f6607087d8882f0e8420b472583621c9233bc0e70ced0f5e07c83d69b07142c6c14df18a0a474a6f4c42b21c5374e15090a689d311642744dc78a0639e26ddc4230fa11f2e14a87ca8f8300dc3e048bf80b222fa0dec10f0379369619a90449113142c4444d9581e24442278c1c109e11fae2c587ea9b230a9c802439383820e4a6c5c2a51f85361e1c4848a9aaf160c3354ca18552036a64fd02105b132761018268993707941154c69824e471a618c34511b907f60fe85bb1231278614f8230924700b400d8210815703b405547c983ca08ba335c7c90cd523460f088d09237187c30a861b1851245e5ce812b140513c608b84f091e3076c14b822291cb03ac64f48bf84da22c62bd81e7041d227e22e84f8827b070409e488d8a12417a354c6110d5121ce2c7890a90d3045c27a817e90773a1411c8d868d830d54360834e903320640fd820113c120664e1820313a11fae2fd85f70c0207bc14f822c8fcf12ac25884b717b91bbe2dc856a8da3184c2a8888d0c6900fe06780c1031a073a012c5831245008e06980c100ce008c012803f0da20f8c1f0844f1ca11b460338065103232e2012c025007f46d401f46c78a0a115423646a99f7619422a5c1db23a1111e756854c888b082c2be43bd8c1a1824266436185be24c213dc5c906d632820b6c4670c0d00961de802502ae008c64e816d004a0ef40ab82058fc6209a0b8c23910e505b606980c1089e008c01283e107c60f747c780691df20ef408d80d3019e05b424c849b1f3618cc29e87c51e1e1e2c8738ec1046e152c434416d877a00940ab880a804b0ef4012802302b24212057c1930c9501f63c58730804b019401180251a260f646ca8d24804b019461d80cf0182009400b81cf235a409202dc5fd0c0a0c3201fc3bd00ca00fc02d807d02ae056467f407d80b6008c033806519620f8c71b405b877a00fc032802300ce016c65883e11b2a472202dc3bd007e055c02d8065004622fc1ec8d9519f9016e0128017075a11f401f83bd235a01940ab8c310c9500fe032803f077a019c65881011b2a482467e8023083a0f6467b805b036212640578ced00fa1abc3548c31019e03040128017075a0ebc234847d0af60dcc664804522fa04ba057c06500ce32c40348cd9051603a4784405b807e01940118d9519fa01a466c806b00ce340422387e31236016c44f8303065e4834490865f0cba340c18485830c06166c48b405b8fc6246c0328d0100ce32c40348cd900d60b8402d8cf480fb00fc03280231b2a33f41de8067196204040348cd900d601f467a80d11a02111c3f1891b00b74834490865f0cba340c2c189170abe166a01fc03f01ca037c01183e107ba016c7928f1f015e35da02dc5e9007e037c01183e1018201ac00b920923e231a46bf88f10c9609ec055403f80460f840358069007e016c8f88edd229247b4752405b877a00fc01183dd00d2016c76b86ef1935016e1de8039007e01dc2f491ed1d4500fe343805b1b2a0ef401183e100ce38d408086a90072033c0128021002e0eb422284691afe04bc01f818102f239c2068c1b10932052202dc02307ba01a476b83e11eae1a1439a806b00ca178c2f481711e3e10ac2c1828f0b89008e06980c100d620ec011805b10b6113c7b0405b9076008c03583bd00ce38c40ab8d951ec2039c0348ed900b605b47b281b1083e) (ReplayFast.packedGroup 6 0x3de67bc92c8a6cb156474385b503ce4d329b1c55902ea15f413a9328a6c30ccc7bf535f8b062ada9a2ca8108922ab26f3d3451bcd4d76317933d0c0d4c262de826aa57707ec9844a7394c20cc45394e7583f63d42527c33f0666293a456c8ad199239d474147e18e8e1f8295cd2bb25714cb622e932ca6b74a945355359955e2a745418fa715714d5e1998b74a6ab0c249a9c1130c0d4d4606280c306a94d3e7938ea704aa3c1a9a6c5b50ba609429a4c7bd0e320c8a99ec2d12691432602990c89f7b3ef458c417582ea4cf29a5cae70fcd4466585852516093c267849118a67b03b405b5119a2322b52456c8ad26794ca699485b0a6930b4c019531d8866113a6cbc2ad04592f565ea897d09922e6a5eac4c309762602001c06100052f2e286892188921532486cbcb17a91dee0e1835487eb113c2f5417580a636242ac8e870b620fd43bd824f0a3605d406984d523cd22b611d823519b105d63bd80a7012a238c0ba91c30046230c45b88bd115a14a46cb417588ba146c06d8175037613e247cc921121a148447c44aba58e12aa6c4c5a30c160cac39193290b560914195860b0bc6179432584d703460a140fb857b1b122f4c966932b263a2e2a966d1331ced36266c4934b26924b326c4cd8920be4d3285cc6572172304c2928c1ea69b2f241cf8be8a6972f245f484b918454d2625f84bb17794d169a28e3ea68f0ccc18f4bd5979a14c45ea534582ae342a981d303134a14c44cd52eb9cba4baa9a1c9ad268314844d1533f8a521494549533d9d9a39d4676533b80ae04e288cc333063e446432b53398e261f8299bc62926614cd6085810d0c0d4cce0938822a6630b4c182532f83720d52996c51909ed4cae16b83331c2d4ca6195860b0bca192c0d18280a63b2dac5ba844926394c9e16b870d0f8e4a0a992caad043e307a991c46509f14a0e31a904325054c863098c02a63f0ccc1a94f4186623d0298ec39f09723e3a784cf0923b54b3e5798adb096a257a255c4ab16e94b1e96384a9258e130c4b947e78fce4b3c98e44ab96fe12ac4bd4fbd9f7a2b92573cae7097e12a456c4ae795ce12cc56b531d930e129c4d05219a4320b5a98dc5070f594c661019134a62f141c4d553158c323002989c20316294c460a28e36a487080c9214e2f8c7e38ba987c51117b14c3628d8486a5173d2c251928b090d4c2e2578b3c9def016477b47db8c221f6a984c075199131b62578c6ca60f0fc427052fb8c3a1e7a94ec0e9051e41ea8f9c61723e546fe3de92b688e746fc23944e388b24a742714779886614f224fc2d90ef2127a942ce7925f614f23b6c76d093d491e10192469cbf0804942479b874a129472f474b8e961e6a427c84f0ca9099e10182b704cd23ce28184b111e63ea27dfc5ef1f7d4c160ab8e2a8f0b1e142a453038a4a14a44cc52ab8a4a4aaa980c2a920614bfe49782d8a5fb1c1435c52fba062110473c529da53a127a6eec51f1bba39e297cc1fb14f93e3609390388edf1164290876f224536267c78f8d080a362297bc12724914bae9758b97096225f297ad2ed174a12ac4c04c6d8c2a31b2979c0d7089d221606c82a911094bc60898150a5df4a747d44e7b8a0639ec27052ed894e13044cd52eb895a131c4c54e7d897239f480652e9873e112425c92e7a07e1b1a80dc4590a42406a6f8c127238237c2835c05920d60eb295ed2bd09f94b9630c8ba888cf00b40188466a46f049c91b52e3873e4032970c1fb20bd4b7e261924ea5bb147c33252d58a224b5296dc61722054b6689281a4a5af007401883aca5ab14342838bd49b1f32fc2f791708aaf182c2ab8d8ea5a714345cd523d897648f2968c6170c262cea967c4bd09822eea966cbdf0992265a965c61705c54b1e9638b6ea5930adc1ae52c7898a2d82962cb37097e2ca272fc45322e1200e011880297a74b1472f92bb0fcf26543f38bd2a58b4b1c91e92c4a58f2f345ee84b317354b165dd84a717f14b0e0a78302a58310e421d9234a57f135424252bd8872150295dc4c9095e13144bf40c9817e03240ea52b9a57212dc2658ba4a5732604259899aa56f18dc58dc6170c2a2c6a95ac1a501da0752959c0d90a794ac638688458a1a1912349c69310894abe2248844a55b12bc2628baca223114488852ab8a522dda832d0650ca54aa629484af0d514446888848aa54f07dc86852a583f60b5a951c72d06c539fe73f818a9047129441152a18a52418a94fc25f05b91de6382876c8edf1de43b7901aa53b1dbc3bc505ba0b618e294dc4a31e1d4a662dd92329233366c48c529784062c0a8e9c52523a54a56101820114894a4e101820114954a46298852517f14a3e9478c0b0a1228aa947c5030a1e288a946c07502c94a2e08d9038a51314342838b80a50f141c60352858406290a941c6130c2a300a938d01f0f2e0b6c9388570a503048c93fcc9f031149f628b845d090a3c3c1c4927b80ae0eba93ccb0d03f62aba93bc52916fd49d656e84b315e949ce0fd8aa8a4e30e6c08d848a9b3f367c16e526f8a2a143451552698a1a49a2936c11b1e1d49ae28a89cea4d3145451352678a1a145451652658a1a3072931c51708ba0164930c0550915497e101924aa0a7414c31a525d856617aa92dc3351e8123be477879aa4b3080c1008a3aa4af08ac2cd525588aa45c2929c3a51e15)) (q (ReplayFast.packedGroup 6 0x8c46348c3a3e2008c46187e30c4a231a99cc517267213e2463c8b70a52231a99cc0cf0042192c1948178a1cf144c23a500fa1ce4ce4807534f9db2126477051118e0a19e43ce850122214d2666c858319f14ca619882e2a647173c74352a38a324c8a460c5171181088603082209a97024c6a550a380be428a79ec3291e7924b602f892ca3af08dc8eb529f87ce00f403c4265a53e098e131826525454a7e3ce87ad0e5a407c94f8362a643189433082af1cf14c562698c6a8bc318ac2f08662a5c7144497150f181f643c2446cc9f1119383670686349c3f048c6dc45d78bae387a97fc2a3210d4b4e1a4834701b54ac697f92c8a55f378467f81571c6d4ab62929044858f029c1634d8b8b62362c2cd4e7d8a1639f293cc5fd0bfe046292ac50524a925fe26184bf12fd433e3089314a173071c1aa506b8a224b4a7ddc42f089d36262868dfe87f3146c8ef404d809a0cac1fc91de917b03147dd417f836a05fa1fcc8bd009a14648678559265242e48358d8907f23ed488ccf2f0bd5433e83888e911c641aa2aec55d270542e628c932920d63ed49c450718ab215f248dc91b264141ae6c48e868d1314a4344404d8b3a013281ec333207a0b5a17bc2f70c0d174e2e9939d0bd53ef62e985b09ebb410c783c7c70d271ccc964404d809a1a4c7de9071255a308493c8613219d1a4e349804d09463c1c787819d27413c1e5e9804c8d271a4c2ac8f5d0af91a4e45e804d26fa3d741228f071d0e16fc95c86929f3f4a945484f7988863e7a0ffc1ff05ad3c260fd8f7895fb09541ae404d8b3a013232bc1fb0d39013602685590cae41ac2be46578cae0e6c57e8f0920e3308c55d81fb20e13c2657e86390f7a1c1493c85bd0a1a389a57ecb19161a2c5c57286390f861d247d38afc8caf167432b4e738b9a16c2565c35d05ae211612a831e8fc339dc3de870506664d8c16b46578ab201349bd93491596013445e937b073639cc32b86d3048a3c2495887e08d2739cc78488450d253c269bb932a908b0ccc99590b9205e2112349d1191e11195e739839b0ab20fc4957845d0fc21a4c9bb86568d27195c0fd86931501195e199932b22160b5c12281670e0616c427c8fb90b7e147c32b4693889216f42868692a5630ccc99588450e5a1c6418f484586ba0c7c130872110891f865858ae3162a11241998afb21ea1f847cf52af87524aba739cad5171639cc838c2d70b7a4ac2565cacb20e14cb60f3937ea0e315642be804d20d74dec8384acb959641ac45e937b009a2b2c1d493a1255e11742ac932d0b6216fc354851f032213e2996c24521c53a763278e9ca55f4e047834acb873622f49bd804d159639dc3de87bf255e0fc474385bf0d52147c99692890b7a1eb2957c70526b61d4438282d703f6298c28692ae9597156456593498afa41c69b68f5da6fa3ed49cb4acb9cee1f0c3a4839b159615ec8358f0708ba3d72835ce870b7e0ccc8384f5d9cee1f0c3a4839b1596156478383331eb94176122831e9ebb39dc3dd8fb920e241742df851f0b6213e4122816726913c1e783938a95972b245698acf1f4e2b2a77ec1b926a20752745c3331ef139ce0fd8a708fe714442868bdc82eb3bf43f98e8a809b4e4c2ac88bd02ea013483593952746178c266831b1b01082e7a38f5b0c9e3d72026d3930b3a156410588bd270a15f4739804d003a4e549cd85ab1b2e133418d934f115a292a915c50d0a222f7a747c09b271939ce9c3922a9aeb39cc12a825f1ae939ce6b582571d1d082e7398031003e0e5c10593849ce74dec3058e730c961afc9c24e738c721f0c3a49393273e39cc9ac93a583ee417a9acc8bd0b3a15642be922b07360074026939b1b2e4d6293cd27905ad4d669ac831b115939ce9cf88bd0c721ef4382939327423bd473953a3a736079c2d84e738c2218e43dd8fb90ab248ac00e939b0b7e16ac329832f0322133418d8e72a7434dec8ef539fa7263f0a065c0bf01960b3a991c1772645387606c8e1ca73b0a7415185b0a72715649c99385072e179491585b1003a4e6614e8250a6f7146c28c88bd27324e5c9bd539b8bd616c422780c504a14bce06192f2a6f74e549bd9384a11b03548465399a7263c1a75ed3511d794e06898937c9c7716f471d4f078ab215f42f28e870b620e2414e83ff1c3b031c16748bd8652182c39183290c16192c19481750396072478382c905020b246b1824d272a113c06d8d071186008c2df8bd3116e231c70e88bc9e0f4e0428c8f07272f4d949ca937a9e0f4e4c9c04e739ce63c1c18e8f4ea72b17447e18e869b0336047b6840d1eb10fd606280d907e94e4e7da93918ab24e3e2f285b0928b00b44a253818652182c9c0864aa71b0e24019538b87124e267e183fea70314640ba832926f24e049c25387871215f29c2ce870ab24d349c1c01d006248aa9c0c3970ab24df491583ff003a4dfe06c8250a6fb15642d885b50ba24dee1cb83fea6f30b241425377961607ec556417582ea068c9b95375889e341a9b9c32923bd4dc61ca83fe8b330c242cc8304a57f146c95f536f8ab24ca29b6c45d257d4dae9488bf10a52302a9b4ccff1e4e08e476f53678b7e16c226dc7190f5e136c190531592364c529b1d0430f8e1ccc1ae825521c54496155822c82eb4d8c0ba85590afa01448924ebf8c3a3afa964c33306bd) (ReplayFast.packedGroup 6 0x4e565f18201151d4a5630b90d0a4e74a549398b06a4bf497c305860d272a28fa92fc60b0c1a497a9cac20115d525fe305860d17b2080454447e792fe1f9c26184c90c1a2f323f3c6090c1a1f9a4bfc609134218344bf898aa2ff45fc3f15101a202483a9acc5bb26b14e4e3428076a71b15448d4538781ce4a7a9c2c1e710813ef62fb8fbca70728ac0958bdca703182c30690c4a6ff049c507537d82aa00b41195343875630ca981d303268626d29bdc2012269029e0538284a6ef144c81c536d8c1a1c8e1958722a6c70d340a741c3860a0c240e19355029d4d6e197831ea6b3080c45a4f0b9e16415a17cc6070b3607bc17c4cd399a60f8c75c4d93803a364a17cc2ab05f208aa99cc04f006604c405952ff840222d296ec5db1861485e22092fea3e70cfc30b903322ee410a8f8c441087219ea15ccdb904760ae28f0c60d0a2e192a8edd2351cce40c28ecc52523b547563248280910f146c44351c380ae1212811d00b08a6408a8d6c33f063d39ce02b8134821b157c73941098212043427c518b8a36122a5c9c5cd0cf52c865c9833f1641355e2158d56a2cf037c03d4fbf88620f52328c5251f7240b47df8650a05f40bc124514d803e3f42847c20103f62b126dcc03b1b714166118822d05ea07ba0a4c037014904160828148a0ab4cd409a41e983d21f72813c10502e53d168a682509e2b41649524efb8872238a729c1ed230538e626c817a9c3f453480b42b9a1660ae270ac3af005e04d26dcc23b00ed36a601b807899a332fc30b86151649241600d8904997707140a94a29814629222bcc5791135241601783ae91f3108412f929c91eb27b44e7821f1451237e0f682a50455235e0db92b49193003400987d6912710b42e5467385ce224c02f8672918f0ab411848c3824e366245dcfc31e5d22d686885ed246122ae07291e100f5227e26491e891370164109489385c60b9c0d78148912310e41ff48879f5e1212432cfc30ba216ba42ec3fd09ed210602c8e8e907f18748139044906b06d40bc48278372423a34fc05d0d3d207e0f7822e9007165429f47a581ee01940e387a48ffb026415280da8fc7108c1bf83c683eb09440fa85ae86d30da432547458362334239fc0f1085e426400f83fe892f15642d844958b9e16c21c0c517113d0b9610f8584819f1d843a24017910e005c1c082e5019e1f8c7ea851f0929033e8f880cf10061ff40a2882705ca125c39f48139dbe0b847a74803895e226a3fec2e5019e0b7c03383171c6d0b96067801709aa200c0a283810fc6147c332832f23e21484311802305ca1c4438c87611b0622d445d81398a2e117409c473f819e47c43f687c50f16219478a88128bf30cbc96e40d381ca01ea067c0cf0182075439f851f0fc6033c069853d002e47c42fc87fd115612c47db87bd0f8a1d843c58d8320c6224c41a860d0a2e40622fcc38100d2019c1a2830d0bf2033c06091ad1ece073a24bc497104d202e286880584021f6e2dc869c8e7f008c00b91d90ffe22422b4c50b246d125606780c10929125e25786150fda36e43de811b0e0a1d8478782d7100a07dc2858453107e402c3d785690736153c2be881e892b07541b68664802f005c26a87e311be033c06091ad039e081628c8d22828f186c81390f4827313e40b38320802f005c06980cf0a8247c4035806900ce470c09c8611040a39dc3dd8fb9092a14a487a8cbb1f2e3bec7298da910ba0a5c24b88f9020206bc0ab814723fe459a24ac13923860814308801701a6033c2a0849511be3c3c464880b0d53049c6dc4495804601ac034806700ca3e5c77d8e531a5237ec35487db11f210ac1e58101035e055c39f8fed0291081624a8139a3e2470c09c88870a5212c41024139a386005c06980cf0a82221c8f8806b00ce14a43f18cbb1ca636a40ab8826802f005c8e1403f8c2a36e200bc021002e00fc09c41718a16485a01fd1f1007e237c3f1817111ea184408d88411b7105c601f88df1186034c067854119761f8c8f880c100d2231c41384b11df607541ba81711e89231e03580671c723dcc2498f649187186c8f884af116f046c6dc403f88ba034c06785410a2e00fc27c48a7a05e4b2244dc4b1104d225e198832087030e048ec485d80d2019c77d82e11ca5149e286879c8703230c8f88495070214343079054892b21748f84381a3e2230c1c085270929221e01188b68a4f149c42ec4af1083132440545278c5a183c42e8841110e1ff42938834910f051440148419016149c420485d8c5a0ca442e8887112e148444d48878c1e18dc3de832910ba1c14432880b0bea0b640938723119121962908145102521762fa8f668a4f132470f44a18b7237fa1c0c381092b231c8f843819186183c315862d0702225c8ea918b05cd0e06316862b0a3e47c4461860f095e14842938495114e24143f6917b0f7a1eec382870f05ce0e04229933911ad0e0614b876b0046019c03284a123fe19e41c083c90e82420c11282d7254a08dc11a8887059232ba24ad1f1118612bc30784950c6e1eec387876b09422174173858123e5217630784af0c5a18dc3dd876b09420f044484495a3e21484316862b0a3e01ac034806708a6125470a886526722172432c06b00ce01a470a862d1136087c43253398bea17f499c48f98b061aa246fd1f111f214a429288de918f))) (q (q (ReplayFast.packedGroup 6 0x155c031941321ee420c352874307c206d433883cb1a5a4f7c69987cb02a5155e03194130d4a1d0c1f081b50afe19c41e58d2d029e054c169811327ae155c4918d30a7eb0a5412553e1a2c634ca9ecc09104aa41ea34dd08311a106d6a0681b52816350c9fe8d3f01ae0f9ca0341b5a816350c0da93fd27b106d6a058d43282650449f08d33034e44240da81b918f634bc69d808f052e1a6c11c93f527a234daa09c0e727e550462bf93fd1a7e502c6a180d70a460e3c1c3940f9ed635029fed3fd2816350c20e93e11a6644240da81bb037231ec6978d471a76039c24c87cea817502ca06cc7b0186021aa05d3f52813178c6a440e581ca4ffaa03d0d91a79501607293f3a21231ea6dcc0e51b714f869f980d527c234e29f9d10927e5500e9e38d3aa7f7165411653f3a7f6352469693f318f54fee9fd81ed1a6a06d40dc8d2f28030c7469d53ff8bd234da9fec1b71a594fee06a9182a7eb4fdc02e81b7036a06ec0dc8d2d1a5e351c69d93f31a664fd414d864f011e069c06b86a50f9e1e9c24c85c927f334fc2bf83d4a7c30bcc9f053f78856109c69f8fe31a814fce02f93f327eb039407393ef1a6d0f2e24c83caa7e706e469d829b0376351c327842d036a34bc04781a70d4a1e9c2e4857f22c64fc618e8d34a7df17a46a153ed801a34d41e6857f22c54fae46f80911a694fa616f822aa7cf039c34f4f3589de3cd29f2cfd118f54f8e07c8d36a7c308ac0168150a7bf0a7c8ae823127ae34c26e2c0f91b8947362f18d42a28f15fc1528d35053e34dc1568d4900be0a1c8a387810b92036406a864d0c9e15046a3400f835e017c17080090e7a436c872800f04510026004800b23993fee074828705560a9c6998d35277e4f04698909f1ff61a8a13fc27f04aa08ec51e42fd9a5a0bf469d535382224d4a866cd41071e34fa299c36b0a650ae61448255219a0ae29eec499276d0a4e04882930e794f6e799841d27b3106c2108d3f1a8235242c7838ea7af08dc69c82f31a6536ae1c58daaa7ab06bc69c82f31a594f4e087814ea7a317946a453cd9a5a4e860de8d2e9ca70a1c144828b051e34d46998e531a914656063843b1a8202247b550e18dfa018c69b80e9047600ec03d8685212a4654699828b03b64eec1118d4905be110421d8d471a8243849bec1b1035a4e8469651958dfa34dc074823b007601ec347875d0d1a1c04342873908324f342bf93cf1a92110421d8d471a82024c3f184991a5a4df40de82fd1a5e34ec0d59194a79f34dc11d80e9051e458c15d82551a694f3620c80e922b2350421d8d4906f30de422653cb81e63ccc63d86fd047600ec39a53c986d634e29dbc1551a591e867f880c71fa11d6e1ba8d388e6b039c03d46fd87c20f6463d8fab1a791a8e12a86a28de34efc69981e501d21cd43ad87a121761e04215806307c211341bc857f22c644ec69a82ab228e34ec0d78d2d045e14ae1798d3886f30f8421587ab22b20f2c9db8d410a560de46a345c7851202446b782550de242f43d386fd225e171c19c82bc91730a5445c53c58b5635246a3842d053a0b3c13693c51a6234cc0ed82990b8a1e84872822905be0c4469c53c785da34e29e2d1630b420c6c69c521d812248729e1c9311a5d4f0611a82391a6231ec7fed3bf1ffa350a9dfd3bb277b43ac63d53bb81d20a6411c88c587c2355a1bdc28b00c21f5c83d81d903c2094c80b8d34813f0004005809e86f310749dd87a121760f241bc801306f6231469e53bb851e10742e248c5851e107477d84f31a5e45bc0d581a91a6234ec69693bb1a66160c11a88c4a7770bf49ca53b786f634f40068379051e03a420e80630d4a43dc3d391430b8a15fc2c18d3322de34c46b791631a694e866338d2ea72b069c0a9458d8b060dec21583cc8b0f16342c3519181b6175c8c890769f1f4e5468983e11f1d4e561ec83dd1a492f565ea923da47a132c262898ea62b16f44b04fb1898613245ec4d5186662a42590cb2106622d7a6a6c333164132b67d88b5a987f313c626840d187d324e64981591959256e4ad825904aa35424adcd4d04ae381a499c9330246049c4ee493392b604ac4994ded9ed637b26fbd3151bee10246a15315881a10046a05195851a1a7a4bfc60b23291f9e30482c9063625fc304860d0fce4c5263cd3a118f14e3e216878c98eb31d4883c3dd276d31963048c6492ff441c4bf4c6586363192883c26d0bee4e3a3e5c2df0f9525fe1648609220d1f9e3f3860b0c124e544bf84a91836080455653958c16182430684a5095e4e529dcc4a9174d0a0e8b1915d05054ede1d58c70a70324f42698c7298830eac620493d80a64e022e3c2950b8d24b6700892d002300441e341c1927a049c506417d838213b40be53b5822a05e29d9c0f700914ec692c8a6ca5cb186c972407d80fa15229d7c4eb1df54dde0959376a0573ec48158faca05f048c81c4ed1812a02647684dd9a05e3692673c25904ae36c2480c09b01322402662c50f200132060ab8dd898ff00dc3ec4c7d98fe331463e82551901331612b8259198d31fe63f8cc504be339a8f5c5cf23d6125216ac031005e0b529d6c51b26e54eae32192fea753026404d86d29e3f0ea478f40ef850603bc84c53a7a2c61fac2d853a38a1e1e729d0c3e118ed4e7e2798fd8a73716e445a50b3a1660afa9cbc1db05ad) (ReplayFast.packedGroup 6 0x18469681a9104e023c02f86a50e8643dc84180e51a66160c07f90a30faa08a49e0801303b634dc1e48d3100ea126e8c68c7a82330afc69f842b01ca34cc2c1806102ce34b40d4808f00be209c07f82df05a60464228849121ee1a9485190db0faa420c3a1849b278208a400981db23fe0f2437080750485124615f8d3f00c234b407f8021004e06d406e941301b6350c219842f1a8e1c946a040e581ca0a9415594011a6903969ef802d01ca0aac9e3822a81cb039469d858b0b22124415f8d3f1a9210ac030816724f234b40d4808f104e03fc017801b0042009c0168c3d21b6124c6a2852b1a6e41fc169935d060e3ebc7ef452b80c234b42bf8d3b0b22352402f82bf1a7e10ac0d48827011e43dc2958781005a0c7469a825104a6172c15f8d3f0856018469681a9011e017c4138333214114ae15293f089230b7c46f93f0857f0184696802f057e06c405e8d46857f018469684910fa234cc69c82e11a761e8463d86d70a5615fc16f8827036a1f4c15f8d370dff0dac1a742bf904e501436b852b0afe1e8463d8239243a34d40308d2d09220b8469d82df06f60afc047835b27850afea02837b057e002c90086fe8fa70a841538d371a6a501411c921c8fa3165429547a1805e006c3d046d7805e10647f846b39a763a5c69a40fd80c234b40108027036a399c07e8d3b22d20b84699466b880223546a0452b805e0f4a248c52b087a351c0308d2d083206c42188d43282603fc41384371a82024c86d84911a8a46d469c452b805e3fc203dc52b00f5196e11c80d30a57001411144278d662342212c29f005a4fa2042c23927c9018603080851a92043c69783cf855e34ec15493f0810b043c6978061010a34dc180c2a11a760a749f84085810a34cc69c82f327f9021603080c500360c0411c93c118f6021469f437da80a160c2a58ffd1a610c060178301084210ac6a191791a7d0c06a028301021e34bc047882700c2036401781b51fe234fc2c183cf0fa90c0603080d9018a043c6978113022200bc0108027035a06ac6a38d3b19e244246e982ab1a9231ec69b8d33060234fc9dd931d1a850c0661e87d280c3044c088802f187a0df40308f18839b35042bf838e80c301846a487d1004e00840da837d01b614ac699882701ba442479986fd1aae31ea030c7d1004e00840da837d01b603742138d3b0a5634cc030810f1a5e023c0898111104e00bc61e84250cd635040e683011126181c2d483591a6a0b7c85b86d721ca1d3439e816f21990c060da8427060234ea0e6cc3d036a044408984271a7619ac6a0857f039a196c69f466b8b4e0c04303465b8fa2009c01081b506fa036c06e852b1a66209c21191091e661bf43358c7a884b009c01081b506fa036c06e84271a7614ac6998061021e34bc04781130222209c0178c3d0cb6197c3038d47035a169c6a0842509ba1a943a790cd8abe43323e8c37d022604440178c3d0fa23c663e98d3e8fa3109c69d852b1a663c643e88d489e3314ac69985e51a6e08e49f943018cb60c041ac47d1a78234e478c8d3686fb0df4072d4131a8644240728c7a86fb109c69d837d1a720bbc9ca437d883214ac6998061021e34bc047882721ee1a943c0874f0b0e35241be84370fa10df60878d2f011e209c20c852b1a660184352874f0b0e35046a48419011e209c03086a50e9e43dc3c08e8706fa13746a3843d0fa334fc2c185c486fb1064017801b07ee0df41d78d3c8b0f106421f8441087634fc6a387d11a81109e2958d3300c2043c697808f104e06ac21387370b0e106421f844108761a9469f8d471a821d3c3e8c4dd0fa1161e2138113022230f42c38427021e34bca0191831a81500e01784272806242c69f8737021e34bc0478827035614ac69980610222044c44986a50e9e0dfc0da8c3d07ee1364a0586070b524fc2a05c6590a85500e2138737021e34bc0478827035614ac6998061005e224c352874f1a8e500c6a084dd219b0fdc1bf90cca80734bc8c1c5ab27e1224e4498d47085243364858d3e912706d42e785408f473ccc06d47378042009c0da80dd2826036c21a8d42884f043c69781ab0a5634cc41380ff0042009c0da8d49084e0374a0980db1a8610c42198d3f1a8e160c32787370f46224a39bd4131a8610cc6a3842f1a821374362817303023fca213cd492306043c697808f104e06ac2958d3300c2109c87b8781005e1cdc6a390cd0b060f4c69f50cd8c9e209c4494737884e00bc39b8d3f197614ac699858300c2043c697808f104e06ac87b908305be234411487d51a6a076c9e08d311f6a34da213c42b084e43328c1c1b5230618bc0a951838226044461e855f0c0d14ae2959182a7fb06d40a953df805a08b28c1c02d0455209e4138287005a08ac41391831a920a6ca015183904e0a1c0169182904f34cc1458d37004e209c14b8d3b0042374a413cd33051634dc14b8d3b050e209c14c85dd1a914f5e0d9939505de34ea9e6c1b1035a4f329e4c14f1a594e8601883d2a2bb0d5c2e4c64d0b913fb6210829b0e791f2e69d8671835e34b40d593a08aaf06d40a740d38472034a17bc2d302260bda1e5c3cb036634ec9e481b507190f2e1f094130856018c14a80910d421e343528fed0d0a1d0c2ab83cb0b0634cc8ae89e11a620b7c01d807b27be34b424c80110e890f2e04882950856)) (q (ReplayFast.packedGroup 6 0x184696882701fe0abc1548d3b1a6a06bc1709180810b004c08b8d330012351c0128d2f00c234b441380ff09e63504049808502ee35241578d3b035e45820bbc0251a5e00246a384f31a82136400981171a660afc69f8583221d021606c80130012351c0308d2d01fe02d4a0994051a8634dc07e814b0d5e1d3417f4013822e34cc0048d47057e34fc0da8013282650140068d431a6e036407e82a3053a14f46a48d350b0623448fc82fe80270afc69f80611a5a045c69980091a8e00946978021004e004c0d78d3b22120f3c63d8d49010a1ec46a193bb1a6e421c1b788e8810b031406c91b31fb20d1c0bb8e488027045c69982bf1a7e004c69d808505420a9c1578d371a6a352404881e10b064f046ad4085810a0c0410a8d48810b018469681171a66021469c814505be004c69d82bf1a7e00246a3805f104e06d439e86a521be1e9c10d8359045234dc299836b22ba3522114c54b047208a21acc1171a66009469780611a5a017c413802d243a1f5c69a81db202e24c46988fb504a60d6c83e8d368437087c1e0807f27e502160098d3b0012351c04283cf1a91004e15f8d3f00c234b408b8d3300be209c07f82e1010a3524180873d225e428c86f90e500260f041e2821b11e201ec114d3bd1a61086e08b8d3300c234b402f80ff0036086c336806f03ae31ea009c0611a5a209c07f90a300be1cf487290bb022e34cc15f8d3f0faa08a400981db079234c403a93bc810b021408b8d330012351c0128d2f057e34fc0308d2d00be209c0108583042a1cf43ea90bb21ca4f041148d370026076c8cd83c91a62350c1f0849a842b0afc69f81171a66160c2df80091a8e00946978021004e06d40488093027e34d46a0843909e6036c8c985ad2109021608b8d330012351c0128d2f057e34fc0da80d9010a02440498d351a820aa42798d490a8616b42c19085027d021610a8d37018a045c69980611a5a017c413801b0e7a43941ac8d49055234d404290b686b30afc69f88270b064f041134215822e34cc15f8d3f00c234b402f882705460a746a48d350b06024410a88d085ff009469782bf1a7e13642798dbb1a81045e08b82a51a6a0244413829f1a6e50140308d2d00be0aac69d81af0d4a1d3c06c80091a8e009469782bf1a7e09ec7ec8d4109b236ea08bc0251a5e045c017801b0042009c0168c3d045608b42c5935c84f710e49cf42338872046627983fe801b008401381b501ba504c06d84331a85002601680091a66046415593e9001234cc08c82ab00c234b40d882bf1a7e12640128d2f022e045441380ff005a30f43a286b70e8609ec86d80910126003469a8d41079a15fc11985ad05fe181a13dc02d06b104660048d33005a34ec08c827b280a34dc14f8359892215fc116427b9a7609ec15f8d3f01fe018469681190e8a1adc3a190a9001234cc0d88499004a34bc08a805f104e00b486d8293001a34d41e682a50afe0c041198d49060e18b432788fa84f70afc69f80ff00c234b408c87450d6e1d0c85480091a6606c424c805f104e09ec86d829327d909ee0128d2f022e30f4a028d37053e41642bf84908233002469984251a6e501416f80611a5a06c4016822f228e08aa004c0611a5a0024170837d1a75002608c8d37057e34fc13d8d490b060d640308d2d0362126441380ff0922002486d437d823234dc15f8d3f04f635242c183590a3e06d416f8d3906d60d5c91a831886b30afc69f80611a5a03fc14e82a11a6a34ec17084270e8909ee08c8d3700c234b40d882bf1a7e126441380ff036a0a8c39b830121b60b7c13d411982324fca072c5832782039208cd40500c234b40d882bf1a7e1264413823901ca160c6a48119060302440498d350b56350208cc0611a5a209c0d88d39057e34fc24c80ff1c02436c79f82df05c234ec1b6914e81cb312446483cc804b03940128d490042009c0da82a30e6e45cc0128d4900c234b40d4808f057e34fc02f8827083210ec22084350d4a35046a38d430e860462072c0251a92018469681a9011e0afc69f805f104e34dca02837d0d4a1d0c072843b088210d46a08d471a8604661bf84990dfa0f1a072cd37280a018469681a9104e023c02f837d0d4a1e0c0728d3306020b8469d82df023200946a481b5237a351c1ac82bf1a7e01846968499035200bc326853509b213741ff8d4086fb018469680e51a660c041708d3b05be04640128d49057e34fc0da8429237a351a180c119057e34fc0108027036a0c0469b837d1a7650140128d4900c234b40d4808f057e34fc41380ff21b612646a383cf8882197c8d9437d823250140128d4901ca34cc0308d2d0352023c15f8d3f00be209c0da837d225e1f3c18e874d093234d46a385870b5635041bf852f07ed0df615f8d3f0042009c0da8301883210743d14119804a0f3c6a4402581ca34cc0308d2d0352023c15f8d3f104e160c2158025023234dca02837d0a5631ec17087d31a7504661808025857e34fc0728d330b06018469681b502320094a0284911a6e09ee1708d3b0dfe34e2012c2bf1a7e10ac0728d330b06018469681a9011e017c41390f70d4a420c3a1852b04f634dc9e0837d004a31ec0098005079a051484e427b80c234b40728d330a5634e41708d3b057e34fc21581a9104e023c02f90f70f0204642c181b504f514ae15f8d3f0856) (q (ReplayFast.packedGroup 6 0x24420e910918f60f84009828b0472501402e8009036a1e3439e8d170d0a439403f8223028a4f22014c0071a660784048841d221231ec009828b0472501402e8009036a19c439e90e50446009617093c8804306bc0b740078026001c156925d0042422c69f4021800e0a9469a82ad1a92008421582ab1a76004ca02910918f6017401285c71a6100960f28de48043442463d8d3d07ba009400382a51a6a004c15980210f9209fc6984021a21231ec69e83dd007a009400382ad1a9210ac1528d3501220aac69d8287002600a411d8d311a7246d40104029a80a442463d93d50d3d009600382a50219001e0348013280a442463d805d036a30f40038d432156350404980291a7e0094211837f0476178c6988d391a9244ec84d8c9b05e60bac17a828f0afe162c69d8d2d0c0e06bc39e90bb07920f8c1ee8d451a7a18fc2254029800e350c03481b50862036c01585950dd900960038d4300d206d41f880251a8e10cc3fe85e30b6500960038d43002600240da85e31a9200941479405221231ec02e8c470df606d414790dd21a9009602f81b1276d001e009910918f6009469f841d005215fc2c88d49051e0184003823b1a621bc42e24007a80a442463d814b006a001c01e803b0f5634f469887410af607943809185041d018620e910918f60f84a0286850d1e1ce43ae83788053009469f80130566442463d81b5227634c401d823b02961a3438093cf045a018401440139a6e004c08c8d33053e00962ca802482334ffc6a18d37002601ac0da81ed0232108420d8d491a820a8c04d80da823334dc9e88d37023205dc69a829127fe350ca09910918f601740e981771a6a078469c8d37023202ec3e582a106d617941678d4904a622e20f6c1771a6a0a448848c7b1a724ffc6a194131a6e004c08c805d083210f421f8d471a92074c9eb81b11a59074e048881682ef442463d81771a7208dc6988d3706ea074a0bbd3ff1a86504c69b801300d604640da8d3903da45d40bb8419087a10dc21f8d311a8e35046a481db012624a414c9083042a1f5a0f6cd3927fe350ca098d37002601ac08c910918f601740da8d3501220a4484f90e5210607bc0f680db083210f487b8d47042b4f5c46c8d2c83db026c0f6887083df34d40489413221231ec02e82a30542352469d87cb1fd907b62c4858f0b6d05de9ff8d431a6e004c03581b522ea22fc21b940e802717a40bb8d3f221231ec0da8d4303da35040098d35013245a469985e51a923dac14c8215117e08dc69840139a7e04648848c7b1a8607b46a091590e82420c10d80131a660a4446881ef0cee05be16f93951a59004e69f8119221231ec6a181ed1a82456439d874d02ee06d400991691a92025c14a8dbb1a5e05bc33b421b848a07b46a08d3f1a8605dc0da821b1a661fac00985b6843704648848c7b22b21cec85e81e1052219dc2f28d490f964fd4150914483df10748848c7b2826017469c836b1a761f2c170829321ca23420f6c177036a026c8b48d331a8634fc8848c7b0bca352414c8215046e34c40f682c91a4240720f6c1b503a9074e14e8fc482ef34fc08c910918f605dc32481ed03de17942f48d491a86086c69982830b3a074c6a084391a8e0f2c9e28d3483a706d42008d3d0756146c0e9421b84a610648848c7b0532085411b8d3104da34d40f088b8842b442463d9413118907be16481ed8eb638720bbcc3d03da05dc70e41ed84a6046420c8c3d0bca3524325826f04ee34d469881dd117105de1b88d3882970f8439a4119a7de17946a481191a66160c69f857f071e3504200906f1a7904669f7857f22c634d40da85e51a920a7c01481191a7e442463d87eb0796351c21c85b482330a7c012411783de08b207ed13f1a8d021620e83d9234d01ee69f8d3300f634c40428d4927764fca03dc28b00c6504c20c80c7001206d49df8d49087611046a08d4701260dfc37e93cd21ee1e3439e90830d0a42ec1e393dd05be01ec8588c7a810b0acc06c81b5232a438463d40619a9211046a38063282610640f281ed1a6234d414493d926fa017e0d881b305f900969d093fa804310ac6a2828f280a0f8c0108d350122009469993c11aad00966a283e321361f2469d82f31a5a3cfc24981af1259008614794050042458c9e08d3280430f8c6ab93e080270ab42c88028801f0e1c439400d8aae002601782bf1a7e00946978009083210a421181191a8d00260108027036a00246a3800f010a352422080db1e6603f400780851a920c040048d47001a004c08b8d33057e34fc0308d2d00be209c01080272212485c37e8c7b1a6e345c0a587410e86420c347865b028201fa0a5c2bf1a7e1bf40428d490012351c0098441004a34bc01787e3023304646a040fd810a352408b8d330012351c01080272212485c63d82391a6d021600780091a8e00840128d2f010a34dc8cd8d430026045c6998827057e34fc2c186fd1bd21d0405ac7810b89021615f8d3f022e34cc0048d47001e008401391090f6231ec9dd8d42801f004c08b8d33057e34fc0308d2d104e021405a81771a92160c0078d3b05420a9c69b8d3527823fec84f8d430dbe1d0c877858d1a823f2469e40b581b2004c08b8d330012351c15f8d3f00c234b407f80b5282650146a18d3701fa0a8c14e814b1a9234d435a85830d3505de00981171a66) (ReplayFast.packedGroup 6 0x55c67e406197de14a4604405fa55e017c6d0815d1961017e0ad8159192d00f66cb85b080770b241bb40299a5234ac3278d0a804b3e3c1f38d1a8043144c0959248802716f4051851504d100362df8496801712a4004c453074a14442364007883e06cc3c64005855e4222001cbd31bc10006000800701f2394c69b4001800e4f6c0008d33002634e417691888003004c69c836d221231ec0da80011a62076c00380dd018a004c01480050d0a425411182df0006009469b82b91a6a08940068d2d007a24c411081a91a5d000e0008d3103b600a40028685212a088c69c8013000e03748848c7b00ba01a43c6836d000500160008d31221231ec01d8029000e031c799807b0296008469e40018052001c060910918f600240008f3300161a1403d8d3d000a1b7c87290830e86017c04880931a6a4e146a0405fa21231ec003800d1a5a3ccc03d8d3d01ba017439e88d900be351c1788d3f07c235a40a540058052001c006910918f60004799800b0d0a01ec69e8059000a004c69c836d1e7e37e41114005a21231ec03d8d3d000e030405f800903b20014019814b070e34fa005c013221231ec0068d2d000234e41b68029000e037402e8009187a4254001878d00d206a485b8d2f1a6a43046c880ae80070244047800b1a6a34bc1b08222800300a400380dd004a34dc033835b216600a400380dd221231ec03b80610002000a033c0251a6e00a4009800d1a5a001c062910918f606d401e80030362351c79980610d0a42540338d3f277646e46a44067800e00346968f330362351c0d48d2f0052031c06080bf0012019c3358d3c80cf01641c3803303b208942bf853e80c3001c0068d2d1e6606c46a380dd221231ec94f807f1a7a1bf41788d3e8007009469b8029001a34b400380dd018e442463d805d0f1a1cf484e80030d0a4394002807f044a0f049fc403d801a34b400380dd221231ec048808f017234d469783610db900a6003910918f608e49f14021a1b234fa009c00727c6004c8848c7b004208ec11c806b1a6207946994021800e03748848c7b00ba00346968d3b035e00a439e90e50f1a1a1406380671a7a00f469982e11c861f5432d80610afe01c40a58020807b004c0068d2d1a7606bc8848c7b00ba001c06e80290f1a1a140338d3d018a326c01e8d308053004c69d800d1a5a001c06280c100120244049800b1a6a35040148d3103ce210469e806b00ce1a1484a8085193634ca042c2e1044501ae00380c5221231ec11c822b1a65019e003910918f601ec7994029802600346968d3b221231ec11d80291a660b8442b4029a7d6004e69d8013005234ca01ec007018e00f2014c029011e34bc0498d41012234d400380c7187a458c69c858b0c5e0bac30384f526e100a60068d2d035e001c06e80c5221231ec02e878d0e7a1a1485d8061004a00a469b8d3d00f608ec69888fd227634fc2bf808480c33ccc0034029801a34b40d7910918f6017400380dd0f1a1a1406380c1017e002461e80251a6e34e417582f5005234c401ed3cb100634fa014c1e51b55009607c8006804314fc69f401385be00346968d3b035e001c06e80c7221231ec79980f91a6e08e40098d3d21b234fc1f080610002002c1e180d2802700f403d83e70d3e1a1400590950445001e0108d3f004a001c21e93cd1a8d001e0108d3f221231ec00980071a6608e4012800d1a5a06bc69d81b500d63a5c69a828b280a00a4342868d212a1c0484f82bb0d4615fc1298d3120da148a014c0671a86008469f910918f6004c0038d33047201eca03402580ce350c01480211a7e004c0038d330516442463d8239280a009469e803d07ce1a7c04f8093039900960108d3f070e008469f8ff10052008469f910918f6004c0038d330472501421b8d4101260f4c2bf802506f634ea03dc03d07ce1cd2033c5e3004234fc05d8d49004234fc21881b500d6019c03d8e971a6a001c699802900260a2c8848c7b0472229484f406780ce350404980211a7e10c4014806b0026001c699828b221231ec11c9405036a039490e80250d6503960108d3f017715fc7df40258052004c0038d330516442463d8239280a00240da80250fa901ee69d8431036a06cc6a38c610e2a1502033c0211fc634fa014d3f71a92008469f80238b1e3f72010c009036a008405d80228043019c01480211a7606d48d18d3880d30b7c00481b502824eda02fc009036a050c9e44029800e34cc0148d4300be442463d801304720a2c11386df0f4e019c2f18d49001206d40a78d2d0362351c21985c92365019e00481b50047053c011405f8b065022011c0291a86502402f857f221231ec00980071a6634b40148d43051608e4a0281b51aae10ac0728023243a126469a8d470866150474b871480bf34b400980071a660a2c8848c7b0472501402e805f1a92160c21580e5027e1f5c3ea878d000a05149c9405fa39a00a61da8013000e34cc145910918f608e4a0281b5277601ec1f0841d1a9200a469a80990552036c0338d2d00be1fa4030c05d0f1a1cf434f8d170d0a4394002807f028a088a02fc1af00c234ea014c0071a66442463d801304724eec6a483b500f600240148d3b055e017c0308d2d070a025c69781ad01f901861578009036a30f40d481b11a5e351c04b80db191a192c0c984ed02f5017e0038d3303c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ca114c55f172647c47e7822907fd101e2e7814b0b4a18ac2af887917261c544488fcf068e08a60189256816702cc5d88b99176616e428887ad0ec6002c5d140b3880e16e428380b3174219143909101173e1c54114810c8167173c20383ab074a02cc315855f17261c547e7824718ca0be2059c407074a16e428387ad24aa1e5c8b280b2880f2e745b38bc108aa141c2e78897080e2efc43c8b930e2a147c1f8832f09c2226433e44078a0e184c2038892912f4ee45e044078b9e115428390610f7a1c643b087770d8e101c270851f0cc217ec316849524222caa449c79d0f7a4ee431947a7802e072c3d342478bfa4dc43a6907681672f142548ba880a302cc123805120e122165d083a51781217600b846310ba00ca43ec35f20c60cbc28f91aa90e3156424a4597802e165a433c9fd24062e5a004d223214e0022370c561112105f6370817c801b091400648578b9e4462420c60906da0da47ea8517099d1536825854c90674d4c0a741c183823212415c51f2029209e7b18edf0b063dd240bc5b92635204e0fb92cc877f147c1df48038a3e110c80a47fd9b7e325411b8db08f23114c3c8449f828a127a3fac5171dfd1fbe9828dd68fd732ac11a8ca88fd308dc70847e389b20ffa3ebc33115fa3eb23eac32b04f90dee2dc837a8fa716e49c647d1902638da3e7c6270c811f2e7508e830b063aaa3d5c23b19c91e9e96981d28f47184c30b8a5c8f4316bc2da82a91e891e3e748863f1d351e263218ea28f0b0cc48199177241d1e0e50f8a150a6228b23c0c16b1b091d7e04b8ee481c303846bf80e91aed038607080e31e491d6e12a8d668e9f02340498d648e9b13bc21c93708e973ebc245446388ca118c01941b5905606d46ac840d1c991d1e02882108e8b1434935474189aa49f2125c5b91b0907860f0829104951cee2b1824f0b611cde6408cf48e4b06fc9da47178aa208042b746ffa4a2307237ec5250a422eb237dd1330c6503de2f5866101ee4c72378d31d0bd51bae67380008dd3198c90b86648dc34ae45dd84b1130d1b7e10181d882fb4ae44d08bab098e2fe209ec4f1027a05f424346dd8b7216f458843ed840224648e740cf894e403406783ec8daf04345c9826f27111ad6199905c8d6716e410092188d4b15443f746a382f6166a1f7c32b24de0fbc51885b90c8a1c348e789d487df1a8c399870d0656167451a832713f228ac50d89d5140e12b41e0844905ae0d8c5e5823b0f121d1c1f746a3865649bc19389f91456286c3c787e503de28dc2ac91eb0886281c256854c8d3f0fc473d427f84fe0d7a34dc7050be519de1988717112d19c609182d925fa19b6263928c8cd716e449d465b8a3e418a2fcc9f3024625c22f9c7870e5a0d7c2fc85488b9708e40bb45c99932056c6d1413b805e007c09d45c7848a04322e2c0590af643122d6c50902d6048c64f81848b1b470442a458b8b16048c9bf458b932a04ac49f4589866240022c3c123256115e69b58c1685eb16e417a45578c3649122a5c1bb03a90b1e19482c688970354225437d8a2637320a1c5f706f9019603281428a8309d482341eb83d615e229fc0df1b5114d616486ea8a6700dc8b3452b8c9a433a215c631085513d628b8e5689e703c44a144ed85a64d52210c4212539126e2898866892316ec64e444b868e2212219c50b25d110c628d91e68857184448d4427864e4de2212c4b925d9106e2899228882f143420b4403870e0e4424543f797462ed42948bae879f16bc2da843f19410f36106821103ce47521e5c0ed12850f260768c44878f015482443c5826a04dc02b88c0820b06a4082414984ae05221e1c32b27310ed60298389075d0ece070920486cf0d9c32543858366193c8af4025804a3e3c1f183df07b63442012c025070a0fa41f28d18870b3e1c1f58d0c804b00947c4437f9c463d821bec5fb0c06034a155c2ab04610dee28683a509763c2a1bcc74b1f4d0dae310903286c314dc83b4359859207b49bc4305843e0902180c1bb235d0bfe02685a485fb12f43fa42e58c460f04172414d9196053424342f58a22494a179c4b726210bc62a885b91fce1fba012c0251f250b5693191ba80770c9c01d42cf8256439a15fc6d10736483c3de91110f75045608a8834857718b4182936306110ae62de93a2855b4bac97a8b9b131e12d45e641af835e256c6a7416985aa05a2152c14501c90a8e41988888533147c1c042938aa2488a141c4590806102c270875f2015074e0e9866480fb147c03e427fa0820b8a134c2010d3908a6197905c844f12941d9422384063dda110c54f0bda086e43e85b0842b184444f420f894a00220f7c33321e907b6106913d042107962a8861f0be5076e2c888c683b3184c86841d386ee485c33141cd9ff21f7a0e0cd11080a343a0dac82b1c8106be04e895b1c0a097c70d4193813a095c0ba417b82d23fc20bbd15b02ee0e7c53e4177874a456a0b7c1c10256048c4c940b181da02c20b0c5131d59052e2e78c30828703cc3d941418dd2199208cc42f07fd03f619391e0809f013c80140e58246058497e82d881a705a41e940c18a4a1e1205dc5bd0b722c0205cc5bd160902be2da809f8876238a042d36b184501ee100807b05b901fe30a8bea80f7366c2b74077805e007c09a406b813610e484040698a4223ca033ce351bbe) (ReplayFast.packedGroup 6 0xa8437844138c4a173c67088fd2469091e2e7824719c109ae005803f26da09ac2d0862511e6104c2fc86df100a251c53b85b911e11b7e5dc8a7b0dbe260237ac5391cf206fc1c046df840216e42a889188bf32da453185f90aa208042dc8d9e882723cc40289c684d7002c9b6803f0c4a2d9c48b8a03176e2e9c4c1812309620efa01fc6df178200fc0058bbb12ae1dd44268649118a281c2878ae30b76028c2e787ed176611742038bc50aa249c437a8753092209ac12282b31d9217ac1f884128fdb052c59784d90fd9213636f8775140e2eec5e0803f0016052c59791e117661fb63238bc517561544310852108b222023bac8a1007d1b7e3f685b9109a1dd43f6803f0016227c4ad86df0a1e25fc4678adb0a2e23ba4bfc8cf15791b7e20386de92b7002c30680fd1fea2c9c28092da913f00fc3ba87ed0016227c40489db11e6233a477cadb08ba4a2a44fc0fd26da27fa3bac775109b227c01f47758fda1dd4477816b0a1221343e690d706420cbc38a922f119e2b82426c84d157923be283800b007e23bc30b817d197d1b7e56e86df177123be30691c513cd1dd601f800b0c1a4db47fa850111de05ac16483270ee923be96d89e6880f173c315855f080e2e4a44fc345113d1fb647787ed12af002c01f80fd1253191c2d248ef807e22845018bb70a1e40bc4c148a19012002a3bacd85048a14d40568280807f00fc3ba8986857f154430982be8fdb16f456f4775807e260c2dc92ff128d1a6e0b58c6c877f1a6c16c407d8eea139a01fc07d11e601f400583bf007e0f162868bba807f4db40be84d5007e088c39687bd1f6e41845d48715065e0d7c5b1403f95ba2b64281803f24da2b6a1dfc07d0a1a2eda03ec1d100164db403e83bf0fda0f142dd8ae309922b723f6c7ed0b762b248e38ae28fdb2d9c8e38bc0877f01f40be800b26da255c7a58bc080fb002c9b687ed02fa01f42dd8ac9157a2b8c56e85cf11ba0cbc450407d96ce2f045958bb715be18b42f9870505ae0efc130807c8fdb05f4005895b26da1e743de89290c5a1fb45b588ef17751fb67db87ec92b72d9c5958bb70c5a23ba4abc2df12ae33445d54957909a382c571492d99c21984123c2470cf924a66688b2e923712c415249198246367a48bca030a1e2eda1e2cbc123ba2eda084c109078923ce28a88f291fb071c959834e91e7143450046e986de1ba20d2c1a511e610142008d7a91e73d542068d7c838307046448401081a321a0d2cd7f1ed210247ab417f82fe0692478c4b111df1e742f948d7840628f224fc623093d23561988d552069234693a84af15b1232e93e84f4919306f446b46a38c02181435148c584062b8a45fc25f14792296095923a913f1c542d247179b361c5a3a5c53d018e38744494017802e1d2a3afc0170ebd118e00b8462878f005c1e346e9802e1ba21e7c017079d074e00b81d280d7005c0354899802e42aa002c0170009224e00b91908ab7005c2ad4887802e476a433c0172671210600b8886904b005c969481d802e43c22ebc0170bad1ece00b8e8e8f63005c99e4431802e10c23d6c0171b0d1e6e00b87b28f2f005c8ba4793802e421a3b1c0171d2d17be00b8dd28a27005c727446b802e255a151c0170f6107f600b901c81b7005c06d4033802e00ca0f2c401202902ce40e8c688017002c0f280b30c4a210467041e583ca07f45ce800b16c227ec3128ce117360cbc28941e5854607f4005862519c2168419781e508d62d8c4fe85138b723312235c5b90bde1e6a151cba7001611ac2d08bbf0c3e02cc0fe8bb70b9e48d427585af0a9e0a8a235c46b174d0a8e2298917054511ae05981fd176e12942298a030a26102c28f90630f0e1d8448b846e83fb02cc00581fd173a14644378ad70b421e4c5cf41fd81661284059800b0a322094433850b10de16842dc88930f5a1e5c3b1846b03fa05dc8b248938b72142c3cd8ad890cf16840f2cba508a60792412cb670c4a18243258ce106560cbc53e8f0915bd1fb64268ad88017002c5ce8ba10b722e5c8358dff173519fe7f1859a8943005c1948519230e192c2fa836119c2072c969446b9772083c5d4440b8b9e46ac33085fd0bf618b427c893109290efe2e791ab0cc20cbc3168f211655002e1df8511081616e41df851108161eb480f876326ee219c0058a0688172f045d389170cfd0efe0598519075641ac5e984cd077e0e94639864b0656102c2dd87ad22e220943cb820308d5102e5718add09422b621dfc5cf17822edc5d38615112616f456f832b0c961fb42fa8c730f8a198420583be912f048c6fe45ef8a26142c500437b8a220e941bd85ed0bde23bc377479f85ea415a3c9c79314e907965dc8a7b174a473c38681e48f27473c370cd9b03f915ce2af8d8a880f3f8c6c54247854e07d41238e1e816702cc2038b99173a141c2dc85cf246a19f4122862519c20cbc8aa44078166101c31285cf0c8e338491a832f0cfa091437083a50b7245942b9820114fd1b868a98792880f191c2888bbf1762173c91a867d048a101c30f8ba6880f173c91a851f0c4a33841978455080e0c7c2a7871f0b5e1df4983467d9d921b8424a4647802e21e438a81c70baa18ac2af8b93021a47c47e7824707fe3a5c8428d8b05f2007c165897f0c8e455c2f544078f3e087438d83f1063e091476440b3880e)) (q (ReplayFast.packedGroup 6 0x2a844e88a970d362aa25a2cd67168a187c5ae4d678c42188c6004d659aca1324257894a9acb2a5425b894e83e308bc46f81f1092935662e78559092e3a1c27c83fb1ab1356e78783810946196a6acc0c5089e174a27ccf830aba0942157c2af09f1350e28a8a34910b350c4424d4f8b9e353c6704d5797fa2f8c4448c1a87330e6401943078c5a0c1c89f86649aab1354787473f8b9e17ac39f85ae8bbb007c00e85df0bba09441ff85b49a9f3c8c3304d4d8dd636ba0b6c38b02d90e6623183989a5f16e469744f9a29242e427c44eb89d619826a4c89107fe199c06b86c0838346c40e04d478bda47b2496c5cf12593516198917a9a7b16e43224d2f8b7a2c4a0e0c5970e8d06d669781c102ae06d209dc481027531f61c791b70b5d06be0d7815718f915e61c78d3d006215e26a0c4f526050ec64be83a5130504ee09d83b09a7712d47b14a0582a2017a2bcc5611a750186030857880272b840098a0487fb16e46a0439987fa0e62077c0ef04f9350e1d0839f17c535062de8aea9a7f3e1468583e11ef934f6291890b071e03640fa4d3ba69a16ba69cd121182134de95e84f89a6b26f45f384bd183d01860308c150a42300a2bcc061184102169b580850af2148460247378e6e38b2699c39f17b134362bd85a4991b29444e38a7b1506073453c46f39a1a323211ec7bd0f861bcc373823d1a62028c9844d3195c2087c55e479f92a21e7c4aa4d198852107c68c4d2f9bee37b46f54c8f991e08d46484d2d9ca23c6c65c4ce78a360eaa2b9c5cd0ae5321e6438ce69a433f8c7ee8e8683b7237c0ed849699a3334466c4d1782ae38c25fccff31e5d05f60be92b917f134466898c8b081a3492650c53b194131ee76f815b1c2521864308c7a99bb337c1ed8cdc9a1f41c43d986d29a1b343467183e91dd934361f583e519b933c608684970b49339e7b1922519fd334676c83e11db932861358f72993f16c42d9809b0b2d1eae3d591e519aa08e474d47ab9da61eac7444c9d99aa3b041f08eba993347ec11b83e71d690ec602b83b08fdf326411c87ee993337240ab8e18991b32346724c959d420f847524c8d9dde0f9c77c4c899912338c1ef8cde99130f8c1f58ef08dfb1bf46724bbd99ca3bcc1f08ef890b725fc65f46698cd208e437eceef07ba3bca1fbc0c501aa073a135c26b07ee1bf45de437f86fe216c8f78cfc97f32fe426384ad13412fe64d984b517f1321e6438cfd07be33e2643c3e3244132166308fdd246931ee63d8f5894a7294c0a28a8490b7216c1ec8cf6990303648694c7b99fe0f747b14c6d9d4a33f411b8edc98cb1b8c12140cf873e033a624c51923bd311e28685070a2a287a5bec6130c2a2df2622c4c5179640447d94adb95b6389a61ec601091130262869102814f3b4428980a701b52fde7cf8af097df463c04082849787145496d4baf8e0a473a3cfc79f1291156e09981310ab50fd64f08231118e0fd25d2c32b07f12e8e0fb9294973308e478e4b978a1a4b6a179c6d905e50e461c8848486f712ec1bd47858c261e120a4c0df02910e5621c83948a9703ec2a54b6980162f0a3a7c08f0e9d219e0cf847f026d02be05785b08507141c14140c18a0603020c9c2b303250e561ca8f34812b025443342678b76099a590c4cb16411b1e1cf92e30d8e2fb2351c5fd0d452c9e2869286964312cc4b943b3811a0eca57ec5110a1a2a224abc51512ad2b6e96284bb095e2cca56bc11b0fe927fe28889fe9593185430b8b40945b26ec4b5833512ed1bfe8e986fe9457185c3098b58942b35345904a018a2228024bfc61312fd0186030852517ed2836286930e89872f9426189ba9403145450549ff8a2a28323bacfb10ee927f62868511166d27ce18b837693db14544f64385885a0e124f6c50d13d9278e288851513d1231628888c493b714544f7498f814635aa4bfc6150c2e2d0a41fc83f04f9256e076828092af141c510492f83f648e248cc617048d245e26584bf132123f606a92b291e30cac8ef48ef8696176446e48c58a2a2722450c5bd14990d961b2864a807b458c01e489f8b7a276a440c5bd13c521369799050907f42bc14047ed8a4230823bac9af09762642293c5b90a4d1d2e5fd8c1911122f8233dc67b17b11bfe37f8c0683eb07d42d94359864e0d623a3c60d08ba181a37ac27d0e8e0a0236fd1c3090d1aa630885030a4a405216ac45d05a919ee12389ae8bf31ffc2208c308a0b0b5c497911a85ab183416a4007851a001a0e6c33f255a05ac0e644738a0a115423982d8869306e483981ce865b32ec71b42bb8b724002135c3f70a4a14c45d2424789861aa20a0c145067e050481a4139867e3ee486b81392089051e0a2814682831c4441f87190273147c09c403f9e2e2eda00bc67f0cf5002e00b814b04d600fc00b820d0282002c312860d0b9e33842039235068e08c4123851723c20d9c1b280f7115a29ec15d89c684d700fc005826b002d0aee5288947123629da135c0fd0c4a173c67092351a0e0d243bc41418016183428d9019002f002c01f81410bf209ac312845d0c1a145c8d88ce1080e192c1a58e1f065a125476486030ac649f4116863f0576006c0988905002d17e601f814104d618942e7918719c248d41a6834b0e950506005803f0c4a17e437a81408bf3104c01f41418282173c670834f018a) (ReplayFast.packedGroup 6 0xc2e185802087771354460409f8ab216d404f8496804300840e843a781b2419a182c5cf11b90b3641d8cef199d0ae6300855b231505fe28d801b026605fa0e9c1bb08d504b661e857c81174cc489f830280434ae4010403d954e1e044eb40218b3a18c426a801320e2052c2ac803d18fa00840408375043214ec7b98f631eda33fc1f0826a804318c48388021059a004c3189071029600842ac842b007a08642f585bf271616d48b1803d20e218c43198c471f5613543de87bb0f563ee471383051142155c15c403d8c6241c401e83a72752004c1d487b10ab21d1c30788b71aa900f65ea8631007a00840e9403d8b3a41c47d5863109ae4b5c2ac803d0c6204b4838839b1b221eac04542cd864e0f2c14241d3859a41c2057c3450c5a074a045c8c50c72389c3de87611171004e05790710026022c318802107f2013419583531f4618c4848823d82363552057d071077618c4009823d0ab202ba1ddc0130a3223c411e408b8c62004c04583bb0ab241c4057c0af049a41c401089dd00990eee009808b059f0cac62441298a324dca045c3bb011641c416780130c62167409683530a36102c28f86170c6a1ef43e287c70e0a1c643c5873305b20b5c08d8f0f0946103c3eb8a6b0b7a04a2207ca45206e28f21ddc013061718c402642e58b7a3b3a167c0130c620b3c02693ad26da0c4c83881db0ab2173c172939d20510b9645690690bd50b3e0098631047a0cac2ce855d045e41c42ac802117de013418988ad18924e744ee423d802618c4096d071004201346ac83528253143442d408b802618c4010c809065241c4305804d1ece173c10c8d070bb9004e0098021025227a42ce92d103a241c41668b23157e16f40458b36825304a4096411f8c62047a096c59d0026008496886330f7a1c140e89071059a04b411e851513b6231211ec39b0ab21d443828ecf17ee173c43885af07e2103c22185d309f104b62ce801300424b4431987bd0e0a074483882cd05b2177c49789328043008425484bf025a2c92010c013025a278c2ce855d045e074431880210592109c4729227023e2712010c013025a278c2ce8021101e04ac1cf89e6804308f43de86330c2600844f8423d8e0a1d8416789c5254a2762096c6170b3a004c0e8823d0c864b7c8e58635025a04ac09087bd0f761c143b0870f05ae41c41cd9241201611b422b82cd110222e410f92a503f220c433942cd8796109a11ec01314123d2c094c01317a903be07a82848027004c0e8863101de109c29a82c9231e237c08fc317115903be00981d101de109c16480fd025213140e88013084e03f416480ef023e04a62ac873f1919047e2ce87a314aa18d2077c1d1064e273c52c86170c6a1ef438c85591e3e03bc122832502d603f454f401387760b9408f82b30b3a04a426284af0616227c2f28497048a004c0fd8ad8802708f490780128253047c2ce89e103a20b341dd82e5025218d43de8705061615648388c7d011217a42c285bd158516169528add1ad62c221ddc2e50b3a1e8c3a286350f7a0c142628d48860b35443ce42e58e920b945618c4515790b963a482e5172e0eea172c6170c661ef438287490b0a047c0e8859d13c20b94622889f1abe2562172c59d0c2e18cc3e186e70566182c56e8b09043e0c142ac907118fa01b42f482e48e934b842c2c7450b3a1e8c31987c50f16161451e8921148916162de87451a1d0b965de8cd108fa0dc208fc82b0b3a047c172830b91e61614309861713da0c2a2c2cf150c690b9608f82e50776143408f8e26877716744ef81290a2a32fa172d2e1105504a6309861716a5047e41587490b7a2344251859d098a132c4ef8ac311062c242ac90710c2e472c907811b0252047c3de8f0f0e0a4e2c16b85af03f216fc10f87bb0e1e1f0c3cc858505ca0eec3394749905618e42de87bb0e1e190c2ce874915ba2af46988ae10c2e4b2c19791f315ca45ac2e788030ccd1d2641586390f861d242de88a914ab1f143c58bca915316745618b0915ea47cc4548b0c91e7295426288f325b62af252ac9df17862b0a454d07122d60e6c7bc482b8b3a1e8c3a2882b22050ae652082b9139520ae2ce87a30c6a1ef46a48d51098a1d14454844310564bcc2ac907110ca08642f1844f0702125c0628179005a0942454cd510bd616fc8b588a1255222a452a4d518b7a29126a4ca7b147a0ae44e34d0f9c4e4b6c52c84c514a128067538cff04763c9a185d2db16a61314596429185220c2a4eec5cf13ba0e2474349dd8b9e352474349dba54a27724abc1fb25290d4e2e783529173190c2ef900b059e272a2efc5bd147d1776838855925ae40246c385df0bba094468744458a2a1112216cd5114c90d4e74382190bd638744714315a2c622b210cc5e3062904e682187bb0c2204e4881821905c716f45624219867e086209cc957140204e44ed4219a0861eec38787bd0e320d4c906842d0c2247cc8d682e3043216f445c4d9f8c22440c6c5c5b91b15366e25892a09b234e649c84d8b8b7a291a6c3c4971d0e094406c88e29afb178c01244eb8b9e13ac7644d7b8ac2173c6a48ec883c342dc85f81e09ad7087c6444d699aca255454d84b1155933be41d8cdf046a33ba00bc55f002d359e6c48a968ee3188c3b845e1868e1782369c24507e21b4a3e9c3a50fa51dc63b8901a8d37))) (q (q (ReplayFast.packedGroup 6 0x341a448cb6b17662f24503816b2215215e3098bc68fd310bc79747979aa60b846b647418df6255237fca7106662aea36bc8710dae46ac21c8fb510ad1b5e2ac8871235610e42be88e30a72215c07c87968d6b3a9467e8edd1ec23dc411b935e8ae70c9c41f448b80c6024c211873c886349649d881fb15a10ed67988ee90472342a1d7d24b15d505fe0c383ae802f005c9b68572802f157c2e68b93021a159431888df086205fc24085cd021a237c00b92be82ff173408688df002e15945c9851b091624146c983b507121ecc35a88e301b204340bf86d704a11ad65c986310e81005e2fe80168863146c93e8fcf0b3617f436f84851b2610c2333ccfb1a02137465e43c38fd21bfc5ff42ff83ce405c8a883c30b9e173417f43c3a2a2079c4488519041a01348ef8667078645ac35a931c91234544106804d1d0e2244333466b8b7219aa35ac0c51f05088635a8220944f1f940f746b183f61ac238bc717239d27ce6c98de49077157c2d8826d04191ce606280c3069d10a62d1800a80231ab439c84990852004406847e98dfe34e211ac7e9107627cc11a8cef092632aa4f9cccf092632a241dc83b047608e470149f1837206ec73c495b82ba475c0ad8d9c8fd3256c2498e070fd232ba4f6ca4f14e527a60a892f1003600bc41549e39a0a0f7c68448879b9e33ac0ab8e2082f705ec01245e78bce221a4efc8e91e5d17266f385c902ba056465949dd94b2051454a40efa31e03bc04349db818a3e924ecc0250c7a034a4adccef1d29231e15588c72061255e1ea83d3018e4532201c40307a5250602e806319f124ce6308fdd0cc124be1e98f628e7f1cfc74f47ff8c5a0d1404587fe925b146469b41338bfa04ca494ce6f223e0a02490c32f007523ce1e080a31b1923c68928d9720611d462928750913701dc488483f92b620fa42ac525207e2152427c4ad109d22461cb88908edb14843ce876c8a7b182c31685cf19c221c43308e87069a387c21c84ef89de14f221bc4ad0b7a112434443cf886e0f3a25cc4b91d090ae62ba82b88427084c44d926088cf08b4233811691cb1f9487a48d1a042062a45ccbe7025628d245bc50f0a0605ca454caef02562792450c5bb1f81083e91190a7041d0bd617a8787179502be19380ae8dd70004375825f1b95227e1d289489103080c1008940880701dc2014307805a0b44183452b8a56195242ec5f90a7a1ffa2cbd3372585070e2868c1e8267180430281c282631fd409981310b2e0e6242dc4c111451f4e28887d286f30e841bc86a490570ebc244480f897218641e085292045200e2248e7c8fef14342888ae889a30e9426847a78c5a24b2203c24f080d12be2578afc8f4714445b744078a324a8c20341d383a631da0c3c031200900163a286310aca061c3a286310aca00f43cc9197059213e40e58c81000a4dd23cfc5650f33083401e4781862e00ea3a8c52914251d2630b92a70d5116162dc86a903ee16123a2c6a90da307dc9cd46a9807a074234dcd7b092919ee28a85b9242519ae2de8b068bbb0e8490c44d187422e7a261c991073e260a1d8c3a10761103e24386df1c2a1212059c12701650e563008394845317341144385864e1e9a03ec50900f90a6e14d838484c7190c1314407881e2172084c51702123c3a163c3a10da1074e1ee8c72823f49cc37d403d802600f408f8631030f1284494411f830e00f4213811f0ffe17e447781d2823f00f40c38535084e004c08f8745080e0b1c2ea87a3240d0b1e31888df1a0e03c45a782c70b49101e0098187023e2aa44e8841b151603f434d42c78abe421208fc1870592109c472853511be047a123c5bd0d39061e01e80130c6204e620385a4807b091c09c8327030e00f43fb84fb0bb900f61239267030e04e429a8245058e03f42dc92ff00790b1e27d89d71522106c5574187848e04e40098c1d24ca14d42138245013a061c51988090985061e20d8be501fa30440b583250e3e1b340c342478cd604e49b681390cd6091c2688535049a0b1c6b182c9004217dc43281c901b5134696a9208848f04e433583270fee04e4213918f0cd60b2482187bb1f72004c31887750cf616d435484d10c22269c1238bd689a300842688c3b18c608ec62846a98c2218c454582470f3d19ee308867a8cd704e40098535048a19ac2dc87488cd7410c3e2878b24d21aa407e8ecf0ea2289c3358a2109923c5a3a8d0430f7a1c6438282d9064a048c89547499d9e4bfc3a246a9912a445a2dad1d9245a1aa22c2cd472205130e5f289bb0986493a09cc1390b0a15ce3178b931fc615ca2c2c01305cb18c42d2413985ca004c09c85851b1616d498c8a45172e28e22c2c01305ca13ec09cc1390b0a16d209cc1390e9119ce93982d68273183409c851b0ce51776548837b155d0b9600982e51b161d442da42e580260b943a49359161a0dec57842e5802612bc90484af05ca17723a8d0430f7a1d4498c8a3f0a221e723a8ca8b0a22367a3a4cb5b12ae2c4a39fccc907ba3a82339c64b065204e22eecaeb158a24644b045b5949a4d6455a4585955214346cf455b898a40da27dc5b925fd13e619489f2895f4eac506442b874234ca207c097013613ea205c5b926290c2e1008203149100861948f668027004c185802120e21564316860b11de21c42e785af0cc24ebc3a688f11e89) (ReplayFast.packedGroup 6 0x3b46b681831b82042c01983810e4d037600381810512030c9da400781f63b740198ee1083e0a2407580dd01da35b404680f301f23364766805d006e06cc0888e13056a409c72d87f70466029476a80070d210ad601b805d011a1b0c36290df0d2e1a8429982b5014908ce07c8ecd01e6336414480eb0e4a1fdc0c687c102ae3702088c111226d06ce0198ee1051206b40d881b31cb6384c76a82fb18cd00ce14486030bfe030c62980f319b21e8c76b80331066384c63d81571b8202fe24084ce80671e8c76b80bf018e03143c98ecd018611ac6b680f319b20a242ff860501d603ec76e8c530a7e1a1487684051db60e241198e5b0fee1f040c18dc10216015c01983c703e63a0c6b78ec68f47031c06280c308d61e8a3fbc2890bfe18140628c5304a6095c7a28ec68fe7103476b47a39ada03ec2068edc85130a2407d80bf018e03143c9916b23651a8e2bd88ac8513031c62982891db2008c1ea86a30b250a2606180c5018e03ec76e8ee108d635b40798cd9006e03e476680eb0f463b6c20682891dae3b8c1c4828f0fe622ac8b788ac8fe73b742068ed71d9a094c12f82571d063b1c02c88b08f4703ec76e80c3018a031c235869e851303e4766808d00c603ec76e841f01ba030c20685ab1dae3b1c14487a3217a450c89788d9035a384c9e98e5a8f470e246b7916f1d051b4e26c88e286bb06c41ae469f880a35b2257c4051db503ae25780c701d6436476b40eb81f63b741f38cd901d619de2068d6c8adb3f8c76b84011db512be07d80f319a10d7672d81bd1c250c86101923085330d7414c8afd03f60a64257832115fa0adc2b689fd0c5214147848ce9245515b614c84af06422bf415b8f408a571ef451f8012895f12bc14c8a090a024dcc9ac8a0c895f140450483291a461fca203ca4f05ad0efe5d1801285330a641aec3bf06ba1ef21dfc7f30c6a1854288850d17990d7638287f305ae07dc00984ae864b18fc79d43218a1a1e8a054c32b050a09f4054840685331fdc504850110dd099e4e48123129109969018703205a435c62b86d30649096e1328e7e8387307c190835d0a32304c28d8be708aa20dc5c8825b1852099c14c8b5d0662070c18285b9184a173c6008d351d0e1484141869e86bb20dc5c8826706420a645ae833103860cac18291df160d0c8641b8b9105322d741988a35183e19dc1af816702d61cb43988c130e0a1e2c16c811b1ab622e2182c6450e421a740fb8fc7063e0acc12287d485330a6412d8c290c5a099c12d8c29106e2e449b68c1f17ce0efc4de429985320cbc12d8c290c5a20dc5c88a350b9e307c330851f06be43e4396873102d61c143c58c1305b2418c08d929b11710a6612d83051851099e55b825b18520a64612931305ae1c2437b8729162a16ec41b8b9104ce091424a854f0ad90a6658a825b185220dc5c88ab7254a1c0c2e7887121ae091418f8fad065e23745ae425b84b60b5c386829884b720dc5c8833304b60c7c39082998a56307a12dc1f704b60acc1228255162a1f54574425b906e2e44199835d0e661f9441b8b9106660d74282872d0e320c7c190824502ce0a64322825b162a16e4612936f15d10a6641b8b91066614442838be70532304a295c83717221f940f78c0085330a642954ae9906e2e441998ae8960f16e46124ae9946a225c4de4ae585920c94122857291a3143c09188d11abd20de41b8be7137a300455fc511246d20de41b860d0a36406441bcabf162a16f46a18fe5157e20dc58a4abf9a8628d44de812305b21c2c366818502d6304c07e8be7246e30024fdc46b084d20de9528ab68f13049c3c4883693c734fc55f89e292fb3be47a182391a49229645289fb024625f256ec57b075508d611a87aa8dd70b7c0a2863f15b21b643754ad992ae41bc1e98fbf005e054469646eb8c7e392a0d7c1af0dd635321dbc01d076d2b0e0488fda957f0fac1f18f7a956732245de4a7789b214ea001c4d7000529ce9498a6b956607ec5884845908a414a52ace1705b1087622c8531043922ee15b81fb24b50efe2858127097a0efa3acc8a703dd10563ac841516c622ec0a58b24917722ec5d5841516c62e8c01e4a4f83ee00f21b5c33f06d51d665d688bb17561d645d38a4da26a215e0fb8012882b215c5d685cf082928fe0fb8f76882b1d645d38497048a215c5d684151752168c5d58a77241e1e143de8b250e324d6c46e48bb8eb2168c5d34857882a4b941998857114e194a42bc759174e16fc24b82450b46438c5d547598eb2080453b4759882a2ea43a9c55105ae1c2439485b90ad910562ce85a114ee2eac5d3800b26f62eb2208cc9d19a60fac1ef8cce8233331c74a83e31d35027642b85a300260fc436b8bc9150216745e2804d140e1054571907107360e2408c8411013a109c5b58333112e261a08cca070ea61d6480f873324064b245d08b6b01fa046445d4411940e145430c83f10822110c45d8b6b066628cc9018ba1147e229c32a4a3f8a3e43ec0b3816b07022eca519c70511bf1cb496448bb8592237a20ac515254a16f405187090eaa10541cd907090af07dc36b85a30b3a22ec16b870d0f8e215c0fb82d70e0a1cb45e492c916d522ee0fb86d70b3a07642d186d7009a281c28a81f70d3a16f457182c91176237a0ecd13503b22f1a42bc6352086215a46fc5730b56)) (q (ReplayFast.packedGroup 6 0x10c5ec4041973601042d08bdb15120e8438b4047a1d603ba021c5a300832a240208bd909f62f72020c041166e0efc5ee404197ba01045b780430b7e4c7c2e78bde80872f740208b6f1eba2f7c0218bd90b722f740208b6f1eba2f7c0218bd925fe2a22021c497048a004c0fb82d70e06237486b935a80832f740a58bdf0067410c3de8705080d00461f483eb1d263f2c74c400f92c207ec4a84007801e3b740218007169d003e0088edb0082010c1c38ff110e641bc62980f9001e044409986d8801f010c21e8ee1006633648898edd01ce3b8c20c857f00ba004476d8093001e384c0d88053008e3b34147829b1a96428c76a864d05be3202029c03319b2039c77180111db6024c7638295016a2362023cee3008610f4770803319b2039c2bf805d00223b6c049804705363b52023c0d706de09e4137827110f224a2021c043036e001c0e78043036e44dc0de811302a6001c0ea87ff125a04ea021c0371b82384c08080111db63b64211800f000e014c76e806b1dae10246b680470142010c98e8ee0808f011c041406b9c26014c76e8ed900f235b406880df006e370408080111db6108c049800f000e4c7412b8ee1036201ac70040799c26014c76e8c53214a13ca029c0111db6001c20284011ada3b5c02983cb016e0f240c081a31cb601e407380d19f56336203cc1a9006e37040808ed900223b6c03c86af2152424c2458173050e137477081bb08d61104771828f052a3b341388ec680f306a422180371b8204040088edb1db2108c0318093001e034477081bb1f563364668803900f206840d9868480d717a42f1816480231fa476e80e3001e041c76b80dd19b24e1c86f80e700ba00446b680070216384c89b81bd036e054c00d8e5b011e043c0d681ab1dc23b5421c806b069646ca087c41d0136001c39e828701b610ec7718ac3051e3b1c8618ecc8217107407c800f020e3b5c06e8cd9270e1a1435690df01ce017400380d11dc209ec0358e5b050e023c0d4873c81f300dc6e080ff020203e206ec01101b9010e06884990d6e1d0c0214107820e35b4008c7e90021041e0298007213202dc1c4936d0759038e7f18ed880233b743f9810b1dba003c66c840d1dae041c29f86850d1e10143ae8edb01363f8c76c80111dc209ec77d8e5b09b20522008c0e3083a113400780111c2644dc0878288820f3b740838cd0829300dc6e0818302061a14343919f218e05cc01b8dc10306001c0d681ab1dc23b5421c879b0bde0522144c40d1dae00dc6e08e5b0306003c0038449011233643e08253036e00dc00386d9029e46940e781d500364b643ff85190275095e0038b4f263a4d3a119c4d91f91052676381491d9906ce0d4800f0d5a1e3484b828706760b7c1a78ed482cb3b8c1478ecc806f059401b82ad1dbd059601b84ce81d716942f486a2806f003c01b8edd01d63b7c0d9898102ca3b641198387006e3b740758edf0a8a02f47704233806e3b740b2856d1db106ce00383e507d63b5c66c80571fa105960758edf006e3b741ef8415091e124c77091411c2503ae01b8edd09023b5c20680ea806f001c01b8ed702ca2d3c227931d086a3b8427a81b327660284135923509a906ce7708ed91dbe0f6c247841482cb001c7dd413b801e14ec9818ee081d73e846b64037800e2d3c76c84811dbe120c02b800f18a64bcc4ed931d11323b8476d848f0c9636546b680371fa2336201bc3e322fe14fa007c007001e3b7401b80a5a5e6073a01bc18101d635b40198cd9006e037c02e808d001e3b742f185e91dc63b34147813b014a1a4434c8701057a0d6c86a854b034e4e3c770413b84a6095c12f8ec705fe3a0a075c13b000e073c8c78cd9036e384c0ab80ea801f003c8c7800702ca073c0db8e13037207440078cd902ae370401d90f2834333640478c5306d20dcc76a8ecd063a0a3476393e7115a15ec2a04165801e04ee0d081a318a6192a075cfa11b81003e33b8ed701d6035c86c800f0276384c07581bb1dc2110c76c8cd10932105209dc6771dae042e003808881d7001c0ea800f1c26314c00386771dae3eac66c81571b823cf40e7400f801e44e46e080eb19b2057476f84d5036e054c1eb859681d706dc0a7801b01d5041e7f184ae801f19dc76b80070112336408580070cee3b5c044844318a6003c70981b7020e33441c3811107a6054c099c1330b25041e08381811ada001c33b8ed70112336401b8ecd02763a0c456919d224e1cd209dc6771dae1a7c76d838922dd003e08380070cee3b5c0448cd902ae37040c6819d1cb606a42408d6d0886003c668813b0755003e66c805d1d9a023400785c51dc63a0c45688f882773b346b6857b1d0622b414288be820f001c33b8ed70112336409d8edf18f605746e081071ce504ee00386771dae022466c8165115a15ec09d8dc102ae3f5c7094165800e3f34770841f0cee3b5c0448cd900ba3b346b6808d08860594668800f1dc60a3c0d984210766094c741857b1ded06ce0d6835c82cb00dc0718735138e1a3438080a303a20d6c160410b9dbe31ec0ae91391b8103e689b8e1281e71ae40b240eb800e3f4206ed18f1ad900ce043800781860314063846b1ada001c07d8edd081a101476b88e31db5001e07d8edd09b2001c06e8e5b01da35b40c18dc10066015c3f940338512136400380dd1cb6) (q (ReplayFast.packedGroup 6 0x2ac98680411522265c2588082815710840a08641023617f43e78fd5209a28444eb8487043e19240038089855627841bb40838f9e413410f800705561f24118822f13c2031400e91a106ee2804044808323a202ac6c0442182821f3c8268127077e107e10f83f5000d0cb65ab822f003a00b464f420f865a3dca0a0c5a3023619042fe87cf209a05042448905083e3eac0a8805f12da259c4b5837907ad05062d1904d02822ce459187cf16762ccc1bc80408283168c82681270756259c2d184e30f9e3f54826814114ba2cb45ac8201070e10820a0c4f5028215441078b2889eb13d41c38b5089eb129c1d18f5889c71f3c7ea904d168e2d7c2d18b3116b6298410083790841137e09589ee851341342d082c9084e0a248c787aa89331f241e982c90cd232e469484991a3512be5ff833316f512a60fd8af6892f12cc5ff448f8a422892245c76f035a137c3b8444d8962140c290806909c6137c3b642a18bae036c33182a10bd508e611c895b089a05643f544839c56055c67942398ffa323c11d82391b5911364ad8f28888b1aec67e443593e23c42214c075153d0b0e062932105861764378441f8b462d4420f8420884b0e8c3c444218b7248641d08b28883f080452c4419802e2d4a205c4ad0d11102683c82d8880f0f244ce44058c1210444f989d887af101c202898707ae00fc0098405130e07dc8758409226a2622204c409080a0c6c4c383bf12e20f5c01f85cf10e2167446e8e8722c62614197838f000e010c309823920a510262038405130e0f5c01f814b149a2622203c3bf080a0f5c01f8965062e16740ed806b1309101615e83d7880e10144ac85bb07ae25c4101869d0a02348c19485151269101e20289590aca002c4c49319130d10162b2800b131210144c3937b077d10161eb8971064e348c2808805077d0f5e1e4856500164d844c4427d9f8e1a7432282b303ee1c8482e827c879308041df43c7824e099a02bc05700ee04d493d857526690efe0c1850d129d0bc6178818281c7060c07182f18a222522071c3ad12a2060c321895501c60afc4a940e385e225244aa81830c860eb44a888b503ee038a178c51103070efc0c1894905e22554254894a83070eb44a882f112aa060c4aa83ad0b0a25421dfc3bf078d0bf61d682fd12a10f1e4aa83ad12a216e434e81f70d52003c9b68949113e363a178c3ad12a216844a982f105350efe1d6895105fa16844a943ad8b4635a44aa83ad12aa215c3a043ad8c2a252a17ec94b05fa253a17ac2f5151601042d08a8d05fb0de414d42f58532168414d8425075a0bf417a8ab485fb0bf4999895085fb14a479c83a30ec2203c3c382fd12a50eb691b894e870f0e7c401436b8b7a11121aec0fb26390d2e4bf8b448677085c64c40a78656029a130c50f04be098473f41858246143c0c2431595b23d8a17fc5e31bea198217dc5a315150a6e20a8947053629d414c923685370a6c054851b05f6217c53142fb94f614340548415128e29ec46a8a510c521d64541829b26da28f4258886d0be50b060e58086857b168c01f429b85362a0c4e3894714f610540918d9b056b36643c3429b885202a2102c0a908522a0c0fb89c7082a251c53d81231b3647d43c340a995020a6c0fb8013007e235c540829b03ee004c01f85b900162a0c354820514c6410c3dd87c70f7e3ee4399889d22364c6c28f82b3015229e2110c33304410a6e540939b007e0b5c89a87031506085686b8264840b2a0401e81f705ae1c343e39135252a18d45418a510c264b7453f4141807e25945988b290b46013459789e70246215c10a403f856a182417d8141165608145b3904d0582128c16b870b0f162da4010803f1761081615a8a7d05f62da41998f0915be0cac1028bb126da2edc5ce8df1130505065b4833f02822d9c14d870305ae07dc17f87110e320c7c122853505790bfe5b482ff05690a6e5b4833f0e1e105481a898282832da4519829b13062da46d2910d173a1054298814117610a6e5b482fb0fbe1f9438287190e660b5c7d6911b03ee1f5c14d42fb96d2280c17d8b670666225c4c142fb856a0bec16b870b0f16280c5b48bb71306366c20a42ff94fa0dac2d08bbe85f7280c15e8b6905822cac19f81f70a6a091418f871b203e357c4c142c183ee0c3c53e85a103f62b7c16484270a6a463c18a42b596d22f0489a81f70d522da45e0913503ee0ad401e8b66857b4be456f42b596d22f0430886350f8e1ccc3de8719226a07dc19990e32236211414dc24505661f5456f4295a64a2d52147c57b1286109a144c7c916ae14d2057c30f015d09e61a6851284e3325466442658b9e21c4743824526b61b5a12bc5b92071088e0fb86a883b3080415b822318c907561d086b2839f010414c80b28367303c1008aa483634a3c8178a22835b4bbc80d41ab93720686100895483074db42058881116905ce29387bc82cb005c4d841619faa0db473c41498d26191209dc5a3009904ce2ce91990aba365a088c39f02c1043e18d81a48217186483241079d3a3aa2080c1d9112103e60b5826481df387443240e7973233d2071c0170d51037e58c833315a903760e18a9b07822a02068d08f1472080c52d40b5a48e2ad40fd8b12814329cc625400f9102003a03cc4a50ff501ae10f800680a7340c11c8f2a80874d2468140418082) (ReplayFast.packedGroup 6 0x601583bf000202de25a829a800300049d68609004200dc0af8a87209a00ac1df8a530002167c05b860906b60db41ba86d9033601042ef844c82bf00ac55f83be816f187c3118a5c800300dc19483bf00564134304835b06da0dd436c81c90396057c05b819b000200d621381a310dd000612981810c1243ac8528287006a322c0ab8001033e21ba143d0eb0906375c798818d0fba39a40f3831d1e0100d601a828705160a3464d8ee8806b1f6401a81ec8337094c0c08e3f1c560a340cd8e0f21d632e48528c7f1ab9066e1468181056242946ae40b78db206041df820d0676383c71f8e2b051a0ac46ae81a3033602dc24681771c890cee6c5814513ba14343fd8a610bae40c218ac20d1b4e36f40a280d0805700ac1df8315150a10542888127073e13049244315862a146c42f4315882a00ac2d18a970b422a641df89cb02460b6417ec7090e521a9216dc39f10b500ae2d0802a85573aec75a83d91d8108e61ba823881ab0f3414240a58af601641ac820c80bf0b24106402ba09a105413380d512ce188410f802b08120aac052895720de017a155c967118e0cfc4d1402b81aa00ac49b811b0256262c052815187a641bc48840a58056105406a910904ce41344b3821f02a2029415542c1a09a0b02155d04d12ce105455988c70556268c19f89e282a3031411880fb1565035620a82670056413403a82db05fa087c884811b006e41341b6831516ae08bc118802d01aa05e40a885c90676221c18e8cc08677046c0ac8c93063a329a18acce502b21b6465542fd824627aa16dc41504ce00ac01b904d22120b6c03b83d3076e08bc17e821f167e131c33686b906ea1c148fe87aa85fb105430481070c7a015a16dc0751946131c59f821f19220b061fb823084d73eac865848c805700ac2d08267882a168c0ea8bfa847308e43d5421b840212a2041c8730dda341a015c57f0106086c041801f03ae41342bf8031045e00ac20a83d51fba41bc7df80c71082341c37985a3055a42b4106833b1a21086e20a83290c12192c00f81d7209a00c4117851b055a0224107c5a30755022601285a30bd2061c3d5408390be0b0428c85a3006e15fc20a83d310be146c156904d0c12339c012863d0bd2276c23381070cd2087c68983a1168101ee1b6803680c30a1402583cc80bf3efc3794055828a0f0425a8ad91c9643fc6f9403780f619042fe87cf1faa41342d1820f00aa0ab424484851182018448a87b900ee192429d83d3011222b401b85e9190e09aa02ac055041e168c03d805f0f9e3f5410080831942378475388c112463c0a107c07b00be1f3c14d83bf010612d42638a948107378486588611f7e404a02ac5a300aa1f3c826803f0106296c54b83bf078212d40a283148107168c01f80550f9e3f54826808316822d6c4b58b51078214a425a8f6318c23dca041c07b00aa19042fe87cf209a087c0418007055a0224324848480f7168c03d803f0f9e41bc8268fd51f560154107803b23a2339c1a4420f841a083c4ce8a9725762bda107c20d078234ec0078ea08307228455e407b80aa15441cd805f05b201ec38487290ad615bc0fb85650f9e3eac14d906f190e362c1938d23084e339c27941419f263e742c18ef8820f1bf466e83e907c63baa055c0ab1f323e441ee8d2a815702ac7c583e31a2902ae1ed83e91a3d0186865848880ab168c32085fd0282018402f87cf00aa094c4508ab10156195a030c501090a0a6202ac6410c1e1f3c7ea805515562ae45248a99064e14a4691803b05361404197884e80ab017c3e78fd5209a01545a18b5f16b22d4c563820105b61c0c7dc892121e9015602f86410c1e17ec3e78fd5041e08048fa82db0fbe1c0c86b805518420cfc18f824504350156107820100be47d43ef87cf1faa015403084b1137e083c100805f23ea1f7c16d870b0ece018444481410f9e190487a8557065e00ec1068aed0306041a030c1410f9e3f546018af923a20cfc8228061118214645e8867b14310156753892300be378402a81410c8217f448f420f8282017c32087cf1faa30645fd8c270a52083c7b98fe1118247043a5420f97f63064256803e830723047f0414180be1f3c1cd81410b46060c106820f161e2be45708a49040212b4753420f8b460e6c02f87cf041e05042d1820d0f9e017c1cd818303f6486c01f8ea7095a2fea107d21b1561060e60c921b161105062d183ab1faa41348e8851b069200ea01bc0371d5208dc68040ab8b7216f42d18b0e80bf017c05587cf02823f542d182ad0756060c0938be109a23d620c1c993137e26c41c3898480bf02ac320811b0bfa1f3c82684890b463eac482815100be254c4c281d5136d05060558641023617f43e7814117a24c3450c8123133d05063e780ab024e267a055c1410f9e413421080ab0306107c54241838b460504320811b0bfa1f3c8268487091219244828fab02a20224003805f043e0efa055c1410c82046c2fe87cf209a02ac24384890c9214040448007043e168c4828fab140a060a055c0ab030210840a087cf209a0fd4003821f04cd02ae3e7904d07ea02ac10784210282046c3e78fd5209a001c10f89c91e1e23d429d933f1ee612c417e420f88420504320811b0bfa1f3c8268329261a01042948089000e087c4a48a530962083a055c4210282190408d85fd1faa))))) (q (q (q (ReplayFast.packedGroup 6 0x387a056c07b0c4a01a430480ad0b5648d481884f11c3d02b603d80ad04f61894304808d012239e491a9321037e0d3c4348d7105d2169c30340ad8c12065c0cc864a80f701a403d818f011201a404780930122398c15385cf03e902263128ce080f718943048093011a02446b9874f00f639e481884f10b521e8203dc625011a024c0488d730e9e182470f82a7037e13c42e786c080e3146c437406980e201a49b68299011e02441254069811e024c2d189031c661c7c9b6877d18ae234a014c72111c90086010802900f620a4010802900f62424049806911ed01ee047807b0112203471e91228113024c71e8fa900020234267880911a2210a03dc8e1102a023c2b488cd1c661c7c36681851012211a014c021123a206c47f807b065200a4284884a80f723fc69188e708b2023c04985011c7a139a010c07b00420222014c08f011a4a044254021815a1824000863f0c760084047808d016202dc0148d6108ca20d2014cf45058a276c01440b7811a02446b840ad8b4618240108001064e0b2407e863f0b4200ec02a91090372458c05688ad05ea218a056c08f011a248c13a81791ac102260448927012602340488e330e3a1bdc3aa8491111603f446d8299120d0226044812910a1022648e850f011e0234044888b016e19143db849b0d9e1d5c46d8189015a2b5a05bc5bd1115022604480fd11b50226047808d1baa0df203dc08f011a01ec0448e330e3a1c7c3aa86cd09422144287837d0312236c08d87f5015a183428b8ff5111502b61cd809306d5022604480ad016e023c04680911c661c7438f86f70d9a12440c285a3104102de719871b203e4a9441740ad8c120082044c60900420224418832723c220f43f8910d207638ca044c08f0112145c8e887f91baa0612044c50f011e023493f81230256201a03dc08f011a247403d884b0a2a4a0440d407b80e2220c04780911ea207ec43540718a3221ba037c00500de01c4963829900f501c6038806f000a2d94002806f0c624adc3de870501124a2411e82d881130014037807ba56e49343de4071800a01bc58d8b790b7214344b984c9197d01be0378071167e149c4b387bd099218e2038c5b90c2e302403785b925fe2a52037c5b91b1201c403d806f0e8a0afc0b2407b896e05146a2407180de1d1415f841880df16e414c92db15b5017e6e88e2502ae33b202bc07100de0a6a02ac2c9107d01261648572806f417c5d983d70b5a281a015caa508e62a3a014c2a90bd500062d091090b4601241d58049000200ac826805500ae0ab44ed92f31f7e08c401b805f124608348cb8f030592022403d87ef06ba20741da9031005232e4672849905c22cc2044c20d0092413401582ad00020f5c1ae849880bf4134015805500ae3efc4ed8231000217a411a4037806e01241568001222a061c044823907ad015e979815280ab413436c8049055a0004826860900aa1f24491820d030e017c781808312fa00941eb80950fde4294645840d1a25015601b863d005601241568001209a18241448055004a05a41e94055855a0a641eb803f0402383c66a814502ae060a024c80900aa43ac02a804900b215ec0bf40498b46413402a80571136012408487b913d23fcc0568f2f07fe06d202bc03700aa18241eb85a30f72122431e86051fe63cbc0bd4055809200048268057017a02dc02a810926061224300857d024a442408e4125840225ac4d7893b134e07344dd411d99ae3b0c75b83e907ad02de05e80370002413402a848925e2442411c83f7016d015686583b700ee413487f8054817b00dc1ba80bc81cb1e0c294848e817b02f42d082c0817b3eac000802b209a1b647f990d90469015e0b080498092145c7fb8fcc809300dc304837100ae117447e853b08be41340248c9b045604741db848c8093015c22e853b1fee117c230804923a20392024c02b017a413465d8001023a08d4024848c823b00ac8268cbb00023eac05e8235118e167c2f08d9304550396106914b0af6123202bc03701ca00ac8268cbb0002121436f8487026a015c27e91d10872251408e826b081e43640ed8234823b18241b84057890e12143048fe100ad03961c986df2392121a05bc5a1046102561eb88a50fde328a02ac001005600dc826837507ee3fcc1158ff10469000601583bf016e0efc015904d023a000402a811b024a0a9404a4055833604741df802b00aa413407283bf023a048c7878095911a295a000c11d01ca0efc015904d00021b6404a8123062a167c52e829b02a23cda04ad04d0056047400086d9077e01560a281231b4d000608e83bf00560a94826800100560efc072811d21fe0edc03b87a900aa034451c90f3131d015608d859f05360f4c04a8055147223cc52e4055828a01545148d5c823b00041df802b209a27140a2811d023643fc1db815f0f52383c40c859f13a6015414d415f8002273c01583bf209a271408e811b024a273422c8521093d049607286090a2e3fd208ec037000241344e2802b077e039478789cd02be049408e89cf028a188c417882d2036122c0d6877307061a0481a82e7052e078c33a9083044a15fc2c086eb0535057e78789cd077e27140a28da7197637ec29089ce81cb00ac826800102be03941df88c518d21da438683c705b1066e82686d881cb0efc4e48a5301c9057e1df80b70055) (ReplayFast.packedGroup 6 0x5969b680ee82bf16f46bc41539532099c0af8bfb02a604d40e1415f82c2070a0a9c201153105460a98b7302a22dd4532815f16e20586295811c82bf08040a9875316e5054e2ce8b710b422dd408e87bd0e0a0b5c1008a6482a301042d18b7116c20de45b6413f91de18b406d88930bf2387209ad133023904a614c829b151e2a6c9a280dd019d04960d78a391386290448d8a4481df1564438812501de04a42be91311f06498c225412981de0494404932310e20ea436b9017005a07cc860836f27160e0432e81c081df0494077853d06a621c499186d712620a9c791838081df0494991839710e215642be80ef2262498c1ff4125a64621c42ac81250afa079c80b86d6824b168c438859d1a1a04948b5855d1b2104964ed92d704a1047695c8638804300847f540158042005208cc02121ed0426010866e81f3008483d40e3804241f2001cbd3000633fc2c588a50d522b747f740cba736080414d402980520c7a05ec5250a622cfa008c56501c608342d08e5f0022193405e80e30196179c8468e1d0162189464280f9054203d413840f98bce189431f82a101ea1042008c0e30c9a397c00880b101f2159410685a1017a32140848119129a12d45494119823212d403a81d916ed04664ba8999056e0f0474a41098c9a02c42d080e31cbe004407c8c850aca083405e878f0232042475d411981c61594326820d1cbe1e3c05885a1002203e464280bd0c7e3a84084c3c115260adc5bb40f981c603e44af863f0c9a038c5218e5f0aca083405880752212332207cc64d01c64b3c5218e5f0aca0834058895f00ea442466a40118b4202f4071864d016215945c28b030406083455181d9056e01b4748863f0f1e004408c40bd93e218942d080e31cbe1594106885d118e02f488480190dd222b452192991545038e4f880e313e24a1408480f906220ba42d0864d01621594642811d040245ac31f833d080904765498a9f06f22a8a030d18f00c10446227931d204903e607c81098bc640c491a81c70ef103e64f88fd50c9a168405886090b9e461c8b592350a260b2c630867d258209bc07c864b08fa021c1bf40f98c9a02c42b283ab0b4232141bf918f0349038e31282c91ac60b0c44980c7017a0e1485a916a817b18fc00040b7a39e2a1a045c30f068a022a058c08f0122002c04fc5a317650246005801303ee024416b4093840229a2045c6250cca0c1c478808a811f2ed45538093182e023c27d8c10811f024c60b80130126305c04781f7135a167460a861323d2048c09d8a24812716842d18c11154e08042d18c11182a0bf416b408f935a12d45f9408d82ea064c12c8e9080fb04ac91f407b994a3a1a035c5370a7207f2028c08d00fa26cc1eb808f00f625ec028806b1382013449f809f064e0b24140824501263d4204fc50d12c610dc4d0405187ae023c03d897b00d6013449f805105ae1c0c86b8ae5012705ac4d580fd132a2f4c088406b8afe01ec4bd85cf029601ac4b7408f80f625ec0fb81ab0ab241c42ce80e318fa3eac0e183d703f6258c164853522c60b341e089a0811b26e42dc80e3040217741eb406b81c60c5c196806a80fb16740e1407b80f64c5c046807d1371023603d89ab011a265407c893f011e07dc838855906b6167409d809f043226cc18d91631f5631f42e783d708921ad2047c2d70e06435c13293611381023603d931706b60f4404681f70d3a16f45d28962811b41c409d936d06a501ee04689b900f627040478d5502360b64048c2150e05023e4d98995011e48fc4d0408f8b1601ec4e08299011a26e404789630b7a19143908264811f023416789b8811b26cc286807d8b72068434e407b93661d644d0402180f6008474087bd0c6a1854047809110c601f4476407b80423a043de807a80fb08047a8407b8b3a483c09f4069826e183482a402180d2024c05e8021108e212c4218e3d1f51008605e802100f623fa010c021011e023403e88b3115e148422c887e80fb02dc058808f01260234084807d11cd0426284808f012632dc36486cd205a1cc46ee84e4816f02dc0348853017a243c0478093011a042203ec45900f902de08e80bd011e23fc04980b709d2239a05bc0b1023a02dc05e88ff0a121df43db85a30b72244a05bc0bd00d2211c05b808f012613a4421411d817a01a4047809300f6214c4238dc7016f1dfc39080b6821301f422c88fa817b01a408e8e8d017a20f409387f0817b01a405e8109023a214c746811b1c661c6442580b10c4a3c3c251850d0be5047603d8e8d0246206a084c0690042023c08488b2817b02f4034811d024a02dc4218721144d04960478091196e1b2486b8322823b01a4010808f021320e4719871f0d9a061440040bd804222cc19980691096225c40d40b780d200840478091064620e2058c06910a2247403dcdd5196d01a6034891d00f6242471e808f224623da03dc51900d2060403d888b07de247404780910a1a36142dc91df124d01ee034808f01223d440fd887480d3008405b807b00d2023c04880b106461c6446f40b1811e0244058888e816f01a443d808f01223d440fd8858816339d443b40ad885e03c4227407b80f6173c91a407b8c4a338403d8069015a02c432f8091011e39942d8808f0122157c2b1813f071e39842c191251cb102c696086250c1216ac81881c709de)) (q (ReplayFast.packedGroup 6 0x29cc072859b053e1e6489640e598723f8c49e8c37080230ca065c00b0c1618340508c4307ce3102050c60b0c12169430680a1189e032c2ca893d18b231c411b81768197002c305860d18e9028600586090c1a0f841f383eb0142134c63b40a18c1218349c0403f877a094c050829d220a00fc0058c4b18d612fc92f40a18c1618341d580a10c161824306888502ee3c5408e40a1989a096462e403f8c16182410680a0801b1cb41af400b8016168c01f800b0b420a6c006880b1771003614d800b0b4600fc00688048153420c08c400d8536002c15e864307d9002e005800d019600fa006c161001702a4005803b15c5002e129800b176603ac0778bbb1792013414d8a0703f64a940b587030ca200347a8400b80162b8c07280eb807e080c2dd83c50d39039607280e980fa0132072ca071776143c0058ae3053607ec123400b8016146419591df01530f1401f85b90151002e01d8a070a2a002c01f8bc90b7234f49bb8ba10d2603f45b540a98d3a080405440a580122f8c052815101bb133c00040a586b600245f189df13e20e348b5404981d203e2004c0a50006002403e80dd009205445f0861319d23832024c07d0006037404f80a5009203944f78a2f13ee1e144e840e5883604ac9058c1881bb027c3a240a58b3a012404f8745014a2ce45a884df02e1029604f800b247a088c91c409f8092000c00485cf19c219846a782a70cfa000c024806f00fa00242e78ce11a9e0a9c0868a2b0c6a1f143c587bd0e0a19840e38ee722d6110c7de851f053214643ba86e50a8e19ca024c009013e0294670834d230e173c477836101b603ec02440a58012338419788ef023a1ef438c800320ba1a6a04fc11d0f7a0a643ce807d0012173c330811d0f8a1e2c14c83fd00fa147c33584bb0a9102760b9811c81231aa40fb8134811b4ca43eb829120550026046800900060244316815100de01f459c85fb01390246316800900de023414c809100fa000c229862d23ee2d045bd80dd2471024614c808d001218b4037809f0c1e029431b87bd0e0a1d8403e809101ba0b5a048c6c7012103760fb86a90c5a17ec24a82450c1e18dc3de85f51ece0cac81582e30f3902963168003237e000c2fa87050ec211bc095807d170627dc28c86e508620b5a04fc07d08aa18b4001860f0bf618dc3de87610eee11b404f80a516f614840f28fa8814b18b42fd85cf0b5e0fc47d491c71681027e0018b511712027624a824520550026004807d807603ba004c625053200245f1862517fa306c03e809d14e61b7434e409d8c4a28c45fe8c1b0bea0fbc7b38c0f0a42303c219800a801302743128a8f15360234312862b03861544004409d8c4a18ac0e180958b720fb2046c62517a5020e2c88c308033006431585db12021ba443c85e1010501ae0ba808d0eb635da00cc01900d6169200cc5cf186240c491a8019068e3e04041c2a322d501ee09283be80d700dc077400382f20b940a588790bc218ac114800300f6020c04a80fd00d6196416a86a880d7000c618800523c602540018c31000a2b2407e811f000630c4002808324d201ec0018c31000a2b2431987c50f1602548d8806b0a3e413c2a340958106000c35481f70296001456487750df5020e0e580830652212403d85390a6e18c441280db11de13e2041c329109201ac03dc0030c62019643c85a48007000c077405581ca1e0c3a88a1c8077015401d80370c16019443893230b9e1b5c136824d1f8645ac979844f0d8201ec7fb406580ca168c01b803b03ee167404181c305ae1c2c3c5809516d62e543da9277206d025616b870b0f1602545e48bcb095a301204ac619207a4cac2df824519e1020e2ce803b03ee4c9a032c5a3006e00ec2bb81f70b3a0b5c381870d21ae1f1c132928303862e2c61193470c3240f4122936680ab167401d82072752168c01b857b0aee082432486bf04e6348443885b10bc601941dd8463055e133402a809c80cb00ec2bb82730b62178c438859d1a4209dc43286bf0656192410385a3006e15ec10481f707fe4dc4080802f0f5a133402ad0eb0049012646e82790bd500ee2d1859d006e004c0e1803b00920cac1fc804d059e0a642ae812917a6133431688ef12660bfc11680550f56179446e81410cc20cbc032851f16d610545d0809f05060c12032c60b004a321c2ba900905d205b202acbef20e1012601b81d08077168c01b83130b3a0fd48388fab20e2004c2d1859d000e0a5401d804906560fe409440498026168c2ce9071000e0a5401d9345006e41bc42680dd1ec100ee00381c3043e03ac5978449088900de3058327059205ec00185a30b3a04ec0bf85eb0076192c28e828f09aa226c8388083006d00ee164817f0bd605ec09d85a30006008c01d9071006f07dc193804709aa05f46be80368077030c062803b0af627ea01dc2c902fe17442f54003859e0c9c02a8049012a178c16780fd0b4600ec2e8806509ae04dc001409586da00ea024cd0725e60b3c85a403b864e182c1678049007603f40bd82c91ac6060c1878bd3099a011c09b8ff307ee0c0479785eb0b3a04cc7ee85ab0ab2093c0c480ed084e02941048d7d0732081417b809483133f5c3af805b09fd060e2d1878082ff0b240bf417b859205ec0bfc55910ca3cba0bdc2c922d505e6009859d029607dc318834b21a1) (q (ReplayFast.packedGroup 6 0x18c401a855a80670014318831723c64db473b87bb1f7218c400583ab09ae3d64019842a806b147c932800b13760b6c5f284d511960f0a019c03f06520b242da8f67001900461bf800a801b00cc2d18033001a0004251800b002200d416b870b0ece01543638bd680ab00fc02a91c5001900d65508033001a01540fb81fb006a2c02008c03300aa003400585b9074248640fb80351cbd0036006800b006629a44ba8b81098e004404981508023002c00689751702131c008807100aa146c0068a69001625d403a8b8500662ddc1e0863f04d6346c03fc3d320de0e42008c00d17020034534800b12ea01d4019808b011e004403f408b8c9a4aac29d91091a0101c62d08032801b01c400680b704064d82038c0b100e202dc019808b066a051c075408b813e04940194071801a02dc1998f09153d003602a80cf0066003403884ce801b033c05d80b1001a301c5f58a9f040204040e7400d819e022c006810182520152006c0b70162003459a93331679022e05b864d0a760154067832b016200cc04f8133008e022c00592eb00ea04044868d2882670154067812980e200ca087c4c70015033e05b8aff0eb22bca05bc033011e004404f8125017602c4019808f002223545f640b1806602dc058895f019e027c4d3896911760eb2067c0b112be080c74583be816301540198071134a1434067898d001a25a4058809e819f00cc05bc08f002204a2058c3a5023e08041784021866609f2006c299066a02c405b898d001a1c143ce82d902420b5c0228811066a18740198dd904fe089c1af852d272e1cbc3898ebf0042115c97d85670aa6269c2cf89a8816f0cd4019921506be049c39687050b4602dc5eb40b1866a01044d287072219027e04f803300aa02c405d8b01001603ac087808f26da16840528299181a11241e080ce821f027c05880330eb203aa05dc5a3006502c657f803b180d027e01985a3154207ec15b809f0a0a023a04fc0330b462a843148ce1065e3c22019c03f00aa043c099808f013e05949b680bb00661e9c5a54033806604cc058810f0c2618d43de87950d4900ce02a8133011e043c04f936d0066005c9ac8b0280670154099808f021e027c9b6816500662e0c5808c0d023a1c543de87c7065e1c1438c8733159502ee09a80bb00aa04cc047810f013e4db400b9297252902ee02a8133011e043c04f936d0162059409a80bb058d04d602a8133011e043c04f80330c2e05945c183311c1904ce0878033026604d47ae8acc826b043c08e80550c9a013498c80331e0e2e0a099c03f02661c8c02a41338076043c7ae810f00662e0c0a8837b170100ce08780030066023a08fc5b91fd104661d0800a821f043c08c8c0e821f03a402a40ed8746002a05cc3a3075637ba049c10100ff168c5c1405580aa287c08f807e80ab01fc2d18055134a269c40583be80ab024c047858700a9024e03f85a30c9a00440588a21180e269c3388aa08117168c17a8a9280ab015403f85a317062e044058a6880ff015403f8b81170e022c5c1811d0f7a1c1404982d6811701f40478013001607dc26292cc80ff022c605807f0172023c03e85cf026623741978e0c8173022c605800b00fe3c1c31b84b317d5022e05c81f705ae1c143968135011502e635480b905ae1c14396808ba5923dfc047832f0662022c67040b98d5202e40d940e58662153205cc0b900fa023a05cc75917e1022e3168b4c80ab015405c86a903ee000c89a808e80ab0374076830f0002002c2d185a1010601544d2899913520de44d3405580aa14ec047800b0246022c1e180e500ea080408790cb0f723322045c00b1bc611fc24090cb08063d6c68083dd1ec9015629d800b00aa273449c8a2100ea080468090eb1d51020e18787ff0106022a087d109192d02e605c8c0f00a216e40d840ed821e03b4099c7450e922d2a076c10f01da303c0768119954a0754005410f821e03b405cd28f006e2c1405c86571549043e001808f0d5207dc01b9295188e2d24560930b1c750406100842481db002c00084a3021e0404076808f00220464094c5a3134d04660478011023204962d18b4a8233023c008891b0b462882087c00b17d6284c4cc8d5f02461c2c35e866d15250406080810f0232048c08fc9cd0b46202c5104119877e168c40589a6821f002c294800109460b64385878b206d04060058001094603b650f8b49134a048c6af81450e161af4214816281d7168c5f640e5a67e2a7a01fd109007d032e1f2800a807f182c30680eb00160ef401f83ab03a60fa41f18c6e807f00fc1de80eb01da0394305860d075631cc84585cb18b500fe1de800b007e182c3068c630756032a075c6090c1a039407540ed81ca00fc2f586090c1a008c075800b0c1218342698c7881cb18243068bd2819700fc61783e918bd02861d28a8e807f179430586090b4a028401f860b0bee17d4304860d0bd21f9c10680cb0b3603946168a7315ce03ae2698c3a81cb182c106860901ea02048c78fd1003e3fc461f8e1d0f3229ca065c5e90b2a0cf430580a10016183461c8c3507b24d0a050c5e901963f8c30586090c1a1f9c10680a1075630fc539803d021d032e005860b0c1a17a406583ab243d032e2f4800b0c1618341f09106807f182c129820d067a094c01f85e90196182c30485e50b4a17dc2fa8c2b185a) (ReplayFast.packedGroup 6 0x154209803c80ab00f43128e290a7233848c3836100aa036c00c873880ab00f43128e290a723384275807d22d601ac08880550e7101f60678ee680d700f42d1820d0c4a13ac764800b19c201f42e780bb22d603dc08880ad0e720404456806b148229145248379148d01f605d81f0807b01f40ba85b9037e06bc0d28201005600f42c4804c837f05d42dc80bb246606c205dc5d50c561c5443c8b930abe1d347f180ba834b0a649b68196834304640ba41738246014207ec03b017316e40ba40858892002a004c009008100de100804c80130544662800880570194005803702ea0c9c02884d717a6011c01581a1026e328c03a80b9002500ae193806517a6135c023803500a2002c01b817319ce069468980750026049c015406581fa4db4032814b0a7602140068037064e0b2401a80610016014426a817d037e01d46944065864e0b2401b80650bd616942c78035064e01840058317190e11f41bf40658f0201946409075089d019607e80371bea01920dfc5ad032506e6205800a836b08040c4400380064e0a0bac00302e905ce001817280a3000c028402b800600aa06fc00301bd06ce00188a88363000c0e141af800629ca0d6c0030dfd06ae0019344834b000c4424085800602120d1c0030db90686001858a833f000c1f7419b80064d5a0ccc0032521065e001926e8327000c4ea418f800627920c5c003155906260018aba830b000c577418380062c2a0bfc00315a905860018b188267000c60241318006308a090c00317d1047600189f881e3000c51b40a180062bea048c003153501b60018a4a809b000c538403d8006297a00ac0031435004e0018a8e8013000c507400588ba0032001c0910c620014026863100061692002c0030c6201f42d24003800a16740014005800a0b442af8009021a09444ed85d280131674002810d00122e4c2e6811d0f861b9c3178013006a005410b82eb007a0acc165883b04821aa403685191f9e002c7dd8ce706fd00f608e87bd0e0a04340048b930b9a17ac7e1844f01e23bd41424015972617342af867e801309cc19586a8800b1674002803d05321dd409880090b8e0282004c55f0c5e0114228811d0f7a1d8438287bb0b3a15fc0098005001218442948bcf11d611bc23681ff0cf2048489a839d03be0052004c0090b3a00143b087050afe004c4958be517fe11bc23681ff0c2a048416b839d0f5e07e400ac555002904c62ce811d007a0a640028775021a091487e80a1800a1dd414c8009023a1ef43b087190e0a18c45fa8c1d00820b5c805934701422e2201ec55f0c5e0114228811d0f7a1ddc0028747001a2c9c5c9864707e20f0c2704013802600140998009156a04c454584bb259a07dc01e8e768267001400981310122359c9b68d8a807b1eec7dc8131007a2a5c0f78a6c802735949d28012826300140b08aa8802f1fd400640058da2005c08e87bf0009005e00b86a90656049200bc79f002d027627b800c80df0e0400640178e8a01bc8c3801680df4d6404e811d02fe060a00bc06f03061e5400485cf0c5a23bc099801708ba07d4058838f092a153c2b1813107361bba0bfc5651e0e34bc0bf82bf002e2c5a0bfcd2f02fe1e720c1c7bd023902769ac809d159d05fe2888af082f70e7c00540a183ee00f40ba8201014105de253800a82eb01440ba8177146105d660d817500a205ec0068c1b1be24db45f1417982f2096a0bdc17b02e706040b9417b82ea306a0bcc64304c6062c36586cd203e1cc416e826106c505de09182d90e161e2c3b386cd183616b40c2800d02ce306c5fe8d570962196c1c041758dba1434535869c82e70fbc092416b82d633320b8cf5b1eaa1374735416d8aea01120b5ceb107c63ad20b4cccf07b633520a3c2ab028e3acc1ed8eb8828f0f7c1f28eb0804b009400540db81b61d8c980414594ce05142d08153028e02545bd41478b4605165bf8973028e05145bd414782d2051c318816582ca01320b4c59d16fa18c40a884ab024e215c8f44145823a1ef4382814505ad058e25e812710a9051e4fa800b1642048c111905a828b0804533403f807e05a209ac03f0dc9045e01f8116826700fc3d340d3807e034a094c03f0b25049601f8f66820300fc1b240eb807e20ca067c03f06cd02ee01f82f8816f00fc0f440b1807e3d1204fc03f06d1024e01f881e811f00fc276408d807e4cd2045c03f06e501c601f838a80ab00fc7fa4045807e181a01ac03f0c9500ce88d8255268d001640b800c800701bc001800516f6000c0028b1f12ee18c418c84d505e5001601a800b000a00cc0228b51098a034482f404596a21314564863726da1f1c39987c50f162d44262887d13dd00ce8f191c6800b002c02a800500e22c4c24b8617006648e479687bd0f761f1c02281fb0e321c3c399808c80e3001402a800b00e20cd478483bf099645f2038c9610996471a002c05500162d6c56280050fc1015600580550e922d6c78380051ced01569b680358006002c48b8009006a01544b58a2d1e4225da02ac00900661f1c399805502a2092459c4055801200cc46187bc806b00245ad89bb12322f92019ce77195900162598b4080071e64002800b00661aa40fb8003098a4a545a840038d5207dc0018005006a48e45ad403590261aa2019c0050066002c0018c1d1f661f143c587bd0ec2)))) (q (q (ReplayFast.packedGroup 6 0x52c69340338006146c05640218b46000a004c1bf0bc616ba001c06d000602940044015812e026a004c1750b720064004802102ea00542838269035900860d08019002a0664283803302ea02e43e691a91f721dac2f68655026604c4080849c802b00840d18003000a05d400a92bf073606bc00180050042005495f839b0a1a07a200ac1a3002a05d2010c019001200dc0ba802100920ccc0d6880b026100860018005257e0e6c023832b02ea16e401b801902ea09a40108188808f05d4321804700a901260cb8037057605d201bc009009a05d408c85b9008d00ce019803726da000a023c1c5243100de01b81750406033a01bc0090032000c06f817f0142058430d88a70caa147c298806f02ce43e2019c009032e05d4019811d0b7205cc81c4033806600640cb8175006e03c40cf85b9004100de0cb801902ea011c2dc81b50d3900ce01981a3001205d4028803702fe0cdc19c8009032e1914399817f00ca04641b18201032e018c024825d0392108c1d9404980c610740244065832e1a72028c1a3032e00640ba80f102c201940d0805103621544894406d80120742032c01902c2080c0ba405181462e4c08683f1048a1be41b54033806600de0cb88cf02e900ce0d1800902fe1b540c7402b94ee3dba009ccff1eb205a47b14009800620240048175000601940098015823207da004c59d0011004e0018065001216740d14009805616940748013023600640be8197002a05840c18009010a0ad42a34015832e00542de81970d61005603681890122062c0d585bd0371004e001801309aa070a009c0130b4a000c26a812d09aa00642d28a77033201f41cd819300a23eac0be80751a51004e00185a50af6005c836936503ce1f8c9968cf08013060c29480a08007000c07e802b0532072c004812700a1002614c80fd2071000e0098009000603f414c87cd21ae1e7439680190d3a005409080330309005614c80fd0d3a1edc3b387cd21ae1e743968019002a402c252934b006604c200ac13300660282004c0fd053200247c680508013006400980fd0242066c0a48008802703f414c86450e1a004c0ba803705ad004e07e82990c8a1c3402692a5007605fa001c003002605fc03c81508027000c0a880fd00261c346bc4013a54a0132001c0190006005409083330292004c0c241498032048419980fd05320c12009cf09002501e61d281d2802b000c03e81de800705240ea800300f2006407e801480f300640b081b31046028200ac19702f2005403c80f083bf0e940ba4003832e03f4001903883ab05240cb818501fa1e74396911d002505260cb801901fa07540a4812083ab00640cb80fd03be07540958333033e09f207ec0fd0b7a068c03e81b30306061491f80a083a700ec0ba4179825605e20e5c1d30d39071e23c818d0396071a0abccc91c12055c6d94209841a019c0078ea4840f059468b8dda80f722b4181807a82e3072c0b881470ccd08160e581ff8cce05947b28e6d09ba3d7a0fec1530a621fb20eac1d5024107e67a381691e9107de0cb81af02e907d693d848482b738d47b6815b219633f20c9c1ab032507ce0928cf883e33d5c67e81691ec107be399836283d3060c0ba85bb040648620bbc1770f21026e04d800c83cf10ec3f141af835e3fa20e5c1cb1ed1033606b80c7019a0f3a0f2c511027605ec23a41e3996238dc0a58e3083bf065c81c41db80d6130a0eac12b01e1074e0c281fb0025073e7508cc902ca3a920e6cd7f1e4a097c75241cb9ede137473841c9832e2c720e3c0bb013907161008174832701b41f981928387001405d8486838306ec29741bf885e1f8a0ccc19902621484099400b8772002a0d2c3d9001505ae1ef800a82d30f74005416587c2002a0a5c3e30015051e1f3800a80e701cc005413f87d2002a03ac075001504ee260800a82730f6c005412587d6002a088c4b50015041e1e0800a820312b400540f789b2150a006c4fd001903be1fd800c81b7146400640bb8a2e0032057c61b043902ae0e280ea814b168c0b24089814a2f9203ec019027501e6285807880d715941d840558a1a062a023c333112e014201ec5831d110066023803d11de00641ad807d205245aa023c05500d64db42d183ab065602ec023807d190a133c012407d80320d6c4ef405580aa03bc09c405580d600ec9b6817500aa01f40204055807605d405d87d30361006602a8019017606c4035808900764db40ba87d302a1022602a8019017606c40bf80ef02ea15442dd832080ab01ac2d18055065636d404480af00790226035805526da002c04483a102a221bc28080bb015640340a240ab8eca1da4394870d05ae08041498a6e811301ac02a936d02a20cac092800d0b462e246f8897680ab002c31285a30176083401e88ef010610c406d8089065e0d342e791871c5207d42bc813f01ee2e2416b87030e16435c3b3831f048a0e5408b80ab0f960e6c31f8ff724fa12e402a40f7807a020c06d85a3086203dc94c8a3a81ef00f404180db0b4603dc33986e1159d03de01e88ef0106036c2e781f507e2105c00540db8b4602ec2188b8d15a6033e2dd8119243102ae3e5863f01561e940a340ab8e7e18fc055816b02d2041c2c183e91d7502b600081d080d701ac01e407d9016004a035c14b03a1015614c80a52016228c4ce403d8032) (ReplayFast.packedGroup 6 0x3cc39b403f800e0084025803f030e45b402680430022242c2f540438032276c97986ed0bc6028c021404d804245b42f48078807f001c03e8021009622b401f8ce7026a037c078403f800e008402588ad0bd2004c0648011007e0f4a025c231045e03644ed80311b26017a003c07d0096008400c90e90016463c7d581d7003a007c1178087018a030c0639075014e148c00380d11d42069474f404b8042463c025820d231a0cac0f64007800e004c02682e10f2e1034074405180ca33d2026cf47034a3d22011c1f919e9004e01185e9008e002c08d8023002602040264043800e039c072800700a6010c2c18e548047008c00990e900160144026c16b0196025c05f80e11ea60134640811c80a33eac011c01301c200840238097023617f405f800b0bc63efc08c83f513b601449798d93120a001c05180330dbe0d0c0aa82110f66015404e81e300c222b4170814b011e02f47b24013808e03d400985e30046002c7b1811b034a3eac7ac40f58bd2002c08d80f501023f447ac801f034a24ba009c1290236002c7df8013012e02fc09080e107ea276c02892f3104e00cc0a680a30fa22972094d0e90bd504869b487c91401046e090811b20de07cc7b141218242032c0928cf682433d640a38cfe823b05ac7a9843f087a3d6c10585450119046e0b5816519fd046608c8cf9027e3d4a08cc139029633da08ac0eb0605044e08a8113024a05ac68241159a123dec0a58f848227342c0b28f7c806f00dc0898d1d02d634a2089c12502ca3e5a086c5210a620232084cec102963ae2034d0070aea01a2082c17b016d040e00591b51d81000600089de820300041d34003864a000a07fc001117903f600084ae81f7000477e40f3800227b2078c001071903ae000932e81d338bc00140e580022852071c001086103867ea800281bf000484640dd80023af206ac00126a1034e00088e8819f000486a40c98c76000a05fc629000502e60008a6c816f00040a840b1800227da056c00106a902960008b88814700041ab40a1800225da04fc00112f1026e0008b1e812f1904001406780022b4202bc001171d013e00185a314162bac06d886e809300040a240458002013a01cc00106a100be019800503ea070a015c00300020b4c0168629045a0c243bd9336804f2a5c1018a40802f0064047400b80163db401380171ec1009e023802712ae33f2013c04700163db409f906f1ead005e0a5813919fa3eac7ab400b8006168c0138f57002e002c0ed40278006083c00bc0010006009c023802f0072005c0088435005500e60018001008e00bc7b08469004e377c251800b08fa18ec7d58cfd007207440c08057020e26c44bc80451ce2040c09786a70d561ab48cf868b009238d40d49097116e0392024c00103a2032445e88e90016012202bc00103a203240c088bd11d2377c01c8469001601147388103025e1a9c35586ad0d16041471a8049836e371446480eb1e4a0cac0f58db91d4901160c880348057002c024802a804f000c00580bf1eae009c2d181da804f000c00583bf004e432c31d8479005e167c2ca80b718d900be0018fe3001631846428d411edd009e05f90cb0021002e884800b00ce056c0138fe3017e07c2013c00100164424033815b10ce133c0e888e908f2071c0c681c10019002e0008003036e442467e805700ea01740de9139029e1b646ef802d004e00bc07f811305a618a40ae80451eda133c0e888e9117a0e340c0851b1fe211ac79292b51ec235fc19582b9042602c475281cd1e0a467452081dd0d2a002c084409385ba1c2437380750485024604292e6811f008455a83bf0b722a74088808d0a1a0214223408d8006168c60e8119155e000c2d18c1d0e2e1684610407f806601fa045c0010621020e000815101122254958407d8002074203dc2fb000501de000842c80bf148c00840018006037400180010c7e017c03b88090795017e02f8003000201dc23e91d080bf011c00180770002017c23e85a3041a18ec2f480350006000403b847d00be41a4240847710120fdc07d809f234a045c05881b700f5017e03e800300ee00047d585a120de25042d1820d003211f4240847710120d6c31d80930db20c0400382090116038445683bf02ae2494103805f24e602d468c852d19060a2c12f80e280fb000c03b8fab0b4241bc03e85a3041a003c0e7407d8006168403b8001010618a47d5848108ee20242d183f7022e01f430189050b3101f60018301041a18a4022808f022a44dc03e806e80ef44240018077002e1684000863f1012006453b808d00223f8c1ea83d301ae00bc71c8170811b20245fc4077800620240008ff30b4201dc1e9863f1e5e004203ec157124a02d4292927280f30f4c008406d824e230c0794069811a4cea032d06f1f7e3d1c0a38f4c809301249a089b4809314c40244061996233e4021849302a5015667a8f4f029604fc7a4906f1e8d01461078002809f06340e8404d800616841ea40498a4a266a023c5a1000500ee2428489122a011c01d8021009e19242f480d48077122448a803b0006190431390cb009900ee0018049091218f401d80b68093000c24286490912245402380490bf6189c2be804d1fa60182026c02500ee0f4a024c48921960094024812901a501262448047122a180c034404780661b7a01bcf951f36)) (q (ReplayFast.packedGroup 6 0x2f82004c0011519001e00080070006011c4ff816f04ad001e0018007008e26da003c0010106000c0058047156100160238001016e14440018053013d000e00080070012000c05b80050042006405080570a2200e4052808502c500160008003016e001c01080b10256028409b813b000204141d580311bdd000e0008011000a002400380190042004c14c80030112307425e802317fd000e00082530c32000c0068041021e0304027400d8006230c0064013804200640088009000e24ec4dd8001135e0a644c88e5d007214940ed80908023060403e400d8c321f7c1998652800b001c006801700420efc0938004801704ec03a806c801300040038009002e00640108b131376022402b80b5024e0adc0494009800e1864001800900160efc008865311861f7a008c021066602e2005c0210016001c0048333000618640858653056e1f7c461896080170084000800701c60024008809b0142049c05f820d000615fc09d80130062178c6de8579219601a4005401380623b12008c0090006001c10f900f0042019c952870d02bd0036000800700f500260048001000e00841d7400780021f4c05b80070c32000c00682012079003e2838038801b00043e9800700061864326807d0b72002492180390a0e01dc3414009800202dc00186192079001e3e98095000200645484005a56202e2000c019006200cc0008485003a121a000c001000a117c3008008800b004405d80050062003c0e18013001a001c09e40138176001401886df090a005405f83890f6205b4017400f8176001401886df038601bc8e48007832a00d2000c0010062001c0e140018002004403e851b2212011c018800700fe121c00f860108c206ec0a780f70202110421c800e8003000403e400f80b6458c2db40018002023428d8049152a0ccc784813515e9000602380d3221203ec8d983d50062004c0008113006e009400f852503fa0e6c0478717004203f2003c04700fe432c00e800a800700442bf85bf0036000c010803b041a15e400383bf001e009c02a8ccf042e041c11f86e3175e2672013c20d005600c409f812502963ac408485e9059a00fc8b180710b6608cc01783aa800f15fc00d80030af2008410680310222001c013815d027e052c6db8eb1003a401a013c01b0006008408880070b7e15fc2bc820d0076015402193a7199617ac327835d19ad001e10d80268007006c018857f0b7e000c010803b001e083466a80070af23aea003c0310afe16fc2c1810702ca05a474481031d6a458c9d390c91d3635d44ae40038036008410680310afe19342bc80030666038c0288eba800715fc2bc85bf007600c400380750005001e0038d0b0b06010c67240038afe15e4010820d0b7e00ec01880730052010c06e8003007a3aea001c04b005a160c0018fff1e2500b67698fff1d9500a6018857f02263df475785e90b063cc47748fff22c63c3200dc57f00be16fc2e185c1009a006c0148619005a012419980492562012401092c90e5a1cac38c8fb904421954024812326c2080450b813509b6036a016c5bf0b861704026801b007600a401082530afe1934031804500b201742c181e114aa05740ac8d05005a32d202ec02b006201740ae813f0296370c775801d00d1017666f8cdb02d6017467140458b7e15fc01080290b861704026801b00c601142c1806080c71cec8b193a70dea0cac024858713950186031803b0052094c018864d19ca01cc0b281410bd23b4c07c83411dd2017606a8101089d01162df85c30b82013400d803b0052094c018857f0c9a001c02e807300ca3bcc02281011efa01661998048803700ec01480210e76094c01580310afe1934083811100be016402e807500e60194779804500c218043018561003501960188043274e3df4001834101f1011601d8253006219340f08f130132093402285e9000603e40d38341015a3df200dc64d01b2035c080822d061a3df436d814f066637cc00d8127105602da022c021001617ac02285131d76069c0548c5480c316bc2178439003e03ba02fc3d50286033201dd0e9067a17aa014c3bf004200c401485b10b6618042a7856100be267438b839b01da00ec4c5405f87e2186402f80610a02145409a893a80c302bc017899103b605da02fc717073600ec0354029805209140108049080e4caa014c3bf004200a404a80a080530914199932b00520f244d74059820e044468d40559986160c667405382f604ec97b4051820e0122026c2df0021012e15380ea808b0164723400788b6001a001c003000d010e1768006807f0bac0034031a36a001a016c2ef000d00ae05f8010803b008400e401f821a00da00ec47b0066103c0ce80348027070c022806e8023022c003400b800e46d401240078032011c00392f3019e001e003801d0026133c05f80ff001600b401882d107a616640088477022d002e116803f000e08b40058013099e007401581bd029e44fc06b806f07aa00443d982048017004c267800b000e007405f801b003e16641e98603002200fc0de814f015601bc0ff80d70da500fe08a8006803b001c04381d7018a030c00e801b045a053c0568302800f1b64003403981b604d2003c047000d008e6c180b300da1da411d81ee800f001c01f8043003200e407980510045010e010801900260eac24083bf0072) (q (ReplayFast.packedGroup 2 0x3c3ed4001802603b400a83c90002047a00ac01301da001c001813b024e005401c82d924921c2438586430e521d9c23885f1061615c200ac12702761632009c007000626dc09d81270026163401c4013800626dc0938ab1161e07ec16e870b0ece0792000c001053100460008992801b0004576400b8002) (ReplayFast.packedGroup 0 0x1080470006000400880050006000400580070012080403a81d9001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32617 : (runProg 6 (evenMask 217) (s32617,get4 s32617 0) p32617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h38 h64 h76 h80 h84 h90 h93 h100 h102 h107 h112 h116 h117 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32617 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3999 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u26 Z879 26),(R (R Z4995 u100 100) u112 112),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u38 Z1925 38),(R Z5809 u107 107),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z2961 121),Z7182,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4224,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1126 u118 118),(R (R Z5136 u84 84) u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2177,Z6720,Z2177,Z2177⟩,⟨Z3339,Z7387,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z389 1),(R Z4624 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1386,Z5286,Z1386,Z1386⟩,⟨Z2348,(R Z6845 u28 28),Z2348,Z2348⟩,⟨Z3550,Z7639,Z3550,Z3550⟩⟩,⟨⟨Z652,(R (R (R Z4842 u76 76) u100 100) u112 112),Z652,Z652⟩,⟨(R u1 Z1675 1),(R Z5625 u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2629,(R Z6997 u28 28),Z2629,Z2629⟩,⟨Z3756,Z7784,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4027 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z5030,Z935,Z935⟩,⟨(R u7 Z1987 7),(R Z5846 u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),Z7234,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u38 Z266 38),(R Z4344 u112 112),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R u71 Z1163 71),(R Z5166 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2213,Z6743,Z2213,Z2213⟩,⟨Z3386,(R Z7524 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u26 Z450 26),(R Z4670 u112 112),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z5438,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2402,Z6869,Z2402,Z2402⟩,⟨Z3596,(R Z7690 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4874 u76 76) u107 107),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u38 Z1724 38),(R Z5670 u100 100),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7043 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4086 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5064 u84 84) u107 107),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2023 71),Z6070,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3120 u128 128),Z7266,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4495 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1208 u56 56),Z5214,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2257,Z6775,Z2257,Z2257⟩,⟨Z3443,Z7557,Z3443,Z3443⟩⟩,⟨⟨Z499,(R (R Z4751 u76 76) u84 84),Z499,Z499⟩,⟨(R u29 Z1569 29),(R Z5475 u107 107),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2452 u107 107) u112 112),Z6895,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3649,Z7722,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z746 71),(R Z4903 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,(R Z5696 u100 100),Z1773,Z1773⟩,⟨Z2842,(R Z7097 u28 28),Z2842,Z2842⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4154 u84 84) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1089,(R Z5101 u84 84),Z1089,Z1089⟩,⟨(R u121 Z2119 121),Z6510,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7336,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4591 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R Z5253 u100 100),Z1358,Z1358⟩,⟨(R Z2316 u61 61),Z6812,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3508,(R Z7594 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4778 u76 76),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5588 u100 100),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6922 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3708,(R Z7749 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z823 1),Z4931,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,Z5774,Z1825,Z1825⟩,⟨Z2869,(R Z7133 u28 28),Z2869,Z2869⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4012 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,(R Z5014 u112 112),Z909,Z909⟩,⟨(R u38 Z1931 38),(R Z5818 u112 112),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7205 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4235,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1132 7),(R (R Z5150 u84 84) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2186,Z6726,Z2186,Z2186⟩,⟨Z3353,Z7497,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),Z4643,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R Z5293 u112 112),Z1391,Z1391⟩,⟨(R u62 Z2358 62),Z6851,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3568,(R Z7649 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4848 u76 76) u100 100),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1692 65),(R Z5632 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2642 116),Z7012,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3760,Z7799,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4043 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,(R Z5037 u112 112),Z943,Z943⟩,⟨(R u7 Z1995 7),Z5868,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),Z7242,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z290,Z4351,Z290,Z290⟩,⟨(R u71 Z1171 71),(R (R Z5172 u84 84) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2245,Z6750,Z2245,Z2245⟩,⟨Z3413,(R Z7528 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u26 Z457 26),Z4688,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u126 Z1542 126),(R (R Z5447 u100 100) u112 112),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2407,Z6878,Z2407,Z2407⟩,⟨Z3613,(R Z7694 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z716 7),(R Z4878 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,(R (R Z5675 u100 100) u107 107),Z1758,Z1758⟩,⟨(R u117 Z2758 117),Z7050,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4092,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1028 29),(R Z5068 u84 84),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨(R u38 Z2041 38),Z6270,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u126 Z3209 126),Z7273,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4554 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1223 120),(R Z5235 u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2261,(R Z6796 u28 28),Z2261,Z2261⟩,⟨Z3451,Z7572,Z3451,Z3451⟩⟩,⟨⟨Z515,(R (R Z4758 u76 76) u84 84),Z515,Z515⟩,⟨Z1589,(R Z5481 u112 112),Z1589,Z1589⟩,⟨(R (R Z2477 u16 16) u64 64),Z6900,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3656,(R Z7734 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u80 Z787 80),(R Z4911 u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1788,(R Z5707 u100 100),Z1788,Z1788⟩,⟨(R Z2850 u56 56),Z7103,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4162 u84 84) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5119 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2136,(R Z6550 u28 28),Z2136,Z2136⟩,⟨Z3317,Z7349,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4596 u107 107) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1368,(R Z5270 u112 112),Z1368,Z1368⟩,⟨(R Z2321 u61 61),Z6823,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3517,Z7601,Z3517,Z3517⟩⟩,⟨⟨(R u29 Z602 29),(R Z4805 u76 76),(R u29 Z602 29),(R u29 Z602 29)⟩,⟨(R u80 Z1635 80),(R Z5593 u100 100),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2579,Z6953,Z2579,Z2579⟩,⟨Z3715,(R Z7754 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z845 65),Z4956,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,Z5788,Z1833,Z1833⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7145,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4017 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5020,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1946 38),Z5827,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u57 Z3019 57),Z7216,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5156 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,Z6735,Z2196,Z2196⟩,⟨Z3372,(R Z7512 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z427 65),Z4648,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5301,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6858,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3574,Z7667,Z3574,Z3574⟩⟩,⟨⟨(R u80 Z681 80),(R Z4862 u76 76),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u65 Z1700 65),Z5645,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2646 116),Z7023,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3774,Z7814,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4055,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),Z5045,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2010 71),(R Z5990 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,(R Z7250 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z297 u102 102),(R Z4442 u112 112),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1177,(R Z5178 u84 84),Z1177,Z1177⟩,⟨Z2249,(R Z6754 u28 28),Z2249,Z2249⟩,⟨Z3425,Z7539,Z3425,Z3425⟩⟩,⟨⟨Z473,Z4707,Z473,Z473⟩,⟨(R u29 Z1554 29),(R Z5453 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2413,Z6887,Z2413,Z2413⟩,⟨Z3618,Z7701,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4884 u76 76) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1762 u100 100),(R Z5681 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7084,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4115,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1070 u93 93),(R (R Z5090 u84 84) u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2083,Z6386,Z2083,Z2083⟩,⟨(R (R Z3232 u61 61) u64 64),Z7283,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4564 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),Z5241,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6800,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3489,Z7582,Z3489,Z3489⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4762 u76 76) u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1601 u93 93),(R Z5488 u112 112),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u57 Z2509 57),Z6906,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3672,(R Z7738 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R (R u80 (R Z807 u76 76) 80) u112 112),(R Z4915 u84 84),(R (R u80 (R Z807 u76 76) 80) u112 112),(R (R u80 (R Z807 u76 76) 80) u112 112)⟩,⟨(R Z1814 u100 100),(R Z5756 u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7118 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z3875⟩⟩,⟨⟨⟨Z156,(R Z4172 u84 84),Z156,Z156⟩,⟨Z1105,(R Z5125 u84 84),Z1105,Z1105⟩,⟨(R Z2160 u58 58),Z6610,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3322,(R Z7357 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z364 71),(R Z4602 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1374,Z5276,Z1374,Z1374⟩,⟨Z2334,Z6833,Z2334,Z2334⟩,⟨Z3525,Z7613,Z3525,Z3525⟩⟩,⟨⟨(R u29 Z618 29),(R (R Z4826 u76 76) u100 100),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1643,Z5611,Z1643,Z1643⟩,⟨(R Z2585 u58 58),(R Z6972 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3722,(R Z7762 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z853 65),Z4961,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R Z5794 u107 107),Z1871,Z1871⟩,⟨(R u57 Z2945 57),Z7153,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4022 u76 76) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z919,(R Z5024 u107 107),Z919,Z919⟩,⟨Z1977,(R Z5838 u112 112),Z1977,Z1977⟩,⟨(R u57 Z3029 57),Z7223,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4336 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5160 u84 84) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z6739,Z2207,Z2207⟩,⟨Z3378,Z7517,Z3378,Z3378⟩⟩,⟨⟨Z436,(R Z4655 u112 112),Z436,Z436⟩,⟨(R (R Z1445 u76 76) u84 84),Z5312,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2384 126),Z6864,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3591,Z7675,Z3591,Z3591⟩⟩,⟨⟨Z687,(R (R Z4868 u76 76) u107 107),Z687,Z687⟩,⟨Z1706,(R Z5664 u100 100),Z1706,Z1706⟩,⟨Z2656,Z7037,Z2656,Z2656⟩,⟨Z3780,Z7829,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4071,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z976,(R Z5058 u84 84),Z976,Z976⟩,⟨(R u71 Z2018 71),Z6010,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7254 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4480 u100 100) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1203,(R Z5186 u84 84),Z1203,Z1203⟩,⟨Z2253,Z6760,Z2253,Z2253⟩,⟨Z3433,Z7547,Z3433,Z3433⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4743 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1563,Z5467,Z1563,Z1563⟩,⟨Z2443,(R Z6891 u28 28),Z2443,Z2443⟩,⟨Z3642,Z7713,Z3642,Z3642⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4892 u76 76),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1767,(R (R Z5688 u100 100) u112 112),Z1767,Z1767⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7089,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4139 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R (R Z5095 u84 84) u112 112),Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z6430,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3254,Z7320,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z332 71),Z4571,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5249 u100 100) u107 107),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2295,(R Z6808 u28 28),Z2295,Z2295⟩,⟨Z3501,(R Z7590 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z550,(R (R Z4772 u76 76) u100 100),Z550,Z550⟩,⟨(R Z1605 u93 93),Z5494,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6911,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3679,(R Z7744 u28 28),Z3679,Z3679⟩⟩,⟨⟨Z811,Z4922,Z811,Z811⟩,⟨Z1819,(R Z5768 u112 112),Z1819,Z1819⟩,⟨(R u120 Z2860 120),(R Z7128 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3879⟩⟩,⟨⟨⟨Z163,Z4196,Z163,Z163⟩,⟨Z1114,(R (R Z5130 u84 84) u100 100),Z1114,Z1114⟩,⟨Z2166,Z6674,Z2166,Z2166⟩,⟨Z3327,Z7371,Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4618 u107 107),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1378,(R Z5280 u107 107),Z1378,Z1378⟩,⟨(R Z2344 u125 125),(R Z6841 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3534,Z7623,Z3534,Z3534⟩⟩,⟨⟨(R Z646 u93 93),(R Z4833 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1659,(R (R Z5618 u107 107) u112 112),Z1659,Z1659⟩,⟨Z2596,Z6986,Z2596,Z2596⟩,⟨Z3737,Z7776,Z3737,Z3737⟩⟩,⟨⟨(R u26 Z866 26),Z4989,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u117 Z1909 117),(R (R Z5800 u107 107) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2953 121),Z7163,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z3983 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4002 u76 76) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z882 26),(R Z4996 u100 100),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u38 Z1927 38),(R Z5810 u107 107),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u121 Z2962 121),Z7202,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4227 u112 112),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1127 u118 118),(R (R Z5137 u84 84) u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2180,(R Z6721 u28 28),Z2180,Z2180⟩,⟨Z3341,(R Z7491 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z392 1),Z4627,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,Z5287,Z1388,Z1388⟩,⟨(R u62 Z2351 62),(R Z6847 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3563,(R Z7646 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z657,(R (R Z4843 u76 76) u100 100),Z657,Z657⟩,⟨(R u1 Z1678 1),Z5626,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2632,(R Z6998 u28 28),Z2632,Z2632⟩,⟨Z3757,Z7786,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4030 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,Z5034,Z938,Z938⟩,⟨(R u7 Z1990 7),(R Z5852 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),Z7235,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u38 Z267 38),Z4346,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u71 Z1165 71),(R Z5167 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,Z6744,Z2242,Z2242⟩,⟨Z3388,(R Z7525 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u26 Z452 26),(R Z4672 u112 112),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5444 u100 100),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2403,Z6870,Z2403,Z2403⟩,⟨Z3606,(R Z7691 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4875 u76 76) u107 107),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1726,(R (R Z5672 u100 100) u107 107),Z1726,Z1726⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7044,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3822⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4087 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5065 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2030,Z6082,Z2030,Z2030⟩,⟨(R u62 Z3191 62),Z7267,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4506 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1212 120),(R Z5215 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2258,Z6793,Z2258,Z2258⟩,⟨Z3445,Z7561,Z3445,Z3445⟩⟩,⟨⟨Z500,(R (R Z4753 u76 76) u84 84),Z500,Z500⟩,⟨Z1578,(R Z5476 u107 107),Z1578,Z1578⟩,⟨(R Z2453 u107 107),Z6896,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3651,Z7723,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z748 71),(R Z4904 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1777,(R Z5697 u100 100),Z1777,Z1777⟩,⟨Z2843,Z7100,Z2843,Z2843⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4155 u84 84) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1092,(R (R Z5115 u84 84) u100 100),Z1092,Z1092⟩,⟨(R u121 Z2126 121),Z6518,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7337,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4592 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5256 u100 100),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R Z2318 u61 61),Z6813,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3509,(R Z7596 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R Z570 u28 28),(R Z4782 u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5589 u100 100) u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6923,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3710,(R Z7750 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z827 1),Z4932,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1827,Z5777,Z1827,Z1827⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7134 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4014 u76 76) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5015,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1936 38),(R Z5821 u112 112),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7208,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z194,Z4247,Z194,Z194⟩,⟨(R u7 Z1135 7),(R Z5151 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2187,Z6727,Z2187,Z2187⟩,⟨Z3355,(R Z7502 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z421 65),Z4644,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R Z5296 u112 112),Z1392,Z1392⟩,⟨(R u62 Z2360 62),Z6852,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3569,Z7654,Z3569,Z3569⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4859 u76 76) u107 107),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u65 Z1694 65),(R Z5636 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2643 116),Z7017,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3762,Z7802,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4048 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R Z5040 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),Z5954,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3055 121),Z7244,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z294,Z4362,Z294,Z294⟩,⟨(R u71 Z1172 71),(R (R Z5173 u84 84) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2246,Z6751,Z2246,Z2246⟩,⟨Z3417,(R Z7530 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u26 Z459 26),Z4689,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u126 Z1546 126),(R Z5448 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2408,Z6880,Z2408,Z2408⟩,⟨Z3614,(R Z7696 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z719 7),(R Z4881 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5678 u100 100) u107 107),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u117 Z2761 117),Z7062,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4095 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1046 u53 53),(R Z5071 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2048,(R Z6362 u28 28),Z2048,Z2048⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7274,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4556 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),(R Z5238 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2262,Z6797,Z2262,Z2262⟩,⟨Z3454,Z7574,Z3454,Z3454⟩⟩,⟨⟨Z519,(R (R (R Z4759 u76 76) u84 84) u107 107),Z519,Z519⟩,⟨Z1597,Z5482,Z1597,Z1597⟩,⟨(R (R Z2479 u16 16) u64 64),Z6901,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3658,(R Z7735 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4912 u84 84) u107 107),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1790,(R Z5753 u107 107),Z1790,Z1790⟩,⟨(R Z2851 u53 53),Z7107,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4163 u84 84) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z5120 u84 84) u112 112),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2145,(R Z6554 u28 28),Z2145,Z2145⟩,⟨Z3318,(R Z7354 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z361 71),(R Z4597 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,Z5271,Z1369,Z1369⟩,⟨Z2323,Z6825,Z2323,Z2323⟩,⟨Z3519,Z7605,Z3519,Z3519⟩⟩,⟨⟨(R u29 Z609 29),(R Z4807 u76 76),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1637,(R Z5596 u100 100),Z1637,Z1637⟩,⟨(R (R Z2581 u52 52) u58 58),Z6955,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3716,(R Z7758 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z847 65),(R Z4957 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1836,(R (R Z5789 u107 107) u112 112),Z1836,Z1836⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7146,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4018 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z915 u90 90),(R Z5021 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1948 38),Z5830,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u57 Z3020 57),(R Z7217 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4330,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5157 u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,Z6736,Z2198,Z2198⟩,⟨Z3373,Z7514,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z428 65),(R Z4651 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5302,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2367 62),Z6859,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3575,Z7669,Z3575,Z3575⟩⟩,⟨⟨(R u80 Z682 80),(R Z4863 u76 76),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u65 Z1701 65),Z5646,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2647 116),Z7024,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3775,Z7823,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4056,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,Z5046,Z969,Z969⟩,⟨(R u71 Z2012 71),Z5998,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7251 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4443 u112 112),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1182,(R Z5181 u84 84),Z1182,Z1182⟩,⟨Z2250,Z6755,Z2250,Z2250⟩,⟨Z3427,Z7541,Z3427,Z3427⟩⟩,⟨⟨Z484,(R Z4734 u76 76),Z484,Z484⟩,⟨(R u29 Z1557 29),(R Z5464 u107 107),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2415,Z6888,Z2415,Z2415⟩,⟨Z3619,Z7705,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4887 u76 76) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5685 u100 100),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7085 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4119,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R Z5092 u84 84),Z1076,Z1076⟩,⟨(R u57 Z2086 57),(R Z6410 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7287,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4567,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),Z5242,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6801,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3491,Z7584,Z3491,Z3491⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4763 u76 76) u84 84),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1602 u93 93),(R Z5489 u112 112),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u57 Z2521 57),(R Z6907 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3674,(R Z7741 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R (R u80 Z808 80) u112 112),(R Z4916 u84 84),(R (R u80 Z808 80) u112 112),(R (R u80 Z808 80) u112 112)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5759 u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7121,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z3876⟩⟩,⟨⟨⟨Z159,(R Z4182 u84 84),Z159,Z159⟩,⟨Z1107,(R Z5126 u84 84),Z1107,Z1107⟩,⟨(R Z2161 u58 58),Z6614,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3323,(R Z7358 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4603 u107 107),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1375,(R Z5277 u107 107),Z1375,Z1375⟩,⟨Z2336,Z6835,Z2336,Z2336⟩,⟨Z3528,Z7614,Z3528,Z3528⟩⟩,⟨⟨Z621,(R (R Z4829 u76 76) u107 107),Z621,Z621⟩,⟨(R u80 Z1646 80),Z5612,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6976,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3724,(R Z7763 u28 28),Z3724,Z3724⟩⟩,⟨⟨(R u65 Z854 65),(R Z4979 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1873 38),(R Z5795 u107 107),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z7154,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4023 u76 76) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,(R Z5027 u107 107),Z921,Z921⟩,⟨(R u7 Z1981 7),(R Z5841 u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3030 57),Z7227,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4338,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5163 u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2209,Z6740,Z2209,Z2209⟩,⟨Z3382,Z7518,Z3382,Z3382⟩⟩,⟨⟨Z440,(R Z4666 u112 112),Z440,Z440⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5434 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2393 126),Z6865,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3593,Z7677,Z3593,Z3593⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z4869 u76 76) u107 107) u112 112),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1712,(R (R Z5665 u100 100) u112 112),Z1712,Z1712⟩,⟨Z2665,Z7039,Z2665,Z2665⟩,⟨Z3782,Z7843,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4074 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R Z5060 u84 84),Z982,Z982⟩,⟨(R u71 Z2019 71),Z6014,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z3105 116),Z7258,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4482 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1205 u56 56),(R Z5192 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2254,Z6761,Z2254,Z2254⟩,⟨Z3434,Z7548,Z3434,Z3434⟩⟩,⟨⟨(R Z491 u90 90),(R Z4745 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u29 Z1564 29),Z5468,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2448 u107 107) u112 112),Z6892,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3644,Z7714,Z3644,Z3644⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4893 u76 76),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1768,(R (R Z5691 u100 100) u112 112),Z1768,Z1768⟩,⟨(R u62 Z2790 62),Z7090,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3858⟩⟩,⟨⟨⟨Z88,(R (R Z4142 u84 84) u100 100),Z88,Z88⟩,⟨Z1083,(R Z5096 u84 84),Z1083,Z1083⟩,⟨(R u57 Z2100 57),Z6434,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3255,(R Z7322 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z333 71),Z4583,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5250 u100 100),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2308,Z6809,Z2308,Z2308⟩,⟨Z3503,(R Z7591 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z555,(R Z4774 u76 76),Z555,Z555⟩,⟨Z1606,Z5498,Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z6912,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,(R Z7745 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z814 1),(R Z4925 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1820,(R Z5769 u112 112),Z1820,Z1820⟩,⟨(R u117 Z2862 117),(R Z7130 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3880⟩⟩,⟨⟨⟨Z164,Z4203,Z164,Z164⟩,⟨Z1116,(R (R (R Z5131 u84 84) u100 100) u112 112),Z1116,Z1116⟩,⟨Z2171,Z6713,Z2171,Z2171⟩,⟨Z3328,Z7377,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4619 u107 107),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1379,(R Z5283 u107 107),Z1379,Z1379⟩,⟨(R Z2345 u125 125),(R Z6842 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3545,Z7627,Z3545,Z3545⟩⟩,⟨⟨Z647,(R Z4836 u76 76),Z647,Z647⟩,⟨(R u1 Z1663 1),(R Z5619 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2602 116),(R Z6993 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3738,Z7777,Z3738,Z3738⟩⟩,⟨⟨(R u26 Z875 26),(R Z4992 u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u117 Z1911 117),(R Z5802 u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2955 121),Z7167,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4010 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z887,(R Z4997 u100 100),Z887,Z887⟩,⟨(R u38 Z1928 38),(R Z5816 u107 107),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z2963 121),Z7203,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4228 u112 112),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1128 u118 118),(R (R Z5148 u84 84) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2183,Z6723,Z2183,Z2183⟩,⟨Z3351,Z7494,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),Z4630,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,Z5290,Z1389,Z1389⟩,⟨(R u62 Z2354 62),Z6849,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3564,(R Z7647 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4844 u76 76) u100 100),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1680,Z5627,Z1680,Z1680⟩,⟨(R Z2638 u52 52),Z7003,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3758,Z7787,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4031 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,Z5035,Z940,Z940⟩,⟨(R u7 Z1992 7),Z5855,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3045 121),(R Z7238 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z268,Z4348,Z268,Z268⟩,⟨(R u71 Z1167 71),(R Z5170 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2243,Z6747,Z2243,Z2243⟩,⟨Z3390,(R Z7526 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u26 Z454 26),Z4675,(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R Z5445 u100 100) u107 107),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2404,Z6874,Z2404,Z2404⟩,⟨Z3609,(R Z7692 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z703,(R (R Z4876 u76 76) u112 112),Z703,Z703⟩,⟨(R u38 Z1729 38),(R (R (R Z5673 u100 100) u107 107) u112 112),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7046,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4088 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R (R Z5066 u84 84) u112 112),Z1023,Z1023⟩,⟨(R u38 Z2031 38),Z6206,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z7268,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4508 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1217 120),Z5216,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2259,Z6794,Z2259,Z2259⟩,⟨Z3446,Z7563,Z3446,Z3446⟩⟩,⟨⟨Z503,(R (R Z4755 u76 76) u84 84),Z503,Z503⟩,⟨Z1586,(R Z5479 u107 107),Z1586,Z1586⟩,⟨Z2459,Z6897,Z2459,Z2459⟩,⟨Z3653,Z7727,Z3653,Z3653⟩⟩,⟨⟨(R u71 Z749 71),(R Z4906 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1779,(R Z5700 u100 100),Z1779,Z1779⟩,⟨(R (R Z2848 u53 53) u56 56),Z7101,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4158 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1095,(R Z5117 u84 84),Z1095,Z1095⟩,⟨(R u121 Z2128 121),(R Z6538 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7342,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4594 u107 107) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5257 u100 100),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R Z2319 u61 61),Z6814,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3510,Z7598,Z3510,Z3510⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4801 u76 76) u100 100),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1633,(R (R Z5591 u100 100) u112 112),Z1633,Z1633⟩,⟨Z2560,Z6926,Z2560,Z2560⟩,⟨Z3712,(R Z7751 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z840 65),Z4935,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1829,Z5778,Z1829,Z1829⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7139,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4015 u76 76) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5016,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z1937 38),Z5823,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7209,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4248,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5152 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2188,Z6731,Z2188,Z2188⟩,⟨Z3357,Z7506,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z422 65),Z4646,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R Z5297 u112 112),Z1393,Z1393⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6856,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3570,Z7656,Z3570,Z3570⟩⟩,⟨⟨(R u80 Z679 80),(R Z4860 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1695 65),Z5638,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2644 116),Z7018,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3763,Z7804,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4049 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R Z5041 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),Z5974,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3057 121),(R Z7248 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4422 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1174 71),(R (R Z5176 u84 84) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2247,Z6752,Z2247,Z2247⟩,⟨Z3422,Z7533,Z3422,Z3422⟩⟩,⟨⟨(R u26 Z460 26),Z4702,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5449 u100 100),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2411,Z6884,Z2411,Z2411⟩,⟨Z3615,Z7698,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z720 7),(R Z4882 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5679 u100 100) u107 107),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u117 Z2764 117),Z7082,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1053 117),(R Z5072 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2055 u56 56),Z6370,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3211,Z7278,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z326 71),Z4559,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1228 120),Z5239,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6798,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3456,(R Z7578 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4760 u76 76) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1598,Z5486,Z1598,Z1598⟩,⟨(R (R Z2480 u16 16) u64 64),Z6903,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3663,(R Z7736 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4913 u84 84),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1791,(R (R Z5754 u107 107) u112 112),Z1791,Z1791⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7112,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3873⟩⟩,⟨⟨⟨Z141,(R (R Z4164 u84 84) u112 112),Z141,Z141⟩,⟨Z1103,(R Z5121 u84 84),Z1103,Z1103⟩,⟨(R Z2157 u58 58),Z6578,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3319,(R Z7355 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4599 u107 107),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1372,Z5272,Z1372,Z1372⟩,⟨Z2325,(R Z6829 u28 28),Z2325,Z2325⟩,⟨Z3521,Z7607,Z3521,Z3521⟩⟩,⟨⟨(R u29 Z611 29),(R Z4808 u76 76),(R u29 Z611 29),(R u29 Z611 29)⟩,⟨(R u80 Z1638 80),(R Z5608 u107 107),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6961 u28 28),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3718,(R Z7759 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z849 65),(R Z4959 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1839 u52 52),(R Z5790 u107 107),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2939 57),Z7147,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4019 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5022 u107 107) u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u38 Z1949 38),Z5831,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u57 Z3021 57),Z7220,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4332,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5158 u84 84) u107 107) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2200,Z6737,Z2200,Z2200⟩,⟨Z3375,Z7515,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z430 65),(R Z4652 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5305,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6862,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3579,Z7673,Z3579,Z3579⟩⟩,⟨⟨Z684,(R Z4866 u76 76),Z684,Z684⟩,⟨(R u65 Z1703 65),Z5652,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2649 116),Z7026,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3776,Z7824,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z35,Z4062,Z35,Z35⟩,⟨Z971,Z5049,Z971,Z971⟩,⟨(R u71 Z2013 71),Z6002,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7252 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4474 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1183,(R Z5182 u84 84),Z1183,Z1183⟩,⟨Z2251,Z6757,Z2251,Z2251⟩,⟨Z3428,Z7542,Z3428,Z3428⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4739 u76 76) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1560,Z5465,Z1560,Z1560⟩,⟨Z2427,Z6889,Z2427,Z2427⟩,⟨Z3620,Z7708,Z3620,Z3620⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4888 u76 76) u112 112),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1765,(R Z5686 u100 100),Z1765,Z1765⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7086,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4130 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R (R Z5093 u84 84) u107 107),Z1077,Z1077⟩,⟨(R u57 Z2089 57),Z6422,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7310 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4568,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5245,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),Z6802,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3498,(R Z7588 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4766 u76 76) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1603 u93 93),(R Z5492 u112 112),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2530 u53 53),Z6909,(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3675,(R Z7742 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R (R u80 (R Z809 u76 76) 80) u112 112),(R Z4919 u84 84),(R (R u80 (R Z809 u76 76) 80) u112 112),(R (R u80 (R Z809 u76 76) 80) u112 112)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5761 u112 112),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u120 Z2856 120),Z7122,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3877⟩⟩,⟨⟨⟨Z161,(R Z4183 u84 84),Z161,Z161⟩,⟨Z1108,(R (R Z5128 u84 84) u100 100),Z1108,Z1108⟩,⟨(R Z2162 u58 58),Z6634,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3325,(R Z7359 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z366 71),(R Z4614 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1376,(R (R Z5278 u107 107) u112 112),Z1376,Z1376⟩,⟨Z2339,(R Z6839 u28 28),Z2339,Z2339⟩,⟨Z3530,Z7618,Z3530,Z3530⟩⟩,⟨⟨Z629,(R Z4830 u76 76),Z629,Z629⟩,⟨(R u80 Z1649 80),Z5615,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2589 116),Z6978,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3733,(R Z7765 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z856 65),(R Z4982 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1876 38),(R (R Z5796 u107 107) u112 112),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u121 Z2949 121),Z7155,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4024 u76 76) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R Z5028 u107 107),Z922,Z922⟩,⟨(R u7 Z1984 7),(R Z5842 u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3031 57),Z7231,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z247,Z4340,Z247,Z247⟩,⟨(R u71 Z1158 71),(R (R Z5164 u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2210,Z6741,Z2210,Z2210⟩,⟨Z3384,(R Z7522 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u26 Z443 26),(R Z4667 u112 112),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u29 Z1461 29),Z5435,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6866,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3594,(R Z7688 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z4870 u76 76) u107 107),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u38 Z1717 38),(R Z5666 u100 100),(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7040,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3789,Z7845,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4083,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5061 u84 84) u100 100),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2021 71),Z6030,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z3106 116),Z7259,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4486 u100 100) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1206 u56 56),(R Z5210 u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2255,(R Z6769 u28 28),Z2255,Z2255⟩,⟨Z3437,Z7552,Z3437,Z3437⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4746 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u29 Z1565 29),(R Z5473 u107 107),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6893,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3645,Z7718,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z742 71),(R Z4896 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1770,(R (R Z5692 u100 100) u112 112),Z1770,Z1770⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7091,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4150 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1086,(R Z5097 u84 84),Z1086,Z1086⟩,⟨(R u121 Z2115 121),Z6462,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3256,Z7326,Z3256,Z3256⟩⟩,⟨⟨Z334,Z4584,Z334,Z334⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5251 u100 100) u112 112),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2310,Z6810,Z2310,Z2310⟩,⟨Z3505,(R Z7592 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z561,(R (R Z4775 u76 76) u107 107),Z561,Z561⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5501,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6913,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3696,(R Z7747 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z817 1),Z4927,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,(R Z5772 u112 112),Z1822,Z1822⟩,⟨(R u117 Z2865 117),(R Z7131 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3881⟩⟩,⟨⟨⟨Z165,Z4216,Z165,Z165⟩,⟨(R Z1124 u118 118),(R (R Z5132 u84 84) u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2173,Z6717,Z2173,Z2173⟩,⟨Z3333,Z7383,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z370 71),(R Z4620 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1384,(R Z5284 u107 107),Z1384,Z1384⟩,⟨(R Z2346 u125 125),(R Z6843 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3546,(R Z7633 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4839 u76 76) u100 100),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1666 1),(R Z5620 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u118 118),(R Z6995 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3739,Z7778,Z3739,Z3739⟩⟩,⟨⟨Z877,(R (R Z4993 u100 100) u107 107),Z877,Z877⟩,⟨(R u117 Z1914 117),(R Z5805 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2956 121),(R Z7178 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4011 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R Z5000 u100 100),Z897,Z897⟩,⟨(R u38 Z1930 38),(R Z5817 u112 112),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7204,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4234,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1129,(R Z5149 u84 84),Z1129,Z1129⟩,⟨Z2185,Z6725,Z2185,Z2185⟩,⟨Z3352,Z7495,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z415 65),Z4631,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R Z5292 u112 112),Z1390,Z1390⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6850,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3566,(R Z7648 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4847 u76 76) u100 100),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u65 Z1689 65),Z5630,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2640 116),Z7011,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3759,Z7798,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4042 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z942,(R Z5036 u112 112),Z942,Z942⟩,⟨(R u7 Z1993 7),Z5856,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),Z7241,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z287,Z4350,Z287,Z287⟩,⟨(R u71 Z1169 71),(R Z5171 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2244,Z6748,Z2244,Z2244⟩,⟨Z3412,(R Z7527 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u26 Z456 26),Z4687,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u126 Z1541 126),(R Z5446 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2406,Z6875,Z2406,Z2406⟩,⟨Z3611,(R Z7693 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z705,(R Z4877 u76 76),Z705,Z705⟩,⟨Z1746,(R (R Z5674 u100 100) u107 107),Z1746,Z1746⟩,⟨(R u117 Z2757 117),Z7049,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4091,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1025 29),(R Z5067 u84 84),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z2035,Z6210,Z2035,Z2035⟩,⟨(R u126 Z3206 126),Z7272,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4510 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,Z5217,Z1222,Z1222⟩,⟨Z2260,Z6795,Z2260,Z2260⟩,⟨Z3447,(R Z7568 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z514,(R (R (R Z4756 u76 76) u84 84) u100 100),Z514,Z514⟩,⟨Z1588,(R Z5480 u107 107),Z1588,Z1588⟩,⟨(R Z2475 u64 64),Z6898,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3654,(R Z7733 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4909 u84 84) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1787,(R Z5701 u100 100),Z1787,Z1787⟩,⟨(R (R Z2849 u53 53) u56 56),Z7102,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4160 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5118 u84 84) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2131 u107 107),(R Z6546 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7347,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4595 u107 107) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5268 u107 107),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R Z2320 u61 61),Z6818,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3512,Z7599,Z3512,Z3512⟩⟩,⟨⟨Z599,(R (R Z4804 u76 76) u107 107),Z599,Z599⟩,⟨Z1634,(R Z5592 u100 100),Z1634,Z1634⟩,⟨Z2567,(R Z6949 u28 28),Z2567,Z2567⟩,⟨Z3713,(R Z7753 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z843 65),(R Z4954 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,Z5781,Z1831,Z1831⟩,⟨(R u120 Z2914 120),Z7141,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4016 u76 76) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),Z5019,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1945 38),Z5826,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z3018,Z7211,Z3018,Z3018⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4251,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5155 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,Z6734,Z2194,Z2194⟩,⟨Z3359,Z7508,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z424 65),Z4647,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1427,Z5298,Z1427,Z1427⟩,⟨(R u62 Z2364 62),Z6857,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3572,Z7661,Z3572,Z3572⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4861 u76 76) u112 112),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1698 65),Z5642,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2645 116),Z7022,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3764,Z7808,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4051 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),Z5042,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2007 71),Z5986,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3059 121),(R Z7249 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4435 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1175 71),(R (R Z5177 u84 84) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2248,Z6753,Z2248,Z2248⟩,⟨Z3424,Z7535,Z3424,Z3424⟩⟩,⟨⟨Z462,Z4703,Z462,Z462⟩,⟨Z1553,(R Z5452 u100 100),Z1553,Z1553⟩,⟨Z2412,Z6885,Z2412,Z2412⟩,⟨Z3616,Z7699,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4883 u76 76) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5680 u100 100) u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7083,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4103,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1056 117),(R Z5089 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6382,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z3231,Z7279,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z327 71),Z4560,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R Z5240 u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),Z6799,(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3458,Z7581,Z3458,Z3458⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4761 u76 76) u84 84) u112 112),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1600 u93 93),Z5487,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2507,Z6905,Z2507,Z2507⟩,⟨Z3670,(R Z7737 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R (R u80 (R Z806 u76 76) 80) u112 112),(R (R Z4914 u84 84) u112 112),(R (R u80 (R Z806 u76 76) 80) u112 112),(R (R u80 (R Z806 u76 76) 80) u112 112)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5755 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7114,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z3874⟩⟩,⟨⟨⟨Z155,(R Z4171 u84 84),Z155,Z155⟩,⟨Z1104,(R Z5122 u84 84),Z1104,Z1104⟩,⟨(R Z2159 u58 58),Z6602,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3321,(R Z7356 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z363 71),(R Z4600 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,Z5275,Z1373,Z1373⟩,⟨Z2332,Z6832,Z2332,Z2332⟩,⟨Z3524,Z7608,Z3524,Z3524⟩⟩,⟨⟨(R u29 Z615 29),(R Z4811 u76 76),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u80 Z1640 80),(R Z5610 u112 112),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6965,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3719,(R Z7760 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z851 65),Z4960,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1843 u52 52),(R Z5791 u107 107),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u57 Z2940 57),Z7148,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4020 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R Z5023 u107 107),Z917,Z917⟩,⟨(R u38 Z1950 38),Z5837,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u57 Z3022 57),Z7221,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4334 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5159 u84 84) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2204,(R Z6738 u28 28),Z2204,Z2204⟩,⟨Z3376,Z7516,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z431 65),(R Z4654 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5306,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2380 126),Z6863,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3589,Z7674,Z3589,Z3589⟩⟩,⟨⟨Z686,(R Z4867 u76 76),Z686,Z686⟩,⟨(R u65 Z1704 65),(R (R Z5663 u100 100) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,Z7027,Z2651,Z2651⟩,⟨Z3778,Z7827,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4064,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,Z5056,Z973,Z973⟩,⟨(R u71 Z2016 71),Z6006,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7253 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4478 u100 100) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1193,(R Z5185 u84 84),Z1193,Z1193⟩,⟨Z2252,Z6758,Z2252,Z2252⟩,⟨Z3430,Z7543,Z3430,Z3430⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4742 u76 76) u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1562,(R Z5466 u112 112),Z1562,Z1562⟩,⟨Z2441,Z6890,Z2441,Z2441⟩,⟨Z3627,Z7712,Z3627,Z3627⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4889 u76 76),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1766,(R (R Z5687 u100 100) u112 112),Z1766,Z1766⟩,⟨(R (R u117 Z2771 117) u125 125),Z7088,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4131 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,(R Z5094 u84 84),Z1079,Z1079⟩,⟨(R u57 Z2091 57),Z6426,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7314,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4570,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5248 u100 100),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6803,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3500,(R Z7589 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z548,(R (R Z4767 u76 76) u84 84),Z548,Z548⟩,⟨Z1604,(R Z5493 u112 112),Z1604,Z1604⟩,⟨(R u121 Z2535 121),Z6910,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3677,(R Z7743 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R (R u80 (R Z810 u76 76) 80) u112 112),(R Z4920 u84 84),(R (R u80 (R Z810 u76 76) 80) u112 112),(R (R u80 (R Z810 u76 76) 80) u112 112)⟩,⟨(R Z1817 u107 107),Z5762,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2859 120),Z7124,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3878⟩⟩,⟨⟨⟨Z162,(R Z4187 u84 84),Z162,Z162⟩,⟨Z1113,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1113,Z1113⟩,⟨Z2164,Z6638,Z2164,Z2164⟩,⟨Z3326,Z7364,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z367 71),(R Z4615 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1377,(R Z5279 u107 107),Z1377,Z1377⟩,⟨(R Z2342 u125 125),(R Z6840 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3531,Z7619,Z3531,Z3531⟩⟩,⟨⟨Z632,(R Z4832 u76 76),Z632,Z632⟩,⟨(R Z1654 u128 128),(R Z5617 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2590 116),(R Z6982 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3735,Z7770,Z3735,Z3735⟩⟩,⟨⟨Z864,Z4985,Z864,Z864⟩,⟨(R Z1897 u53 53),(R (R Z5797 u107 107) u112 112),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2951 121),Z7158,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z3980 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4026 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R Z5029 u112 112),Z926,Z926⟩,⟨(R u7 Z1986 7),(R Z5845 u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),Z7232,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4342 u112 112),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u71 Z1161 71),(R (R Z5165 u84 84) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2212,Z6742,Z2212,Z2212⟩,⟨Z3385,(R Z7523 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u26 Z446 26),(R Z4668 u112 112),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5437,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2401,Z6868,Z2401,Z2401⟩,⟨Z3595,(R Z7689 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4871 u76 76) u107 107),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u38 Z1723 38),(R Z5667 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u116 Z2694 116),Z7041,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4084,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5063 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2022 71),Z6046,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z3117 116),Z7261,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4494 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u56 56),Z5212,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2256,Z6773,Z2256,Z2256⟩,⟨Z3441,Z7556,Z3441,Z3441⟩⟩,⟨⟨Z493,(R Z4749 u76 76),Z493,Z493⟩,⟨(R u29 Z1566 29),(R (R Z5474 u107 107) u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2450 u107 107) u112 112),Z6894,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3647,Z7719,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z745 71),(R Z4897 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1771,(R Z5693 u100 100),Z1771,Z1771⟩,⟨Z2825,Z7096,Z2825,Z2825⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4152 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z5100 u84 84),Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z6502,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3257,(R Z7333 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z335 7),(R Z4590 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,(R Z5252 u100 100),Z1341,Z1341⟩,⟨Z2313,Z6811,Z2313,Z2313⟩,⟨Z3506,(R Z7593 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R Z4776 u76 76),(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5502,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6919,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3707,(R Z7748 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z821 1),(R Z4930 u112 112),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1823,(R Z5773 u112 112),Z1823,Z1823⟩,⟨(R u117 Z2866 117),(R Z7132 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3882⟩⟩,⟨⟨⟨Z166,(R Z4220 u107 107),Z166,Z166⟩,⟨(R Z1125 u118 118),(R (R Z5133 u84 84) u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2175,Z6719,Z2175,Z2175⟩,⟨Z3337,Z7385,Z3337,Z3337⟩⟩,⟨⟨Z387,(R Z4623 u112 112),Z387,Z387⟩,⟨Z1385,(R Z5285 u112 112),Z1385,Z1385⟩,⟨(R Z2347 u125 125),(R Z6844 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3547,Z7637,Z3547,Z3547⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4840 u76 76) u100 100) u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1672 1),(R Z5623 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z6996 u28 28),Z2613,Z2613⟩,⟨Z3741,Z7782,Z3741,Z3741⟩⟩,⟨⟨(R u26 Z878 26),(R Z4994 u100 100),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R Z1919 u102 102),(R Z5806 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2957 121),Z7181,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z3992 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32617 ok32617)
