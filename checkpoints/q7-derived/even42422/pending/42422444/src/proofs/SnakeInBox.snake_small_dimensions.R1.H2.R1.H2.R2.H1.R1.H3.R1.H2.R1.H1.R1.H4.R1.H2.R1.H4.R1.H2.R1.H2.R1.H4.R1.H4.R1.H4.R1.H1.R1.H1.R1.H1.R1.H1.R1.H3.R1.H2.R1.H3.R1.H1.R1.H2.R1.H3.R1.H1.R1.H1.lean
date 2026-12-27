import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s36844 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348770959367) (lf 720657309608706068) (lf 90117)) (node (lf 2617548835) (lf 123156845821996) (lf 2617548835) (lf 2617548835)) (node (lf 927851487757353094) (lf 105560230510656) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13651122103079349665842) (lf 1103500666968145956) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 13490004101) (lf 1035922481624170540) (lf 855777391849848858) (lf 13490004101)) (node (lf 1351106279510458380) (lf 123159932829786) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 647239) (lf 8412724223781565628506) (lf 647239) (lf 647239)) (node (lf 7986864191) (lf 1130514570298343492) (lf 7986864191) (lf 7986864191))) (node (node (lf 5570224147) (lf 116554004594699) (lf 7453376409769309945894) (lf 5570224147)) (node (lf 105015777091735) (lf 900825483422728244) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930389) (lf 1103472078054785036) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227943) (lf 6272640657369000624136) (lf 3227943) (lf 3227943))) (node (node (lf 50031738707987) (lf 954848888547082268) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581121) (lf 8412670160794827784246) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260036) (lf 137998776270870) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473749) (lf 882782497342177292) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597573) (lf 1008892087766876188) (lf 972858889278717972) (lf 1597573)) (node (lf 55528894275619) (lf 16643981364) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852101) (lf 1008916274136924232) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224480056518695862450) (lf 1130500274902138922) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 95118293082253) (lf 9328836660) (lf 7305649331493499338784) (lf 95118293082253)) (node (lf 8707655931444491223180) (lf 94563771777068) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933443) (lf 137997837049864) (lf 5704933443) (lf 5704933443)) (node (lf 3547567) (lf 134703731245130) (lf 3547567) (lf 3547567))) (node (node (lf 10537312403) (lf 126453166162006) (lf 909823888732012592) (lf 10537312403)) (node (lf 12953526455) (lf 981901273039798324) (lf 12953526455) (lf 12953526455)) (node (lf 1126020867820241098) (lf 1130522263121756172) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3260721) (lf 101164197412872) (lf 3260721) (lf 3260721))) (node (node (lf 121506840682637) (lf 7379535384781250838556) (lf 121506840682637) (lf 121506840682637)) (node (lf 869299194305118368) (lf 9150620988537844842550) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 135805726941383) (lf 134702925594650) (lf 135805726941383) (lf 135805726941383)) (node (lf 3514795) (lf 828752500785184780) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 13422362631) (lf 765694405394120726) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 125356808634426) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514207752328) (lf 1117002666804592712) (lf 110514207752328) (lf 110514207752328)) (node (lf 974903) (lf 1130507971886301232) (lf 974903) (lf 974903))) (node (node (lf 1187975) (lf 100064886964278) (lf 909815091028377632) (lf 1187975)) (node (lf 1369121227842879504) (lf 954857684774584364) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510330785989) (lf 1103472077786349576) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260687) (lf 7305541231908302716936) (lf 3260687) (lf 3260687))) (node (node (lf 100615985488019) (lf 123154631311456) (lf 108864000032838) (lf 100615985488019)) (node (lf 1126004373065261234) (lf 1035951066443415604) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 745559) (lf 1130500273425743892) (lf 745559) (lf 745559)) (node (lf 3440955) (lf 8781541966586139164680) (lf 3440955) (lf 3440955))) (node (node (lf 253979) (lf 8043735265026314502172) (lf 253979) (lf 253979)) (node (lf 15235342531) (lf 8043735281518988918842) (lf 15235342531) (lf 15235342531)) (node (lf 58830516477995) (lf 1103475377931894816) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506539) (lf 972878683977744396) (lf 3506539) (lf 3506539)))) (node (node (node (lf 7231862348606289805445) (lf 15435874315) (lf 82470352060438) (lf 7231862348606289805445)) (node (lf 90067113590792198824411146) (lf 125357748158536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436432453) (lf 1117009263874359380) (lf 5436432453) (lf 5436432453)) (node (lf 1121531563521802424) (lf 16443179112) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5435957257) (lf 102263910383674) (lf 8781532974780047196196) (lf 5435957257)) (node (lf 837769598262853778) (lf 9150593961442522431532) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5839052823) (lf 134699301863432) (lf 5839052823) (lf 5839052823)) (node (lf 3293467) (lf 675614716265152520) (lf 3293467) (lf 3293467))) (node (node (lf 14563844233) (lf 109961632350236) (lf 891820483728162884) (lf 14563844233)) (node (lf 4362592311) (lf 7379562420672666271798) (lf 4362592311) (lf 4362592311)) (node (lf 7181475939) (lf 1103473178237517846) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 7453151215494289850380) (lf 3293511) (lf 3293511))) (node (node (lf 106113677910173) (lf 8486511165991677591580) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026937276696404162) (lf 900825484362317888) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911055) (lf 137999447556128) (lf 16040911055) (lf 16040911055)) (node (lf 3539321) (lf 101165002080276) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286727) (lf 85765396856843) (lf 7010528441314304147476) (lf 286727)) (node (lf 6644129827) (lf 136350985551916) (lf 6644129827) (lf 6644129827)) (node (lf 1035941177349128326) (lf 8486511185782886891584) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007251) (lf 1130500274633703462) (lf 2007251) (lf 2007251))) (node (node (lf 106507) (lf 1116987274916986924) (lf 108863999754266) (lf 106507)) (node (lf 103915728511147) (lf 136354072559706) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714443) (lf 8486529214475047567450) (lf 16040714443) (lf 16040714443)) (node (lf 3162371) (lf 1130534361507938372) (lf 3162371) (lf 3162371))) (node (node (lf 12013707411) (lf 1008922874092453972) (lf 855785095679164458) (lf 12013707411)) (node (lf 105015642841255) (lf 1026926274868150324) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885013) (lf 1130500272888872972) (lf 16711885013) (lf 16711885013)) (node (lf 3195179) (lf 7453232278088559411208) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957989897410068490) (lf 1035913683047710748) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028256) (lf 981884780365398070) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099008066820014244) (lf 1130534358420930582) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3227993) (lf 76972793479180) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597575) (lf 1116978477548142603) (lf 765694402843852822) (lf 1597575)) (node (lf 10773348923200854310916) (lf 116560447045686) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166948361) (lf 8265123239698251857992) (lf 48933166948361) (lf 48933166948361)) (node (lf 958549) (lf 1103489672254357546) (lf 958549) (lf 958549))) (node (node (lf 774698310208405636) (lf 123154631229492) (lf 7305703374689027883040) (lf 774698310208405636)) (node (lf 3288719403) (lf 1116987273641361452) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 138001460928574) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 16442523728) (lf 3227913) (lf 3227913))) (node (node (lf 14295474325) (lf 136348770959446) (lf 909831590682116158) (lf 14295474325)) (node (lf 136352328261814) (lf 1117009263874179124) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305051) (lf 1130534357749841932) (lf 15101305051) (lf 15101305051)) (node (lf 3391797) (lf 7969849198544423469064) (lf 3391797) (lf 3391797))) (node (node (lf 990879889489035404) (lf 8043645193033766928412) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4765294659) (lf 864793388808405050) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846534) (lf 138001997414426) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3506533) (lf 6272640659568023879692) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630683653) (lf 14227767307) (lf 855785094336987158) (lf 4630683653)) (node (lf 127005875298467) (lf 116561118134336) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 116555346788436) (lf 1663051) (lf 1663051)) (node (lf 16712130791) (lf 138000521297968) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 100064887128118) (lf 972865487422292000) (lf 1695883)) (node (lf 12953460881) (lf 954857686116761644) (lf 12953460881) (lf 12953460881)) (node (lf 121510330671253) (lf 1130494775062216712) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195157) (lf 5903624711100845686792) (lf 3195157) (lf 3195157))) (node (node (lf 12416376981) (lf 125351439925259) (lf 111063023288394) (lf 12416376981)) (node (lf 12953559227) (lf 125351439925300) (lf 12953559227) (lf 12953559227)) (node (lf 6510288929) (lf 1103489670777962516) (lf 6510288929) (lf 6510288929)) (node (lf 3277119) (lf 972852293282758664) (lf 3277119) (lf 3277119))) (node (node (lf 10805829783) (lf 954848890023739420) (lf 10805829783) (lf 10805829783)) (node (lf 4899512387) (lf 102261695627322) (lf 4899512387) (lf 4899512387)) (node (lf 1630361895557480490) (lf 138001058627616) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3342703) (lf 891789699013197836) (lf 3342703) (lf 3342703)))) (node (node (node (lf 319495) (lf 16643981323) (lf 855771894291628058) (lf 319495)) (node (lf 102815948431523) (lf 119860995244116) (lf 102815948431523) (lf 102815948431523)) (node (lf 182524299526212) (lf 119853881704534) (lf 182524299526212) (lf 182524299526212)) (node (lf 3113076) (lf 1130511271360757822) (lf 3113076) (lf 3113076))) (node (node (lf 9731940489) (lf 105558888153099) (lf 7010528451209908797478) (lf 9731940489)) (node (lf 1387172460461588500) (lf 1035922479409578028) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 48934106603593) (lf 134699302060040) (lf 48934106603593) (lf 48934106603593)) (node (lf 3490077) (lf 101164196773896) (lf 3490077) (lf 3490077))) (node (node (lf 14564139169) (lf 123155772080156) (lf 107759119499332) (lf 14564139169)) (node (lf 4228341815) (lf 8486367065097252634678) (lf 4228341815) (lf 4228341815)) (node (lf 15369789603) (lf 1130500273559961622) (lf 15369789603) (lf 15369789603)) (node (lf 3440973) (lf 8781316788803793485836) (lf 3440973) (lf 3440973))) (node (node (lf 123708011454623) (lf 1026906484061798428) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026937276495052932) (lf 8486403099391829803072) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15973843120) (lf 1130500274499485732) (lf 15973843120) (lf 15973843120)) (node (lf 3391869) (lf 909808493555564564) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286739) (lf 837755301926486044) (lf 7453367392674450538516) (lf 286739)) (node (lf 15235063971) (lf 13422362676) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 1116998268758081600) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023635) (lf 1130511269750145062) (lf 2023635) (lf 2023635))) (node (node (lf 1155211) (lf 102263909990452) (lf 909831583300042778) (lf 1155211)) (node (lf 103915728511141) (lf 136354475212896) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412361) (lf 9150621008329054142554) (lf 53331750412361) (lf 53331750412361)) (node (lf 3227907) (lf 1103500669249847366) (lf 3227907) (lf 3227907))) (node (node (lf 945853788350218387) (lf 1117009263874179083) (lf 891806190077001770) (lf 945853788350218387)) (node (lf 135802505322647) (lf 109956934729780) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885001) (lf 1103489670241091596) (lf 16711885001) (lf 16711885001)) (node (lf 3326251) (lf 7010555456314998652936) (lf 3326251) (lf 3326251))) (node (node (lf 15944730714125) (lf 7084369465202851627036) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421881) (lf 100062672371766) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731273252903) (lf 137999715434522) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473755) (lf 6272613637970259607564) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335443) (lf 425991) (lf 82470351618070) (lf 1335443)) (node (lf 125355869642914) (lf 125356540198966) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729796874249) (lf 8412724213885960978504) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007253) (lf 1130514568553513002) (lf 2007253) (lf 2007253))) (node (node (lf 647185) (lf 9329000500) (lf 882806692772347936) (lf 647185)) (node (lf 3154468903) (lf 8264961094718503436332) (lf 3154468903) (lf 3154468903)) (node (lf 981901281160872082) (lf 1130480481410842632) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178765) (lf 138003205652568) (lf 3178765) (lf 3178765))) (node (node (lf 10256632915856606773254) (lf 1035947770123173978) (lf 891820490707484740) (lf 10256632915856606773254)) (node (lf 32439015923739) (lf 7114244148) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304989) (lf 1103469879568367636) (lf 15101304989) (lf 15101304989)) (node (lf 3522869) (lf 7453367386077380771848) (lf 3522869) (lf 3522869))) (node (node (lf 8117414157133615890572) (lf 7822320292945868685340) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5570650179) (lf 864793390150582330) (lf 5570650179) (lf 5570650179)) (node (lf 1108016365720617126) (lf 134704670638106) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539303) (lf 7010528436916257636364) (lf 3539303) (lf 3539303)))) (node (node (node (lf 11074084997) (lf 1138774) (lf 7305766419586253045782) (lf 11074084997)) (node (lf 126456052375686) (lf 125357211287616) (lf 126456052375686) (lf 126456052375686)) (node (lf 7181393995) (lf 9150566961834990714964) (lf 7181393995) (lf 7181393995)) (node (lf 2039929) (lf 134703329247300) (lf 2039929) (lf 2039929))) (node (node (lf 927828394321723526) (lf 954865384912748602) (lf 7231889378995314442276) (lf 927828394321723526)) (node (lf 3959857203) (lf 94565114232876) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 138001058430984) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227927) (lf 666607517010395144) (lf 3227927) (lf 3227927))) (node (node (lf 14563942551) (lf 1117019160754192486) (lf 130854232637544) (lf 14563942551)) (node (lf 12953559197) (lf 136347495776308) (lf 12953559197) (lf 12953559197)) (node (lf 123709890961569) (lf 1103500665894404116) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440961) (lf 6051198665889813790732) (lf 3440961) (lf 3440961))) (node (node (lf 1318945) (lf 1026906483659030556) (lf 1318945) (lf 1318945)) (node (lf 6778691653) (lf 981886980462428218) (lf 6778691653) (lf 6778691653)) (node (lf 15906676909) (lf 1103490771094913056) (lf 15906676909) (lf 15906676909)) (node (lf 3424627) (lf 76972793921548) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1368199) (lf 837764098019508268) (lf 87966299193370) (lf 1368199)) (node (lf 837764100167843978) (lf 14227947604) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1695823) (lf 123152416637014) (lf 1695823) (lf 1695823)) (node (lf 2007277) (lf 138001460625470) (lf 2007277) (lf 2007277))) (node (node (lf 11879456905) (lf 1026926274868150283) (lf 891813892429758502) (lf 11879456905)) (node (lf 65424633159703) (lf 981884780365135924) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882121) (lf 1103463281961631756) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244321) (lf 74772159610888) (lf 3244321) (lf 3244321))) (node (node (lf 972878685320429716) (lf 136349911810076) (lf 8781560015069509140550) (lf 972878685320429716)) (node (lf 106115691405495) (lf 900819986804178998) (lf 106115691405495) (lf 106115691405495)) (node (lf 57731139264549) (lf 1130507970141470742) (lf 57731139264549) (lf 57731139264549)) (node (lf 3211601) (lf 675616915288408076) (lf 3211601) (lf 3211601))) (node (node (lf 106113677893777) (lf 1116978477548781596) (lf 106113677893777) (lf 106113677893777)) (node (lf 98530627489893313900199942) (lf 8265096213702441074752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 958563) (lf 1130507971080994852) (lf 958563) (lf 958563)) (node (lf 3506557) (lf 6051252713483388846100) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1106053) (lf 85771235803164) (lf 7969885233938512265236) (lf 1106053)) (node (lf 12013887651) (lf 15033172020) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 8486457146985404858440) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056371) (lf 1103500667102363686) (lf 2056371) (lf 2056371))) (node (node (lf 24740957921293) (lf 109960491499572) (lf 118753162035226) (lf 24740957921293)) (node (lf 130304007577741) (lf 136354877866086) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396644407632502259728) (lf 9150612004428334268512) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3293443) (lf 134703731048522) (lf 3293443) (lf 3293443))) (node (node (lf 29139004465157) (lf 123154362794070) (lf 882806693846089776) (lf 29139004465157)) (node (lf 9076653869361651925142) (lf 1035937872303685684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107521051) (lf 1130514566540247052) (lf 6107521051) (lf 6107521051)) (node (lf 3522861) (lf 891813890416492552) (lf 3522861) (lf 3522861))) (node (node (lf 1279038238836817932) (lf 8486322014807327686684) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557171377) (lf 9150566945342316298294) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214755541699262988326) (lf 138000118136858) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3277151) (lf 7453205258689818394636) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1089541) (lf 12214951990) (lf 720658410730946582) (lf 1089541)) (node (lf 125355869642884) (lf 109963645616186) (lf 125355869642884) (lf 125355869642884)) (node (lf 119310502125705) (lf 8486529204579442917448) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121147479) (lf 134701583761450) (lf 8121147479) (lf 8121147479))) (node (node (lf 647199) (lf 837769595577647158) (lf 7969849211738563002400) (lf 647199)) (node (lf 7449468967) (lf 8043681230626878980140) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486623764) (lf 134699301421064) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3293453) (lf 5534653800828964536328) (lf 3293453) (lf 3293453))) (node (node (lf 84023517546408279781031942) (lf 1117012562409111563) (lf 107764488405060) (lf 84023517546408279781031942)) (node (lf 1414162721943142426) (lf 1035947767908483124) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 794715) (lf 1103473178103300116) (lf 794715) (lf 794715)) (node (lf 3473719) (lf 7453376393276635529224) (lf 3473719) (lf 3473719))) (node (node (lf 4228128799) (lf 8412616103305648078876) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 8043681238323460374586) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755017) (lf 1103472079396962336) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359083) (lf 855785093665898508) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221601413) (lf 15033524320) (lf 891795196571336726) (lf 13221601413)) (node (lf 58826892337187) (lf 116561655005256) (lf 58826892337187) (lf 58826892337187)) (node (lf 113263322349706) (lf 8486529211176512684116) (lf 113263322349706) (lf 113263322349706)) (node (lf 1693419988130267224) (lf 138002266783818) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3288473613) (lf 981886982677020730) (lf 855785095276511268) (lf 3288473613)) (node (lf 12282388643) (lf 981879283881033772) (lf 12282388643) (lf 12282388643)) (node (lf 5973401623) (lf 891787500862357512) (lf 5973401623) (lf 5973401623)) (node (lf 3162395) (lf 828744803935240200) (lf 3162395) (lf 3162395))) (node (node (lf 10805747849) (lf 10469408796) (lf 891817186803892286) (lf 10805747849)) (node (lf 35738356244535) (lf 8264979114614571089974) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101264032) (lf 137998775828502) (lf 15101264032) (lf 15101264032)) (node (lf 3162439) (lf 828743704692031500) (lf 3162439) (lf 3162439))) (node (node (lf 10625612834976808796176) (lf 8412697168098940895260) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377215173) (lf 1035930175990972474) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449960495) (lf 134700912476192) (lf 7449960495) (lf 7449960495)) (node (lf 3408249) (lf 675621314945531924) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740205138888510980100) (lf 1008900880973791243) (lf 101166210138138) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 15301640278) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1117018059967332438) (lf 7449747535) (lf 7449747535)) (node (lf 1941693) (lf 1130534361105285182) (lf 1941693) (lf 1941693))) (node (node (lf 1543675923) (lf 1008916277022687304) (lf 101166210678822) (lf 1543675923)) (node (lf 105015777091763) (lf 102260353220660) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769417) (lf 134699569856524) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195173) (lf 720650714149552136) (lf 3195173) (lf 3195173))) (node (node (lf 32437539397651) (lf 8412490002516081475612) (lf 111057654382666) (lf 32437539397651)) (node (lf 105565935583414) (lf 900819988146356278) (lf 105565935583414) (lf 105565935583414)) (node (lf 13134604253569890156580) (lf 1130512368188047382) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342673) (lf 765688905285713932) (lf 3342673) (lf 3342673))) (node (node (lf 15100813457) (lf 109962706092076) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821735768159698950) (lf 9150539929242110165056) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974899) (lf 1130512369127571492) (lf 974899) (lf 974899)) (node (lf 3408255) (lf 7010483405318030360596) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 10469212171) (lf 720657311219318804) (lf 155653)) (node (lf 2885984291) (lf 125355869110316) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 981890278997311552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023669) (lf 134701181108260) (lf 2023669) (lf 2023669))) (node (node (lf 13490069641) (lf 94565113888779) (lf 909820588183601178) (lf 13490069641)) (node (lf 1351104630041640972) (lf 125358956118106) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 8486511200076538052698) (lf 7449731143) (lf 7449731143)) (node (lf 974911) (lf 134703328395332) (lf 974911) (lf 974911))) (node (node (lf 3422773267) (lf 116557561380948) (lf 909818391173873702) (lf 3422773267)) (node (lf 101717107859607) (lf 105558888153140) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 1130494775330652172) (lf 15101272277) (lf 15101272277)) (node (lf 3260711) (lf 828753600028393480) (lf 3260711) (lf 3260711))) (node (node (lf 85231410240267290920763402) (lf 85767678754844) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 8486457137089800208438) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820260004) (lf 1103500666028621846) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490133) (lf 891789696731136012) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1138823) (lf 1026906483658555403) (lf 81370840432660) (lf 1138823)) (node (lf 55528894341157) (lf 102266795671606) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874309) (lf 1026930672914841672) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007157) (lf 134702523826218) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049477) (lf 119852807651339) (lf 828753601639006240) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 981879282806980652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933395) (lf 137998776573974) (lf 5704933395) (lf 5704933395)) (node (lf 3383707) (lf 138002266128458) (lf 3383707) (lf 3383707))) (node (node (lf 14295408787) (lf 7114244107) (lf 972874282441506864) (lf 14295408787)) (node (lf 136902151184567) (lf 1026937269984591924) (lf 136902151184567) (lf 136902151184567)) (node (lf 137453719216338) (lf 134699570495500) (lf 137453719216338) (lf 137453719216338)) (node (lf 3309873) (lf 7305766411889671651336) (lf 3309873) (lf 3309873))) (node (node (lf 103914386137229) (lf 8043618171436002656284) (lf 103914386137229) (lf 103914386137229)) (node (lf 869299194305052832) (lf 1116992771199942710) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 135805726941351) (lf 138001460477978) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391845) (lf 7010501415318493364236) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409392645) (lf 13422878792) (lf 765694407004733462) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 126456320278586) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 972888033719779464) (lf 981901273039814740) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986798679) (lf 1130512369932877872) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 981884783653765174) (lf 909815092638990368) (lf 1302673)) (node (lf 1369129474381430800) (lf 8265096202707324796972) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 117112149942421) (lf 1130493675550572552) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293455) (lf 630578721601978376) (lf 3293455) (lf 3293455))) (node (node (lf 819742003734659206) (lf 1117015860944044043) (lf 1071965575314260038) (lf 819742003734659206)) (node (lf 1126004373065261226) (lf 123152416636980) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 12913153246644708950046) (lf 134702523645972) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3473723) (lf 909801898499457032) (lf 3473723) (lf 3473723))) (node (node (lf 4228112407) (lf 8265096193911231774748) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 9150539925943575281722) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098570) (lf 1130496975696117792) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3539307) (lf 101164465848332) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1105927) (lf 15436177510) (lf 738678302235164698) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 126457259802696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436432397) (lf 1008926169741606998) (lf 5436432397) (lf 5436432397)) (node (lf 136905573990584) (lf 16845832296) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 3288604689) (lf 1116994970222805003) (lf 891802893152731172) (lf 3288604689)) (node (lf 1387172460461703204) (lf 8486529189186280128556) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 7986667543) (lf 137997836746760) (lf 7986667543) (lf 7986667543)) (node (lf 3326235) (lf 675614717875765256) (lf 3326235) (lf 3326235))) (node (node (lf 14564139157) (lf 116558702215196) (lf 7969885260326791331908) (lf 14564139157)) (node (lf 4362592287) (lf 864791189785149494) (lf 4362592287) (lf 4362592287)) (node (lf 7181492323) (lf 1130494776001740822) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 666609716033650700) (lf 3342663) (lf 3342663))) (node (node (lf 123705863954589) (lf 1008892085552283676) (lf 123705863954589) (lf 123705863954589)) (node (lf 954873085387358340) (lf 8043681241621995257920) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040902862) (lf 1130534359092019232) (lf 16040902862) (lf 16040902862)) (node (lf 3187075) (lf 855765297221812244) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 85771235524636) (lf 7969759133148945661972) (lf 155659)) (node (lf 11208532131) (lf 12214255668) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 1008911876761583680) (lf 1646665) (lf 1646665)) (node (lf 2007219) (lf 134702523793446) (lf 2007219) (lf 2007219))) (node (node (lf 221195) (lf 100059182432267) (lf 111063023042586) (lf 221195)) (node (lf 97318390292621) (lf 125359358771296) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 1026940568922259546) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 1130514570432561222) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 1026937269984591883) (lf 909828291207708714) (lf 14161191059)) (node (lf 105015642841239) (lf 1035933474257109044) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930377) (lf 134702523580428) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244331) (lf 8781397851398063046664) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 85769020932124) (lf 1286173) (lf 1286173)) (node (lf 1441187619047604256) (lf 1008906378532274230) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892455) (lf 134700912082970) (lf 1892455) (lf 1892455)) (node (lf 3277145) (lf 1071933684510310412) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1204363) (lf 1116978478823964700) (lf 101165136298006) (lf 1204363)) (node (lf 125905692565667) (lf 12214517814) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259970569) (lf 8412697192288196706376) (lf 57729259970569) (lf 57729259970569)) (node (lf 958517) (lf 1130511270018580522) (lf 958517) (lf 958517))) (node (node (lf 774704907479523466) (lf 125351036878859) (lf 792721500716531744) (lf 774704907479523466)) (node (lf 3288719399) (lf 7379517379178834346028) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 138001997799494) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 16845176912) (lf 3260681) (lf 3260681))) (node (node (lf 14295408773) (lf 1008926169741606923) (lf 104465953325118) (lf 14295408773)) (node (lf 1531963) (lf 119852807929908) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 1103464382010146836) (lf 14832853205) (lf 14832853205)) (node (lf 3424565) (lf 855758702970912776) (lf 3424565) (lf 3424565))) (node (node (lf 990895282853224596) (lf 8412580074508629049372) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 5033730115) (lf 8043645209526441345082) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846502) (lf 138002265882650) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539301) (lf 828753600296828940) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630814725) (lf 14228217940) (lf 882806692101259286) (lf 4630814725)) (node (lf 100066766635142) (lf 12885606464) (lf 100066766635142) (lf 100066766635142)) (node (lf 7181295691) (lf 1117009263874195540) (lf 7181295691) (lf 7181295691)) (node (lf 16712130743) (lf 1130534360165761072) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302663) (lf 1116992772475125814) (lf 828753601907441700) (lf 1302663)) (node (lf 105564995944592) (lf 9150539918246993887276) (lf 105564995944592) (lf 105564995944592)) (node (lf 9003002018649834406084) (lf 1103475376321282056) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227925) (lf 828743704423596040) (lf 3227925) (lf 3227925))) (node (node (lf 14563860629) (lf 1117018059967332363) (lf 118759604551760) (lf 14563860629)) (node (lf 12685107373) (lf 1117018059967332404) (lf 12685107373) (lf 12685107373)) (node (lf 6510223393) (lf 1103492969312894996) (lf 6510223393) (lf 6510223393)) (node (lf 3350935) (lf 5534689831825006821388) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 9150539909450900865052) (lf 12819112095) (lf 12819112095)) (node (lf 5704851525) (lf 1116994970223034426) (lf 5704851525) (lf 5704851525)) (node (lf 13355938164155175485482) (lf 1103486373048336416) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3482023) (lf 909804095912099852) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 16644137080) (lf 882793492458504218) (lf 581639)) (node (lf 837764100167843978) (lf 123159530176596) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 182524299526156) (lf 1117012562409111638) (lf 182524299526156) (lf 182524299526156)) (node (lf 2056429) (lf 1130512370872401982) (lf 2056429) (lf 2056429))) (node (node (lf 10805715085) (lf 981890277923356683) (lf 828759099599880230) (lf 10805715085)) (node (lf 1499191) (lf 1116987273641803820) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 137997836943368) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522845) (lf 855758700152045576) (lf 3522845) (lf 3522845))) (node (node (lf 14564139145) (lf 125354795368476) (lf 1071964470836330564) (lf 14564139145)) (node (lf 4228341807) (lf 864791191127326774) (lf 4228341807) (lf 4228341807)) (node (lf 15504007363) (lf 134702523662358) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 675616911664529420) (lf 3457357) (lf 3457357))) (node (node (lf 10805813393) (lf 9150611967044938924060) (lf 10805813393) (lf 10805813393)) (node (lf 1026937276696404100) (lf 9150485886046581620800) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15973843120) (lf 134702523777060) (lf 15973843120) (lf 15973843120)) (node (lf 3416479) (lf 81369229377556) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 864776894657298443) (lf 882786896194338836) (lf 548883)) (node (lf 11476983971) (lf 14227767348) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 954873077937373256) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023603) (lf 1130512369261789222) (lf 2023603) (lf 2023603))) (node (node (lf 1400971) (lf 105557411659787) (lf 104458973855770) (lf 1400971)) (node (lf 97318390243469) (lf 126459138850916) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223433) (lf 1117012562409242714) (lf 6510223433) (lf 6510223433)) (node (lf 3252619) (lf 134703462809670) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 1117009265149542484) (lf 972870983906623530) (lf 1220629)) (node (lf 135801968320663) (lf 981894675969933364) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117015867454554312) (lf 1103490769752735756) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3375405) (lf 7305703361494888349704) (lf 3375405) (lf 3375405))) (node (node (lf 18143888187405) (lf 7379517370382741323804) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 1116992771199778870) (lf 106115691389105) (lf 106115691389105)) (node (lf 56631493189671) (lf 134701314785306) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490139) (lf 7010483400919983849484) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597587) (lf 425995) (lf 7010483406417541988374) (lf 1597587)) (node (lf 1026915284114751620) (lf 126456051843126) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745161) (lf 8486511190180933402696) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023543) (lf 138000118448170) (lf 2023543) (lf 2023543))) (node (node (lf 385035) (lf 136347495333899) (lf 891813892027105312) (lf 385035)) (node (lf 4228243499) (lf 9150404810258172526636) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 1103463281693196296) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 1130534362850115672) (lf 3195149) (lf 3195149))) (node (node (lf 10256777031044682629126) (lf 1035947770391609434) (lf 909834889216999492) (lf 10256777031044682629126)) (node (lf 1414164371814629418) (lf 136347495612468) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832803997) (lf 1130491477332590612) (lf 14832803997) (lf 14832803997)) (node (lf 3359031) (lf 882780299124572168) (lf 3359031) (lf 3359031))) (node (node (lf 1302559) (lf 900805693153017884) (lf 1302559) (lf 1302559)) (node (lf 6644392003) (lf 9150449853951027707962) (lf 6644392003) (lf 6644392003)) (node (lf 9076870067985174806694) (lf 138003205521434) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211625) (lf 7453250294686092181516) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13221568645) (lf 14630871130) (lf 855766397941694486) (lf 13221568645)) (node (lf 1035927981061849222) (lf 126456722931776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979607107) (lf 8412724220483030745172) (lf 58829979607107) (lf 58829979607107)) (node (lf 13872496543863466164312) (lf 134703463465030) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1187857) (lf 102260353220619) (lf 7453250307880231714852) (lf 1187857)) (node (lf 3557187603) (lf 1116987273641639980) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834291348) (lf 1103486371437723656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3277079) (lf 7969660047360073564168) (lf 3277079) (lf 3277079))) (node (node (lf 12416376969) (lf 136347495776267) (lf 7453367415764194721854) (lf 12416376969)) (node (lf 12684992669) (lf 7379535399074901999670) (lf 12684992669) (lf 12684992669)) (node (lf 15101296856) (lf 134700107366420) (lf 15101296856) (lf 15101296856)) (node (lf 3506497) (lf 6124985642184786214924) (lf 3506497) (lf 3506497))) (node (node (lf 35736342749213) (lf 85769021210652) (lf 35736342749213) (lf 35736342749213)) (node (lf 117111478853827) (lf 8412724206189379584058) (lf 117111478853827) (lf 117111478853827)) (node (lf 1957999) (lf 1130512368859136032) (lf 1957999) (lf 1957999)) (node (lf 3506547) (lf 972854492306014220) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1630343) (lf 954857688331354156) (lf 765702099425329178) (lf 1630343)) (node (lf 102266058326154) (lf 136353669906516) (lf 102266058326154) (lf 102266058326154)) (node (lf 5436465227) (lf 1117015860944044118) (lf 5436465227) (lf 5436465227)) (node (lf 2007261) (lf 1103500668712976446) (lf 2007261) (lf 2007261))) (node (node (lf 11879587985) (lf 1116998268757737483) (lf 909828290939273254) (lf 11879587985)) (node (lf 11437512784544503578662) (lf 1008906378532012084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287332425) (lf 1130484879725854732) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277089) (lf 828750301493461000) (lf 3277089) (lf 3277089))) (node (node (lf 972878684649324680) (lf 774704901304713244) (lf 972886377069412422) (lf 972878684649324680)) (node (lf 106115691372703) (lf 8043681236124437119030) (lf 106115691372703) (lf 106115691372703)) (node (lf 57731139018789) (lf 1103489670912180246) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 675616916899020812) (lf 3244369) (lf 3244369))) (node (node (lf 123705863938193) (lf 11543150636) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217785703672605851654) (lf 8412670166292385923136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958547) (lf 1103489671851704356) (lf 958547) (lf 958547)) (node (lf 3539325) (lf 6125039689778361270292) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1138821) (lf 981870486713761803) (lf 891794097059708948) (lf 1138821)) (node (lf 15235113123) (lf 15301640244) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 954873079279550536) (lf 57730333745223) (lf 57730333745223)) (node (lf 1859795) (lf 1130522264866586662) (lf 1859795) (lf 1859795))) (node (node (lf 1946263557) (lf 116553870114827) (lf 6979977242) (lf 1946263557)) (node (lf 130303739076749) (lf 16643981418) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 9150621011627589025888) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 138002265931850) (lf 3318163) (lf 3318163))) (node (node (lf 46731190509573) (lf 123151745466379) (lf 855780693203468336) (lf 46731190509573)) (node (lf 9076626847213796245654) (lf 109958276907060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 134699570298892) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178801) (lf 909828288926007304) (lf 3178801) (lf 3178801))) (node (node (lf 1279039888305586188) (lf 819740901202378780) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115557105825) (lf 8486511180285328752694) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143526599) (lf 138000520839194) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 720652911562194956) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 12483387450) (lf 828753600967917590) (lf 872488965)) (node (lf 1368103) (lf 12482953274) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 1026930673317609544) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121147447) (lf 138000118644778) (lf 8121147447) (lf 8121147447))) (node (node (lf 647215) (lf 900819985864507399) (lf 7305793446681575456800) (lf 647215)) (node (lf 7449600047) (lf 8265042159511796252716) (lf 7449600047) (lf 7449600047)) (node (lf 12544308434414017740820) (lf 137997836304392) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3162383) (lf 630578716367486984) (lf 3162383) (lf 3162383))) (node (node (lf 10671546515) (lf 1117012563684425818) (lf 909835988728627270) (lf 10671546515)) (node (lf 105016045559979) (lf 119853881704500) (lf 105016045559979) (lf 105016045559979)) (node (lf 794711) (lf 1130494775867523092) (lf 794711) (lf 794711)) (node (lf 3522871) (lf 891787498379329544) (lf 3522871) (lf 3522871))) (node (node (lf 270367) (lf 8486403079600620503068) (lf 270367) (lf 270367)) (node (lf 15235326147) (lf 8265042167208377647162) (lf 15235326147) (lf 15235326147)) (node (lf 66527500738633) (lf 1130493677161185312) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391851) (lf 882806691430170636) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074183301) (lf 15301640203) (lf 909809593470238742) (lf 11074183301)) (node (lf 58827831877675) (lf 13422477384) (lf 58827831877675) (lf 58827831877675)) (node (lf 119860593516682) (lf 1026937270387376212) (lf 119860593516682) (lf 119860593516682)) (node (lf 136905708437720) (lf 16443179088) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5435957261) (lf 1008908580441292858) (lf 882806693040783396) (lf 5435957261)) (node (lf 12282388627) (lf 9150566939844758159404) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 1103490769484300296) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195163) (lf 7010438362724686807048) (lf 3195163) (lf 3195163))) (node (node (lf 12416458901) (lf 100066027552796) (lf 972881979022901310) (lf 12416458901)) (node (lf 35738356244527) (lf 8486340043499488362550) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709823844512) (lf 1103469879702585366) (lf 123709823844512) (lf 123709823844512)) (node (lf 3211591) (lf 7010429357724455305228) (lf 3211591) (lf 3211591))) (node (node (lf 10625756950164884652048) (lf 8486484144393913319452) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111478853765) (lf 9150620990736868098106) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927759) (lf 137999447359520) (lf 7449927759) (lf 7449927759)) (node (lf 3424633) (lf 738671705165348884) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740205138888510980100) (lf 1008900883859898412) (lf 855775192826560538) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 15435874390) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 126450951569494) (lf 5302214727) (lf 5302214727)) (node (lf 1810621) (lf 1103490773510832196) (lf 1810621) (lf 1810621))) (node (node (lf 1812111379) (lf 109958276907019) (lf 1071957877524906022) (lf 1812111379)) (node (lf 101717107957927) (lf 981886979388424244) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691792317210438565960) (lf 137998104739852) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3227941) (lf 6125057697579801018376) (lf 3227941) (lf 3227941))) (node (node (lf 50029725442067) (lf 8486276978811053899804) (lf 972888577166475338) (lf 50029725442067)) (node (lf 105565935583390) (lf 9150485880549023481910) (lf 105565935583390) (lf 105565935583390)) (node (lf 13134604255219358924836) (lf 1103492969447112726) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3375445) (lf 792710503452590092) (lf 3375445) (lf 3375445))) (node (node (lf 15101075617) (lf 116559775957036) (lf 15101075617) (lf 15101075617)) (node (lf 127007083520195) (lf 981890277923536960) (lf 127007083520195) (lf 127007083520195)) (node (lf 811091) (lf 1103492970386636836) (lf 811091) (lf 811091)) (node (lf 3441023) (lf 7231844334202947633172) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286725) (lf 10470121500) (lf 8781370836397368541204) (lf 286725)) (node (lf 2886000675) (lf 126455380754476) (lf 2886000675) (lf 2886000675)) (node (lf 1035937878814244998) (lf 9150566950839874437184) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056437) (lf 1130534359360454692) (lf 2056437) (lf 2056437))) (node (node (lf 900799099506311300) (lf 94567328989228) (lf 93463857414170) (lf 900799099506311300)) (node (lf 1351106279510409228) (lf 126458467762266) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 909391) (lf 1008926170412744794) (lf 909391) (lf 909391)) (node (lf 909375) (lf 1103500669115629636) (lf 909375) (lf 909375))) (node (node (lf 5570256915) (lf 981901273039798283) (lf 8781559997477323096102) (lf 5570256915)) (node (lf 135802102669479) (lf 981890277923356724) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762026697) (lf 1103475376589717516) (lf 136903762026697) (lf 136903762026697)) (node (lf 3309863) (lf 7010510420318724866056) (lf 3309863) (lf 3309863))) (node (node (lf 85232590831888008332066826) (lf 981870486713958428) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187619047604256) (lf 954863183674900534) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1099004218327990436) (lf 134700241584150) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539285) (lf 909804095509053452) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1204359) (lf 85769020735499) (lf 972858890352525332) (lf 1204359)) (node (lf 55528894275589) (lf 105565330604086) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120437257) (lf 109958277021768) (lf 44535120437257) (lf 44535120437257)) (node (lf 991349) (lf 138001058709546) (lf 991349) (lf 991349))) (node (node (lf 6346382602072256233604) (lf 119856096297012) (lf 7305658338692754096160) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 1008900880973856812) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107619411) (lf 16845283354) (lf 6107619411) (lf 6107619411)) (node (lf 3178761) (lf 1130534361910591562) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670547) (lf 9329000534) (lf 882809992917844030) (lf 117108525670547)) (node (lf 16711622839) (lf 1035944469373550644) (lf 16711622839) (lf 16711622839)) (node (lf 137453719216330) (lf 137998105378828) (lf 137453719216330) (lf 137453719216330)) (node (lf 3326257) (lf 7453340364479616499720) (lf 3326257) (lf 3326257))) (node (node (lf 121506572181645) (lf 9150422815860589019164) (lf 121506572181645) (lf 121506572181645)) (node (lf 869298094524989600) (lf 7379562422871689527354) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 131407143297191) (lf 134703328296986) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424613) (lf 7453223273088327909388) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483134469) (lf 13422362635) (lf 792716003158392854) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 136351925076026) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 118760746303624) (lf 1008922871206690900) (lf 118760746303624) (lf 118760746303624)) (node (lf 7986798647) (lf 1130514568956166192) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 1008906381418037302) (lf 972865486348484640) (lf 1695889)) (node (lf 12953460909) (lf 8412670155297269645356) (lf 12953460909) (lf 12953460909)) (node (lf 121510599237829) (lf 747672312786239496) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326223) (lf 5534689829625983565832) (lf 3326223) (lf 3326223))) (node (node (lf 10805764245) (lf 1117015862219309152) (lf 111063023091786) (lf 10805764245)) (node (lf 1126003273486450858) (lf 1117015860944044084) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1843297) (lf 1103486372243030036) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 972852292208951304) (lf 3506491) (lf 3506491))) (node (node (lf 253975) (lf 8412670146501176623132) (lf 253975) (lf 253975)) (node (lf 15235375299) (lf 981886979388653626) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098538) (lf 1130500274231050272) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3285391) (lf 855760901994168332) (lf 3285391) (lf 3285391)))) (node (node (node (lf 73735) (lf 868363) (lf 747685501624123418) (lf 73735)) (node (lf 90068884532267570048622602) (lf 136352864600136) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5033730061) (lf 1026940568519524438) (lf 5033730061) (lf 5033730061)) (node (lf 2056411) (lf 134706147819630) (lf 2056411) (lf 2056411))) (node (node (lf 5436088337) (lf 1116994971498381370) (lf 972867686445547556) (lf 5436088337)) (node (lf 1387172460461703188) (lf 1026915280154820652) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1777753) (lf 1103500665089097736) (lf 1777753) (lf 1777753)) (node (lf 3440925) (lf 720650709317664776) (lf 3440925) (lf 3440925))) (node (node (lf 12416458889) (lf 10469687324) (lf 891820485338775620) (lf 12416458889)) (node (lf 34638576148527) (lf 8043645207327418089526) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504023779) (lf 1103475377260806166) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 7969660049559096819724) (lf 3195211) (lf 3195211))) (node (node (lf 12953329823) (lf 9150593952646429409308) (lf 12953329823) (lf 12953329823)) (node (lf 1026930679425286276) (lf 8265042170506912530496) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040960177) (lf 1130494776941264932) (lf 16040960177) (lf 16040960177)) (node (lf 3219847) (lf 882786895388688404) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286731) (lf 819740903416971292) (lf 855785094202769428) (lf 286731)) (node (lf 11476967587) (lf 12482723892) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 9150593972437638709312) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056439) (lf 138001058676774) (lf 2056439) (lf 2056439))) (node (node (lf 352267) (lf 100064886702132) (lf 12348686362) (lf 352267)) (node (lf 103915460059301) (lf 126458870415456) (lf 103915460059301) (lf 103915460059301)) (node (lf 130855776895174) (lf 9150612001129799385178) (lf 130855776895174) (lf 130855776895174)) (node (lf 3195139) (lf 134703462613062) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 116555346771979) (lf 101166479114282) (lf 12013723795)) (node (lf 100617327796375) (lf 1116998268757737524) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272265) (lf 138001058463756) (lf 15101272265) (lf 15101272265)) (node (lf 3260715) (lf 7010528434717234380808) (lf 3260715) (lf 3260715))) (node (node (lf 18143888236565) (lf 1116978477548339228) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441187619047604256) (lf 1026920777310191670) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029942616135) (lf 137999446966298) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359067) (lf 6051252709085342334988) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335435) (lf 11543085067) (lf 855766396733440022) (lf 1335435)) (node (lf 125905692565637) (lf 119858981978166) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 981894677043822664) (lf 57730333810761) (lf 57730333810761)) (node (lf 2040053) (lf 1103490771766001706) (lf 2040053) (lf 2040053))) (node (node (lf 774704907278172292) (lf 126453166161972) (lf 792721502327144480) (lf 774704907278172292)) (node (lf 4228259887) (lf 7822239236948668891180) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 16845283408) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 138004682096720) (lf 3293449) (lf 3293449))) (node (node (lf 954848892909928580) (lf 1008926172627337306) (lf 104465953521726) (lf 954848892909928580)) (node (lf 34638576115755) (lf 123151745466420) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832853149) (lf 134700106727444) (lf 14832853149) (lf 14832853149)) (node (lf 3473717) (lf 8781505937789120135176) (lf 3473717) (lf 3473717))) (node (node (lf 990895282853224588) (lf 8486367050803601473564) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 5570601027) (lf 8265006138411358617658) (lf 5570601027) (lf 5570601027)) (node (lf 1071983720075411622) (lf 16442327066) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3408231) (lf 7010510422517748121612) (lf 3408231) (lf 3408231)))) (node (node (node (lf 9463472261) (lf 704519) (lf 101165136740374) (lf 9463472261)) (node (lf 126455045701766) (lf 119859653066816) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107521091) (lf 8265123246295321624660) (lf 6107521091) (lf 6107521091)) (node (lf 16577781943) (lf 134702926594110) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695879) (lf 864793387331960843) (lf 7010510435711887654948) (lf 1695879)) (node (lf 1466419) (lf 981879282807259180) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 1130496974085505032) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162391) (lf 7231790284410349322248) (lf 3162391) (lf 3162391))) (node (node (lf 10805764233) (lf 1117018061242564708) (lf 12348883024) (lf 10805764233)) (node (lf 12685107357) (lf 126450951569460) (lf 12685107357) (lf 12685107357)) (node (lf 53332287299617) (lf 1130514567077117972) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375425) (lf 666609712409772044) (lf 3375425) (lf 3375425))) (node (node (lf 12819095703) (lf 981870486714236956) (lf 12819095703) (lf 12819095703)) (node (lf 6778593349) (lf 8265123232001670463546) (lf 6778593349) (lf 6778593349)) (node (lf 1941733) (lf 1130507970812559392) (lf 1941733) (lf 1941733)) (node (lf 3359091) (lf 909804097522712588) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122439) (lf 94567328546860) (lf 891800691847462938) (lf 1122439)) (node (lf 94569476931722) (lf 125358553464916) (lf 94569476931722) (lf 94569476931722)) (node (lf 182523896823820) (lf 1026943867054456918) (lf 182523896823820) (lf 182523896823820)) (node (lf 2056413) (lf 909831586185822270) (lf 2056413) (lf 2056413))) (node (node (lf 11879456909) (lf 981890281211904064) (lf 855785095410728998) (lf 11879456909)) (node (lf 30239992635415) (lf 900819985864507444) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348809) (lf 1130534357481406472) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178785) (lf 891787497707880456) (lf 3178785) (lf 3178785))) (node (node (lf 828750302433935496) (lf 126454307012636) (lf 972885278631592004) (lf 828750302433935496)) (node (lf 4228309039) (lf 9150449851752004452406) (lf 4228309039) (lf 4228309039)) (node (lf 15504007331) (lf 138001058545686) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 6272568601973985820684) (lf 3490125) (lf 3490125))) (node (node (lf 12953329821) (lf 1035913683316555804) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 954868679890862144) (lf 1630279) (lf 1630279)) (node (lf 1949872) (lf 138001058660388) (lf 1949872) (lf 1949872)) (node (lf 3441021) (lf 81370839990292) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548899) (lf 954848892238331932) (lf 882786897804951572) (lf 548899)) (node (lf 12013854883) (lf 704564) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 8265096218100487585864) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056419) (lf 1130514568285077542) (lf 2056419) (lf 2056419))) (node (node (lf 1663115) (lf 105562444922932) (lf 108857020432410) (lf 1663115)) (node (lf 130304007577765) (lf 15301689444) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223377) (lf 8486529217773582450784) (lf 6510223377) (lf 6510223377)) (node (lf 3260675) (lf 138001997692998) (lf 3260675) (lf 3260675))) (node (node (lf 29139004465171) (lf 119852807929867) (lf 972870984980430890) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 1008916274136809524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 1130512367516958732) (lf 1794139) (lf 1794139)) (node (lf 3457325) (lf 855785093397463048) (lf 3457325) (lf 3457325))) (node (node (lf 10477894764999764770828) (lf 7822239228152575868956) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691389089) (lf 8265123229802647207990) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808136231) (lf 137999849668634) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211615) (lf 7231844329804901122060) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597603) (lf 1138740) (lf 7305631311597431685142) (lf 1597603)) (node (lf 125355399856260) (lf 12214681654) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502125765) (lf 1008916274808094792) (lf 119310502125765) (lf 119310502125765)) (node (lf 991351) (lf 1103500667370799146) (lf 991351) (lf 991351))) (node (node (lf 385031) (lf 136348770959412) (lf 101165808025632) (lf 385031)) (node (lf 7449468971) (lf 9150422824656682041388) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 1103464381204840456) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244301) (lf 138004682096744) (lf 3244301) (lf 3244301))) (node (node (lf 10256777044238822162438) (lf 119853881704459) (lf 107764488208452) (lf 10256777044238822162438)) (node (lf 1414164371814629402) (lf 1008926169741606964) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008927827197329564) (lf 1103472078591655956) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3408183) (lf 7969876220142187741192) (lf 3408183) (lf 3408183))) (node (node (lf 2214846491) (lf 8043681221830785957916) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 7822320309438543102010) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 16845176858) (lf 66527500755045) (lf 66527500755045)) (node (lf 3228009) (lf 7969759128750899150860) (lf 3228009) (lf 3228009)))) (node (node (node (lf 10000375941) (lf 15033491552) (lf 7969849206241004863510) (lf 10000375941)) (node (lf 1400875) (lf 12885770304) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 1008922871877861460) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1693419988264583272) (lf 138001998348358) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1140957193) (lf 102263910219834) (lf 7010555471708161441828) (lf 1140957193)) (node (lf 3959873587) (lf 8265123224305089069100) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587159) (lf 1130507969201946632) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293463) (lf 666607518621007880) (lf 3293463) (lf 3293463))) (node (node (lf 14563860617) (lf 136348770959466) (lf 891817185193279550) (lf 14563860617)) (node (lf 864795044787617948) (lf 837769592020877366) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123709823844512) (lf 1130534358286712852) (lf 123709823844512) (lf 123709823844512)) (node (lf 3522881) (lf 6272559594774731063308) (lf 3522881) (lf 3522881))) (node (node (lf 35736342732817) (lf 1116978477548617756) (lf 35736342732817) (lf 35736342732817)) (node (lf 125907571876035) (lf 9150593969139103825978) (lf 125907571876035) (lf 125907571876035)) (node (lf 7449960551) (lf 1103492970118201376) (lf 7449960551) (lf 7449960551)) (node (lf 3252619) (lf 675621309711040532) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 94567328825388) (lf 792723697592205338) (lf 1122313)) (node (lf 1417261) (lf 14630469718) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1035953265466703958) (lf 5436465223) (lf 5436465223)) (node (lf 2007229) (lf 1130522266477199422) (lf 2007229) (lf 2007229))) (node (node (lf 792721505079361672) (lf 1116998270033264704) (lf 101166210482214) (lf 792721505079361672)) (node (lf 11437512784544503578646) (lf 1026920777309929524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769429) (lf 1103464381473275916) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326241) (lf 7305631303900850290696) (lf 3326241) (lf 3326241))) (node (node (lf 972878685320429704) (lf 7822194192156302082076) (lf 108858631127110) (lf 972878685320429704)) (node (lf 105015911309471) (lf 8265042165009354391606) (lf 105015911309471) (lf 105015911309471)) (node (lf 13134604255219359170628) (lf 1130511268676403222) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3260753) (lf 738667307118837772) (lf 3260753) (lf 3260753))) (node (node (lf 123708011454621) (lf 100067101294636) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821732469624815622) (lf 8486457142587358347328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 974947) (lf 1130511269615927332) (lf 974947) (lf 974947)) (node (lf 3359103) (lf 6272613642368306118676) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 981870490002604060) (lf 909808493958610964) (lf 1204357)) (node (lf 8338730055520019054755) (lf 15435874356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 9150539933640156676168) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859763) (lf 137999850209318) (lf 1859763) (lf 1859763))) (node (node (lf 3020136461) (lf 116557561364532) (lf 118754235842586) (lf 3020136461)) (node (lf 6936768500368374268044) (lf 900814488306352172) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 1117015860944126048) (lf 5839167571) (lf 5839167571)) (node (lf 3350935) (lf 1103500669518282826) (lf 3350935) (lf 3350935))) (node (node (lf 46732801187861) (lf 123154631229526) (lf 891809488611885104) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 1117002666804314164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558295504352788506) (lf 137998105182220) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211569) (lf 101164197216264) (lf 3211569) (lf 3211569))) (node (node (lf 88521223348365) (lf 9150404801462079504412) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288670369) (lf 1008906379203444790) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526567) (lf 16443179034) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342687) (lf 720652913172807692) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409359877) (lf 12885426187) (lf 7010510428015306260502) (lf 1409359877)) (node (lf 56628540137507) (lf 119859250413626) (lf 56628540137507) (lf 56628540137507)) (node (lf 118760746303684) (lf 9150611991234194735176) (lf 118760746303684) (lf 118760746303684)) (node (lf 974951) (lf 1103512761998884906) (lf 974951) (lf 974951))) (node (node (lf 81605370723245044590002182) (lf 900819985864507403) (lf 891800692518862880) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 8412616112101741101100) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486509076) (lf 1103469878763061256) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3211535) (lf 5903588682303826657288) (lf 3211535) (lf 3211535))) (node (node (lf 12282159251) (lf 1026943867054456843) (lf 108863999836230) (lf 12282159251)) (node (lf 105015911276715) (lf 1117012562409111604) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510272543) (lf 1103475377126588436) (lf 6510272543) (lf 6510272543)) (node (lf 3359035) (lf 7969885227341442498568) (lf 3359035) (lf 3359035))) (node (node (lf 2080595991) (lf 9150485866255372320796) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 8412616119798322495546) (lf 13624729795) (lf 13624729795)) (node (lf 1621353597059760200) (lf 1103473178908606496) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3441003) (lf 909828289194442764) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221666949) (lf 15301959780) (lf 909809595080851478) (lf 13221666949)) (node (lf 58827831894059) (lf 119860189937736) (lf 58827831894059) (lf 58827831894059)) (node (lf 119860392116362) (lf 9150611997831264501844) (lf 119860392116362) (lf 119860392116362)) (node (lf 136905708437688) (lf 16845832272) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2214731785) (lf 1026922976333217803) (lf 7305793448880598712356) (lf 2214731785)) (node (lf 12550824099) (lf 8486511174787770613804) (lf 12550824099) (lf 12550824099)) (node (lf 5839151175) (lf 1130512367248523272) (lf 5839151175) (lf 5839151175)) (node (lf 3244315) (lf 7305586267904576503816) (lf 3244315) (lf 3244315))) (node (node (lf 14563942549) (lf 102265050841116) (lf 104460584615998) (lf 14563942549)) (node (lf 35738356244511) (lf 837769593363054646) (lf 35738356244511) (lf 35738356244511)) (node (lf 1859683) (lf 1130491477466808342) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 7231790286609372577804) (lf 3227975) (lf 3227975))) (node (node (lf 10625756967207516225552) (lf 9150566931048665137180) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125907571875973) (lf 1116994970223198266) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927727) (lf 1103500666699710496) (lf 7449927727) (lf 7449927727)) (node (lf 3449251) (lf 747678904554307604) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188989884648439812) (lf 1026915282369413164) (lf 792726996127137818) (lf 1188989884648439812)) (node (lf 26941055082509) (lf 868438) (lf 26941055082509) (lf 26941055082509)) (node (lf 647243) (lf 1117019159478976598) (lf 647243) (lf 647243)) (node (lf 1126034063100707004) (lf 1130512371275055172) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 5570207763) (lf 1117002667811340360) (lf 7305766428382346068006) (lf 5570207763)) (node (lf 101717107957911) (lf 1026922976333217844) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900407449987498056) (lf 1103469879031496716) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3162407) (lf 7305649318299359805448) (lf 3162407) (lf 3162407))) (node (node (lf 50031738724379) (lf 774704904928591900) (lf 1071967769371410506) (lf 50031738724379)) (node (lf 105565935550622) (lf 8043735279319965663286) (lf 105565935550622) (lf 105565935550622)) (node (lf 125909316706469) (lf 1130514567211335702) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391829) (lf 101164465209356) (lf 3391829) (lf 3391829))) (node (node (lf 8265006124671624773776) (lf 11543429164) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127007486189767) (lf 1008911876090413120) (lf 127007486189767) (lf 127007486189767)) (node (lf 811059) (lf 1130514568150859812) (lf 811059) (lf 811059)) (node (lf 3539327) (lf 7305631310497920057364) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 548869) (lf 774704907143184412) (lf 828753600833699860) (lf 548869)) (node (lf 3422904355) (lf 11543593004) (lf 3422904355) (lf 3422904355)) (node (lf 1035941177416278150) (lf 8412724209487914467392) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2007267) (lf 1130496976098770982) (lf 2007267) (lf 2007267))) (node (node (lf 1138699) (lf 1116987273641295883) (lf 104465953177626) (lf 1138699)) (node (lf 97318390292645) (lf 14630600794) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 9150593986731289870426) (lf 13893198023) (lf 13893198023)) (node (lf 210014640652350) (lf 134703328591940) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10134659219) (lf 981901276328181844) (lf 972868785957175334) (lf 10134659219)) (node (lf 135802102669463) (lf 1008911876090232884) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564368585) (lf 1130496974353940492) (lf 14564368585) (lf 14564368585)) (node (lf 3162411) (lf 7305658325498614562824) (lf 3162411) (lf 3162411))) (node (node (lf 85232590957989897477251082) (lf 1026906483658752028) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926223028272) (lf 9150539923744552026166) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074083391570215076) (lf 137998776467478) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178841) (lf 76971182866444) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335431) (lf 85771235967004) (lf 720658405899059222) (lf 1335431)) (node (lf 10773132750418740527108) (lf 109963377180726) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333745221) (lf 1117002666804428872) (lf 57730333745221) (lf 57730333745221)) (node (lf 958565) (lf 1130507971483648042) (lf 958565) (lf 958565))) (node (node (lf 702640716170477700) (lf 123151745187851) (lf 765699902952259616) (lf 702640716170477700)) (node (lf 8707709976289488437388) (lf 94565113954348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698586323) (lf 138000521404464) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 134704670638160) (lf 3211529) (lf 3211529))) (node (node (lf 10537312389) (lf 136347495612427) (lf 891817192172601406) (lf 10537312389)) (node (lf 16711688377) (lf 116555346772020) (lf 16711688377) (lf 16711688377)) (node (lf 137453652033738) (lf 1103512759985618956) (lf 137453652033738) (lf 137453652033738)) (node (lf 3375413) (lf 855758701360300040) (lf 3375413) (lf 3375413))) (node (node (lf 846764701413179532) (lf 7379562406379015110684) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1597507) (lf 7822284280641524072506) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 138001863180314) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457381) (lf 7969732107153134878732) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483200005) (lf 13422911560) (lf 792716004769005590) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 109964048269376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118760746287240) (lf 1026937269984608340) (lf 118760746287240) (lf 118760746287240)) (node (lf 7986667575) (lf 138000521101360) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302667) (lf 1035927979182309430) (lf 87967910199328) (lf 1302667)) (node (lf 11879686289) (lf 8486457131592242069548) (lf 11879686289) (lf 11879686289)) (node (lf 119311307415701) (lf 1103473177297993736) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178773) (lf 666607513386516488) (lf 3178773) (lf 3178773))) (node (node (lf 10134659209) (lf 1035953267949748324) (lf 972888582535184458) (lf 10134659209)) (node (lf 1126004372998078634) (lf 1035953265466703924) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288977) (lf 1130507970007253012) (lf 6510288977) (lf 6510288977)) (node (lf 3522875) (lf 74773770665992) (lf 3522875) (lf 3522875))) (node (node (lf 516127) (lf 8486457122796149047324) (lf 516127) (lf 516127)) (node (lf 1613893) (lf 1008908577555529786) (lf 1613893) (lf 1613893)) (node (lf 1630363545428901930) (lf 134702523744288) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3309935) (lf 891789697402585100) (lf 3309935) (lf 3309935)))) (node (node (node (lf 188423) (lf 1138794) (lf 765699900402040858) (lf 188423)) (node (lf 90068884532267569981440010) (lf 14227783764) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436383245) (lf 1035947767908483158) (lf 5436383245) (lf 5436383245)) (node (lf 2056379) (lf 138004682702958) (lf 2056379) (lf 2056379))) (node (node (lf 5436219409) (lf 954868679756480523) (lf 828755801064947750) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 9150611975841031946284) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287348821) (lf 1130522262853320712) (lf 53332287348821) (lf 53332287348821)) (node (lf 3473693) (lf 765686706262458376) (lf 3473693) (lf 3473693))) (node (node (lf 14563942537) (lf 119857237147676) (lf 972885277557784644) (lf 14563942537)) (node (lf 34638576148511) (lf 8265006136212335362102) (lf 34638576148511) (lf 34638576148511)) (node (lf 15369789635) (lf 1130496975025029142) (lf 15369789635) (lf 15369789635)) (node (lf 3293515) (lf 666609717644263436) (lf 3293515) (lf 3293515))) (node (node (lf 15100813471) (lf 8486529180390187106332) (lf 15100813471) (lf 15100813471)) (node (lf 8412670170696942895236) (lf 8412616123096857378880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1949932) (lf 1103475378200330276) (lf 1949932) (lf 1949932)) (node (lf 3375485) (lf 891794094777647124) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548875) (lf 837755296490422283) (lf 7305793440084505690132) (lf 548875)) (node (lf 12013838499) (lf 12885426228) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 9150620994035402981440) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023651) (lf 1130507971215212582) (lf 2023651) (lf 2023651))) (node (node (lf 614411) (lf 102258474123275) (lf 12348882970) (lf 614411)) (node (lf 95119232770189) (lf 15033253984) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223439) (lf 1035947768177016922) (lf 6510223439) (lf 6510223439)) (node (lf 3219847) (lf 138001997496390) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 116557561544788) (lf 8781505956480817807402) (lf 14161207443)) (node (lf 105015642742935) (lf 954873077803057204) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 1130507969470382092) (lf 16711950553) (lf 16711950553)) (node (lf 3309867) (lf 7305676339897124077576) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236557) (lf 6863008536317934354460) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 1035927976699150390) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616103) (lf 134701180551194) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391835) (lf 6125039685380314759180) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597579) (lf 11543863340) (lf 82468741005334) (lf 1597579)) (node (lf 94569074278532) (lf 123157516910646) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852041) (lf 9150566955237920948296) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007269) (lf 1130512369530224682) (lf 2007269) (lf 2007269))) (node (node (lf 253969) (lf 7113965579) (lf 855785095008075808) (lf 253969)) (node (lf 7449485359) (lf 819749695953223724) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 1103458883646619656) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 134704670769240) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 1026940568519524363) (lf 1071961177267748926) (lf 1237015)) (node (lf 34638576050203) (lf 125351037157428) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 137998641610772) (lf 15101305045) (lf 15101305045)) (node (lf 3506485) (lf 7305793433487435923464) (lf 3506485) (lf 3506485))) (node (node (lf 990895282651824268) (lf 9150449837458353291292) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 5033746499) (lf 8486367067296275890234) (lf 5033746499) (lf 5033746499)) (node (lf 1108012517094375590) (lf 16844980250) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457383) (lf 828755799320117260) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000343173) (lf 1106006) (lf 101165136936982) (lf 10000343173)) (node (lf 1035927981061849222) (lf 123158187999296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7181262915) (lf 8412697198885266473044) (lf 7181262915) (lf 7181262915)) (node (lf 136356019617974) (lf 138001461477438) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1695903) (lf 900822189384204346) (lf 828755800930730020) (lf 1695903)) (node (lf 3691421747) (lf 1008900880974135340) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 134702523547656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211543) (lf 7305577260705321746440) (lf 3211543) (lf 3211543))) (node (node (lf 12416458903) (lf 126453166194790) (lf 118759604682840) (lf 12416458903)) (node (lf 12953559213) (lf 1117019159478976564) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401054597152) (lf 134700107169812) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408193) (lf 5903624713299868942348) (lf 3408193) (lf 3408193))) (node (node (lf 104464343359638) (lf 1008892084881113116) (lf 104464343359638) (lf 104464343359638)) (node (lf 55531042054213) (lf 8486484160886587736122) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941677) (lf 1103489671583268896) (lf 1941677) (lf 1941677)) (node (lf 3391859) (lf 972854491232206860) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1237127) (lf 819749699509993516) (lf 909815090625380378) (lf 1237127)) (node (lf 102266125508746) (lf 126458065109076) (lf 102266125508746) (lf 102266125508746)) (node (lf 182524299477004) (lf 1035951066443415638) (lf 182524299477004) (lf 182524299477004)) (node (lf 2056381) (lf 1130514569895690302) (lf 2056381) (lf 2056381))) (node (node (lf 10805715081) (lf 1008911876090232843) (lf 882806693175001126) (lf 10805715081)) (node (lf 34638307581975) (lf 100061329932340) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 666609718516678668) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211553) (lf 909801896485797896) (lf 3211553) (lf 3211553))) (node (node (lf 972865490509791368) (lf 10469851164) (lf 909835983359918150) (lf 972865490509791368)) (node (lf 96111964126363120197550110) (lf 7822320307239519846454) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 1103486372377247766) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 828744804203675660) (lf 3178833) (lf 3178833))) (node (node (lf 15100813469) (lf 9150620974244193681436) (lf 15100813469) (lf 15100813469)) (node (lf 56630687899719) (lf 8043735284817523802176) (lf 56630687899719) (lf 56630687899719)) (node (lf 1933488) (lf 1103486373316771876) (lf 1933488) (lf 1933488)) (node (lf 3473789) (lf 1071938082556821524) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85767678558219) (lf 891794095449096212) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 14630469684) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 8412670170690432434248) (lf 57729796874311) (lf 57729796874311)) (node (lf 2056403) (lf 137999850012710) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 109955995041803) (lf 108858631045146) (lf 1155085)) (node (lf 103915728511117) (lf 136354743648356) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750363153) (lf 1026943867457142880) (lf 53331750363153) (lf 53331750363153)) (node (lf 3285391) (lf 1130534361642156102) (lf 3285391) (lf 3285391))) (node (node (lf 46731190509587) (lf 119856096297046) (lf 855785096081817648) (lf 46731190509587)) (node (lf 9076653869361651925158) (lf 1026930672914726964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107586635) (lf 1103492968776024076) (lf 6107586635) (lf 6107586635)) (node (lf 3506477) (lf 882806691161735176) (lf 3506477) (lf 3506477))) (node (node (lf 1279039888305635340) (lf 8412535038512355262492) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691323553) (lf 8412697182392592056374) (lf 106115691323553) (lf 106115691323553)) (node (lf 65427854647335) (lf 134701583253530) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244383) (lf 7305631306099873546252) (lf 3244383) (lf 3244383)))) (node (node (node (lf 7158066364012550996100) (lf 12214255627) (lf 720658409120333846) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 105565599039546) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 9150593976835685220424) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121147495) (lf 1130522265135022122) (lf 8121147495) (lf 8121147495))) (node (node (lf 385055) (lf 837769590141796363) (lf 855771895499833376) (lf 385055)) (node (lf 4228243495) (lf 900814489246040108) (lf 4228243495) (lf 4228243495)) (node (lf 12544308436063486623812) (lf 1130485978969063432) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3260685) (lf 5460866824533992112136) (lf 3260685) (lf 3260685))) (node (node (lf 10256777044239291965446) (lf 119856096428122) (lf 972885284000301124) (lf 10256777044239291965446)) (node (lf 1414164371814563866) (lf 1026940568519524404) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510305367) (lf 1130493676355878932) (lf 6510305367) (lf 6510305367)) (node (lf 3424567) (lf 882780300735184904) (lf 3424567) (lf 3424567))) (node (node (lf 2214846487) (lf 8265042150715703230492) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 900822185827434554) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 138004682096666) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309929) (lf 7010555458514021908492) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074117765) (lf 15033171979) (lf 891795194960723990) (lf 11074117765)) (node (lf 32438613270563) (lf 136352327729216) (lf 32438613270563) (lf 32438613270563)) (node (lf 120410416439491) (lf 9150593983432754987092) (lf 120410416439491) (lf 120410416439491)) (node (lf 1693419988264583256) (lf 134703731900490) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214731789) (lf 981886979388424203) (lf 7453277329477995986980) (lf 2214731789)) (node (lf 12550856883) (lf 8486484153190006341676) (lf 12550856883) (lf 12550856883)) (node (lf 5973401671) (lf 1103489669972656136) (lf 5973401671) (lf 5973401671)) (node (lf 3326231) (lf 6272568599774962565128) (lf 3326231) (lf 3326231))) (node (node (lf 14564139159) (lf 94568469331996) (lf 7969885257028256448574) (lf 14564139159)) (node (lf 1564735) (lf 8043618185729653817398) (lf 1564735) (lf 1564735)) (node (lf 15101296800) (lf 134700240945174) (lf 15101296800) (lf 15101296800)) (node (lf 3547567) (lf 6493920523659648335884) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293661) (lf 8265123215508996046876) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 9150611983537613340730) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076833871) (lf 1130514567882424352) (lf 61030076833871) (lf 61030076833871)) (node (lf 3375481) (lf 675621313334919188) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1188959098322862084) (lf 981879286095626284) (lf 765703198936973338) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 15033172054) (lf 26941055131685) (lf 26941055131685)) (node (lf 663631) (lf 125351439925334) (lf 663631) (lf 663631)) (node (lf 1941725) (lf 138001460822078) (lf 1941725) (lf 1941725))) (node (node (lf 1204243) (lf 1008916274136809483) (lf 972878685722574886) (lf 1204243)) (node (lf 11437512780695877238806) (lf 900822184887795764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426865737) (lf 1130485979237498892) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178789) (lf 720650712538939400) (lf 3178789) (lf 3178789))) (node (node (lf 972878685320413320) (lf 774704903586414620) (lf 972886378143219782) (lf 972878685320413320)) (node (lf 864796144299327646) (lf 8486403093894271664182) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 13134604255219359170596) (lf 1103490770423824406) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3293521) (lf 747674506507796492) (lf 3293521) (lf 3293521))) (node (node (lf 12953329809) (lf 105564659515436) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768226848774) (lf 954868681233039424) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974931) (lf 1103490771363348516) (lf 974931) (lf 974931)) (node (lf 3383707) (lf 828750302298767380) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 1008892084880637963) (lf 909808495569223700) (lf 1335429)) (node (lf 1351717) (lf 868404) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 981894675970048072) (lf 57729259986953) (lf 57729259986953)) (node (lf 1728691) (lf 1130534359494672422) (lf 1728691) (lf 1728691))) (node (node (lf 80999653353768227677749252) (lf 5771788299) (lf 6272631663363885400096) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 954857684640104492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 1117018059967381604) (lf 6107603027) (lf 6107603027)) (node (lf 3449251) (lf 1130522267282505802) (lf 3449251) (lf 3449251))) (node (node (lf 10182981046450943836164) (lf 125353654517846) (lf 909823887121399856) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 116554004594740) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 1103500665357533196) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244337) (lf 972878683709308936) (lf 3244337) (lf 3244337))) (node (node (lf 103914654638221) (lf 7084387479601361141788) (lf 103914654638221) (lf 103914654638221)) (node (lf 869299194305118384) (lf 9150593966940080570422) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 127008828350631) (lf 16845832218) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490145) (lf 6272631652368769122316) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483101701) (lf 12886040640) (lf 828755799991205910) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 123157785346106) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 972888033719779464) (lf 9150620998433449492552) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 974935) (lf 1130534359763107882) (lf 974935) (lf 974935))) (node (node (lf 1187979) (lf 954863185889493046) (lf 891800694129475616) (lf 1187979)) (node (lf 11215908654132681342992) (lf 900814490588217388) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530437) (lf 1130491476527284232) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244303) (lf 7010393326728413020168) (lf 3244303) (lf 3244303))) (node (node (lf 12282224791) (lf 123152416636939) (lf 972886383511928902) (lf 12282224791)) (node (lf 9224227824150620029098) (lf 1026943867054456884) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794655) (lf 1130496974890811412) (lf 794655) (lf 794655)) (node (lf 3391803) (lf 891787499989942280) (lf 3391803) (lf 3391803))) (node (node (lf 4228112411) (lf 954848888681562140) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 9150485882748046737466) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 1130494776672829472) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 101164465651724) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221798021) (lf 15436144742) (lf 972859988790345750) (lf 13221798021)) (node (lf 58827831861283) (lf 123158724870216) (lf 58827831861283) (lf 58827831861283)) (node (lf 981897982089117834) (lf 9150621005030519259220) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1121531563521802424) (lf 134704671424600) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288473609) (lf 1035930178205564986) (lf 882795692287361060) (lf 3288473609)) (node (lf 12550824083) (lf 1008900881645305900) (lf 12550824083) (lf 12550824083)) (node (lf 5839151127) (lf 1130514566271811592) (lf 5839151127) (lf 5839151127)) (node (lf 3277083) (lf 7453160220494521352200) (lf 3277083) (lf 3277083))) (node (node (lf 12416360585) (lf 105563585773596) (lf 7453376426261984362564) (lf 12416360585)) (node (lf 4362592315) (lf 9150422830154240180278) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 1103472078725873686) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 7305577262904345001996) (lf 3260743) (lf 3260743))) (node (node (lf 10805829789) (lf 8412724189696705167388) (lf 10805829789) (lf 10805829789)) (node (lf 125908377182341) (lf 7822320312737077985344) (lf 125908377182341) (lf 125908377182341)) (node (lf 13503516619794991923246) (lf 134700912672800) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506553) (lf 765693303332225044) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1188989885118226438) (lf 1035922479140667399) (lf 101166478606362) (lf 1188989885118226438)) (node (lf 1351106279510458404) (lf 16643981398) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 136347495776342) (lf 7449731147) (lf 7449731147)) (node (lf 974959) (lf 1103492972534120516) (lf 974959) (lf 974959))) (node (node (lf 1812127763) (lf 1117002668079775816) (lf 7453340380972290916390) (lf 1812127763)) (node (lf 105015777091751) (lf 1116994970222805044) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622493385) (lf 1130491476795719692) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211559) (lf 738665112659066888) (lf 3211559) (lf 3211559))) (node (node (lf 50031738740763) (lf 9150359765465805717532) (lf 118754235842640) (lf 50031738740763)) (node (lf 105015844192414) (lf 8265096208204882935862) (lf 105015844192414) (lf 105015844192414)) (node (lf 130307497435301) (lf 134700241387542) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424597) (lf 855760899175301132) (lf 3424597) (lf 3424597))) (node (node (lf 1335331) (lf 119858310889516) (lf 1335331) (lf 1335331)) (node (lf 127007486173379) (lf 1035933474257289280) (lf 127007486173379) (lf 127007486173379)) (node (lf 679987) (lf 134701180911652) (lf 679987) (lf 679987)) (node (lf 100064886702087) (lf 7453205263087864905748) (lf 100064886702087) (lf 100064886702087)))))))
set_option maxRecDepth 524288 in
private def p36844 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49d600383f280130abc33282bf24361c6c004806700d61a2c6b38d790e0e470c13185bf1af949ce045808d1b3149c602b822ea4df1f8c366524580ce4912936c067007e0374935c07724d302f490bd2170d49499e22d8dd6a4cb138409c526180e20bfc12552098f8a1b7a6fac66b0bd534a66fa8cc3082637e2347c66f0cd6199c904868f012234a490f9261053e498e1098272a4c3487c92a8e66a4af162c1fc52558cce0e4c916c2ff06f1487e6948e051c3e0804034920904ea199c91680af016e06cc90f8de32496392c1bf837b05d60e0492a522d9c3e495c725926124121a3c1458e3f056202340348667242202f435f86930e024874175922ca4c3495c725924b1bc60394756522da45a0de292fc7030d2f1a5c3698130a4af34a47028e1f0402482413a8db7011648448fd80e31bc6482c73351fb855601a433380bd24361afc1c0869306f21c04175823e9a531a3c90482750cce0a3c1498e3f1c9602341548d29036607340e58d891bc6484403380e3017a1afc349870123f6387c90d921d24630e041758378a45f02440535227a4621bf28fdc071041647ec1254d298d1e36dc69482eb24ae33b403292090526392c1478e3f055248bc34586cd0dfa487470f830f1b12489c92ec1bd026148be34792090526392c92b8ced01be0a3c71f82a904ea199c38d82bf07020dea694cd291bc6199c9178378a4af34a46f181651ccd495615f91bd047d49463f186fc9a5307443479209052619bc333837f06f60c841d2468f8d1e031c92e468f9a52482492a924b1bc6035c04492571c7e494492e80cb039a36246db818f01fe019c908921f248602f41588e1f04960bac09886cd0d9e1a2c34786ed0db6076c29c8184a4bb482492a866724b9494690492550cce494492ed22d06f54946694920924aa492c6f18db7031e495c71f866f0cd60a941058e1f056201a401a80d7243e022433280cf039a117c6c48ea5242203fc28c9250a4b71f9436d52579a52482492a924b1bc6035c90f808904ea199c332828704e6381401a80451b6e063c04f86b10d161b6492b837b019e073422f8d891d4a03fc92cc5190309495e904922d24ab19bc335866705460a9c929c093041a09ca3acc7e30eb149460c280bd249f1b6c926c7e50d79492e0e5866724930e5c1bd5209a412399a921c0ff00ce490a923c66706f603441c0847103b202f490b86eca42b48540c780911a51483630c860d00de01c418d920ca413199c90592091c960e4c920c37b247b030c165523b8d161a9403b520b8cce072c1ca837aa41348ac71f920b04ee381413c8d2900ae02441548de3243e4904676923d0316029490482eb06020bfc6db8d891c3e03fc102923aa47b0194071921f0552023491e81cd1b1236dc908924581fe02f4921c6bb0d7a1afc345868f0d261bb436d86d103b6061429b8132a47b0aa4333837b070248f2920c057012219bc33680e9014a48fe0af81aaa47b038c90f81d90de61a5c39082c2a47701a4098823f24731b4c91bc7c50e0548d6098807724671b34918c7e30d491b263f286c8a45f0e54733522d8726399a915c6672453024c137522781fe36da912c69b0e09488628c9220a4471fe43ddc7eb0f75488622d8ea484731c1405e869b0d8508c6118801f0471487e0da8db6a43b081411f521b857e486605e871b242f1f8c35d5215831606340c78d551a52484e02a80a4a4231994240847d241f3a5c8e18ea4a41b199c065837ea41719944ff854113f9482633380c306fd481e105824aa40b014c042520380e60ed42025201804247fe01a822ea3fb18f43fac6870d471fd435187e78fce19a28c7c635231d47ee17f8e668e77199c2f180cf06f51a86350873aa3cb479439e51f9842a085c31051f78c5a0c9c32e465b8c5a141432d47298fd61ca28fac64b23e718b4192865ca3e3192c31683230cbd47be1088036a3db0e2417a874d8e9a1cce3fb8732a3d714448ed51e98cee179a395c1eb025206aa34fc72b07121a7c3a851e78fea47963fb8726a3c70b948d6c669235a1caa32bc6250cad1f463e88600a3c31b943bfc7dd0efd477e3c987a10e891dee3bd878d8fee1e328eec0f30595476e316865aa3b3199c1a0834305ba09b28ebc6e523ab1f7439551d3859203428e8c21b04d9473e1a8867ca39b18bc2c086770995472e320836105e5472631484e9093a12da8e3c01d00660f8a107c20f041a46ea8e2d1bb051b024c106826c84d70834146826aa387025424383bd08bd47068e08f45082e3cf28e0d1b91e8e106c79d51bf858246f637e87e30e350d16333834b068946ee3338344a37310b420a8f3ea36f01cc20051b58ebe46ce3e286d2a363032406680368af7189c2bd91af8cd21e948d6c7dd0fd9084610782110c4146ae0398487080119863248660a35300cc09646638a16198a8d3c62d0cc5469603680f10109468e3f1876ea343146466f519f8cd20e1c3f487eb0e9d46761a9867ca3371fdc3f3519988a2171a8cbc6250caa15dc3ec87a38fd61e8a8cac6690e2a1f2c3f7519388a214728c8c5a52309463e32a918d8d0e462e3eb91898fee1fd2255c6250c76195a254c4a9095600da8c3c2d506b20cca8c2c21304a52ff65fe84ef09e22f925fecbe109f22ff28c1d18316e213e45c5518389de13c45ba518189de293a329c6250ca5) (ReplayFast.packedGroup 6 0x199c0ff820525b54d960e8812f039d4b3e0c6818f1a8e343c02a80a6a4b30e0406e81b300ca49643868d9501164c6436686d30fc61f1435286c1257e02f49678de526c300fc03b52cf81ba030c063806500ee00e401d8d0325f60294704828f259d49fe01d93648e1b03740d9936b0e1a366c93f8d91263636641589234a4ff03740d980cf00ca080491a927f05721e6c6db870526d11c360d9936b26c2037403293190d9a1f8c352870d1a1200ec03b536b81ba0aac91a470d80ca06cc98c86d30f8a1c0c36687e30d4a0374067870d246a01dc15c8005007e4d8c9b4c24326cf162c2f15365831e027a9b1ce3f26363812386c06503664c6436987c50e1a022c06e80cf0186081415882cb04ea175c1315361836601949b093190d9a1b4c3f187c50d4a1c0c9b1535f8366033c6f48205056202f412392870b164d662f18e4aa4b30744337866d035a4d649b0808b0cde19b40e881ad00ca06cc9b093190da21f5436e80ff031649649af536381ba06cc0678065246a01dc15582b10572001401f8de904864c9c2c585e31c7d4d8606e81b3246a0aac1588d9b264e36629afc1b300ca19949af87c50da64c6409b8dab238613846d4535f81ba1aac9ae8703019e031c332845b000a03740d980cf00ca48d412182b70572162c73785e3243d4d760328076a6b7033c063928aa6b3062c0d980cf018e01943328d95011603fc98c86d10faa1b740c2851908b638529abc2b3055239029aac5a50bc54d4e156921aa5af019496b52bf8cca4afa9a8c47d090a120490885e30b4a4d3e22d8e8aa69b0aec71f534b81ba495e0708dda9bf30e0c1614d29819e031c03280750cca37f48e1845f1bf20e9c1db84e11a520fc2129c0cf0196031c3328e6f2386117c7358035074e138492b8252a693032c903534788260fca9a2c58b049949d606780650bc616942c58d791b0e107c93a53438a9612629a0c0c70cce487411f928fa51e370a91ac06524fe1e6c382823f0022001491a527f80ca1ab436a927ea67f12149085277a4ee091299ec6650cce0d7c5ab533b9bae470c6e94dbb9b864c6c6dd5339817a1aec3f1871b058548ee91d86baa66f4c9c67b53358cca11f42408d7d238635e2999ce4105de35a22ebc2b1040a02343608703017a091c2c585d70bc64842998d27d0db92dae5b58bb0a49b005c05e924d0d19494e3cd870e9bd3199c6f492531c414cbe18092eca65b4cb46db531b841a4c6a996c32f1c7d4cae22f8e44a6531b141fb87638e961d8a993c0910cce0a2c1375325841a08ba991c6bd0179493e19780bd249e060a8d1c0bd0932468c35d522d8cce48b2990c09324c54c7e97b838ea63b062c0c792fb1a194c6e3338093050e09c2930c20b24c1350603280d5263534de01d803d1a6e33cc97d8d40a637027c03c92c50d694c6607f8130a62f0cbc130531580e2481a989c08d04c14bae31292eaa6231784987c66b0bcd4c361af8386a4c7199c931473f8fd61cfa985c06501ba06dc0ec8131261349f437853078f8a1c32982c4e50aa94c0e1da84008d731c3c3cd86b8a60300ec01f8cfb1b224bfe076829305954bf60a98cbaa5f70244076829325494be60fd855aa5ef1f6c3a852f58e1e005c3cd8698a5e71a146c452f18cd21f643f587e8a5df02f490bd21700f14bb6333839306f14bae31a86548f1f1fac3c752e98ba616aa973c5d30bd11f6e3ee87daa5cb1b0c05e52e38cca2a1c2a08a7c8efb1fac3be52e18c560b4417252df88be39ba96dc2731c4d2dae1c0866716d64b6a96ec0690cce487411f928f1b312dae1b4835f16d54b6e1b08b5ca5b30b4417152d78856010403d52d5a5823562969c2d506d20cd2968cd990b7e36aa8d0d1a119754b3e15482ab1c0d49960338e2f2506071493252cd80ce333471d8e2f083e01fa95fc48108fa4afa965c667039a0c041bf52138186031c9094d339a664b2c679818d19f54b2e0c9818f1a5d34ce6998d8d032233fa95cc62b05a24ae2958d2b11ab206d46ae52c1826203fc07c8d2e8e0f1f8c38346938cca38c48e18e2e8d1701a415780bd0d7e1a4c38086bb0d161c6c96051fb8126199c137827304ea07fc8fd52c18cce4b0490e52c98faa1c02963c6f1258b1f5435452af80d24aba961c53b03b94b06175837907020b0a95fce152386384a95ec067017a49e409c52bb81fe365295cc2e323ca0cd239ec7f70e794ade33292b5812a116a959c09101514ac60db81bd1b191c76384871d05814abe01e8076a55b199c30c860d0396482c18d837ea55738542ca8e8a8d671f9435952a9a4320b02953c6651b2a36ac2ca91c31b51466e300866923361f32952c05701494a8e0468069040a4a3413186ff8dfe4a863f28708a4ef49dc380529f80d24a3294ec14703551bf623f84831d151a763b180bd0d3a1b1234dc6fd0e0a1a2c34d86a50ec249d294dc69325331afc05e5297817a1aec35f868b0d261a943ae9275a4ea01ea94ac0bd07e61afc949c7d50eb94a46034806b1c254a3e0ff8272a51b0814120528b8cca116a944c3af09c20fe2943c66508fe120c72291c31c854a162df83af0a321152004c08d04f20364004528381fe3662940cda9238636aa93fc077000604c238ec7e50e391a5e34b80bca4fb1f54368527b89c235b293cc6d124ef1f5435f46978d2e1b02391c69b0e45)) (q (ReplayFast.packedGroup 6 0x366496880bd0b7e470c22f86bf254e36a41d383b70faa369c3ae9346a37b06cc06780cb018e01943338273264e00d40ff8cfb011200ec05e82ed0d76162c2ca87e31b520e1635283849b7712141228009039206cc032808b017a1aec3f186a50d8646f49b08dbaa37b121412281b300ca022c05e86c30d761f8c3588009039a1a1404580c70cce389c137932704ea49fc68747058d0a383a361c485048a06cc032808b017a1af43f287650012073406780c70cca116c04584850cca199c3428ca91cde14642df8bd108aa1a2e19881e98cfe07a2122c00903924d2a004c0090366031c03286671ab2358c0458077266a09146b38273006a1a2c6c482b90d860bb406f80d5266e35a2361c0cf0196162c2ca84091af11a2e0048d59018e033c3328667048a359c139803508be35f428c8d63266a01dc04581b300ca19b42f1858b057e0bb415b8d71255a35746c085570a962a02176c2390481091600493351ac601dc6ac808b0366033c03282b1048a36242f1858b04821c143cd86c3017a0afe0708d80848b00246b182b1266a35640458ca303660194332866726b635f428c85bf17a219fc34283311ae24ab46ae80dd017a1af43f2876508aa07a61d883b3233501de063866703fe08141398d6680131864306812f057e0bb4004835705de0c7c3458357025e073c07f82ef056e033c06380650cce01dc19781e9048a08fc2c581ff0bc609cc697c6851c7d07a60d986650e0a1e6c36a81390a76150438681e917291a2e15b80c725ba1c143cd86c30d5a06cc0328daf1b6a038423b8431017a000403d40778cca199c6978b5680131a2c6d180771b9a0afc09782ed24b2393c004921b1cf2033c2f186650c2a18348de85aea437368c04592db025e06cc0328665057212146e2933324360904382879b0d861d8405e933d01aa39bc6878519264e300c2df8e26a43719942ca8e6b237b470c73785191499371615c806501be4ce2004cda301164b6c0d980c3018e019433381e1073a4ccc06f82ab1b8a39e4242921b04ea09bc713800904ee343c9528df09b8b0aac06785e30b1609048de82c28d1704bc03b82ed057e4ab46c692370d160aac1588dc51b8637a6162922a8d17363404581b3019e031c03286671b920e4c6e280df0d16378c2f1858b05861c7c3ea870104824a34947469984e6370a345cdc5090a47ec3458dc285db01dc0978de905da368c9568d8c85db04bc03b8de907020afc06780c70cca199c91b925905da0aac15892c326650e1620182f1881601ea176d25905e20bb496d80ff00ca1a6412087050f361d8499e8e6f08fa14641c2533d819e031c33291c308be39ac1d384e109020fe234cc0cf0b16178c73c858f1ced0e16654808b0366019436186990dc202f40c280df03164da41c280170e9e0ec41d9931d8fd61f3c3005259a5b606cc032931d24b208fa98ec0cf018e199433382ab05623904961ce2704e64c9c01a8d0f08be39c4945c4631cdd48de07f82bf00ee04bc0328667255a0de417592371bae4a2c15582b11b8a370c99392bb99fe118c6ed528b80ca06cc9a092598e0a1e6c36a9318a46f06cc06780c70cca199c8e1845f1ba600d427082730272370c36982b1246e48726f4c2bf025e18643068357063e37a2921c35f14453846102832f04ea09826f6c545093137a61778de5a67a0d7c697c6670a822d5215fc077025e033c06386650c3218343338d951b7e4ab418f8e0f057e2d9428c8e152386117c709803509c209cc703832f1a130d845aa4b6586c24cf215fc0771b7e4afc09792ad1c1e1864306831f1b2a022c0d980cf018e01943328667057e381c139826f006a09d422f8e150a321c341628e0901be4d4a386c6650cce2d941b48baa857f01dc6df812f255a383c6ca86650cce0cbc15f8bab0a822ea215fc12f00ee36fc9568e0f05664afc0f082bf1c121b361ce8e0c857f365404581b30186031c03280df243609d413c82771a064a946f24077a4b24d9415f80770d9a0bac9768e0c8d9b49649b282bf1b2a03740d9806526321b343f186ed03ba152c70b4077a6ca496415f92bb01ba06cc06780650c2a18346fa85e31c3a16bc354807f00ee4b5c2058433007200f47088e1b1a760ed426383e28d531a9435487e30faa1b3437892c302650afe06e80651bda0afc38686f10de61f543e286a90da21c04390807703660194001813301ba033c065806500fe102c6848de905624a34270858b080e390a684c0dd1a5d1c366f680dd036601940ec818b0e1a1b343f186a50e3601dc01c803b1a1234be15582c29a13030c06380a71a111c360d980dd03ba199c38682eb06f219bc0e88ded074a019492185490a7636cc09980f902c634ba15fc6671bda03740d980c700ca4d8435286a90fc61f5436686f10e3e07749458d9b05560afc13a827704de3662945c1b3248703fc29d81329bdb1c3417580dd03664bb49218ded26c21aa43ea86f103ba152c72e52439b3e022c06e81b3019e031c032931b263a389492182b1017a11f49458e588e1b06cc9b5935f1b36367c1c9870ca6bf06cc9b580dd00ca022c07f931926161b34369818b031e1f8c3e2870d0d4a1b04381936126be0e4c9b7536180ca4d829b7cd0d25f637b29b6c2c507454966333838124b20bac1bc9364a6d3030c06380390076029c68752db818e) (q (ReplayFast.packedGroup 6 0x249909273036601947138e791b9a0ad40c6818f017a351c68786bd25f6484c3f28df104ea1a34384871aa37b49cc702818901fe4bca702c685265934a606180c701550996004932124e6098413282031c0a16fc69451a38902082400480cf0196031c3328e4908be329c1db8da69a7f370c0c68d3e8e930194099436f80124c841048d2f04124d6c7248009264249cc24081b300ca35a405e86bd0fca1c24197874904c209d41b74749841200241f680cb03fe185430685a904990dbe104935b1c920cbc004932124e612040d980651ad202f436087c50e920fb410380c30196185430685a904a20b2c175838106dd392e00f824c9c9300249908e43a5c64b446db4e418b7e1152710c0c3018e029a6ddc35903b135a6159934c994f1afc3ea875d074e00d40328413268a0fca104c0cf018e1994104847b08ea0db622d8e9a8413033c2f1858b00124c8493981b3018e0194332820906da38ec75582b3083202f435f87d50eba116c1f983af1d450db610480cf0bc6162c0049321018e0194332841f194e0db41fb83f309c20e9c1d7845f1afa07246eb436da4e606cc3ae875f0faa1f1435f86d3017a0acc6e18d990392359c07f84e106da04e2653c065018e033c0d98009264249cc2f1858b0412107c38293431c660acc6dd47058cca1dcc3bc87d50e961d7436283f3017a0e9c1d782b308be38c2340d2731b3236bc15982458a96468a104c207001208246d192551b3d082606785e30b1606cc1048e771d56073420c82451b0d082606785e30b1606cc032841f0d021c146e681c91ae203fc1044705840e002492a81cb1b911a0620f80cf0bc6162c0d980650e0a0734340824581fe0912382c0cf018e1994738854b09321dcc3ea875d07e60e9c1d792de8d0307441038009039e146e92a8d6c848b01941044207801206cc0678065048a366c1038e41039a37d46b485e326aa03fc2c58e491c86107c240820989c204cc8da83f6840f002412280cf018e199410392871c964d54721847b08b63912103c0092642091471082b31b360cbc65392730366033c03286650cce02f435e87e50e121c1472191c31c8a4d5472585bf17a2099c340851b0412081c8cd445385660cbc00980150312114c133470580124c8493982451c420acc0d98065017a1afc3ea875d019e031c3328e49083e1c141f983a7075e4caa382c0cf0b1616349ac424580124c8493981b3019e031c03286651bea178c2c585a50e0a0ab412281c9237a02f435f87d50eba48849168d872512138475183f9074e117a916c41f1b754886004932124e60ab40d98065017a1af43f286db019e36a47178d79065e03fc0c4851924374adc74551bd819e031c332848108fa4d3a122c705055a033c6fa80090bc616942c58245264249cc0d980c70cca37846e9841f1b7611ec9334dbb80ca4a5a382cdf50012033c2f185a50b1609149909273036601943828dc31b9a37846e982a9039a107c2408d5d017a138499447059bea002406785e30b4a162c9909273036601940e481cb1ae21c1473b8e6b083e1384240869d07ed094e0d98dbb017a1afc3ea875d0cca39bc12991c305d639ac6dfc4e125791c6e00493211c4e49cc06780c700ca199401f8203002e098c1d385bf25bd1bf637e8e9708f63a92354c6bb0179091600480cf018e19949a8866b0bd20744004932124e606cc0328245039e1c1405e86a90d761f8c38d8df91c9e0c0c9a44705a6ae0ab471346a9817a4aa435d87e30e3637e471382771be1091600480cf0bc61694990927303660194122922d07021aa415493388d5300249168381039a4c840d9806500ea359c94186a92599091600481cd03a24c843378667074a0de4175824505523892122c009264249cc0d98065017a1aec35f87e30faa1a943ae86d124ea4c646cf4009801207241228dbf01ba365404587050366019495f80bd0d761f8c3b78e1d1c2e1a662a584310931091638280cf048a178c2c58009039206cc06380650cca199c34c8d8d01ba46f49088273006a07fc22f82ed011e36aa908d2731b32081417651bd8cca11f424092808d331c1406782450bc6162c00481c903660194332808b237a1a6492b82ed08fa120499d4699818e199c0ff82050d3146f60458705019e09142f1858b0366031c03286650c2a183433380dd0b5e0fb48e191bd03fe001410282730d2611f493551bd85da11dc704c47d1d3537161978bcc9b77199423e84811cde470c7354705801207240e6866f0cda36ec15b82ab0562368c6e68e271c824c9c0d68d0f0aae1c147384dbb801207240e6866f0cda36546df8e0f05660ab47038e09264e06b468185571c2e1c160c7854b12d1091600481cd048a1b0e36182b90576383a361ce1f056e39e2122c245001207240e681b3018e019433386c31c3e36dc6f18e792422022c05e86bb0fc61a943828e3f04e608349b08e048e0b36dc04581b300ca484405e86bd0fca1c2436d80cf0186031c332832f040a098413a92152442061a361c245001207343618dbb0e0a37140e6868525b5371624281b300ca022c0e682ed0b2a1a142c580cf0196031c3338e6b1c4e09cc01a84089b7700240e686851b451b0e00481cd039236ec24281b3011a1b0c6ca8da31b1a366c1c18dc49b77121412281b3019e031c03286651b764b8c6ca91bd24e6) (ReplayFast.packedGroup 6 0x199c0648471091239bc74d8e3101c2498c70a91fb1c8a4c9c9258d191bae06b40c7895c815719940bd82650566482c28c81c102fe022c03291a31d3603fc0708477017a1aec35e86bf0fc61f943ea876f0db61c243ae8701030602ac2f1858b24263a2c9aa8e1505de081412340ab9d3611dc06480cd018a122c74584190d2602ac130520b82fe199413282b302f614640e0808b00ca3a6c0708477017a1aec35f87e30faa1dbc3ae87012416178c2c592131d164d549468e14a42711dc07080650832126429b83f6a417022c28c8e9b01c207040328477017a1afc3ea875d0d7a1f9438486db0d761f8c352806f019203142458e8b08321a4c13080ab0306392600180788d2701940ff8015040a0fcc9a28e148157062c13a80ab013a3462132c5190382022c724920f04ca1a4a724c6671d3638c423b809324c609cc0bc81ff1c91060601480d082ff19940bd817f0a32484c0c0817d0012199c8d18e6f06fe0dec17583812616375c9058e58a42714640bf866502f60afe73792cb1cb105fe28c817f0116199c19782bf0412024c931827303fe3924907c667012609cc01a86650912117a724c0651d163a6c70a848b01c211dc15b8d798bc6162c17642bf865e05fc132c4810a32022c332817b02f301943338e311d36024c93180e102f1081e2d785e282f70254244845a82f309cc20c8e15041a0adc6fe80bd007e485a004c17901c236bc6bc8265019e4adc10381cb0cca199c7248bd100121a140bd4009819e00240bc80e1057e35d47564e49840e072c0bc80e11af20cbc7384d79819e00240bc80e1057e35d410381cb26421c6a6bad3551d1d351e2708d889a5f39c4200c6851d590db63428ea4857f081c0e481cb02f203840049321057e38cc13286650cce39c419784e1178909960bc80cf01c2031c332851906d9081e9a5817883d3082c149927082f30024067866502f207a46d491c326aa39220f4c17900124c8493981b3019e019413282070392072c6a68d47017a1af43f286db0e121d9469793550cca34bc8e1871b0a36100407f8189065e0cc46548e6f03d2390233fc67f2335146e6c4851b1cf134be6bc8e2f1cd6146e07f832f0311061e0c2818701fe0cbc6b84453800e01e2200cd711afa114c720420780124c84200851b019e05e46a6868f056a081c92a8e248803146c004820702f2351c132932124e606cc03280bd1a5e4954347920f1aea19948e18009264249cc0d98065017a1af43f287650d761f8c35282650802390472c4401819e032c178c065074e001c1788400a41f05e472a4d75801235a69908e249a5f1af43f287650e121b6c93981b30cca34bc0c3818500261c6c1978e6b1cf2470c7208e6e9a5f06cc06180c703161c6c6978685259e3732697cde31cf24854197827503120044130471b9a5e389a28dc00902f2351c99092730366033c032851b1aea1de40e6874b1a9a1b1636280bc84cb05e413281cb06de35a438d51a38a3235f2715c5190d3135a600480cf02f2031c33293550a324d3a6a6cd4d05660ad473593551cf135369908e271c5e4d546b44ca79ad238aa132c26500124c840bc8209194e073c6ba868f056a351c93981b30cca14646a691c31bae49146be4d4d82f2002499092730366374c9228d7884cb05f40c58009264249cc10381791a8e06cc0328209194e073c6ba868f056a02f435f87d50eba1af43f287090cca14648d191c31bae35f40c6818f1a9a346497d921304ea09928d1c519019e486a6bac2070012073c92a8179019e4d5472a4ca7801205e46a39321194d351e067933f26aa11dc7474ca7841207341b782b324e606cc03280bd0d761f8c3b7851b06de1c6e28c86850d331994907451b82f2002406793551ba63a5434c8e8e86df199473591c30a3239ba104c5190d2505e6004932124e606cc0328209090205e46db8d9923460ad405e417b8b7e39ba0bcc66506de05e4333817b17a248dc10483ed0c2a18340e7868f0baa16a45e7417b86de48dc240820900124c8493981b300ca073c347817b017a0ad46ba80ff1acd05ee0bd836f194d05ee1b79237090208240bd8d751a8d0dbe91b836f0412002499086650396389c73c871b1ae2138473785bf0a3231a20bcc179246e12041048009264249cc0d980652462146c05e8665039e4884347451ba46e0dbc1038009264249cc0d986bd0fca1b6c0c280ff0a3635c2918c179246e12041048009264249cc0d980650302329c6ba80bc9c57389c15a8e789aeb002499081b3019e031c0328665039e1a3c15a8d6709c214643a48e310da6117c3e283a7076e1d7c1f884131c55329e35f87d50da21aec3f186ed246e081c00481b300ca199c0e792551b92329c0ec92312631329e91b84810012033c06580c70cca14646be845f194e0edc6ba523786de12041048009264249cc0d98065039a389c73c82b5017a1af43f287650e364a14737471b80124c849398481036601941b782091cf2389c15a80bd019e032c063866504a7117c65383b71cd105e61b7820900124c8493980650cca05f40bc871b0392072c6b88e271cf2138415a8c690b7e094a38dc2090e361a3c0e68009264219946a39221856a359c27085d918d1351e38d81cd040e002492a8481264249cc0d98065017a1afc3ea86d11ada13843a4471b83160dbc2408209040e)))) (q (q (ReplayFast.packedGroup 6 0x5e433f84770a36383c73581c100e6470c7378d250d8639e405e86bb0d7a1f8c3f286a50eca0bc46e24d258012178c709858b1cee389c21882b11c35146e33f8d250d86146a70ec0f301a1146e04581bf00ca02f471d842f1c3a1a140df808b01561af43f286db1a6e146c0a88eb29c771af43f286db0d761f8c35281bf0156022c0328e1d065e39240c44e1d8d0a38fa692c1bf0156022c00480650cca199c10385e300e6470c2c58e131a4a3874703843105660cbc05e86bb0fc6499c5e24d25837e02ac04580090cca199c15b8e1b08623a8c71d8463065e349446c80ed01a1386e03280bd0d761f8c352807b000a0bb2709c667012609bc681c2c701a119fe0bc80ab0116019433284711a0632a473581c12386122c73786c31cf202f435e87e50db61d946e2801307620ecc0c48d471c4e0cc433f4e1188c6343a6e2ce411aab389c6a3c463264e343a681c17900ca4c3c0df8471011612242458e8b1c260adc05e86bd0fca1c2415b80c50192022c23084631cfa345499380591c5e38440544179811601941f68475083205e410386c3038202f435d86bf0fc61f543b7875d093214ec6814d3b9c3e164475a4d378cda155c05586650cce378c71f854b1b89340e1f683f107ee0e9c1d7922125563a920bcc41908ea022c03281791c1e07046818e790d86165405e86bb0d7e1f8c3ea876f0eba126429d83f69a0711d40458065091239bc68191fb0b2239da681c75d0faa1afc05e846305622f2668793271c4d05e620c847507da0af40458065037e05e4361848d017a1aec35e86bf0fc61f943ea86a50db61d745e48d031a6e051403c8007007a482c6aa85951a7534de06680ab00120194337866d0c32183492c8143062e052403c81ab007e34da681c08b037e019405e86bd0fca1b6c06480ab0cce46f46a3827309c207fc7228d6297931afc3ea875d0192106423a80650cca2f220bcc1bf08ea022c0328d0302f249c405e82b709c2135c6b181511c3549c60bc841908ea1aec3f192678ede499629d849882f312240df841908ea022c03281791b0f019435e86bf0fca1f5436d875d24ae0fc2681c489037e11d404580651b0e05e605e82b3056e05e4703932708c6340a6c3c489019a106423a83ed0156002403280750cca186430686670d7a1afc3f287d50db61d7492b83f12416361c92c92630286111418b832117720d7c5f14d879b0e16442708d629b0f13846c35263819a186430692590286055c18b5259837e03240458667006203dc0838273031206141978d3ea4af06fc055808b00260ebc0c4832f02f148ee05e9279026548de1d383af24423a6a91ac667036a4ac46e69231861e0dfa916c0ed242d4886332845f812a117a90bc07101a1485668e93271c65081e30a860d040d484e6ba9355093210c474a417f837e022c0bf4d7980ca35e2229c06508a53916032859505d938fe35d87e30d4a4d849b14df585de48d21c2c3851d1611cc747438588f611d474d417f81fe0bbc95e40ab815605fc1c28e3f1c8a03740708e71242a37d2722c0ab1bea02ac99f808b03820e140bf8e451c7e39e415a8065017a1afc3ea875d242639c4744d2551cb938fe0e0808b1c7e03842004e3f85661a1499f8065017a1afc3ea875d0cca470c74b8e3f1d5939167228e8901ba037c0708e711c8e48569258dda9d1302ac6fa80ab267e022c0e083851c8a39e415a8065017a1afc3ea87010eba19940bf91c31d12484e33291c30012199c71f8e6b06f60e4c72a4e899d1e0ad400480650cce385c73882050b2a0dfc17582469c8b02ac0bf83850382022c3428e4501c23ab2722c2b30cca470c04a933f00ca02f435d87e30d4a3a241db845c8303060422f4e3f80ca106404a86650a822f261f883a708b90e16055933f0382022c00486671c8a39e41c293210412389c1bf837b1bea484c175830f0702492c6b38dc301fe138498592bd02fa17645e443859c7e05fc33280950cce0e1273cc68f1cf138fe722866502fe470c055933f0382022c0328e3f1c0e389c15c921325361b44004866706fe0bac9328d6725963892744c0651d2e3a24020841300f5484e06f80d501c238cc72393271a393916055817f0d0a025433286671c7e0e16139803508b905fe05585191d4a0e1471882b5267e0704045806502fe02f406e80df1bae391492586851cdd05fe05585191d4a0e1471882b50382002403286670d7e1f54368870106da39bc1bf82eb242a05fc70a4dfd829e39621c2c0ab0a323a9499f81c1011637f490983849bfb037c06a8e45264e34621c2c0650cce024c93182731c2a009c01a81ff041a0ae46fe80bd007e1aec17687e30b160e14955521580ca4872909c0c901561464752933f0382022c032866724c609cc70a820d057237f405e803f247547ee2398065075e47ea905c06523f710641f9417f861e4c648d1417b81be12042c8922c815719940bd92b502f605fc0558519001219b43338e6f1d360dec15f924b04ca155c6eb86938a96236a15fc66b0bdd09968e98393241905ee0bf80ab02f614640e0808b001219b43338471091612247458e6f057e3a6c1bf91a301c20bac07f84e10a724af45e382a90aae492c722417b8a320704045866502f64ad400486671cde3a6c718837b01c211dc049926304de385416291fb1c8905ee045866f0cda) (ReplayFast.packedGroup 6 0x1ee03d930e815316fc6b3407b8156368c0558daf00f602ac08180a90d3211dc340469981562a1a340c07b0bc6162c3b280ab0012019410380731c26071c6ca82b7242102a61f68475083202a410341038122025467d84631b5502a605581c726421d940048065242e03cc3408d8c80f702ac054807b1b5d02a6245869c80f7122434c808f02064c8420c80ab038e11c406280c90eca01946cc82b3017a118423186bb1b4e33ec3f1805901521a94162930100f5040e24481030d31329e15b8e06820702ac0e384710eca365415b810316cb16446da4a87a6aa36a23b2c0ab01c236ba386c2ef1b7d1c163ac86a48d3b02ac6d44699815636aa081c065011e1a748fd40ab8206037c0708e470156040c06e8dc88d1f383c73c86650c2a18342d98e6b0b2a323a345d25b0eb502ae08180e101aa037c05586650cce391c7388179242910065b2870c84cb16fc5434187865e0bbc5ab4179865e28f2081c2bf02f2040c238818704ca35d499f4265830e11c423d92b71d35061e238847508f211cc34c93552435040e0e0818702f24c84045800900ca199c081840106fe0bac18782651aea1a3c3458e3284cb022c0328e3304ca1a2e15a80bd0d7e1f54368806526323602200c103030e05e41b58d751a5d0dae13286851ce10996756848b1d1d040e0c381791d12061c738808b02f24c840c38103080201942f18e330b1639c491b8eab0566107c94a4103830e05e499080ab00ca040c73881870801040e04586650cce122474d8e71195a040c71941878382061a129c54b1259061e1298d690012199c1bd924b030e02ac33686650aae2f1413282c5126e096c43b4253811601940c3817904a6353405e86bd0fca1d9435d87e30ede4c8405586650cce0dac3828ca91c4e39e473591c30d1639ba1b5c18702f24c8403880ab001219943339355242639ac717854b065e374c46c8e1c84a7061c0bc932100e202ac04580650cca0dac65380bd0d7a1f943b287051c4e39e46c38e6f012a094a382c18702f24c8403880ab00121994333870501e6034470288d88e0b1a1469b46c3865e152c6e1436b8832061c0bc932100e202ac045800900ca0dac22d8dcd01e6034404880952516343a22dcde104890dae0bc81870bc6162c99080710156022c00480650cca199c22d80f301a2025446c86c306d602f222dc4190156022c032866d0cca199c2ab87051a4a370c05e832f0d86236422d47058cca152c9a1892d0e09061e0bc93210012199c0c3835724960dfc92a923505d60c3c6558dc50d1e022c0328e25056a02f435f87d50da24c646b64dc589163952655c18702f20024333837f061e0d5c925923524aa4c846e28cab0d1d361e1d78e409ad305e492a8d6899571064055808b00ca361c15a80bd0d7e1f543ae927b0cca32aa6e2c18702f20024333837f061e492c336855706ae48d499080ab011601943328d871b8a02f45e2825d190a14ec6344bc58cca199c5e6853b17893716244818702f20024333837f061e0d5c925923500ca1afc3ea86d11b8a35f407f84e10265371635f87d50eba10640c381790012199c1bf830f06f60314064807100ca0ebc8fd83f10b1613842318e4b19ee0b140544d878cda155c3328dc31ace152c2708c628d1716fc6e2868b17a1061e0c3930e995731a42ea83f6830f05e499080ab0116019433286670912122c0e081871cd632ac7178e8b02070cbc1598bd1017a170434186bd0fca1b6c0818188830f022c0328d87017a061c70482b31c9d38260bc9321030e38926f0c66d03a2152c2ab8de09b0f061c20c86bb0fc61dbc24c84890832393c29d8d86830f12240628179264201c4055808b00ca061c05e85e104a20c0c3328e17056638246b84e178cca359c704c4e114e934966e682b31b85061e692817908324c8403880ab0116002403286bb0d7a1afc36187e30fca1f542c5876f0db61b4412882eb060612642a28e09073a07f40c59319030e359a704cdcd1aba13846c34d2582f24c84055808b00ca19b40e885571a4a02f42a58de18cca199c5e68c8504ba0dac7134d2588321aec3f1876f26851b0e35f87d50eba1af43f286db23f6482c92b8e6e82f305e423b8d2482f31b0c0bc866700120dec055866510a609926bcc625231d1b0e36181790cce00241bd83931cb91b0e0e081790d861a3c333800906f60e4c7068dc90012199c1bd83811af13726004866706f60e4c9258dc89af3022c03282b9017a1aec3f186ed0a960772361c00902f2199c1bd83930d863972686d27701791b0e0bc81c10916199c004837b072639540bc866700120dec1c986c31c1924ce158921c8d8705e4244866700120dec1c9808b0d860ac472c866700120dec1c984631c4a4c9c68646c388320024333837f05d6019405e86bb0d7e1f8c3ea876f0eba1c04361920b002a091a361d24b0b224d0c6f0417982f21b0c73849319cf2383c33286150c1a0fb42ca85b3126224cc06846c382f21b0c692d33f08e2199410391c31c111b0e0df808b02f21b0c2008009040e01cc7098e171c660adc1028d788d8705e43618400820b06242e0868302070414081919a8d8706fc0bc808b00ca12242458e9b1c2e3a3c1d782b7017a1afc3ea875d0d860fcc20f8eaa8d871644755467f8ede126228dc09301a10bc619788d882f302ac04580650cca)) (q (ReplayFast.packedGroup 6 0x5947274207820639bc738847300f639dc10383ed011607246e68a8706de351c7078069001233540d980c30196116c2058423240a39a20f0c5bf16d5040e9878207011601ec0d980cf018e186430685e30b16040c70a8ea300d20adc0f0831f1afa03fc1778209040a497c12342098cce38c413782c51bca28920f0ce9b0366033c06581c91bae32ac23b80bd0d761f8c3b793430816108c9818e80820701ec06386190c1a199c081831f092e18643068103063e01ec0e782090b8207841628d2884130dac129832f0a2e14641778384820701ec06386190c1a199c104932704de0b140818153062e1702104c07b0cda07242ab820707da0db4178866d0aae19943338e331b8608242a58b9506d22f3228bc6650cce145a1b6c13f00f50bc61978b6484a738cc2318d06840f022c03d80cf2522081c37e836d1cde383c73c8e6b25b60ebc2ca86811ae203fc12985bf1c4e2f2498d8df1008a0bc2129c0cf040e094a340ce0f019e081c73c8e6b0b2a183430a85b30cde19b433281c91b9a146434785bf1c4e2f24993818f035a276a1b6c07b0d02033c103836c8d0318643068681063e01ec0e7851903ca1002340c60d00f6033c103866f0c3207240558153062e0e842e0c5190801145e5ae845116ad0e16366840085e3005c34687e50eb64a2203dc07b261d02ae004868519d901ee03d9327015636ac0c3c6811b5d02ae03d8187091609540558e6f1aaa39c20c3c667012609cc0138e128157022c055807b0126199c1399327070a0bc40c385171c2a35f47458e9b1a320adc17780ff09c2036c95e45178c1a186418f86670126125e1378519058a10021b5cd8108c633da178c0090206337a0c3c031004e18643068153062e050a081c00919c6118c658407b80f602ae0e081c71b4501ee004807b0156390c081818705e233547378e790b7e393c0b283ed06de1af2178c36d065e1864306831f0cca199c178851917a202a42df82ef1c3d0bc619786650cce14645ab4187820602ac72181871cde39e42df82538a321a3a0c3c60d015618542d981031c86186403d831f0cce0cbc0c38e151afa3a9495582ef16b5061e08180ab05e2390a082c98f06c2267a081c71b01571864306807b063e00240558da31b5632ec6cc8daf00da03c4082848b020504166ca8d5905de4b8c2e08ca50cca199c6d484e116aa2e24341832d0a2d02ae03d8105015601cc24586190c1a0c7c0c380f101a202441298e6f1c2239c2129c6650cce0cbc45c88d911c2468c22882ef1c2902ae30c860d063e02ac939866504a639bc7358d7109c2146453a4253840e199c197825306d6468c28c8e151d160bbc2708b5486d710040fd8bc484a711c43368557178a468c28c80ff1c2a3a2c655870c830f1864306831f001219943338cc9196e33548d08186820b1864306831f001219946668e271c62381c6b3806d01e20bbc082848b01a2232422888c2820b359c3328e2f09c214645c4407b84a601ec7218105029a094c03d8e4306d61a4c1f684971cde0dbc36dce790b7e1af66e6866d0cca155c738854b1909125e721868507da38ac33684968d2704140a6860d0c2a16cc08280f10cde19b433386931cde383c7358e79126216542df8bd902fa4a744f6469386da0bc6342860d0c2a16cc74b851905e1125e2ab86931d590dae03d8253020a053403d8253091a0fb424b866d0aae199428c836b0d26373473c854b0b7e3212349c6650cce0cbc3428bcd0a96378a24bc36d1cdd0bc63328667065e1a1469d8bce820b0024332866719aa337c676832f0b7e46845e8407b84a601bc004807b01e60414068814d19760024332866723420bc466a410580f60024082814d1975041603d8dfd09164a44238807b04a602ac93981050fca1af43ad80bd029a1464245929108e2002433686650cce33546718cdd065e0ebc24b8bcd02a2154a24bc53b092d04160a687090db614640048cc919aa3284102832f020a099a03dc06f015600243498cbb1b5e363407880e500f6040e08180d08d27094c65482070cda155c1f6806f0012199c65691a106de1464078832f1d36375c34980d0995b19b42ab806f001219945e2832f19aa39c46e680f10a9624b40684ca984a602ac03d8a87195232ae74d80e51bad32a6197866d194f155c5b2c5191789125e24b83f0950f39c40728dcc8d3b002465f80e519c5094e129871a84c34a740534253801233340a68e33001233340788d991c6201bc055866d0cca370c072807b01a2155c28c8252815702ac15982b11c1d02ae6538e2680f7122c948847124e602f403d80ab0d3a0bac13092e31b4636ac22884008ecb146472c426188e2122c94880bd0d7a1f9438486db0d761f8c3b780c5059609d4130832f1ce237347358e77082e4d0a34ec47109164a4405e86bf0faa1c0434e8d951b5208145b282468d3b11c42459291017a1afc3ea87010d7a1f9438486db09164a4406282cb04ea09841978e0f1cd639dc1028591048d09861308011040a062428c8e14815719b42ab80090cde0e8497e800901560024197815323422f12055c15319a901ee36087c50f321af43f286db08e2389c7188d991c5e38cc6e185190a96150c26b92631c6d002615f807b01560024333837b0726367a34cc275058102a60548d888a2f145c8cd407b80f60afa340c46319f5) (q (ReplayFast.packedGroup 6 0x1a4400b468d8d1a005a344c689002d1b0603489328d7f03fc35ec06724b91aee299872a8d3b18ac96c46938c92196a347c09323a11986316866084d7024c13540ad812202b22c1c62f0b0519ae0389190849701c41254459812a116222ec09508b9093e038824e849b01c4126425180e20942139c09304e509b6049826c84e3024c13843418cce0d02266c6310999148e33285228a4b199429245218cca1482201c0730805050e0378142814b024405245818c5e16022c4c62f0b11161631785848b0f18bc2c344d38c62134a267c631099d132e31884ca89a318c4268408580da021232ec62d0cb9197e316865e868f199c1a343438cce0d0a19fc667067d149e3328526880b01cc202440780e6101a022c4490089181632491da8baf0ef48d5451780a2469224bc071230911560048ce68813002466f4401801233721d9c00919910ec60048cea84df09d411742618f961c52129c0df255d06a61a7829e834f06a433d81a6847308e40c7818d1ec108e67cc81911ffd061e0df806905de4c6205ec073081102ae98386de814f19ec1cf404580f6199c02283791bd24b8c03d804525da367c022866d00f6492c28c92ed0cce0de47128557058a19945e2825b15aa01de29d8acc808b01ec30c860d0cce011418d81cd06f637a403b80450156029c97140ab8c1a186418d807b01e20244026924b0cde19b413040a7830e19bc336807b249606b403b860d0c32011418d8665014e146440e81471a65029e03d924b2576070428c807b0c1a1864022831b039a483403b80f101a219bc336924b035a023c33286671c4a16fc90f848b0a2e4a440a38d3313460974923407782f2011617592e300ee01ec925932f256202ac04780a726364c9c9158275008a057c9608d330da21f5436e8187011e03fc2288184808b002465d8cbf2342330c65880ff008a063c06b809f030a1ac4054c7e30db1029e03d866707260dec063924b265e4ac433680a7015202f4158825d194e365205ec23904a502a6333807b07260dec925932f2562031c0538077011e02a411c80bd257508e6333807b07260dec925866f0cda48fc13740bd819e4ac4055849702be4b0436987c50d82175c95f80bc815319bc33686651b32370c28c816b02be155471b81ab1a7e15244eb40a78012332466682b10b7e029c676407780f6199c1c9837b019e030c925932f256202ac15e808f06ae19946b18d591aba328c03b91a308fa0b2c13a82391ace02a41588c0304c62f44385870f06620e1c3ea879b0e9e1c043b387eb048e11543e7863d07620ecc300423980f64cbc1c98d592346328c9258d5d057a0d5c337866d0cca4c9c0d68cf7031e467c4d440a9811e359c05482b10bc636042c580e50472091a1b7c0f902610db62b98c6c8413136453b41e180660fa20bcc00919a102ae03380691ac5029e04780690012199c671869d08e602f435f87d50e02029c12381ff040a09cc66640a78012162c2f1848b19d6164466e407b80f64c840538dab1c860e146d4847b075e02ac1b7932124e6368c6c681b9070a36a40358d990566366c07180bd0d7e1f54368875d0d761f8c37683830cde0e8c0048cbb00e2186430681e1041605e4125824d0632162c0ee815507e60fe42768db283c3366c9908d990cde19ac6c8829f04ee27da0bcc3851b5201ac0048cbb00e2082c125815f02a60bac96a40ab814e36ac03d93211c860e146d4847b1b4636641598009197649cc6d78db5082e02ac3028d8c815701ac0dc80e50489029e0538e4f014e0db40bc40a782f202ac0538165029a186430683190eca1002053c1790156029c10440ab8d261a3a053c1790c321834361868f015605340b283191cce029c0f08e58814f01ec0bc86c3264202ac33786bd0cd61b34152804d01e602440f680a68d9b03cc36682ca8d7b059435e46cd873a03cc03886190c1a053418c81e5049609440169311242d1b0e03d81790d1e1a4c302c16501e601c430c860d0c0a007c00d824b049a0c64988861783920342302c6150c0a19ac35e8583070a03cc038866d0c32183430b814d010a0c640b381590496133421e803507d11af603886190c1a481c0a683188d27002419786650cce468451e468f80f605e40049321199a05947124683841608d2340c13d0221170610582328a2f125c6ed80db19fd125e07280d71a39116e20b929482f301ec9909273038205e47378e270a321b6c23e800919aa373499083851ce22a1c7358de10a9601ac05e86c10f8a1e642a184e109ae35c40aa8e7482f301ec99081791c620cbc6eb866d0cca199c2ab8e9b0a962f342a08bc682f305e403d438589164d520bcd3210cca199c1c28e330a3205e21c2c66d0aae4c8433286670a3228f43618a8086df367c004816519750db6004816519a90dae320919a85e301b4028808483c3199c19781e080f701ec15f42098cde05941cf42078d8202f2081c153063d01ee03d81031b4636ac1038e43264e061a103cd95056e01a46d5808f0366033c06386670bc636bc2c5847304124c9c1398cfb03fe081a104cdab1b5e11cc06785e30b16023c6ca8009197606cc10480db01ca33ec1788d8c8413366410282b700d2002465d80bd0d7e367c3ea870102a6091c1778d58840f036c17641038206081c03d8209039d0bc60ef826f809a3882104c00919aa) (ReplayFast.packedGroup 6 0x46866f184b69fc73f8c0c98f7ea32306340c78f5aa31f421c7dc819120194616109824c9fff4b5c91981309f3329b41e68a589d6b17548fe4eb384b61f9c39e83329d5b086410d86209d4b023415492e49d47082c1264e9b81e60e741654e9781fe3922747c08f08fa1aa2744c63d0d0d3a060798e7d8396034273cc48b080d39de143820d04e139d62b085789ce3118c2308f5c9cdf1894735d2f1095533ae67583f09cd303ac7b14e6788ea106467583f68e0716fc38146b984f2027c35c93128fd71d94369404980921faa72cc52d035d395607c80ff1e99392e34686a69c93019c91d4e47837a060c99881329c8b017c01b4e43840609ec9894e418ad638fe32686209c77120c2c683f29c6f0314126801f0109384e2438e129c6717141ab8255067d38c68ea87509c5f0dc416b833e9c57143c8d34e278a5e1552712c49d09ce12e2710c50f1c3f14c42aa4e1d8a5e19f270bd1e10971385625384ca9c270ef42014e118dd60662707c76b0f7938266f184bc9c0f0b9c2fe85789c0b17342f74dfd8b9a19f26fcc62d07d70d4c2e7867c87c30f8401083ea9be30edc1f14de9a3b6183c2c14de5859e1cc41714de38e961b4a6f0c1d10aa9374e29584a70999373625384d0866f0d7c19b4dc98fce1c242e34dc589ea195a6e1c2cf06c20bd26dfc6cd0e3617221dcc61b0b06160402f83b907c51c4e38487129b6b13ac6cf84b89b6714b42914daf8dd21b4a6d3c3d92399368e16682e49b3f1d2c3ef86569b371dfc25c4d918c6a195a6c6c7d90cad36262b48567006d361e25385209aeb0d2c33e41f3a5ee0e220f1c1f303c603426b8c5030aa535b627286569ad313946b3c1290999358e08e81989abb13ac6a04d598fce0b4439e83389aab0b142f54d4d85a20ce26a3c08f011a34ea6a0d2f10cad34fe045808903ae065a69dc5610b9134de24f851c9a6701a43b09293244a4a6400682409a5f024407580d09a5300741174d25876a10d48db4b6b83b22dac04f4d1d80b248ba68cc1c1038e07148164d0f80ce13843cc91b502713436021806701ae341c1b7926f0d61341e0c9809e99f718bc11a4ced87e633ae382807899cf16342ef4ce38a1a156266fc09f16d6076a66ec059256517962f2867c8b43166c2d0862099ab19e42f34cd1852e19f2666c5330cf90f061e083bf0c41332604682b3249d330e9138240830f0bbc0c39239047d32fe1dd83e287370e6c33e4cbb84024d84913823e996f11dc3544cb180de07340684cad87260b2a655c3990cf932a62178079194f1abc37c8498994b01549594bcf86f60df41a68bce8fbb0ac4102808d00d24a6497292c924a61f7230bc06f0c2d328e28a8188994300649174c0380aa48ba5e6c0ed00ae2f325ecc32f037e060a5e8c37d179f0b5c8dd4bcd85264aca5e4c3a907e12f1608381429713017c1f14b6b8d661bba5b2c241002a0fca188c311061618825aec6c9023d2d5e96381da96ab0b441994acd8d9a1c3c2364a8785c61ca43a7838693b715340ed49a98266267e8d98016931f0ed48db4933876a0f8a498c62d0cf91fde33c85ee8fe7152426c81db261204ca3f8d1bf04811fbe099926f0d8d1fb627081388fd712d408f420f841e08ba3f4c3b501791f9635c809e8fc7009c11747dd847e099c175832b06ed1f5696280788fa7122c1da84028fa31a5439347cf87520fca3e6c19d245d1f2e026922e8543122c068429d854219e414e47c9a35e15e23e3c09f0d6a1f16962935c8f7f0ed41f341a18cd21d541c4419f833e068433e43bb87760ee431047b983821aa23dbd35d0f6b48cc35f429b80ae0a6c959471d8e661c9a381c2a904ee080c38e82628df7089c37d870a863b1b0438191b30d7d0c5618a861306391ebe0e0924485db01a417647a780d234323d2c05d235105ee155817a8d3701ac34d47a1836e49b23cfc08d262d1e7623b93428f370ab46fc417f856e05fa3ccc47d25111e4e0448d4086df06dc1b74749836e1d223c5c47524151e2615892a2801300248d0478380b608ba3bcc42f2371198e316866280fb019403e407980ca01e203fc06500fd15e631385788307022c0c1423f80d208fa131c08d04c5061604581848313022c0c443f580d60fd21f9c06b07e5027e044809e87e301ac1f843f980d60fe21fbc06b07ed090e0348242848f01a4123424180d2090209cc067027104ce0338132826b019c09a413780ce04da098c06702610b9e31582e685cb18ac17242e98c560ba225ec629097912ee31484ba897318a425c42e38c560b8a133c08d04cd195631286548cb3189432c44b78c5212da2bac6270ae915de31385768edb1f743e847378fba1cda3b5c7dd0f491b463f586d08d231f5434847678faa1ed23abc7d50f111bee3ea86fa8d971f5436546a98fc61aa2344c7e30d111d563ab87548e8f1d5c3a347318eae1cc238cc7570e311bae3ab86ea8ecb1e843cf475d8f421e4a3a5c7a10f051cae3d0876c8dd31e84374471b8f961efa38ac7cb0f5d1c3e3e5876a8e1b1f2c3d346958fee1a52384c7f70f711c063a587c88dfb1d2c3ce46f98e961de2379c79b0f8d1bb63cd87b68dbf1f143c546db8f8a1bca346c7e50d191b663f286f88cd31fcc33446d38fe219a2368c7e90cd11b363f786688d871fb433446018fa6180234ac7cd0c01005e34a80168d23))))) (q (q (q (ReplayFast.packedGroup 6 0xdfc1b4910884af0e4446d839104ae205412d80950ffe24da12bd2070a52025412b4815818e024c1bf910881330264435480d813221ac1c8880d102a24b648b85391239231604a88c18a5a149245fc6490cb9205640a889d8a8214ec496488d875e4932437c02d049520561c8880d8cba201e04a86110a4d0d9e04a8807118a0d9c4619235117e18a4369874b11823894292852d101a0474446436786ce2312403c09911960e444038859101a05f440a886e900f0e4404a88c30fff14a412bc5210c22029e287865e81330e4490e8095100e026444e80a7101a23147bd825711861136294852484af22fc3ff86250122021c049817d0cd21f9c375878d1a6e02742268f791ed606640cb82570236045c4cf836e9ef748d446188db82fa2056048809d1ef9029e4038625014e0b5440a40a7900e02641c8889d014e236c04a8091013a3df4292900a91b70b543128827102b0da475940a78722201c04c889d012a024c46d85291ef6096c05388151039029e16a862504b63acc33483570e32029a7bdc80701320e4444e88db0a52402c80448db8722208404e809101263ebc7bd8f7c913b216446288db11392506300874b096d236e42c8095012648d4496894104b62056228910a8133024404c881511b621ce1a8887291b7026440a9235103a14dc40c481591b6151444e88db0c7618947d88814913b0b54312809106a207b40d681a70a5a044c8f1889c91b715143128091101a0d4446d91bf117e1b4c3a581ed035a069c2968113246d236e1a8809110e714cc90d409990e6026445f923511860d9e29b88c0813348741c88099100d029e053809d057a0a0204cc63b0c4a0254048808701261b443ec865709de249416a825b1d6641fc81f8faf22160d9c1b2809908fa3a5a43ac5d30d0d21ce27a86250da21f642558838900f0e44437887510e6236c403863b012200ac00d8fd510f621b4096811d03f63fdc7f0818f1eb1402604a80911efa422c231908c9fab18947d8c4f51a81236e31d835110b221ec46d849f210214b443b48db89ea025404886570fb21f7c3be87651faa12dc0e8854f08ce11847de487590de0e4490e8091005a48d443b824b11b621d4437921d018e05f4815907905de0dfc84348dba46a21dc16a86250a66201c0be902b20f219a417791fc90eb201c1a888da87230c9c43583911f623ea4437900910e9420604a849b093e148443b4875900e0b5431d862510ea21cc91a887720ef05f4334874725a521d6403907709d621d283bc86d023a41d617290298e621f8432b500990de18ec1a88859121e21ec43984f50cae1f643be81ed1fab02440d681a70a5a044c91d88769f3f3e447f1832f1f3d3ede2bb8fb58e1a1cb27d8c39110e23ea61a7809101260b149094fa3859e0b921c8c3911075243e048853311b704a40d7485986a202448de439991b64bc425584ef11a90e567f8818f1ea10e46193886b243a024404991a507220e6440283951f22481491a885302fa02747bc4395900a0e547d8817d10a614ac2949205109621640b48fa909ea3ed21ccc391243a0c9c43591a5005a092c13a825b07320e4c74d86251192209c4878f9f02260274708ce110cd13e7e0488fd51fc50e661c8867b018e0e641bf83a29ef7096c487c6251192402c31d852b0a52243c6a0439984ea024400d802d072a0e641978f9f045e3e8a1ccc275003600b47bd4391a43a0c9c435839907213ec6016824b012640a483b908105de20e21ccd1a507313ea6048809320123ec40c888049f3f09ec13b8fb687330e54016824b100a20e492283989edb46b434e43998122024c04e8fa91eda0bbc7d84391864e21ac8d28275248e006c016822f07220e6492291d10b9a3f7c7cf8804a0e71f64394869c873349141cc4f7b9ef608bc8394399812a02440498f792106118c84243918122024c1cc924b072241d47bdc09104f609dc7bd4391872220140be909f21aa3e42925c3910732201413a801b005a08bc839817d1f3e427c86ac32f1fc53e8e7d1827921a9427e9028ff5a46a214a7efc835044621727c8c0931fbe3e440c781911fe93e467ef809101263d540c68f909f3f02440498f9f031e427a8e8c0950cfa18248e88521100a214c048817d19f234b40c98d8aa48f031c04a837f00f5491612d8866a017402c41351bd8a6207d40d651a586a202440f691bd034e06b408981290a5a227497087310c4a19a244ec625115222748d288a4a47f11442e1523b893e12e291bc4b9093e230a91ac0951b0f14ac6c3522b88a21722913c4b9243f0b9483ec7310f0941d67bc827d20f941ce04880931eea41cc13c9074a43707b40d64fd5a4360bbc7ea902703263daa90ec0c70056050a90dc09120ca3f740c98f76a42b33ec15252138b9e0a8a908c71b0e854836366870d0ae93f7e04880931ef2419c0c98fdea4171c6c2e2520786d2230a8c8c2a5003600b411a500b82fa24da7f1c0911f273e4c7f14ff98c76481a7dac09101260cbc7da819120153e4e8c88ff903223e4a7f1cfe320d1481e17a86570d421f82902c02b003604b28fec747066947b616891e2a3a300ac00d86310259473648384f51259243e48784f5128146fe45f84f5118946f60488531237307bc0d651ab8c760b541ac91eca35304744484f87832606347c351a589ea127c8d1cd9b0d85) (ReplayFast.packedGroup 6 0x9d43f190a126c20804353868d0d920f2408f90bb09660f8a34cc0731f2e035401e87c484a701cc77240a5923201cc365849116ba3b9448c84910d9601cc5ae818b00e2429412986ad0e460aac06f80c100321a640524b5d80e601bc81a80f900e2429412986a70d9200f4205811f096649c41e590ba8d972d74249849108621094650891901ba00f420580730052006466880f9036e076c37886cb023e12cc1f1916499a301cc037905896bb3284248891900de01cc82b80f901ba00f42058029003245d4215916126ba0f8c35384b316b9328648c8073031a425448c818b092210c40c9807319423f223f7c6b3013d1f8e00c87e2892301b4039806f1dba246478c8cd10fde3bd40db80f9026649f43788f3b01ca124c0ed818b03263b04036807300de3b740db80f902661b5439184911d9a3c3a248c0e500da01cc0378edd036e03e4099927d0de201c4783808d0562392424881db031a3bb2766c0c10032029413a807100e601b4783828b1e260aac07182c08fdf01cc03687ef02d23cf23f7c06d00e6102c01480190fde12cc25a83e31e5d1fbe03680731dda01b403987ef1d82030400c922f00da01cc0378edd01f206f409986cf0d921fbc76084e50226062c08f80471dfa05bc060829b00da01cc66d8401033d1fbe036807300de3b7407c8eed037a1fbc7664cd180da01cc79d8cd10ef23cf2767cdd307c53b360218191023d33467668503081600a400c83e319a13b3603680731e763c640378edd09b23cf40b48ef50a962152668c07300da33447978f3b08463cfa668ced91e6e10347a3491999a22464039806d1d9a49b478c4ecd99a23b44039806d1d9a058c7674ed9882e497a766c91919a23b4476c806d08223b3276cc06d02c63b52766c1631d992d5e5ab935c99a33bcc2158cd1201e3b64039901aa01f2464039906c9de7334448c8ed100e644c40b1900e9da7173446d4ec58a861bf436b4cd1883e104c48c8ed100e641b40b1901492333b442058029003224641f184c719a2106420f902299a301b4205802900320f8c263806f20323b12655c0c119563344165491980e6246480b807300da3b4c767491992323b660b18ed09d971cc4174491980da49cc48c8f1d083e453248cd273250201b476884191d960574779854b0aae01b403789191db149ce039913d00da01cc9398f18a503102c7688029003213141f152758c72195a768c07324ea3b44944815b25024a0a944c15b0ab14a1e0399266a50b037c15586a91c921a94001935ca03313844274ed180e63b449429019085e405a942c41d08324082768c07300da3b44767527580e649d4942841d0832452a942d13f085e44f2940c07300da49e48e09281082a3d1a941d267250524662708918a50701cc037806d1dea3cf42a48edd09b22462940c07300da47047a4527f840a0bb293dc2b11c8549e620e841f083245fa93bc2b1253d49d6039806d1e323c7c20a8f1c88130ddc7914045808a1022939c073083210c48a05029a0524b82938c02900320f8a936cf2108223c5a933d267085e10c48bb5267a2e610cc8ba4ed38862406a768ced3082a3b42931c75f252646cc94c800b0265497e2088f32a4bb15942c145b18e520ba22d6c5b10c1e16b292cc1b71e9541b6836842b08264502836d131083e44e27c1c413226932860608ca09dcb3b9483681911f2d3b960c9818d1f053b2693781309bfb18bc6fe40cd819a00a422c4e97837a3a5a763c7d90e520b8a75ecebd1d923adc0c78ec69d7b496475e81911dc949660c9818d1d75495e9238f1899db00540028cec9dc701cc037806d1dc6105c76e5255859617ba909c34d2425493e2e68580a4970d3c16283a4a48f10642129130a48b192c191865ca477174433e5237893a12da543c2cf150d489e7da82e2a4370d5c18f52158eaa1ff2909c52d0355481e33e853307c5481614382caa3fb14b433e51f9a0fa4b828e8c5d10b1146fe0398071234b15942d7510b8cea4852229c6ab0ebe106422983f0a1ab0aac176469b8d36090284fc27304da420616b907f86960d0281fc3a9081e0fc23eac7d50ee540ae0108029005e00d425484cea017122c2015009818a178a370c3b708bd1ae68fc824a80230cbc13c86e10306000c00886b88dc31b8490492530d6e1e7c002809e9fef14640c446b985521ae27f0c1bd01fe04e27eac067038a4b92388c21304d91c06074808484c7098c38887010bbd3ebe24483c508b13df622485249ef71b347b7c71b0b851e4638d87909c5f0d247174f6b813a21c2703c667069219f26f8c7810f0a1c343988e06998715842ba45f78bee17e49134ca58a62155a4cfc3cd0b7615d249bc6790cee06b465281aa91b715942c048d58b6e157c2ba84690e561ea245cc5830b02017c6f8446f813a1b34387846e910b0f541ee803690e3066c8f084ba83c300740f0485986c20e22413c5031ba502b602c80ac902b18ac7b6480d9f5202623ffc6c323aa0b8a1ccc5090cbd095e66180788133026412b88e50c4a22e41cc8099117200b4125839110e24874063809110b2204404e8f6f1f560bbc1bf8fb886cf1184877425781320e4412b865d100e227446a42578a1e0e448d3409987220d9c406809904ae143c32f88850192031c32488810bc60dfc2ea8369225d095e1c88859018e024c12b882704b6)) (q (ReplayFast.packedGroup 6 0x181c314936316922cc46e29365893a0f448d053638c524a246e485d30baa16a45a3535f8cce0b5c720535b8892095494a9359943e18a49448b2f967e14ec5975357878611629aac3bd26a7121c22c535189ea13ac638928918d94d3e9a792b1a56232729a7c62b25124ae695c8c98a69b2d2c9488b50a69710f40298444a57714b495d5349859e12948cd534789d6273a9a2c62f1ae94d0e2b08577a35e15da763c2cf1d8d3dee2b08f7aa6834a44455533f8b722a4a99ecc8509de31a299dc17d137135d63338d74a673033c1be53378a76319299ac3b72669330e3de876b19854cd628484caa66718943138b4a83e70d640f948fd803223f2998c1d7265f0d840f9510b8c72442a984c0cf26114cb62ea8c88a6570d5c17953198c564c62994c4ef188d4c9e2758c6ca637139c63c5319a51232328f6c64106c21a1a8efc1df01a134de31591ec91f7477c69b47918e961ea22f9c4892611147647d85f10be617243c8851c91f71f9c6df878d11f54c5e1e283b70b014c2e10d820d0b054c26139803508bd1f4616787d11f454c1e8f38686a60741f425c53018d3e3e8a6cdcdbf1b361b0a97ec4eb13a54bce1ab86869b8b13ac5984d9b8bf6366a44bc8970f7917d631592890da236fc4f587d90bea3712978c56525bd4bb62a08c70a52f4a5c25c4de39bc612ea971c24b0b594b7e32485a8a5bb2c041b08aeca5b7144421e52d98a724b5e29d8c42a59f13bc27c8c128b6316c43ec5015823a4b3a3bcd0150ef11dee24f877b1a6d4b5694b84ba8ef71dec25b52d18a8231ba967c1d7259b3e8c718ce31071d4b2e29c8c929b6b12746da52c3804208d2960c6030cf94afe24485eaa3cb13d425e4bc5978a05d26a6cd4d23ca1a722e5c5630baa172a95ec74b0fbe19626dac11d1b694aee29186090cca35d26dac6391b694ae629d8c78a56f1e143988fa2a56314ec63f52af8c6a18fc59941f383e612aa956c22d0b0d4aae3348dbf0e6217f417252a78c4a18a459452a58da21f6497552a386be4ae294fc53b1661475e8eb82e8a53b05c421d816ca537047425e9297a0fa0ba294acb23164e4a463139288a51f13cc2738b10a51b084c1394c2789e613d42738c26a41f151c907528b897217fc17252898ac236fa708c629023a3842943c6351a814a0e9788658a4cf18e46a0523189ea139c599520f8a9637728e0c3291cbd442e2778d4096af03745ab4011855a004266fc0d719bd1fce0dd87f2999306fc664500f81c2403a7fbc6712215114e070845291ab0f3446a42c381ce0b0a7cbc0dd03b5399e0708e669a1f07146874ce78906339a0c3c2b7030d1a3e30e868e9db303cc8e04e47883e3b62710c1c11fed36de0f78e209b5703fc7234d078086341a3cfc2b30f3d1e76072879c8f37038c3cd479980d61e623c9c03b0f2536a62958f969b330734918436f80ce0dba6cac08b0cca023c6d591c31b5202346cc93211b2a483c6db86150c1a499a380c04d0e014a062e792752502031495988af00421172940c5cf24ea22bc95a5275a4e61d749594949a56a116425383b709a1243695a84590786148a3aec01f04d91c5e2ca869a8e271d742e787130e2d23ee2fd851c8fab10943ea879c915f19e433b88838a46187c8dd47178cee023c044808d110617344a4822305061c5c395846d078e0f441e6890d11f649d449f85070996129c4575279811602346a652758cee226a939c0c524e309b401a84588e271734044808d10b620b4389885b044620b2936c5631b7d499e2ca85b310c1497e09484d09107173c44148af924614dc49a48a784460a0a44dc4ff0aa5225e3ed86548f8307d4652471385061c4c6a3475d8cee023c04485cd115e22ac6a387c10e561d7423683cd112e497c453889b114614dc44f489b8cee22bc2e688ab1a8e1f04395808f011211b41e6889707a2226c1e387bd0fb6129c26584e50a0a22cc93a889ea4bf022c04783c707a2226c27f84cb0936129c28e88a2a46700c400e82348d1f0d041a3834b0d1d47061ce81fc99db33b412151318c3a16ba86ad23300f12f165e281768d3733b434d50bb80b604b2859d14922a216fc88650a987a239d2852c52f099942860798558a0db106403150358c9a15942d45015a02a470280cd1bb050e47123bcd0151e8e1de47a45015a4f2499a3e3c03b0f8d403e217854d09311f2e07487ca9f2f129c2914f3d8c420eec789c56d006d3bce1bf837d1dc70d248dd47c781aa1f1a768c95712d6088c4ac4ecd8b9e0b2a1f5c53107d51d4e167919a803301bc036875300323b3477087531dc53b360378419083e41826e8c6a526b9334624f84b699570e4c2f74ca1840243523f5c4631e85153e3f5854e84d70cec1354b6b836e038c7244b5d845e161a48cc0d716d51f8e1c9837c8f8b1a9493782528ecb12c43104753a0320062365c7510fb64baa34cc61123b512461c7854f0eca1d4a1e4c4550cf90a660bc867c84a70714060c4e102650066248807300324504218913c803300649438490803305a400c40a5838a04c2031c063084a10ac8ba4063a2c210c48b240198922246403986cb21660294854806304a60a640608019245e01cc6e8806d080232ac2988855092642f2129c0c100324aca031c07300de40d407c8071214a00f42058063005200647cb808901aa094c34c86b5013e) (q (ReplayFast.packedGroup 6 0x1b443fc93550892368c4d589eb08ae18b443a89e708b219241e183c526be16a44cb92758ba647b2938c62908921bec4bc4977987627444bb51e58446468e16782e293a3368c4e8935892ef30ec4bc863523461f6432b84eb12ed468e3d1937c92e718a49aa844912e6262c8d1890d08b212245ae8b911311468e4c58449130e368e1e886290da61b0c944872b0ed611b413d90a8987714b41a68882887f17d44c085f5087e368c08e862926aa1124568809d159a1b4c395874b08da0f1c1e58c3b087a31dc272849d09712b3631483d115992b463148ae507a21b4c3a584bb093a2b42707cecb0cd1368e2248981154d2e46366871b08ad2d7692e85ad206a4c5221fc43f04fe17d45ae4769823a11b43b4877f0976126c2914b5d823a18a4334873116ba19ec6d191ba96bb220c2918349078621d422c499f89d613d4636499ba346274a21fc5f5087e26069a8890d806a00845ae4875818a4afa22bc5630baa170a21fc27f26aa112421f84570cf60d0c8dd83570c3a0b5c31486fb16962bd475a86410da22d1c3fc887525bd115e21f866708ad1eae04e846c88af112422b86290df73dec2e985e688af2d2c4988cd50a4612249ab443f84fe4d541958449087e19ec1a191bb06ae184c30e86fb0c52115c94446fb8c5218d43688eb50ff22d1c34385d30b51115e1e886290da61b0c7bd872b0ed60ad423690a9013a026c10186fb1c8510fe29183c326a108669bb875d24ea1c4404a890d069a06b406784572362148c0d791d9043218440a2815b03da0c6c1be427f8bea4ddc9b9866704fe266c21f8981139214b41a689310f55260612a844913024aac94889c49303095422492910c5649d404a89c517e614b41a681ad0cd207443aa838906ae476221fc5f526ee4dcc3ae927504aa4d543338449164e2604591852d121a0d340d685611a76115c49881af0f7a0fa459481590ed6267c0ae843f161d266e13f85f526ee4dcc12a8e0f0c562e44315871104aa4d54224899a9c1f11242fa825526ee4dcc13f929497232b249bd8c5a93374a449368dc918b2174c2d6427f8bea4ddc9b9871104aa4d54224862924e22e44955827f1c1e262c4be89e904464e1c4cd8de59bca19a2707d2ab26fe383c314929123c94df676890a8a3cb36fc6e4926d0aba174c96f89e69c1f27ac707897e84ff49c49558b910c5217d49bb937304aa47944c5897d13d2088c334871904fe4be615e85eea55714b49c251e584aa11249c285290a5a4a443148de313bd2e4693885f526ee4dcc3ae927504aa062c09691e525f24aac08e862908924df49c183d10da61d2c5c884bca5570954224811d0c524aaa97cc449154e18a49aa84491b9236fc94485d30aba278c96f8b4aa3cb1c4412a935508924e0497c811d0c5249d42249383270a14a41e891ad1f464e1c8f28b9ca70f0d2416b837106814e1670386090a454e0e572809d0cd21b4c67886eb0e56381c0cd846b0a52152c64b52f9823a095431492890da636fc3a585fb0972139427a93270a524be29c0caa70c52372494485d30b5a278a9bfc6291b9236fc94485d30aba261c4f1852d0b6618442914e0f8ac20f4469d82231c1e15e2938c5f524e64afc938537d95d64dec64f52bf85964afa9bdc22326f302748ca8282954f18a45535377806209b2553caa716920f449bac09d15994dce3ae9373006a2d761e283b716b94dce22c930b23614aee08e85f68beb0d2c95d85f5068646ec30e82dd05ae4dcc9b7837ca6e7030c067845900420edc91782a50b0208d29b1c4ef137d366e0eb81a08f57318431a89d31b3631223d4c7a90f561cc43a5936305cd3fbe08e8feea6e30b5c1a2536f858a17ba9b5c53b13a94da631a89d2a6030d8498053658da646b4172874b26c717fc25d51e58da61d2c8f2535b89ea4d621c5c2bd07154d663149286a51717547bd52678c0a139494545f5a4ce17d29a8c459269f12242f352678bde0a1c2c18faf0bcd401639982f29fdf13d42fb4fb19fde40140c78f689bc718d47d84dc58aca160c2c0822d1b6b0edc8d8845898ff12bc29148d5892623524e8c4eb13a1311e2da865493c72d249368b468beb371412a93550696199c22485f513c64a446248c7f188e366e27284ef2636315263fc63f13a6311e63089310a5214ec62a49e38c56316c623926d0c7e31646df8dc90aba174c96f8c5d13a61394277931b18a5274e3158d408beb3714315825525760d2c33384490bea24c42948c7f09ca18146cd929107a22e444f184e713a52e46272862b023a378c8ed86690c961cc47d18b909b37366c9368c7709ce325a6cdcc9509ce31d263fc62b04aa31fc9488d9b26ca274a6cdc62b24cd31fe63f8c770a76325a63fc25518fe277c29d89d098ff18ac08e8d9a8beb37143158255257611242fa92911b6a4d3c4f88c7f023a0f446f1c49d1bc54d3e2729351263714a42a94db5a52218ac6da9267823a0f447044db58c5627c493389d28beb371495d84490bea14a46da91a389ca154a6dac62b1b6a04744f5926713a136d631585f718f212748d145f59b6a18ac12a85f526a24c6c64c4db5993e31dc6da89e88beb09542fa811d269e17de31585f68beb17d44ef45f78bee35026e2c2550696199c22492951b8a24c42949358a69b0f4491b4dc58892095494a9355269a4d6c2948d750c06) (ReplayFast.packedGroup 6 0x176422e83c5256a12248e186fb25be173c01a826d0b9a0edc33c84490fca4b6c6d1887f0bea14e456e487f95aa2b5c46a8ab88fcb4b6c4c3849f0bea325461c83cb09e6311a37dc0cd0bb211741db85cd23861f944ba849f0a72327464b83d112c6311c37d8c348fcb112406691c30bb219e42e785cd256a122422e83b7006a09b44e480cf0ce21f944bb8e2f1316368c43f498b8c6a262c24f85391b4627462b086290ea62ac24c5d35b1b462b524bbc03504da0f141e191c313164d7c1be833f115f184c2d9c24b0b651f963f289770a7222ba4e4c9791b462a944e3c539154527165a48b43169a235458d49959916321464788d5185925d63148c931bc632123dec3d1188d17d624f86290ac6175431e84570bea1ef43fc876d12ea1a1a4c3cc811856261c644498b889218a44c58995133714e45c88c9a932b2e44648498b8892262c314899513361b3438d845725a117d62b1849f0c521eec98e85f50b95266e5c88c82932b13d49b4498b8c52262c29c8b911681262e5c88b38930f17541e5849322d5260624f8c4692fb0b3c98e8d8c92f715046364979966e14e459f497792ee2b6c6d187e492ef4da443a84f709ea30a24bac357059a0cfa457d36910ea13dc618488383ae4c022fac2550be921fe56d853915c11f9664c853919191da611193428bb303342ec45f5859a46ea2ecd34f256909fe59c8539168108ee5e88342819b033413f85cd0b9e19e433b88af0bb208ec4e48ac9013a316c111862b0d9a09841418255110508ee2ec827f0b9e22bc066823b0b9a271431584491ef617d42ea89c68beb17344e285cf12ea088c31584490d863dec8ea85d323464c9c4ca423b8bea1764315827f019a17342248a6d0ed208ea3aec62b0ffd08ee31593550b9a173c33c844915961b449448f7b25161cd412a85d325be16b4993861d04762ab419f82cf0c824caa2fac5d9019a09fc31585cd0b9e11242fa875d0ed3088c04e86cd1ef60984938475d8b9e27ea2fad35508922b1431a92948bb30334509422184aa34ea066c27f0b9a173c22488af019a08844f4898b12ee25f2110c5cd0b9e19dc1108aa70bea047456842218c522d24572809d023a1b4c374874b033631dc0e88e25256d033622482211b460332235c511234d0a0690f84bc819b09fc2e685cf115e0a0406682210c52112436686c30e36475422b89e708d627ac324865d064a265c1678ed105c511ae22489d085030334110827f0b9e22bc94087130cf219dc04e811d0c5231fc22486cd0da63844130870f0dd211ac0cd8523110606d407283c304aa1c443ae845924da0a04141812d08e232847a944a3823a1ea473a4221819a0884251832b08920f443148f7b0d9a4a242ec870d0e1e42a42368469044a390c06d87e489470884066811d07a212863149364844309fc2e788af019a088433b85cd12f218a436191d50da61d2c08e84a124ce2b9a250c9810c6a266a110c5cd0e26173c224898704422d1c4bd422187a2173c33b832b089204743b4809b07a218a47bd86cd25121b4c2ec85d50e1a1d2c43f90a90976088472184a109464bd24c3c6290b9a173c5c88ae2819b09fc2e788af26aa173433c867708924bf40668af51b46261c04e8b091ada4d645a54d6d8c8218a436686c30e1e1f6c23683c707962c5c6b6843c961318a458487e7231247b42e985ad0e22220a57acda315e92d1e22b87bd0ed64df257ac6290b9a2e445a340cda5fa09fc2e6844926ae03346d18af4819b09fc9c382d7019a173c33c86772606220c1a0848924e60dd428d5357a6ae4bf697e827ea6b319248fb48af8cee0864457535784fe17342249357089209fc9ac85630b861c6c31486cca6b317342ea93579b462d1a993d3550b9e16b498187111c5d4c0e32693550b9e16a41e28459018a0b2c2f652fd8b9e27ca97cc4e9093a4c0a95bc557192d4a2e562928b158d3ed67da82e8a50713bc58f438b8ba619a43aa8685071617b28e2c61d2389468616b8fef8c9a0c6a763d2b71c4932ae24e93031f45316627584f71841311e31491a09877088c5f9cec709552b3617482e50bfe17e425d85730ca9260608e8fef264e17da4b1c62909ee16ec94145f5813a2b3228fc50b23b510fe31b8c4684ff09fc61d843f12c617d44c085f5087e147c564809d164e316c111862b0cd21c6497c828490eb18d44e986fb89ca10f228fc5f5130210fc13f85f508924d5428f93570c5619a436687190e36115c37d887517e6088c7bd85d30bd20af404e828497e70d2462e8c590c921974655834290eb18ac22486cd0e36115c37d86d10ff219a438c92fd26aa317462c8bf30c5a21d422c83c3078a4d7c96f927517011bee22486fb15894d5e59186270df5147e28f863513f64a5631286d30e5619a438c809d08da4a541e386250da21f644e9865509ca109c21e8c16a5fb027494ac2231ef649c614289ed8ba625ce15e85ec8a3f189437d8b22887f09fc61d85f5087e25cc28f897d12ee26044f4497784460f444bb89f10c521b4c361874b0ed615e42fd855f096e27b4272860492ef18a436986c30e961dac2bc85fb25fa12da28fc5f5130217d413f8c3b087e11244bb862926aa199c22492710d9a1c6c94a8e2f0692368c4f584570c5a24c44f3851f0c9246ec30e92ab8d7216ba1b5c2cf06d54a5631486cd0e36)))) (q (q (ReplayFast.packedGroup 6 0x8648dd5197819a149210cc52d043214928c6c6cd0ac2482a8b5c149029e06aa150c07305411ffe11187fe844311441e88cd10f021c6c11091ba990b0f4464251618446437a870c3c10179437e31491af2151437602f822ea1a3463432b50b98c4a4a1a7bdc53b16553cf6364875a841f0d341074e438c2647da71fc51115b938ee44285809c67160c2c08de380be47fc1f14c9786fa0d025bec031006a12c2107cc970b9a2df42c1805f041d37161e591c89b7f0f1c9274d8d859e2f426b8c5cd24b92bc67358af088d3127c22884f30796124c25b84690e1e1e026b6c5cd0b113556228854708d1350600f803507c5330e31785651c7d17e6334873105c617e46a04a6f94de16e452c4c9b859e18ec1794c978c3a15a45844c9597e213e45ef4c85893a311a639c0231869309e6398c27259e3212647d17f0a964322644c2df067d31ce6448c5918e532266228c5709e23052639cc3709d231ca642cc4b09da307235dc53302521aec66e81ae98f72cf42778b2a98ef14cc2728b3898b714dc5994c398a7614e45954c3586820d0c04982de985b024c1a14c258a92151c85b4c1ba172152c8ad42df85ba0b7c01b4bf7856e32ea5e8c62b23c51e363f3878d23252e661db8458967714cc59d4b83a6d213e460f4b818ac617547198e8889a714cc094850709a52df62c091c50b112d362d785ab1693122c8db4b3b8a122ce259bc63b13a52cc6368874f071d0f0e0eb83c3033526562b2858484fb09f417448d5876e1172457c63913a509fe0668ad1115e09fc55f8b4316622cea457cabf256a12242ec8abf08ba0edc1e292b50912470c13f84490b6622bc56c92cb25be4b6c4ca853718ee31ec46a8c2495b34bb464248af84fe2afc22e85b3006a4ad413683c50912470c59b83491c5e2d24457853915b2322c64786350446157c2da9196969318ac56f8c97173a088c6f24b318a6e2cc259cc12909a52ba62848add864e469a4cdc5cf1ae90f0e3158dae84ff266c95a827f0cee4d3a13fc99b019a09fc22e83c3266927a611189e8958f14e499b499b819a129c295827f26aa4cd422c8489138a266c2848aba933714146e991a702be111213fc0cd15a22afc13f899b167a14e45a2499b957e4ad4244899b13160d2c067827f089208ec12a8ac725222b7498c4ac7957e4ad4244899b1316033c22e834b0476173c1db83c51671266e55f827f08ba4ad401a826d078a12248e1809508922b1c1a48e2f23b222bc1ab8ae90c56266a5a3cb9906c230125a0c22313ed2ba64f38c9095bb14e464c49e3844628224bcc5410a7231ca13fcabf15d203344bc8b1b256a117401a8489131609b47178349078a470c04a844923b222bc1ab89e704fd25e60668ad1157e2cdc4bc856106964ad4067862508922b724bccabf15d24ad459b834b019e08ec2e7845d076e0f140198035256a12244f18dc512f1278e12a86250892278c2e78b398b0e0a1c2f54b37957e2b1a457c8af161309b48dd4ae9957e03345848ae8963714bc0fd855696134ad4244898b08ba00d413683b707860d248dd82cd091247a426881130c4a478a57ac6251a812ba655f92b5091217645634ae58b76291a571c22313fd2b5e56b834295bb08ec56bc2551b7d2b462978d70958f117401a92b504da033c062823b0cf24afa562c42d084e106c8b04abf9b5203324f4c6c323aa1dac17389e90af1216631286c323aa18d47d188591a812aee29584a70996374c1db805d07c92a9e2eb85ac954b2aec2788ace954713c46364a878c4a13949434a01844628024f4c3c7022613424c3c507099924360718ca090eb193479e485982261394266457b83ae2162066c0cd08ba27a42bd85b38b9a24322bdc57b0b6627a45648b27019a11741e283c318b6088c43a8c61130e2e144fbc62b1bc921d62d9857b164e033422e83b7238621d24f4c0cd0af616cc22e83b7078a0f0c95a8489164e470c2e789e90b02316a4f4c5cf1aaa2fdc315887518c2261c2f58b85057a225e1b0919e90eb18ac36187db25d621d42dd8c1a8b6716cc2bd80cd2386112495a845d09120f141db92df138a4b6c44b91c3256a117424483c525be1124537862b1721279e2ea845724463a2244bcb23164a225c2db8b0e938b17342f349878c5a199c16b864b0c41225e5918b25161e115c1e68cc28b6703344c385b30b9a4ad422e84891aaa24323b4c6130b5d16ce4c3857b019a470c22492b508ba122401a83c5131609b47178a130b6631743158f7b0baa4b8c62f45b38912262c7178a130692225c8dd86130b661da431d862b1a8213940fd85588ed318ac5c08aad170616d43b448979c5e284c4e282cf091238bc1a48449112e16cc30991ba939318ac36848978c56262c44b86c323aa0b8c1118a6c938b2df429c8b7e912f2b1444b8ac69317173c6aa4987819a4ad4062848912ef179c4bacecd0bd9225e31a85b5112e115a4b1c361150d21fe2528c4a8fcb127c37dc49d18d517d611189f68bb3173c2f3457b819a176433c85cf256a117401a826d0cee15ec2ab80cf03f608ea2bdc5d90b9e033495a845d006a09b401085cd046e0edc1e283a70912470c22486fb25be17d43f2887f07a215ec56f8ae911aa4b6c55f457b8446438486e90df21a215ec20b82b51c76339c379876090ff322c29c8c968fcb4b6c4e245f5819a) (ReplayFast.packedGroup 6 0x1c768d1871d1b8511a63ec87290d3a2e9c5d28bad175611a45d851bf8c2646fc16f4bdd8b9a2f748f14d67852617ba5dccc271771260660e8981185d2ee66c88d6720e62ee2905c64d16db36cc3104b5f96be2db2903c35f16a5478e66e80ed0bdd477e5ea853b1795476601e8078944b210c9218a24a38b2fe41af8bc2a32f043c310516181860dea885d0090bd5434657f825b16a13c6620b84311e313df6281855a9b670b646d94ad980e22b62735c3291c3f04f40b74db385b600da5eecbdd0526381251bca3714fe296c2dc8a7a946f150429d8a8090870d841b48a3680330064421473b8e7601ea6b4c63521a1359e61c8b149abb01a49424b6d97660da45b64beda5b22fb26acc3e30ace160a5eec0591ab12f6e5ee85d517b535661a985cd0c5e160c30a8567240d2c7e9478b1f09da2c3a6aac533095200dc09284cc9a7716e45084d099f82451c231914a99a3077c0e74c959e3e1f1c7e04c938c3e0c5a5dccbb90a822eda63bc62b1ab1316e1af8d0898a7314c5f58bf909e63032629cc9509ee13d45f24c4d83de1562621c35f06652fb6622854118992e8e29d8b858a7229d25c1c4eb14292d7e1b0835f16bd2dfe602853918190426084810b0c4107ae0f58084968707ac8ef4b2783960dea583c1ad02ba06ba581ca6514e613a453f4af3a2923f0c231914c95e33d243c98fd295df0b441678b5895d741cc9754adfa3b247b256dcb070a722c1256cc06f01960dec18a4ad5960a15045814acf8c4a3572564c5310cf92b0e5ef84f117d9086603b821903de387c03b4ac181860df2558c6111acd086603b850304310606244818093a3127453a421998f608623dec49f093a2fea10cc21913a21ef24bec50d0ab51ef616b862724162ac48f1897d0ac22b0424f87bd06d62aca560d16115b52ac65658b2916822e1a4becaeb19262e8c1e8897c8f7b088c1e887bc93a301dc287861323b5271e287860492fb479443fd07d19a11fee3fd91ec8f7b2b6466842218862330210cc97d069a271c10c887f041e08843de49c7989608642a08c5092fb36dc03b48afa42a1a1a28fc6490a3d1ef63de8c6090ff3214635421b8e9648da107c49f10fd01de10d820f12fa01dc6d4897b190101de457821b041e25f403b8c99133e314a457c21b041e25f403b8c99167e22bc636497d92fa36a4911821b041e1ffc29c8c6492fb488c10d820f2172267c99447ff8c4a442a10dc7ff1706086c5a18adf05ae2d045ce421b9706187c10d85331ad22b044e8821b0a6615843ff8b8305ae0b3430f86271cd6271c5588ad512fa12945674ac19592274603b87ff168a2b846d9821b95de2b0410d87ff17060b5c7358af115862ac456a863b093e2742578c4b516822dfa577c7ff14312b263ff8b8305ae2bca3ffcb830c3e1ffc2998d691a751ffe3ff8b8305ae086c56084f5164e2e145a08ac8958331ec10d4ab7a3a60e924f4c4a513f9271e2b089e88fff1ffc2998c5b0ac22e0c16b82cd0c3e271c4f48d5509de13e455b49e98c4e27a24e3ce6b138e1ffc7358c5b17060b5c03b8af118ee2bba3ffcc4318b62e0c16b82cd0ffe2b046aa47ff8c4e1ffa621cc5b0c4e01dc62192869cd7482c5c14db39706187c6d94c5b80ee316c2b08b8305ae189c7358ab315a6191c905934915b539ae62d8b830c3e086c6d9c2cd044614cc171872d0e1a39d41e3925e98b72e0c30f807718b636cc59e4b839cd636a45c18a810a8229da789c56b1e2512d631382230d8647543b584b49cd72e0c10d8f7d1cd64da410d4f7d94d613ac53b4e6b94322e0e29c8b82956f0d3455b86bb09a535564578b37155d31de3138c77078e1b4c3958d549a7731ec9114aef9a7614dc5774d3b8c4e39aa63dc627250d310e2779231163d2e0e6218da913fe31ec1118c431b52488c31386c30ed64da4277933d1706471473a4c43a44618d463d8d3b13a613bc27a8c42958313bc27a8ac09a7714b48cb4c7ba446189c03b8d3b18f64a1a69dc34d2376095429686270d9a1c6c94f8f7d1a75489e9138e7495e331ec57852238a72488a62dc07718b5488e10d80771b52487e29d8c6aa38b0f1c269421b843601dc10792b8843701dc8e28ae1168a088c64e90df04351db616786410ed9471603b91c5243e14e456d521f80ee471496580770436471429c90df04462cf2905c61f1b6508661a68218843701dc594834d1596088c63086270da21f9c4fb87f90e122e1c16b91bb16122e0412a87110436317c8e4864d25d12bc63138af1044617e28ffc5b5151925f631d897c95e7189c7358af2896b39d425a82e8a3c72aa459e8da316a12cd683e84ba8c03191c16786008f231e448544ad98f2239d203bcad900ee083c5454ad980ee2cd48e28ad898d3088c50c4b35a38a01dc1a691e305ae192c31387e70d9a4624384870d17022cd42a08acf165a088c8548e75188a0f3432d8c20966b2cd456a8c83044642a43028e75189a141463451e380ee47148f18ad50a822b3a8f1c077238a479c11191e313ee15045c551e7966a150459651e3966a2d045ca4c69879a30a20c0c09503012afe55f88c080ef47141078ac70a7201da59dc64923e501de8e280770c4e1b34386853b187231a411190a91cea310c1e38b3a9b4711446d140778a7201da8ecd1e7234547262b085c4a38b0d346d9861f0433)) (q (ReplayFast.packedGroup 6 0x22c3d74bb380ce498a5cfc1b7190d1d26212804100f1114e229841923661d24009800319d52db60458e9696a338c4970427d8da21b0c3a791d504fa0e3a5a7c6291c112ade8e98ab7168f19e42f54b0780ba0f8a56cc50321492ac63088613022128de1a68093018e2f3c639498181d24aca487c56707ae1602008c0d9002123f66ac858890ff2f4445a46fb8c3a183c18c4299a4b61a9a0f5c5a30c4106be24f84ba824f0d7c8cf41258c9a16ba014c64d09522db2013c019004e1bec1a98299024a2fb41158029121e08b42998b9e824b0a640148533004e0d4c09386fb03d604949368ad8824b009c1a98029121e173437d853307ae11a41ef8037024a06ba0f5c127004e0d4c014890f065200642e680270df60d4c29983d708d20f7c01b8125036207ac0bc85330c5e17348ce802688d315a41158582853300a42998b50819b4c2c1394029819a15942e68ed3004e497411683e3076a00a401783b9238e08ac1a981270df618bc43f8469237209cc1518517053223f46138b0690ff03342b285cd1da6009c92e822d07c60ed4014802f0772471c115821f06a609d409386fb031618bc336852d0a6221fc56d851711fa260498a8875206a0c342f08b430a2605d24c0c5af0c9a2ac42898779177123f6194864d10ea0bec2d7487fa6be17bc1a993150b5e184c80c43c98b22298a066c5cd0bde009c1a986fb1302033443f91b90a2e009c1a985cd079121fe2e6862f1aea2fb2066c0cd0a5a14c451b821f11fa309c4bc921f10fd23f62e68027146e08b44c080cd11fa0d4c2c0861d0ace434c5a74a379ada260606688fd004e0d4c2e6862f238e28dc116822b0a2e3a8c91180450cfa033401383530b9a18bc51b8ea30a2e23f411591c7045a488c0228ac907c60ed41e3852d0a26309c4c04ab186520de45584a37804e0d4c37d85cd0c5e2ecc6ba8a3695632d1c5584bb38a6214b433685cd078e033431785830c3a183c2b38cbf00a6144c613840513031de44c043c98c5e144c61383c8819b009c1a986fb019a46e437d802706a603345d98a37045617343178513184e301415185170791301673b8ada976703345a8c02708d317349a240cd804e0d4c13a86fb0b9a062c2988469019a144c6138a3704562b6c28b8c94946f17341528bb30b05033623485310df628dc0668513184e3f048a38465226d2d3e16f9018946f009c234853104ea1bec2e6818b146e159c1da8513184e3f0489f85830bde453c28b8f1f083e1e4a558cfb90f8e3c52234c5cd15622d4401386fb06a62ac45a78bed045608b410f81270a6214b42e684690a26309c56d82bd0a2e497c73591b117e3178c2f34adb84e60a8a234cc5315b611a46c84bed8b9a0a942c38bb38ad209ca5a8c5670b012d3e013812706522ac41a985cd0b1217bc16b9018967304843404ab195620f1c298852d0df617342f782bd184e36443ec877d24be069c08984bd17d928de0138ab10a6214b41a982750df617340c583e3007208b415382bd184e144c6c887e10eaa2ce41c783870372337c51b8fd296734da461c4ab1824e14c46298ab11b212b0e13982a49563049c2988c530a5a0f1c55887bd17d92ac63ec877d096e2fc429c8bee83c707bc7be402783c63b4c56183d70b9a497402f8565004e46f4117820b09ca2ac45a64ac39bc6078a413c35f260e1a720f1d1bd004e139490a81e28d772b0c27584f717c1078e03b8127004e13948de86bb1672078a35dc6bb0b9a049c2f790d119a91aee03b8127004e1aec0f1cc5318b24a145044027904e3b4c2e6925d00be08bc3178027005a1bec8de928703c633542f0928a83c72b2498881e30359209e0939287169e18bc2e6928f217228244138b51148a0d7c54c8a9b151211444f34b5198222c346078bb3180a096c31585d508a237225a7d287024e1734317928f217228248f18a57148a0d7c7598b4f1d6a2d4294ac2d124e14a3e333834d1591209e0948826a517078c2ab528984ee0e1a943c077024e42e45048a57250b2914510862b1d670b4475952818c4a4a9286bc25516a9434e04991ba9d67291454d835f1d653e967d290d704f2434a939c5cd0b05488e04a9222960f19bc5838454a4e30d7c19a526d835a056c0d75267817e0b2a92fc1d1263e36422d9c5b308b1378e2e68de298b3189462c92a49bc73b4c6f1925c83d7014c0f551bda37a3812921c05f0b01316653784f518b146f609385330b9a46f42f390d11bc63b4a8dec5cd24ba049c4e290d1a0120b2a439c0c50595049e37d8351237a1bec43986fb024e07b41a881ac824f07b486886fb2486049c1a885cd058a0a8c1158272824f43442e6925f024e08bc01a856907c6160292fc6fb034d34a60188d28a4870d4403b82c50746309c16283570a5a2dfc2e686351b221f5c8c492e70d0d488e1db8036a1a307b437d85cd0b0616242b383e300ba069a643c0f9026530de8688aa897ab4dbc117487f98ae2d1461b8c8717aa0f2c43f869c98d7488403d4b9f8952497a5bfc97918d614ec6434b4796fe2d1c1b08539173d1a7e34f82e29cd70484735521583de15528f1c62b254d442e18b8157063d370e0d581c902212f763208dc2974f138474b46fb8df6015c5d38bdd1da617349598bb181da442a5d5c35f07112e9e5ee85cd1ace162237dcbdd1ad9083e10786fb18a1) (q (ReplayFast.packedGroup 6 0x1904063809106fe48744728edd11ea0b4c0e881a71f3e20aa1fcc0bf003602142888e3f267a0fe2456cf510ae63d72440c80723b521f62ea910e8813096c86743f9817e25da13dc3f910c621f420483f904f6164443580c7005a49141bd824d10763bf4782487d88120fe413d801b012600b416b8345046e218c2c8888110fa3f7c1268efa910309ec2c8801b005a08dc1fc802d049a20d441782231df510261fc827b018e116c3cc8591128e2544463894f081222048fb837c910322b47608b4111011026063837f08111e6606485e3005a093c04a8f0901261e64785858d129d116e309802d049e031c0498ef3068e1024464894f11c216441b48f0488134874016824f0192024c2f1840908b61e642c888c706d2237a3cccf010b7e3c2a22dcf0d0b7e3cb2204c02d049e02547928edf1e123e5417788c687f3031c04983f90812184c3268ef28813116c1fc827b018e024c204861d1de647cc270892888130fe401685af25b216bc1fc84090cba21aa345c18f03b5116e22d83f9018e00ac3458143012a0c0478d468b87f21a2c063802b08a2050c32683010cba2552345c0c70056050c04a864d06020c3c092861b0a4e197449d445b812a3b7c0488eb908c63b821fcc58b04f602540488087012621ac59d921d1e0e34641fc8eb91dae3b7c1598481075e3b8403580db08b50fe659d921d1e0e19242c58095005e006c24084e10d161e641fc83f70752102c79883e7246a44044964799812a3bbc07f875f2366094a345c58b01221e643ad925b0d163bc475d832f01fe3882345c7990ebe46cc27080931dce03fc7f083690d153bc62c58799252612040e1806b010e0acc759929901b63bc2783c58b012a3c947758edb1d6706f407f84e11d661e6277ec35f107d3b7640688478126211a760c093129b0d2c1a1484786920d0a345c0931dce3b5c1c8c7990d16388213dc84704f60e444aa46ff865e3c8a204c0c701260bfc7794391812a3ce44a69345257e4d2447f83cd1e5d09ee324865d064a19242c58093005a092c2d7861d04f63b8c1c8427b805a092c783801b1dfa024c787827b0dfe49da13dc0931e1e081477680911d82031c13d927b0f3e0cac204484790c621ac9a1885d0b6e031c015802d049a211c7838325028620e476e82ef1e4638fc1be5349805e006c1f48451246a24ea95fc02f0036111495f8440a68b251429d8928a6871974064802d0c96178c1278f419e82163c7834efd846a3bf299ec0c90c0a178a978c0931e1e025479c8f410b7e2554978894e8b6316c497542e1806a00cc17053378b9e24c2956c5d107be4ab299ac2a5115f03b491742d386be22bc5d5411585a604541725333a3d2154a994cce926523aa2995c4191bed4ca620c8e92a64f054418c531f81f204d2121c20104854c661948e609403280454545fd8bfa0b8a988c63114d507d60fa85548e0b1c1403e530b89ca483c2a48dd8a60f070c643520d8abe4832981c0e10e911efe31786310f7d4bb627286730c5a4bb453f84f50aa629da97ec6730aa54bd608e8968a5df284408e8960a5db18c45334c458c62273c596811d18890b0e07382c2a5d3193418f433985a2096c19c52e7a62e1162971c63106a6333296fc109006d4b66184824aa59f17442c148759b6621d2965c62f033e174466e52bf87d213fc1f252bd80ca019c0358edca57318c4332852b0cf926060268980a56f31ac1db807aa54f0da416a8332a54b19d433981aa9eef064c0c68f76a53f449c2c890ec9927184464951a98b2234ca5d7cbaf06d22da28bec20b061e092a38bc4830e2d2e7e26d8b9ea2e3035403c51058372039436251038c521b42880c50123b541ae7ca910322de16548be4f959f2a44042c691049f2b16442c791709f033e040c8818d1f293e067c0819320d53f9e7f38f5e9fbb3f747a948d1a35223427f9cfe5031e3fea7f3cffd031e3f9a7eecfdd031e3fca4f1ca9713c62882437c86f01a14a3e01f80788e431b6c390528b81fe04ca943c0ff030940b60dc902ca50b136c27d526d875e11ec1f95263807601e27bec52f1ef9486600e9262866b0b5419a4f79811a022c7bc42c3855e4864161526380660f9292fc051046a08bc612c5d10b0126d64db85391369276e07289da9837309460d52498426092a90fc487077a02f2699cd3307e6003c00a82ec8353173c0d4489b8a5e226a90ac49d09d64af425c4fc18cca3f023cac543030a496c3ca51c9869e4db28dec05f24454636313918c9a0f13ac683471d8c821c728dcc51920f1005e1d5804b002d46760e59248a28f0194977513f8126024414e882ea26f061414c8078a07f120481f50d588f60ebc1f850a581f606d40c2509f8a9206ec7cb47ed838a1fb27e0c52d12613c7e06f80789d6b03741b7803d21a93ace3af91b302653a5e30f83409cd74b4c39f874f1755392e8a7913f0b2243da4c3c11d1f4521562998129130d213e42a853b109d38c620991689c2b0f649274e0980e601c427090f09b930b4434a4d759c9601e26acc4e108a5341e6c887d90efa48da675c2552391325632681250c3a0c7a63fc5cd18e70f6446d4c599d5a427a629c5a504990b0e15782c2982314b42904c0f81ae341a602c52d18fd11a62e8846897db14ac70a4bb98c564cca053c64b064a029a3a9c62b0ea51a5e03386968f5f) (ReplayFast.packedGroup 6 0xca466748538276044241dc4630326375241cd2ef14b120d68c28ea30549005e00b8835081618bc31883e11d05005e1628275107201d40328429082610ac7578e93108e0bac429815702c605a441d8d531bbe03e41b78d0d2366348c14582931c72380c9aa808d0406005c7504853907210ac7304851890a1e8241cc83510723382425c5bf1529211e3169318907f00d40108ff6907732d42158d84907320d420582c7010a014c74188351d52109c753816b1cb520d641a8423084210947578ce902d639823dfc0590f7d20d6205862f0c620f847438431085a335c742816b1ca120be317863107c120766888e7b26aa118c73f480d9c922ecc3ccc01307e1079e0f385588d6b0d7c1b08b588d630d8490345f5941e17d452845f7847217ba2e1c0ff0d6a1ac435b927d01521b6c35f8dbb0305102620c840d1e6d08e6078823780a60212119c42322e5008e11b8863004608cc13a801b005a1e62011c023046608dc11c8863105e35c410f8835101a031c12f837d1d8108e67d48233046e006c016822f1ae2218a11bc02310ce08e42288563005a162c12686250192025401787e70e12170c2e980bd20d508ce2fb882f046621742fb801b012600b441a8223046e20fc4338839103a38bc204883a90730c8440ecb41107108ce41a885d0126219c05f85f707020b2c016801b046620bc11c80950122088c2288fa4903314c40f7897c8bef17dc42846a38c4a467a2fbc0230b9e09d431280910036024c0168235227e0a9415e834b024e20ea11cc2391fea214c00d802b118a04b2226c639159d08e611c86a30046074491a844d103a231440585f7103214ec4504819a46a206495d853b1205206629d88188bef22a4484891d104221ec24e811d1c2e17da40ec0c7017e3ea40fe835301223962405c80b09d613d448e480b920613bc48446a38d462b4444e8916900b14bc2a946a3847222940e880230c4a241c351881d100a21dc6d785f6900b207408e81d11f52173c47685ef057a4b345a888c304be2362351c239114a07bc01191cd26d117de04e811d033508e64298091034e008c43f85f7101622c47c882390b7e189431a86a3112a3ea4436825b0da222443fc92f310f91a8e31286a3110117de0118091034e48d43128805109604742fb884709d6249243fc091034e201491a887f106a047442548818c6a1a1c1ab835f10fa224243fc835246a008c425862522061b4c36187d90e96475443f8acd123d21fe24e84eb097121f604a809306860d1c33d861f0a4121be08e8bd090d7114494848519f5220fa421c8a5101622c42288239812a024411c884320de064c7c244ff89fe156a423c8431f22032404885bf1f621b0c8ea82e9043e35c42f14843812a024411c8fe8901b18947b6883a8f3308bc6b8451f805e00ac25840238046147c9a240238046032401787990179201e15986968f3303240178023236e19248f5451f804603240178799236e147c05e4799925211342a0893a889b025422646ff86be1fd2347c25b10f9026e309861d0b51018e20f80628047026c011886a872b0e547ed445b9f1a418c0c88ff0804747d422d80c70d1e20fc41c86ff100a008c41d879906fa0d840488093068e3e4c309816923b5008e22d86ff100a20e441f80c706560b541ac83770046087c40387991fc5201e41f81d10d3e20d2011c45b018e0cac1bb921d107e20e41ac868f0dfe201401180c9017e21bc40387991f3e07440b4860523b6218c319858f05a51bfe3cc86fe900f019404a8091010e024c874907b1f5a43fc81e90fd219a080c06a803b01fe107c1d78d748f33044c41c883f0046031c06480bf10de20d416782e50e4e462439991ed2396174c2c785ad10c51bfe41c883f0046031c06480bf10de0244017801b034e074441a82cf146e1904421883b07120b4c3a885d30e6e16b48e5858f10c51a3e32e880710a61504428445ba48a203406392450126211c7218ef287f311ec446427b83ae2cc204dc09b23ea21aa12fc09326e109760c88f8e813709ec04d80c9018e008c05f886f234a16b412e86490ba61a3c46588e5118e0b54089887e813709ec04d825f019221ac1fc845b0bc61e6497843f98122476c32e816302d2069c75e880484bf097c2e880c917e1097e05f801b010a0fe4165409b81361bfc12f48019dca3f9a37fc0c7017e006c042837d07f338fc435425f84be026c063809306fa3bcc3cc861323ee254212fc09b005a092c12ec0c701261da4779409b84f60254048808701260fe444088e11002232c4aa88f5125a232490e88e50dfe0d647758f0d1d7e3c947888edb04ba097c06c847b075e06f407f8207249a1144904809b0309232604983430d1e19e4464492d84f623d44658093005a2544127892d128e23941a38343116a187433c8583043e37924a3c6ff06b21644782492d99b2164466248e184f6032447085e30b9a17a23ccc0c90bc600b412787991e8123862e688de8dff024c78786ff1dd91e662c8879891bf159432485af11934c5492e488190d6232441c921d0192031c01180bf0122006c042886f0a2222048d3816502be069c7cf88190a822072464c83b01260d0c7608679017e006c01680850a2208bc6f443f98122024c42380990ba20d3c151427b84f60fe443547698c2644c2347c093068e1a3c3b448c79196)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23b42318467107239fa465c183105e0a1c41f862f0c6223640c18d1b030620bc143883f112b225474c84651d05225633986091073148c22e482f9bfe060c680801704ea1e4c317863108c6119c6fd8df3076e0fa402e8d350322363a371c477030f151c43e41838526232c3718183081610943df8df283071b8c465882f05260a2c6f3808d030e0b1c2e78839031606746c78d35007a03ec039809100ca179c24580791a5e185c74086a50366357c6f7847724de02a4354818306ca04c241cc6e311960a4c41c80591be64d5444a4839858e48ba371c8cb105e0a4c0c38075020e18c41638df7083223d422086e3107234d4481c055025920e631888388dc70a4c6fb8187105e232c23a828b1bce0194305818b033a363c1a28d3501f6332437148f588320a4c3ea8dfb1a3a062c0ce8d8f1a6a03ec01e8519038244da3eac0590c5e18c43ea48cb852637fa417c29301c237fa371d19d1bdd061e162818701ba03546dc92ff19f9061e0c386e3081620741498df31bfe1efc995481d881620bc741841910391b8e0c3862f0c620b143718dff1d064bfc143805f107e0fa2371c187020e18c413a86e3119623d46e78d110f26062c0c990bb1a9123d6143883f11db18bc31888d980be0fa2465c6311b7237cc68087930316064c69a88c380ba04b2371c1870c5e18c41498df300b21b8c3eac3b707d11b8e0c382931be601646dc81070c6237ec3da8079000600f469a812d0316363c0da83e70dc6078628c8184830f0b14020818703c20a4c6ff842500f21f54357489588c237ea3eac29307ce37fa0f0c2c5030e01040f087d51a351ed635783e78df21e720f0c10704ea078421284131d1a4d542328e9883c307842338dfe83c318c43c9818b032642ec2338d4e830f36e46ec92ff08ce33f209ac2b91c3504463178675058e173c681851b01224642083c62f0c5a0b1c162801d2466044444a8107030e0ca40ad812105d604d46af8d8f1b721afc06e91b30d56005c931922f1a0104d6317863103c2044401f82c50c5a061c19482eb112a04840ad8107003a0b1c3da813507cd1ed606e80d5245e33f209ac2c50c5a061c19482eb112a058c0ad8107022203dc339862f0c621ed4214928f0d4a49bc2ad886d026a36142b98a6d133e2a5a3dac2c50c5a061c19482eb112a058c08381111b62005c6c187b5251d1f3627a8a5e87cf36943db8d72830f2254088801d058e061c06e80d51b8e1f346854187912a041c08882c5058e18bc9198deb007e061c012802b1a0623b4238807500660074316863102ea396c46583e71ca2230c21288d891db11c4090815d03fa397c344c54510fa396a0c3c0cf112a041c6b58d9d0c5e48cc6f58111004a00ac01886730c12061c74085231b8e03744768e5111861a24352820124de382c35f82eb049523b6317863103c11a260888025005600c444a81070c5e48cc6f58d9d030e3a046e380dd1ad6022c01f806501ee230c352926f0d12094c1d58e532386395a0c3cd6b0c06182c18c8e4d0496382c1008186912b182c30488531129238606e88c9a3661aac463c01700f122a662985e6912b22a444a862d118e04f40a881571b8e4a946ce8d43031a25644b2897112b6191c4e948c781ee18bc9198111115200940158d03116200cc00e85cf118e37fc69a8d5f007a238420588c900f21f146fb48e188e218bc316863107ce37cc21288d90e91231e08888a9004a00ac68188b108e218b4318803f118e232c00b807911b31abc37c8ded0a25232e08880750066007431786310b9e23241f48440918f044407b88a9004a00ac68188b10b9e35fc46386a524de23241298e8c9193122c2f348c78222230e00b928e9163038406e8dd902d2396a454c895022201d4317923301ee0b14700803f113a0bac09e81731b0602bc452c13123661aac450c01700f902be17580b7015e070c65d8e7305fe386244ec62d2381225627288918ce6154c43b487d81c232a243bd2ed10db18b4436931109d62a42436c62d0c62139c2778a7290c7153453b4111858e00744318085058a18bc91980250056181c301862d0c62173c2f3886d0bc2034409d887d022216bc43b843708720ca46f58e511cbe15cc5368a9709d629e2088c5e70276178401886730c06182c33a86090b4a092c08892fd11220c640af81651b86223444a8ea71b06354490784e11889225698584d714ed2246018824b004a00ac17f8e811cbe4c2c53b8d6b09c2394a088c13b0c1618240b0811090fb06cc2c5840b01ee3aa44238d8505d604c436b876310ee1694749847507ee0fcc26d83a91d5e10ec74348778c06182c304831b02be0442436c2c510c600c4301860b049a21b4423813d063636140b588811d5d21b643b8031049a0b1443186030c16173c43e887f10da04f40b5831a90db173c163801d10c621f4436488d9aee3a44440c4d925d921fe31683291ca61644705487d8bce00cc43d48778b9e179c019887710f7122c05e487790c618bc919887b10ee05ac6f5487b858e218c43b801d010a18bc21d816b02aa39446b58e530ae6138463a4877858e0074431886d810a18bc31881e10879218e4318ce090cf13ac61148638c6218bc0f082c510ba04f465a82eb0c5e48cc66080f704ea335c0258ce90ae6071409886cf0db2119c657828b1996080c114485d8c5a) (ReplayFast.packedGroup 6 0x5c1018101041205ac6b58d0d02c205ac6a1420982d6342a080c203002e0b1413a81010411089e0db84db026d0826301860b113a060c0af831a8203040444684d725d9080e08080170146180c30582c504ea217465a8cdb195e0c6c0db80d71a1a32cc0b18ce509b604dc36b86f919c2052623a854d082a1262080c01703a2028c33982750202052465a8caf1a1a32cc0b18ce50ab633842a6820919c9052600b810102be05ac0a4419d8042100a0a4c275030607443398675036218b4318855b029215340ce8cf51a56064c97689c309d627920cec54d03a219cc2ad82088307347c6c18d0d1aa1052668d8d4f1a1a35fa080c0a30c06182c16382c504ea0c6c42e8d0b1ad634346a1804f010a10dc72d80ab88ce394200bc1d1014619cc301860b058a005c055831b10ba1c0421c897d1cbe28bc2a68e5a8157028c14580ab196a332c18e8cb88157057c95287ca802f005c305860705260a2c10e80a3020e180c16282750b5e040405581d1029232d46658ce119b606dc15880e508ea46a20a4c0910ce61824036804d0e0205ac01b897d087a22341db88770b223a742908e350f12114454240ab99d238e46c28ea91d26057c04682b1036e039423a80ab1aa5040630186070b5e182c18d884710fe28ca055c0f90d2d028e05180dd01560b14316832902020c0417f82eb105e0a2c0c1803f04ea005c94786a50d4e49bc92886d9029232ec12182b90b16080436082291c7216442b98e3d1c5a38a424587e88293358435f8d92814702ac162862d0652040417f80a305d620bc1458183007e37046de86c124a21a94450410181460b1431680ab06520bac0c1803f0292055c0b181011b9634c46ad81c301f22292080c19d015605240ab81011ade0acc0dc80dd0306080c046882f007e09d400b8d85251e1a9c8a386d9045215cc6b987d508fa35ea080c0dd0306067410182c50c5a02ac194814902c60bac01f862304ea06dc1d58d450566005c6a9928f0d4a1a9c383926f0db24c4c0988137044e08a4196810125c215c439384e30d290eae06e8183058a18b4055832905d600fc464836e833b0b1431680ab065205240ab816301460bac417828b030600fc6b28d3d1b8223841b7414981460b1431680ab06520bac417828b030600fc1d58149107220bc31682c50156028c0c1828b06520eac0a482eb04ea080c0ce80dd0e1506766e58d5b033a362a385c82f0c5a0b1405580a303060a2c19483ab02920bac01f870b1ade1edc6d0470b8306080c31682c501560ca417582750e16360c6d8819d833a1afa385c183040600fc13a88071aae1e7c38592c5118d201e0dc882f00ea028c0b78631020e240c0c58183007e2d5c0dc8183058a18b4055832905d600fc2a2886d119204da0a4c2eb02920c0c6988d3d1a8a34e406e82b319750eae05182c50c5a02ac19482eb105e0a2c0c180750ce6044c0b7830307561a262ad88768757377471a8e1901ba0ac465d40a3815605a497e80a283bf023440340a3815618b4162814f02d2056c19482eb105e0a2c0c182750146354469e8d2b10da080c0ef818b1a5a1afc6d586d5065e48946a282ff0d8234e20efced90366072c69681371a8a067636780afa5421e7a051c0ab0c5a0b140a7816906520bac417828b030600fc032827510ee38d46c1808d040603e405781310d9e4a8434680a31db2072c6d8879f1ce5028e1d3862f0c62028c1f48e8507520eac74893551d3902ae3188107105e20ec0ce828b03060b1413a8e230406350c344818b03be367407d8bcf1c9a1e7c0558bd88d1320ec4178091030600fc16382c5107e054430b81c91cbe11c434481fc907f18c4083882f107606741458e23012220fc0c14891803e48ba41fcd431ad601d40b98e5b1162019423b88910d4a20fa448c1c501f2023493786a9190e094c15982b1056a38247298e4d1cca122c740419d833a240a41fc62f0c624a3c3a4840b07c2394241dcdc701ba060c417828b1c46080c01f827526ba1a9c36c8229007e371c06e935d0d5e1be441d862f0c620f84205879d1cb520ee72885731cc120e66cb8d651b8203743db482f830600fc1628017105e038403c86a524de20e4685862d065220ec1758cf1107e05a40ab8cfd06de33d241fc6731a3e4bb4436855b0c5a0ca4175814f19ea1afc67c483b8c5a0ca4175867302c605240ad8d1f19ea156c4488cfc907320bc2338463107e0b1400b82750f26062c41780e1030600fc03c84670d4a49bc08386730c5a18c419482eb107620e409681630292056c02e855b1b9e3a146b9889190da06dc09b4839905e118c23386730c12352441c8d4a907719cc30481930322224441d88391b9d22460b488911b6120fe33986091ca2395c41cc3b7107120be00b85cf0cea060c10f82a5020e18c416382c504ea20bc41f88cb025a008402e88951a35232e3398675035920fe0ae815b028a232c41f818b0f26346a465c6030c160c649248d6b1a16393470580d505de2fda41fc6730396154c0fe482f9a9e005c13a8d1b0f2606446d6481da4a21a949b041838306232c4178425103920be4658183105e0a1c41f88ed0c5e18c446c80e100ca344423087491a2e1a9435786f911ea1d64682808d1a4e4d5423c82b51a26126435483a90a7a0fc247ac48908b123b64658183105e0a1c41f86730c12)) (q (ReplayFast.packedGroup 6 0x162c0468cf319e222947af8e6704060acc15a8f5b1ed216742d188b1118f13847a548b1861e050c08691968407019410186a8914b03cc7a78f63018a00fc7b384310faa162c10f86ad0d5e1bb437c8f67086216f480788ad1a4a3d923d0cf63114a03c475b8f6301e63d3c3d08f53118e3d7c458824c918f03cc7a780f11d6e3d8c0698d58916300d406280bc914b11cc23a8f61243e3d7a3d0c08d056211dc3d048a189c208a214ec1c503763d2c7a7814d053a3ada24bc7590e2219ac24b8f5f0b160fdc20f8f66913b0af40e8808301e9091623b8244912b11e47b1488d9eb249847a8488180da03c4068487f811a0acc94c4877829e3d62436c1571eb1218e23b8f6290bb3d641818f52908f0eec722483f9eb20c0c7a5483b836e3d2c0a4870690731dbc3ce479f882a188a383c1551ec91bde1f986038b223d9a14ec76700d63d5c073803f00f21a9414e8f530556180c7b484891ec23a3c1b6c1c11e990a763b38f5701ce00fc03c86ad0e461a943ac829d0b160db47b484891ec2435427084d71e9616be0a88f6486db3d5c07382af230a0b0413b8f54853b47ec7b0848906da3da210bc0ef1cd23adc3b3803f0fa902be109820b053a3d8c23a806b04ea1b047a780e5042e02bc1c98f588453050c7a540af84263d5404681ff1eb616bc1599323015e3d3210bc21304160a740788f63003e02142058f55011a3b34152834b06f61e747ad86f9056644120c1c21304160a747ac816503060e4c8e441838426082c14e80f11d9a0e1466a82a4809700b41058f51105e084c00f80851ece085c21b8585115a485c7ae804b006a201c7aa81ff030609d411486f70e0e20e40e58f5b0f3e3d3241ccf631eca3d3c2a685591515060e1058213003e3d4441780851ece085c21b8585115a20d47b18035100e3d941658a03070a07947a785e70a9a19dc2ad8182906b3d547a88f57053a09dc501482f842e084c7aa821f018a03c47ab829d04ee20bc21b8f670b0a22b4501482f806a46da403c439236e031404247d581c201e23c4c0e709311d9e20c84151d6e059c7b245af8372070c2d7476186063d62131c2b504c51c4617f8f588e171afc7a646f5886e08da135c33d04d6406236cc08d24fd1b060b28f588d6f165424180e70c063adc7ac816b02ca3d947a78149082a1a263b9929309ae0fda311cf650c1305ac7ac460381ce0ae420c87168ae3038c0dd85708b83008c7b345af9e9605347a745718b1e095e12b827181163d3212bc2ab00d20bb465092a903fe08147a882751eaa09ac138833d161104d62c78135001b000400682568a7f023c2398e1a8a7b175c7b044e380fe3ada1d5cdf51e950db600a8f66865b46147aa40158b1a105c15780e708ea01ac677801507e61d8494986ed0de61dcc2de8ce709321f9c3848d470a7e4a6200ac2af01ce163420b847500d6003c00a83f725261dcc94c853f0931005600782af01ce105c23a806b002a1dcc94c853d093100561d48f5d002a001c15780e7065a0b0413a858d082e4b14964876700f209042de8eb71ea615bc02985c11ea209dc3888f54865b163420b80e708ea1c7c39292930df249941fb431d9eb2054c0ab8eb7083a3d92121c14f1e9e080e0da8f4c83bf054c7ac418398d22a2a096cbaf06c20d7c5ad411196ce0da45d641079bfe37cc2338d0082032fe44d7811d161902ae73890128147011c80e84651ec5011e23384611ec1005e0518017008e32f40558169029e33944408cb48157028c6678047802e011c0b2816b02a637744408d5a808f005c6e3804702ce397a023c0171b8e4bb40a684d91ad5005e05181070c5a18c416382c5002e0bac194885d008e013c0a38085025a05846b5840b031622740db8e5b01ca15344ed86f50df2052424c8e5308e64d5472b4047858a18b400b82eb0652350c13a80471a16028c42e81d10ce6396c0558d6b02aa1a2444e40ab981e1adc36d8193008618b41948631036e337c4ed8545113a144c21d80aa808f0b1400b82eb014621740e88673058e0a4c380804d12fa21dc44e81550485005e0e880a3058a09d400b8183008e21746708cb501ca06dc080816d19660bfc68680f919a632bc1458ccb08ee077a080c6030c16060c16280a3008e21740808163063232d46708017020e19d42e78203106a0924088805b19f5044600b82c50146011c42e85cf0cea20d412480710221080e0db80e50c62240c0c58cb90d7e49f4378854b03b5011e0808161002e080c080816b030619d42e7831d2492092c6b58deb1a860a9471181ff00ce03e41b780470e020234367843908761a3472983a91ca10c7600b8203020205ac0c180710c06182c33a82c70b9e0c64121801f009a0934088c2a50bce178413983750221090e0b581d10ce602144be8439087637ac73082430a96396a121c62f1ad6394c72884e106d9080e0288208830704040518155063904060e886730ab6080c0e880a30ce60404672855b19c221b4431410182be060c6a881d10201060e0af862d058a005c194830303a209d40808d8303060dbc38086d708161be43ce8ea6841318bc34140178146005c66382091c32382c0a988811ac108260b58e0a802f028c00b820904860c760ab8cce8487028c0e88ce50203040443b420983a2005c0aa810102a6080e43b8e5e820319cc2aa401784ea) (q (ReplayFast.packedGroup 6 0x3adc40e8240848f0ae40338479019607fc03e92992592091c1778f590fc63d6a097c2b31ea9002e0e192c500ce032c43f8f550d4a1d64097800b00261aa415b82ad1ea63d5c1d48eb7230a162c2d2878b1ebd0ea610983a924910cb60e180670196001c48486a5258a1d6493781310016004c4708f69070a3d7c23a878b10fe162c1964909819623b603c84311ecd001e0e18067019600040038003007e04c47a886d724fa3a8c3b1858b0f163d7c2d28f6911c311e415d9298915b0fcc94987730f392146205879c8b83122c03e85c1110114f615580e30402090491284771faa023c29e480781ba01e2304c08d04ee4aa21f3cbb307e103061fa855a80fb030475b807d08163d8c0618f5902d63d9411b84211eb9030603e8f6301823d7c067842f084a21447b241c98872175a03ecf6300fa03047af8473100d01f67b181b303923d3c03e8f5b039a3d2c72a86091eca136409983e70dad182630488e080fb3d8c065827103923d3c03e8f5300d206cc15b82448c1307247a78f6301961ed403f41c99ec6032c03e8f53036607240e586091e95032e07080e5019522a67388f6081833d8c03e8f5300d206cc0608f4b039a07247ad8f4d1e9e0adc04580e511523adc20c8244915303047a588a902aa22b2463c40d179122b67b180c11e9607247a7854b1eca156420a84d7184122a67b180c11e963d3404581b300fa3d4c03481c91e9e03940e68f5b056e102c12240c189c20302304cf5b1e9a395415b82ef118d05fe3b9849881833d8c0bf8f4f08ea03942298eb70182188a0bfcf6308ea01f47a986c103963adc7a68f5b01c213840bf40c19ec611d403e8f5309b603047a786c103963adc7a68f5b01c205fa060cf6301ca23b403e8f53044e030430448519a4a3d7209ac2b9026918261778f5a883709cc22f832b19450fd633b85ee8283038c06f80cb9e9e1b0475b40c1836607347a58e55018101f603e80cb1d6e1d841fa40cb819601f40e48f4f01ba01940e68f5b03664d74962814124923d54431887e82831d8403e40cb80fa032c0638cf319e200fc0208f511eba082c126824b0c9a0c340a0884680fb106c03e41838e223d6a03ecf4b030601f220dc609083501f67a781cb1eb6214403e88a490a33d3c0e58f5b1e9a033c06580c719de08541098f55068e0cbc5a1895d1b5e066a0c1ceb701ba060c7b4807d04163d4401f935d0d4a49bc0d988a91caa04ca0c1ceb701ba06cc44a818312120004001803f0d2e3d4415782b5115a3d5c4288f54921303740c187b71e99106e1fa80cf0836012c03e83a90bd9106e3608f651e963d3c7af84db0a92079c53b43f5a492092c10a80cf00963d7c1fa8f4b1eb205ac7b284db0d823d3c2a4855914ed0fd67aa81cd02aa3d6c7a683471eca0cbc26b8a3a826f1b5c3b183f680fb314c7af841b049604fc7a584e1049604fc7a58f6705d609342c581b3026e1b5c8d987630d56182475b841f00fa001c1fa441b849a3d9c6298f5f04960bac2c581b31eca106c09f8f4b09b604dc36b876307ee11d47b1458589c20fda0c1c5d305d6030c125924904a2082c7aa8f51011a0ad4484858503063ada484c2eb24923d5415a808d0496007c0d980cf01863d644568085009605ac2058f5f1eca120c26d89091019231e0458696915b245c7b48eb701ba3d6c0d98065115a0bac98a8f51007e0944924935d0b4a3d549628f5f090221fa456c9171ed23adc06e81b3019e22b47a8803f26ba1a94937813709c213647af8f650b4a349490f8f5d1ec211847b148ad922e3da475b88c7115a3d7a385d26f0e15245e3428f5a918f169475148ad81ba138424084531ec5214698a83751ced20d617686a9000a3742403d3551ec116160e588511e9d060e109820b0ada00d4016801f0d8202144638f5f100e0ff421b8f67196216144568171030632b441a48c7803e021420582131eaa3da415a82490062162c24188c707ee245c1e48f4a922f1b047a781b7176624260728f62918f00c41e488c691c3182475b48a991c2169445448e1806a21ec454c4e11ebd1e861098f55006a0ad47b484e11ebe169443d43ed856a3da41548f5704061e821e4c1cd028501d6175807500d611d407089090d4a4b143ac925111c20f247a583ed1ea60bfc8c28f5b11523d521f6c41f0b2233b21e4c07512121a943ac88e1083e0fb418181571ea611141e449098832038403f48e188ea3adc2c5841907ee23844634907a4923d52470ceb7083203842c5878b000e01e435786f902ae053c7b281491e9d22a60e1887e87533d2c3608f4f107603c4175824d0b162384042840b115205c494e84391eba3d8c7af83a908ea0fcc3af91b309c204da454c0f105d60c840b58ecd1eca1b047a78f63120622a47af490381ca089c476c1490df21b5a470c6c11e9e3d9c0288053115a26547ae8f591ec6108c0b580811eca15342ac8c308c2f03cc30b48cb80e20c3431083bb021e12a425848c9875e0fca201c40b0856100c1da8f5c914b1a147b4483b836e06e4392cf4b061e3d6a101c08d0b4a3d7c03580d3018a030c05f82031d6e03bc4408f631e9e3d5c23a82a904ee4aa416087250df220ea101c5a51ebe3d9c069803f083e01e435286ad04061c8c7ab82a904ee0b02101cf63040611d423c8f5f0b4a3da2101c0f31e9e3d8c06980c3007e) (ReplayFast.packedGroup 6 0x3d42196c051264906760238f690b823d5c2d28f530556162c0a086c11e9e077c7a581b710c61b62025c0471ed2122c7b3802300da01f406840479ece008c03680250096163c2c68f531ebe3d8c0238f5100a2082c05ac32d006d011e7b3804b0b1a3d7c2c78f530b16011c417824c808f3d9c025858b0b1a3d7c7b1858f1ea6008c03e80b5086e3d740238487242d02d60428e370339012e7b1862300963d7c7b384170196120c3608f4f0d120522025c5d300961b047a78f630a9602d454691e90aad02d62438f611ec603141fe82371ce1012e21c8f5300961a1405a8f5a8873245c2428f6700461b047a7807d0ae222047ab441b855611d420b85910f121dcc94992c916c90cee23a81b7082a136c19d800f10190cee20a833a87cf122444043ab8d823d3c2a68706867706dc26d83e6827311d420687ce81673d7c7a982ab019611c435b8f6909123d8419d80b30c0634ca059c1bb038a3d3c7a586c102723adc05990d4853b0af403580cb08e2082c1098f511eaa0aa414e8608865f3d5c0a0848b090e3da47b0824d0416084c7a887031ea9071e0e281c70e490cb61da83bd11510c4e1288f631eb20c0e175830305fe3d2c1968f5a85df0504135d2c500fd095e7a581c3075504e626b85ae81671d8c357807e804b3d3409c8f4b011600947af80b30b4e3d8c23a8ba6840701f43f140b58e22092a012c1391e96071405a8f5302723d2c01282ef1eb602cc101858b10c60bac03e8f5904ae3d5c1c983771ec6032c36c8f551e9a022c176820104d63d4212bc14110c6080c2c581391e96009417782571eb502d601282eb016908fe06291b6840700cc05e81391e9602cc07b8471090e3d847b181c5011e032c7248f63019604e47a5806708e2071405984871ec2023c35486a5006613642028f65086a10e47ae87491d6d009601281391e9611c40e28f63019603dc05984871ec2023c34b4025806646dc205831323661aac20d8eb7047e3d4c0128f57028201fa012c0310406009211fc41b1d6e0c4c8d986ab0daa489420580b3065e08fc7ab80b10049106e18986d70df21b047a788511ec508fe20580b3047e01e2197cf1f047f001411f431382723d2c0e281391e9603dc09842658b4a17b2103c00d0f4d009609c8f4b016603dc012802b00fa034444080d301e63d8c75b8f4f036e04c434b91b300021aac4764203912a314c7b44139805604e41328f6904063d3c30b89ed1ead080e1328f69112a3d340da832f06263d84015802500fa04e406880d304063d4c034808b016603dc0198031040e482436c841b1ea90cbe1978f5f062611fe7b0858b243d0cbe1328f690056009403e813901a2034c1018f531e9a02cc2ca8483065e3d3c0da84dc865f034c3608e690ece1c5c75b43138b263d7c1328f6908fe00ac012807d0272034406983131eb6080c7a98f4d016603dc01980bd0b160cba2c9c2651ed2080c7a985950b25099609c810f021a00cc6798cf10bc6162c2d08f5f04ca164e015802500fa04e406880d304063d4c7a680b308f613740da8f4f0d8239a43b3869b1d6d137618e8d32865f01a404581c10f4e081c1759209065e0dfa0c4c1890663145422f426588b23d82121c3011eb104e62d381391eaa3d3408782431ebe121c24585271ec23da428c826484873d8c1018f530b4e04e47aa820508e201a47a6808b016603dc67782431ed212247b081c10676081c94c82ed24124a4c2c985971c42435419884dd2335090e2388f4d016616540e086d8827304e41218f58827304e4018827f04e504e67a6808b016611c41018f5300d2081c90480f7006204e2197c32b1c4104e67b081391c410c4e7a6810d01ee00c41ab88a50bbe482418984890db90c4e2ef9209114a169c7a6835704063d4c087810d006233cc67886f30b1616847af8313037e02cc07b8033065e1b640c4847b0a2a117c7b046f38bc6229236ecf611c420cbc18945df9e9a06fc04580b304063d4c03485a710c6081a2d3c0cb1ec50c4e7aa830f84e641fc13642038ec202d20c1c59f0b4e188209cc32b04e502d6018824a816702cc018824b016602d47b482bb030504be1878138816b02cc07b8031016a122c2448f631ebe3d84101824f05d60cec0978f4b09c21fb4187d1b521a904be01880b30406093c6798cf1021e0c4c1878f5b18b204ba19dc4190f3e3ada101c0b509163d7c2448f61075e3d8c05d80f70b163d9c20b83f30eb6496c101832b1c423d32101c0b50b1612247b0848b1ebe02cc07b803100fa09cc7aa82b31eb60dfc6cc82eb1a1e3d2a05ac0b3004a00ac018807d01a202d41398f5505663d6c1268203111902d60158025016600cc00e803119e633c416f80b5049a07ae2ce81ea816b00cc19580b301ee043c2578f4b08be3d347b085e30b1616941c88f5e81670094015803100fa3d4c15582b11eae3d540598d0304d902ce7a982b11eaa00c413982b91ed212247b0848b1ebe0ebc0128f6305623d541558f57056e3d6c05d80b5016603dc019801d00560cac16f833b1e9a388436e929320323d441008691007e3adc3cf86f6875306ec12242478c9a09242d54229806201f411484790196162c01a8067038a091c7a982131eaa023415a92e50de6177c2df93531ec1091e0e280cb03fe00b403e82b9048e02340478f551ec208342438f511102)))) (q (q (ReplayFast.packedGroup 6 0x947a980151e96000c00693151ea20fb44834005802a3d2c0078eb7001a034c0038f57000a3d7c7b3841f00fe1c2c3524007804a3d4c00180151e9600340038f5b00163d541f6888c801700947a980151e96003c75b800d01a6084c7a687b7007200fc7a88287045d001e0068f63004a3d4c00a8f4b001e3adc00180bb016e034c15d80071ed24d74352800b1d9100960078eb7004a3d3c00680d300fa3d449b086af0df23d8c7b384310f3901f600182ab1eae0ac47aa828705190096001800d01e63d5c1568f5b05523d541578f6905563d4c05d80151e96003c75b80051ebe009435284e1092d009600680f31eae00147af8003055a3d6c1558f53042e2232002c003055a3d6c1548f55055e3da41558f530e2219aa001c86306da00147a98271002a3d2c00680d3001e3adc032926b000600fc34b8f5105d64c52002c0151e9609c40e280251eae00547a5800d01a603140078eb700ca1aa494c926b1aba1a94964800500fe090420583ef0b16101c7af402584e200547a5800d01e63d3c0db8f6301a603140078eb700ca1aa493586a5008201fc0128f5d08323d946928f5e808f082c4234025885e01fa00ac02500fa050c42e80151ebe180c0238f570556003c75b80151ebe218c00680d3063a1a6a023c02500fa050c02382431eb5011e00a8f5f004a01f40a1886305d6011c7a98603001a034c0078eb7056e03cc7a781b91ec610641034047804a01f43b08142802b21b47b18f65004a01f40a1886305d6003406980c5001e3adc6798cf1085e00547ab80f31e9e05dc1818301060e0bf47a98f5b21c20adc0dc858b040d0056007800d057a21dc07a400d86da3d8c43180af1ebe011c00a8f530556003c75b814101663d740208425228e0034047847e816702e47aa809310c602bc7af8073008e00547a982ab001e3adc0a0806500fa0ed40599299011e3d8424380d0816b102c2eb40b3815e3d7c05a91b7016a02bc7af84871ec2023c202858b016502e67b18863015e3d7c02380151ea60aac0078eb70282019403e808d040a1b6475292990b16494c96293031eba0ed405a8e1320163d847b485bf0586099c1c0835f0fba3d6a05ac00f1d6e011c20582ee8167218c02380151ea60aac0078eb70282019441a40af816602e405740b3802a3d4c301800f1d6e011c155814101663d9a057c047002a3d4c155800f1d6e0504057858b1ece120405940af808e00547a9800f1d6e3d9c2c8886102f500567b18071008e0af40078eb700fa3d9c011843101a202bc1978f5f002a3da414e8489049e3d8417581c7107e138409790d500061d8c357804a815f3d9c02382bd015e09947af40af8b16003c75b8431008e050400a8f69091202ba023cf57008e3d9a03ac5bf04c501be92493150549012e20c87d4808f003c75b80470b160774023802300fa163c2c88f6905423d7a023c04710be011c025864d00e601c43b4806f06363d7c0078eb700ea3d8a025cf59008e080c0078eb700e23d4c03785a71eb60adc12b404780963da4011807d008e3d4c05a80d0808f011c0258f69004601f490b81831ebe026c7b1800f1d6e107c011802519e633c4065819d1ea24c54105864d108e3d7409c80410ec61abc3ea418388e2009424383ff07fa3d8c7b08183007246c412482288307023c0078eb700fa3d8c21880cb00ca33cc67887d508c21ab435792c51eba1bb437c85bd0f3a12642b78f4f0a8e0f847b284bf030605447a581c5228e238415a8f5b1eaa0e5c184833d06ed011e0078eb7008e07761898f52833b003c75b841f007e11c4012807d00f21a943ac83f70b0a20fc450404780963da40078eb700fa0ae405a851b1eaa169c93b92510d4a011c7af84830165011e0078eb70806011a05ac2b9001e3adc23885a701663d7c2438f631ec210c41b6853e8167107c34d404b8046003c75b807d1ec6012c06840af9ec247ec3b186af008d012e2448f6109163d7c8fd87630d5e10c4065804789c6003e03e806d1ece008c0238f69015e003c2f080d0801f02bc0238f6901663d4c2d1859d1ece03c47ab8f6300963d7c20b84750d823d3c03e8cf319e2003c7a583ab0f121ddc391879b11623d6a007c0b31ea63d9c0788f571ec6012c7af841708ea034c057858b00d61b047a7806d004a06dc05a87890ee61dbc94983f302720fdc00783af1eba1aa47b080530f42488a05acf630d82152c7a740b380963d7c7b38f63082e11d40788f5701a602bc2c586c11e9e0aac05a841a815f012c7af8f670d823d3c0578f530b2202cc06980f11eae3d8c20d82ab08ea105c05ac3ab24b234ca059c04b1ebe3d9c0578f530b22011c7b480230d823d3c03e80b31eae0f9c7b18f6108ea105c1d788ac8167012c7b3802300da01f406880b31ec502be0258f5f1ece008c3608f4f00da01f41289185049a3a8c41d8f55003e3d4405a80d1010a102c05786c11e9e3d8c2a580cb08e202340258f5f00d61264122877505521b6c7ab81dd070221ca05ac08d00963d7c03580d301e23d5c7b182a904ee11d4954404b816a011c7b4804b0916020c20340b59ece011c7b485c11eae3d8c011806d004a162c2d28f530556067438f92c9048207fc1008f5100a202d20cec19d1eaa011c7b485c11eae16947a982ab0b16012c7b181410d823d3c0ef82c11e9609d444e832d0a7a) (ReplayFast.packedGroup 6 0x45f40a9910d0d7e42b4890911b01ca0acc04346bf81ce0aa48a480878122021c23a806b11924a4c94c84631f8a06fc7c4469787aa117c98a820b049a16741498267086e114c2c28051041201b4442869722fa043c03d920a8d2f09342c5847500d6102c82e90472086023c46480e7055240c494981c12531117e14985ec84cf082c22f824b0416099c126445f876e0144036820b244602541049315057e36cc3834293841601440368ea3262a001c11a8267052a0f541498305860a117a149c4530d2e001c14986bf029a3dcc231905c8d7f3e7423190c28d2f4c5405d8051041608d41ea800704ea3a8c133858b0526102c21b84530b0a11d42f084590f3a102c3b9877125261acc464901f181e3f322c2d05902a64502229c20b049602ec21d843708160144104820b00da0bac229902322fe45d475584db263e08d436b857f0ec643548bc80952446170438390350499114e105824d0816162c22986970dae1d8c2c2469785d602ec21d86bf1fda4c7c26d909c88a7099c05d843b086e0144105806d1d2a406c11a83d50afe425c22f81bd22de11cc8bb84d908a5117e04a848908be17040384453a2ee45bc28c854708a50cee26d8136860b122491042678c9a02ec21d843700a240d436085a90cee186c2b584cd07d1089e105922305b6082411a81710afa0c1431084af11a902ee05d815f229902ee05d80f70e2e1c7c0db931505d610ec21b840b026249f4378822722ee425c2a689db04ce062c7e480e91805089e07b81b705d604c436b876305b601441058475049a162c1fb84db1d62042a05dc06d041646f438f931505d61c5c21d8437081601443888ea30b1602ec8ba917908f6089a05dc0bb010e057c38f931505d61c5c21d843701ca0cec8a040bb9d46162c048871f262a0bac38b843b086e102c05d82270d2e45d2113c7230ebe46cc11386bf21391c8e1fb88c909b645ea34bcfc908c645ba19dc1b708ea0cec34b80ff2139042e0858cc304691c7e0a3815f209d1c5e0ac815f21691c4644282348d831b04341412f89b604ba341c0510d051b0681a843711b5161e85d88c30b0d0e66192864b073114f602b8234853314f414c86c083871c440de81b7038641a2388c711036a06fc8194711a05a409a385c62b023a383a038c071006e093412584af19851c1e244824d0dc212bc0f5470381161ee237bc4d907f1194e83986528de712ac8c591ec8ddb09fc6c346d58daa431c2a38c8e8dbb01b402792de8dab152464746c1807a03749ae46078ba2181c23488848d5b135c26c90508cf3184c30e85aa8c7f19e46b882910bdd0e8e33d835313aa1b044e5834b134a263431f89eb0daa1ab44f78643093a0b441d146d98cf614342a946d589ca139c2a989e48d97087c34e46ad86a618fc4f5834b06a626944c686790d16497231fc35313aa1b044e5849d131a0d2c4d282d10c561ab431f46c186a636a435bc9dd0a82275231fc63f23351ab61a9856113e11aa616d86808d374dac4f2468b843e2052183c30707111a2607782f08cd734ec50e46238d960e22303c6070b0118265728a508c0f362411685888bf311a471d4105820a0d7c2fc4603a38e230a2fcc3691321177e0eb8baa8b83187416d8e3a8b5f075c169432f865e36422d3c18d17550b9e83e82e686670cd419983f9247249da086c10d0791168630986190c3e3ab41394123824604ac01b43ff827a21d2133c1b507fd010602082668b0b12042c2433b81ca0cea0a4c0e50291102620b840881bf037c03f4011837e00422cbc507069d095e3038256840f0c94103459588ea231a2c9c091245906a616281a88ae300ec8b8453f89ae40fa29ec18d2149120e01784828a3702247bc44e38c52250226ec5cf158512fe31585f8892f18a48d641e38a62078a248c62b0ed9120e00d8a3688ff16ec99f445d983e14ec61444539d8a321a21cc0eb1a39106e312862b1679100e02d91ee87ff035c34543f9837a4a2a1f9c059076e0f921f6c5cd0bc20ff45ae43e7a4ae44f212bc60f0c3a185412b43c583ae12421e0c50923b50eae2e792e2874718a48cd8c470aba36fa1c0c24d1d4615a42c140f585923812050c083014203d21bbc4470fd211121b6c4a710a90d3e09583db099d0876124821c83eb14c40fa433d8c5e48ea19cc6311c390cbe97b8baa865b047425e4285813a4654142431d869a3f02189cd292175077e2af81de860f1d34179430386d22ad217ed0731b2100368e9800c85df11d422942c3836e076a15dc61d05b60b64442924e856b2c5c150c3d1161d0a767cc829d0796298214ec3d11f3109c6143832c84cf10a484f92c7100d099604783f884c702fc06381fc804b0d3c012425787821012122cc5b16c5090e24486e08483173c49b4229878a117210bc62b233d084e9968c8a840f1444325865e8407173c9b741df87a215d20d5c353035507760fc8ce2838f173c2f741b998ce14ec641419d86920e820c1c6110c3e0c62023c071008d05ee15886d882830b44111833904b6229c0c882e6827304748fc84bc81970f64267861b249d02e62d68aa707f60ff422c40b789b20bd2059c25b254d02be4b9838680fb13ac9a640258b9e4ae200ac34d0cce18c4666400f8c3a183c18b400d86a20e8a005c0e5196d001e1058ea304624374769400580b2488a001c00505d6)) (q (ReplayFast.packedGroup 6 0xda416a86350de612ac0f987d90fae1f840dd873f0e661d5424292a705e64c34071817a8e9b4cec61541d983b226c2358c6b116c21ac41b48ba488cb229c23285c88e930eac03b4725962a1ffc58847239f86453423391388e3f06443c947178e2e1c7c23184611f751c7e89984671f791c5e7df914508ca44d2388cabb1b0d07664de84eb1365006600c81d881b3006406c40878032021a085c0190215100e00c84028247006409146078032181a1ffc01907fd17e600c85f88577006415d470780323c4a006c0190019001600c80048ddf00648de46dd8032482a36bc0191b111b0600c8c888d7f006455b46b380322d0a34bc0191aa91a0e00c8db285bf006416f463f803230d230cc0191109170e00c8e808b83006468145a3803234ba2c2c01923a5034600c80d0806f006401b44a9803212a227fc2230e1501f603e8be0896316d453144af89d62eda256c34d1d2e304223dcc1d07a230f222fc4ef176d116e0fd83a088a70474763441187d64aca204c52b1b990fde23a83f0872b1744971435986b24a248c3406d86a60a7a00cc84f0032143403640738376076a036c01900e601b42224391825e41521b7c52f09fd07de0fb83a486330c647a38e3122e90cee30e86130c32187c9554319a0da102479f430f8ba62b7a182c60f0c2214146d342bf8b9a14246f442b58a0e032a159c5690416160a156c2d10e521a7498e821f0aba49ca14dc04f01090a565008a1884cf099c1ca4293852606440c790008527000c0c68f9a84f319c42f3426f856a0f2c591426788b6064c0c68f74847f30e48f34233a18e3f44686902280e314a429784b080a310dc9014029876a10dc11f400780a2082c0038085018a3a8c014898f00e1089e2088232841345b48bb840d22fd07a64d3817d17c502c6196811d05cd00a6036805104160824003824b010a02fc75180b10b3a145c15f823500e200a4326857f045e1c0465f82d703d100a61eb802883d318fc56d41d9861a036446540b180a23a8c10580b1049506ae044808f1f0904de1a5833e800f082c003824c82630234044808f1f6504be27084d922ad042e09184ce81b319943108087895e021a04fc1ef0a6206aa043c4ad006d001e003820b00e3014411a856524bd001e105824d04160144341857f045e359c105806d00e2008c341888501ee014498a8437016215fc1ea83050c9a0bac2c580870876102c08580d902ca057c93080070386027c097902081b304dc08580d9041601b403880230d06221407b8051262a10dc058857f07aa0c146d9859d0c9a0bac2c580870876082418c8e5d0dba001c0b88131223e343c88e413782160364028820b00da01c401193150c9a10dc058868307aa22146d9822f0afe0c142ce8209057a0a8c99086dd000e03dc2c5820b061e09cc930832b227a45141c8908c825f405c80e847b025d042e98a868300da01c40118083010e193402883d51b66042c0b2831907da39f2098d0192339042e036805104164c5421b8071004602c4341857f07aa0c146d9888505d6021c21d813102e2042c09b84631bae35f474f89031d1504de67b8cff1a42240c68a413180e2008c98a8083010e014421b80b124c217840e79216825f0cec09840d98416014411782910fed02ee27584f514ed001e04380071fad02c610590350469021e038802304160144036824b046a04f44424007800e02c405d8051205e411482981c3206e021c07d818d0706038c4c0828f03b24104377925b17b102ee0a68165209902c68be8266800f01c401184370816082c028806d1d464c541388007052a07a42c58235206a09d42e083d5110a0c141a280f7027a416c817905720823dc423d819111921d6c92d86b317b2303c829919d206d027e05d806d00a2082c21b8071004610ec20580f9013e4c54003829505d608d481a85c107aa0c1418c81650386431485e812f2181027e2c5843b086e102c028806d026e05947df820b2296027c26d913c813f02c404f8191211902c61fc93072125027e02186cf0dae1acc3b1822f04ea027c05880d907ee447209bd0711bb6431485e90b71f3642ac0c884db01b20ab40088b6d214e11ec9248227218102ee0368051086e162c21d840b03a2070c13c8293034e3e1c14d80bb056604dc0ec826f12c90ace07c840b04164c54003829505d608d413a83d5206a34341828fc7025e3f2a14dcf8703a210ec21b805100da021c8178d8120ae3dc4829931504e203ec03580d7044e4104664847b20b50a4e041829b03d217ba05dc1d103861bc4149927d0176321a09bc0b101c6447426d8137173d0a4e07c86f10dde49f492d836f173e0bac84a924917b2444213cc1d10386456c82f909901f2063413c8fcf03d2448c1c180e303b21bc4377927d24b60dbc5ec82eb2492444a13cc18d01ae010c2e1809f04ea001a137c0bb09b60e0c88e4087841640bc8228f71206e06d4043838320a6099e930904c8177414c26d915480e3114c038906102a64532043c18d008609bc48c407180a2082c11a845f262a082c126859d0b460a4c133845300a2082403683d50afe021c04993210b8201c4465905d08c63dcc1478980810f082c126858b0526099c20584370176114c2c284750d2e02440438fd920ba411c82190311ee62324073804304f206443f7875a810f082c126858b029a) (q (ReplayFast.packedGroup 6 0x12c423f8a60815f117c51c406180c20c8409f837303ee17842f385ed0cee0e5c2ab80ae827f018419080af03f60e8433d8556815f02bc2ef412ba5ea29aa057c061064202bc06180cf06e6079409f83a1041a0c540c186fb0cde19ec2d282d302560b9c0428a8702e90b9e283876085a705b40b884d10a0e08da057c0610642193405781f78046161406887f703ed02be2f085e70cee02bc6d48554815f008c28383fd015e16a2133c7f7073d08360118cd50d7e0dcc1d041dd8a7629e20eccae3142d05de2788a78813718c433284a70c41018604d86ef03b201842e9863503b905be0b7830102ed07761ab86250fe901862cf8507261e1934011837b0bda0774030844511021bb43a041dd8046141c2f6930f0c62193416a85ab0b86220430d856d0ad6111c2cb83ff024605ba0ecc09b0dde141c011848d0bc2076409f8679269610f464a83d3256e09242ce874c83b3026c377848d0bc207742e985070c62008c0688083088a111c1fd83850b3619e41ed92b708b20ffc3a686831b0e126c64984c10986053c10682d3029e07648b580ed0fed0836283802301a2020c22383470e221c1c106826917460a54133896885a718d43b482d30a760b9a169c54905a51da63b4854115011da63128a75139e2f1c638817d0f190b4e3b482d32302292a3b4ca3d0a6f28ec29b8a3e8e0f0d1c3888269015919e61fd838525d2187c2cb8682891b026c377848d0b3f030c4bb459389de2e12246c679261e141c32680230bda01842d48445015e220429582290919018612483fb07fa167c09185c10b2622043a6823107b6018233cc64d004616ac33c861b063e165c09e87068ecf008422c4763804617040e347618c62008c21e934b07a61b723a6c63109521b723a0c5e107fa123411485a88ddf026c31a86ef15e91c460508076891b17841fe848c81431acc06885c1014119c628686708ddf139405d867183ba1784999410382060c5a311c1dd0bbf42e405dc0bb14ce13bc53541dd804614340ee81e701a10b9e5258d6906be28ea0f5c6710bdd026e0f582d7059a026c31a85e10ba6177c19a86090e2213946b4855506be361c29582e720ea044c4a441eb8136174c2ef83350c62193438884e51ad215541ab8665094e07ac88540af8ada1d0204dc5df066a02bc3b0809a815f177c19a86090c9a008c3118711015e09243a6928d0ec216a42b581230c3615540628d870a5613442f68cd524320f9402c86ef10e63b34152474d8bbe0cd432687610b5215ac22c874c8ec3175c3a6cd870aa902be2728d910fc21d5432680af22151c4619a85df0e2215523a0c61b0ad6048c26646238bbe0cd437685548bbf0cd428188050669155622e853d8b7612be5638a8a866b0cd485c40af86ae02ba151c29f0a7a0a8a19ac3350957296c2758a5888bf16ec520443f802e48f2060c389070e074415e80c0880742841fac3f50aa50cd62dd84f714d90cce20184d085cf2bdc2dd8afc85ab17841fe85ac83d313e42dd8aa283b304a40d3419d86e206720d4c249024902de2778a78813f127408e82e7097101f603e809f144e02dc0d481d905aa0ccc6d481e914b90cce22f8bba85ab027c58d80b683d3189483b41d980fa25820d4cd910fb21cfc0ec81e906d20cd46d4817d03521d320f4cc7b1779076658d8da9136902de513807d03d2076451c876105aa0da431d862506661b4439a80b718250cce27583330e52261c588433385aa0da431d86250e6a1f6417a82f3087e0ccc17ec7470cd107a67378a26813f01f435884ab095e07a417e809f17fa177c3b1855503ae0b5431d862325a61d0439b80b71841188e0be8da91851155616a863b0712188c8d583070e9e16d426c85548ec726dc2a487668bbf26e461881d70ec50bf66c882fd0fb21f8439f8da90eaa0cd44da817d17c6177c61441e9895e1ac40f484e510091d9e8d584d913651d8e7358da90e9907a66c887d90e7e1d9c6d4833503d214bc3b147678a5e2e943b1d32f0a063782257cb5313262d842579183095e139429787631bc22eaa3b1c6250eb71b443a744af865e07440eb8f7d16e912ae03e90b90ec6309c27286b1095e1d6c3b086bb0a8a139425582d50c760e2431182d3235639ac183874f0b6a121426c81c502fa1cfc2a192a70f2e4b2493b476190ce305a3adc4e5136226e44d384eb09560b5431d83890c4646ac183874f0b6a155639f8332895f18945d281a10957074431286d1233e1fe415e91ed0aaa174c1acc6770bd10bf65d289a126622eea0d4c3691b221f6439f8b1305fa30ec5aa821f03522ae203ec07d03df297c29d8a5a80fb078c03e8a6103de13940fa41ef94b236443ec877d269a296a0d4c255035101f6358876100fa12ac25781ef06b213940948dd308bb117429c854118410d660c58358895f078c03e44ab80fa078c04fcbbb0a762eda03ec7610d6212bc03e809f03df2f9429d8be0813f027c60a853b1825027e0c587cd06b101f625786b10ec2027c0f78bdf0d7618ec32b87d90efa01f20f7c531031607bc982835985aa12ac379832f1ff21f643f084850e7e1d549539271261a0aa43ad409f8a622f9c58b81ef260a18ec2558bf320521f643f081130e7e1d5404f8359157912be3b08bb5095e39ba3b0c76103c61d8e5b7844d16e11d865ba853b16e11d6e07187ae83e7) (ReplayFast.packedGroup 6 0x1fe439880e7089e112c2df82590d0e0ba408a836310fe046434840b382e202bc0588d71043e1734318800f0c4a0aec2978e0703e61f9c334873d0e62468c50f8a9d01662bda0f9c651004e18940f942bb8ca205c401380af1ae2087c007862503e6092631286690e62468c39241f39556264c14282bd1c0907a60e881130335078e312860906c2297c6cd896082e302bc1248a6113f22d0450840af8162008c0f185cf02e214bc057817788d2243c0e7845e815f02c40f181710b160ccc2dd86310a5e266c15d80af0c1205dc0f9417183c6173c058802303d21594234890f255a0c340b891bf001e0d2c01180370952048c4298c9682e3078c0f4830d08d202c42b292ad0046173c4878037095235c476985d90bc2003c1bc92b70ba6194419485cf121e11a40118123068e0cf4262817102761d8a1a3c67b099a13941eb430d8406078a0f4c1e90b160c32031c0631c8e3cbc2118f3a866b3c6478e841f22790c362dd82bb0c122a2c27c830c83d3078c05880250a79078e05881e31ae207a41c6828d0b9a243c0078ed30bce17842e983df078e194401180270c4a0d548df83351ad20d5c1a3435586f20d546358338871b0ccc0f4433589e210b44fe846f12c90cce58d80b083d3078c85c84f909e2194476983c7004e003c5529183139e0ccc59641e381620cd41c681e303d10e362dd8335085a109c3128a0308de25aa19ac5bb066a2cdc50d43358b760aea199c62508de10b459b430f813a047400140b1866a35c410f80b1061e0ccc52c430f801e12c2058c335071a35c410f85cd001e02c427b84eb0bce1aec5b8830f16210c6e3938733239502c61c68335063635c410f8ed3078e194401385cd0c5e15542f385d3001e18d432b87d723121f643be84ab133614a40584555801e18d46c885550fb217fc39482e312b2283c5059331143112c65098bf3145112ae512868687af28946b4438d84060c6a199c4f114cd0c6e6f18334861b36443eb86f3090a0d843f087550e661f643948a1b10b6468c5ee8c9b265e0e1c0db890c8577003c5184249801e289c2dd8a3082e71594011890f0b022d341248018827b0d4c19e40718aca46941da8b4c80330f5c00c40618ba217e2022c2fb061a05ca00cc56507be1d32007c07100c200640078023008a181c2e685e7006621ec15d850d027a1114671815902ca2ac418d42b38d0e1fe43fe878f0eaa0e341598a670a822fba159c4eb0f7a2fec8c98c0080e30064338800e808b01842e68019001e179c2f7802305760ccc16591dd10e603c480485cd11b619346b883dd07aa34a411785b3056601148d28cc3086a01c42ad43338032099c007c01900c21734011800f0a5e243c0e7833308d2117e254839b82462b62199c01900c217342f7800f0a5e2c6c8ee8556863f0e6c2ab41cf803a0f7c22f890f0c5e008c2c0861b0c2a183c199400f8ca2018401380190b9a167c23481cf14de18d410185ef0bce003c10f822d05220c7c1e391c71b6a1cec19e8529096102c605884b6863f167c03085cd0032003c11685e70ba6194401381cf08d2093401185810c3a183c36b84ab1ad204f490d400f803201842e685e70ba6167c3288027039e11a412685830c3a183c2558d6906ae003c18f814f02ae1562258c4ab0ad5073e03085cd07723b4c2b28603096222e470280611da60ed481a85e11ae219348d280070c5e008c14885c1039e0c242e18e410cda155a0e7c64d234a01ec661833d05f60c340b98551039d169631285b9140a11bc4b6459f80c2378c85c84ab895616e42788a7a8b3b21cc5f8459b8046186436b85808033006403085cd0bbe042e1ec85070215165e533853b14d5164e0af84468b0b17345f8456b8aaa02c624f849d165617fc24f849d016227322aacd9f096d01160228e048243048470f44d1886e001c8d244c3821205ca260d347138512c62e6924f1712160a00cc019074207ba246c53b14bd11fe52d84ef14bd0e862dc83810741042e48780230b02186c2b4810a88bf008c2c4858307be1b5a22ac5171c090e0629d8a7a82e305cc344817086370e0418d43ff8ad2048a1d0c5b9151900663288061004e17347698d7100be159432680230032243c5a68683049200dc25481230d01006602f85650c9a18bc0118d4107c60ee42898c27076a4694003845519861e9400c82fb02e50e7e06280cf03f90dce0568981088d0c061e58c4685a711445c84127810e149a030c2d300c204fc09390b914f213ac44d8a6c830714a433e4127830616d40308a53027e0b4c09382d70c4a143436c86d10e9e03041ab8340824f0184169813f0a1a060c09385d3060218d45208a5106be1a1c3fe875501810c0631a86250b6a290c37f8a52824f01840c185e70bda173c91482bd2482049c5208a5115262a54501835f0d1d049e31285b51486049c52942d380c207da0eec1dd1515060e9c3818300c204fc133c1fb19c5084e0fd897c83ef0b4c53c87ff1515060e133837306ae177c190818300c207dc2448d870425099e0c183210bbe01841338023060216142448d8705a612ba180c06105cf033c2f142d3a3fe14ec0f242138c6a189436887f9041a1a1c563897b042508362da91ff0a722a120c1c0611316177c6d486350c4a2bd436191d50b26060a0f2c5b514f5060e14a91ff167e1a745e9413f88fe))))) (q (q (q (ReplayFast.packedGroup 6 0x48bc08a407584ea01be88b80c10162039c87681ff0231007e007800d040602cc1bc801d00fa045c328832921b2007c007800d040602cc1bc8651065201f408b912b225e11e42f682c70b16008c0378075245e17048768fb903660ae4100808901b60bb200fd12f21b2173c639801f0276092c05c91288167007400685cf00fa31cc059814103720b7404082348283003405982c70696199c00e86310b9e01f401181b10bc217942e08141245e0a9413480230a0e079426481cf0245079628384a9099e0f4c16f8853006d050603e801d01030f6c2838081088d04ee00f83db04e6449488485731095046615587f0803b050400e411588c63ee2065c13b19a10306924824b04160a7a03ac00d0b16080c13a800f2492092c10a803503fe0d1422c811706f244ac894912f221211e403a40b184e60a8a00ec00d003a030c0628762803b003c08c80cf001a173c03e820306fa194403782510652030427280bb038e179c15e85d3091612242a98559088a14a40e8814d003a18d408b82b3253e449c8948eb32091007603e8119001a080c00780230162181c06080bb019e1b6400e803306fa18fa060c07d001a008c0588607003a48bc00781190b9e080c32883290182179c244850d1a110306007800d00fa046405980230162181c00e922f00de0304007800d00fa080c1cf8251019e0df4205834b01950306007800d00fa080c1cf80230c0e00cc00e8251019e0df420580c1050e1b04065c651001e0ca408b8d69215e3ee4876912b01ca022403482b907510306011860700660074234863f09b902ce0e3800c8163003c00685cf00fa04640378203019602c427281c70bce0af4245843d078e030468380b3022902c6006807d0232003c03782030c6a195c3ec877d019600342e785e70ba61bcc058406f8b9e178416a8cd50496224403741b9850e0d1208cc62300f902c608a8119016106c62ec800c82ef182c19d40c183ca29e205bc8010b2202b67ee8f7704ba4192006c00d016e03042e680ad0bce17bc3e090d0827f06e429c92d0818302dc03e8819016e0304006807d06da12bc03e836d041903060a080b780fa003405680b71c0a17342f3826721a102de09f800d015a01f400786510c4a0ca406590b909ca0dcc05b83610eb6030209fc07d04ce02b62ef800d00fa42e427280ad03ed032e52885b514a502de09f80b6815b38541ec80cb0ad21e0c6b6400d80fa02b440c807d02ee42e40568c7f001a01dc00783790ca208c408b832921b20a5408b84ef0c4a19a43aa85490712292a006c07d02ee02b403b800f004600341a8853309a604a40f68cdd0361078e2e6862f239d073e1fd843c82ef02b40a0c07d1032177a08dd3150b59003606180c503e20dfc0064117801e2892058c00f12b502b62c5807d016231fc1f68ed31ae216cc1e383dd015a087c189822f264a07fc098800f022e046c0bb8a9f1a0e2a8208dcaad089a2aba08bc56f00fa102c00785bd0f6605043128177143e25644188a13013a4dd4001844f022e046c34641778c4a37920a0c95b14160c3c51440b18282139405880b70c7618944ab8a0313e6281c36187e7059e15848ea82e510de1a5408989fb1ba627a44ff4141816239bc05bc00f13e902ce1b086a28163003c0588651065201f405984e506e604fc0a08a1b0ce202da0a0c00f01621944194807d016613941b9813f046218945a08a1f12b21b4c04e86e90e563e842b9846d08a2285c5c18a130a56374c0f181e912f904fe118800f12b6282c5188223013a3e82059ce6f00fa04fc05940b182ee050403e80b1039e078c05bcb41016e2a2a0f1ca1909de28520e7c1fb06dd02c60e78a1f12de02c453841cf8c4a1b0c8ea81cf14262d0453641cf839e25ac4c38a1a839f13d427284b51432368c98d8a1682ef39bc0a0c0b30c4a19a43a387190d864754007895b141628c4111814126f20b8c5118255059a3b8a09fc6250d861dfc3b58231001e04fc08a850706e6256c5058a31044602747d3413f801e046476890a9132d04660078a0b14620f441964115801e28a2059c00f146902be3f387f90e122e0203ec07d0cd604640598115015e05dc297813e82ef02bc23f8b36827f1894361885923aa186c8d1821f24e5046603e866b00fa194409f80b3004604642e781cf0a5e05dc08a41cf80fa0e8208cc07d023210b421385a4823301f459b85b9001e28ca059c119016504fe013813e816701f40e780b314dd073e03e866a816702cc4b080b1015d05c608e8280816702cc08cc651004e045603e813e816701f4335807d14de01f400785b909ee28cc31d86570fb21ca44c3896c81630b3c43740af801e289a03ec07d0162045429980b30c62266a03ec0af0ca2003c05881150a6602cc011807d0aca174423481cf259e243c10f869709ca39bc08c4115816604542b280b108d2008c95684a90ba2243c1cd80b3022a003c0578565259e087c1248b750ffe2dc208ccaed102a2d4a08ac00f016202bc05981150ca2173c03e834b0cce0ce40f182030165045632885cf00fa0d2c333833916ea14e43768b72816702bc05881711ae2087c76983df078e1734328802701660454124852f0bce174c117820b00e2184431287e710b246248f68b00822b003c3128b79155622ec45e8b6113262bb436886350cd211bc9ba9379050a) (ReplayFast.packedGroup 6 0x154c29485310cee35c42e985ef1ada160c1e382390fa615743bc820f163a26f460e8c2f1882047409a84ba83f3154c2ac81f903f619dc92a85590aa614c411a843903ce08440d585290cf619dc0bd82a70b82122c22281651c560efa11ac55903ce154c108867b0cee08d421e423b89ae0cc211ac1f9091608d40bd80d0846b07e40fd92548423154c294847d0486079c23e83f52142154c29892fb100a15642a282110cc6059474d840f088908460f3855903f611f41fa90a10aa614c4294867b0cda201497e854525f6174c8ee9205081e1114003816502b20534579800d0ec61784108831504760dea108c05f043e0df4163864f042208d41ea807516be463c226440f84ea102c245843701a21d8c01590bb082e000c7e68fd11fa63b0c239840e882f11fc20b902321361c7c7a3441788c645ec7a1841710f911fe01d80431da911f61fa85530a624bec2ac843d088e122c0b281fb03ce47743b18722882f11dc23e9178881f00f443e4331881e14fc3af86df09f90616198818480db173c036420b841611fc20f84171ded11fe85e84311de911ee2318fc287030e0455443238a82296a0cec64b064606748f844798aca192498a8b4c80331934317866700320b5c65f446f8a12181222fc7550e621d1c0e7417d97d630bc58e89bd177e05f4951444f97d60d7c5df444d931a269441389ae889708b41158036814b03e405241f183e201e2105c20b1df10aee3ce903880df01bc15d430386062aca06ec5cd0bce3ebc2448b99249d01fe06e807e886701dc914442d9e361464774442b8c56383a213d26f0eb21384240879904a508465be8210884710c420b8f228743189c1d044099d7a0a4c20c880087ff120487843e7801e35e21edc09321662552090cb0302410c0660e80ab139504865328a7314fe127418040618ba2193446d925d0aca13440908060843b09a410e4293852641c41498f871fd508ce119906087af186c95684a8877f29fc2a08a88856b173470a82b5121e0ffa1ddc257240616021d4c62b14350e86314862b16450e7e4f8811d18c10e6e62f811d13dd0e3608e8a7287032b2c08e897e86ff1e441a342d58c4e0b521b8c4e906e5067616b8371264e0672124c22304910dce24e864309c50dbe5a2923116510db630692c086c7152c14a4035806a4b0a04fc2cf013d0d5629d89cc868f0f4425d409d813a11447e6421d8ada0872182c3050cb505ce6398172867718ac3e8433981ca0ea219ac0c7024d0cce0079280865b0d4412242d98c7218dc49041098212161a10ec2d904390c6608e8b35130d0c4e595817d13050c3e04e8aca861b25c404e8a0886171f2c03142dd85ba26fc25289c085df2b2c56984e715c10bb624f89d085bb127c24e89cc85ab0f4490642c7858e2e4c3218ba0858f19143238c7c817702ec5488a7f09ce29ca15dc9e51396139c4ea42b387a2315a155c7e509750a8e6258c5f07de307212cc25908f50a5e31387c884fb09f464f404b9f023fcc001403f807e012a144c3bb0ec9044635a8110850b189c90642819cf2179a13ecbd704b62b9a133cc610baa317a122c66523f9089e122836918b62ea2104c209158a099c8b4841522c90826104822722ce105c8b142678842103c8ba42659e56457420c915884bb4cd414f4259879a0f2c62e42518a46149c33b9350830719940c142498c4e15da123c80b122625142738928842b1f4c3bc420d9e8e1fac761420ba18e106485f41f78ef224cc0c7c20b03ee10cc213842d1e6502ae4008ebd08263e04001820d031e3f92051c0a301564042106cffb08263ff2105c1f7041610a42108f4684173cdc217916883ef07dc1058423084a3d22105cf45085645fa0ffc1ff1e050806100858f0b22450a100d0f10b1a43ea0ffd0f1083243d20fbd16d22ce10c479a41f387022a320f8c03d0076000a031c063063107a619a81e883cb0f9c0f28f831e3907a6790914d083245020f2d247081a3c5a0e7d2950b4e4b820d8cc550a7631220d5c00d250105ee04980910549050640c80268277181c01341238696434c09182dd04d246ea09ac4511ede1e0208dc405077e132a08cc6670e91045e3158dc8822b182c2d0410d81ba0bba085c56d048d039e04581aa81830c2c08640b98c5609f2059c06524d502c60358264810307043ca400b8376002a03ec0eb259501d661686c080df130427a9362803b044c2044015943213d4941400d801a00742e7807d0216005400e8ad103ed007e0c78792802b0034101801d0b9e01f4639858b0c62003c3288329003e0d4c29981b1002a045c1bc8e4f00dd005600e800d0b9e005400f406f8bca01ba00fc00d040619440078329003a173c03e8c730b1602cc08b83792256007c03a85e100de0a4497f92b91f724ad4040406fa256173c13a87f700dd01d689582030816008c2f6811b225e0b1c97f931507fa11e40688fb921da06cc06d81351e2a119c231843726aa454a00fc00f001a080c0598379022e194419480750fee0a5c7dc912b01b60a24884801f0bc21d8c0d9858b016243b40bd846308ea44a49aa91268163003c006820301660de408b8651065201d43fb82971f7244ac00f85e1049600d422c808188c644a203ac01f0bc2003c006820301660de400e85cf00fa31cc08b8651065244ac2c58075058e4ae495a91290102)) (q (ReplayFast.packedGroup 6 0x51481d86f723661aac981815d82b23c0a086d0f5004205740b0814b21463c0c81d810d21e210d487793030d561b6c072854b058606560c5803a821b0574851814b207605840868f02825309ac781403b8002066a010c02100760574851403b807600040948c0321de07e487a403b807604a487790f503f207440008e0d0346069412089308077008401d851283230b3c18d8fa2804343dc01d8c270ca243dc09490ef000206448518549047618148788405080e197c01080cf0c9602145e2419182b20514781903b0852136452d41298002017409490f1032a43dc26b8190832b0584781814b207604a40ca90f0821b43d4270810c832b43e4270841f14b5064652d841d032104a601d805d126500ee08984b321ea07ec87b803b042a40ec12c828d1e060384147812902ea2c544db81d109b213ec3c386df24de1aac1fc8571251e475c0ca428fa1ea07ec2a390f6851b00ec000829a84b30004210842f21de3c0c02e8084842b07ec87b90f5042a10bc0a38f02842b07ec87b90f50076085487885470bae43cc6c391b9185108560fd90f721ea105401d84d714b505fe26b85710d561b7c2a384fa807704a420581fb21ee43d42598001007643c421e844508ea34740ac81471f56428c81d80db0a9a4a143ab817e807704a40fd803b088e2fb43e591c30e2d00ee09481fb21ea000468e84371f563c0c01d86e321ed07ee26390ef21ea0004094819b980607e20c8c0851e0504d60ac90a281df054481d407f8f6a01fa074c463076e43ca06fc4db028e40ea069c46721dd00a623390f48003000406180c521ea152c85185a31f56034c01490f281a743d42a590a3018603142d1803f88c63eaa000d0f500023eac11a8029a1ea03142338b9921dd002e0a2903a8003002c878800121e6023c07590a301da43ac03590f5033600a409a90e6805303a487a8029007e0a3c146403f9e0600fc86540298d5e1be40144001a1ea11dc0cd80d300021262014c19b21ea11dc0698498800303ac85180e91e0643d40cd80d30ee64a4c00080ed21d603a478190f5018a0abc87d8459074e4d9c3c5400b801600a487983bd01be3eac07680ee81bf002c01490f3077a037c78180f101df43ac15788f521f5037e87a84770336034c653819b0ae100a687a8477033603bc3b992c5005243ac07680f103223eaa014c19b21ea037c7d5846121de15c40148f0281bf066c07480df1e0503be0cd90f508c63eac076878921d5002e87a847701de3eac07480ed01d643ac0fd8f03214643d40cd80d3000301943b9876f258a002c000807883f7066c3c490f481df43d423b80d3018a0224077903b00ce071436286fd08ce118c87790f3238614542a184d91a4a43da077d0f508ee066c06980c5017e07ec85180ef0c2e3c0c875803b00f21abc37c878883f7022487a81fb0016085411ac46321e508560328f030106175a0fdc19b21ea034c352846708c643bc87985d7086e498c781419ba1ea0314205819b21ee108420a90ef131e43c20cdc19b018a07ec69290ee83f743d42128f0301d207e62338faa83ef1184879419ba1ea07fc878840d21de03a40cd8faa83cf055481d419ba1ea03142318b9921e506462b88f028303127c08e833a80db18ac3348747102a087c10b8b55057a0954036413585520ce2051c361144d00460d581f90ab2028c00886890302154c33b8559026a17bc1ce91a6830318140a7c215031d04d630285530cf619dc2ac84030bde476c8d3814f0c26192c1408a5b240a079c8dd837d0469004609a880503f200442b7825923c6028c10f85530a6206440c090df073d06068d78180832337c40c883470bf61ea42bc41919f6a060673a8c60826b0044051821f0aa614a44028b3d165204d424f837f143d004605181f90aa614a429888050ab207440088b4b131a2cf45948b1d093e0f2c09a8f6b03ee2aa209ac805165207e458e83cb0aa614a459e849f0a6226348f18a1f08a21e3436981910e5611b2008c80523c6028c10f81f90aa614a4298813500220f1c76981fb03020e6c169839e8303028c10f81f90aa614c4402855903a2066c40285530a5207e400881fb078e3b4c05182a5187e06043e18c4108a2115a152c3cb002107ee62883cb185d004605185530a5214c4402801118a2277408e81810f0a0aaa008c80523c6028c0fc85530a6215640e885d3054a07ec080830d023a127c1cf84510da21f9c366878d0e9e1c24387838f0712171c008846c861b14c40fd810123c6087c0e885d31396244c1cf845103420b4c56f9375238a0e6c5c38acb1da611a41168018854b087c29881d103021e140d7819b93963074174872f0dd2066c18781f7845a1a240fb4181843e3b2a09ac25913d6323462e849f023a4b52051c1f90aa614a4298867b0cee20142ac81d10ba604d40518259030227ac5a58c8d18ba127c08e887109763dac04b878115ce0a9438d82552332327a0c0c135014628842ac88050aa614c40fc813501460964294867b0cee07442e98a7312e22a2408e849f10e20d1c04b830d0f020a9438d8ceb1535028e0fc880507c2154c29485310cf619dc2ac8605080617bc8ed91a70c26192c1ce814f1d360594140818f14b6079c0ad837d0302084435891bb05164b740518961023a296211ac6b104231ab41c841358aa619dc6f4880503f2) (q (ReplayFast.packedGroup 6 0x1fc2a885ef01524774148899b0cfa2c9c04e40a98b9a01fc2f785510c5e0e5c18f809d81ba01ea03fc5cd00fd020601188891056255404e893a80ff00442f3407d8b9a01f42878de880fb17342f380110a1a140c0d58120809b013459e407380e6200203cc4e500f21f646c88b330a822cf203cc2d7059a139439f8ad500f249c41898541167a2614590800f065e063490a407995f2150457d4073953229fc1f78a64805300a452b4065941627d41118a3080bf278c6f5405584ca108c8aa841f1e4d01361698a1e8093017c1f2850511b101064ea83ef137900fe1af83e6807b17047024029952201dc6cd8970804306fc43f40138dba1ae2005ca9916be001694f912c80030004851801321de008402090f5000a43cc2318fab087238341da805900523c0c205800b200e00f407080790d4e1b240c5907901f6047c259803e808343d400290f306ce002c80380291e0600f401083b5236e43d42388041030e43da020c021076a46dc5a492030002428c0a880291e0643d407090fb08e2002c803803d000a43cc047903b038a010487582af0165010687d800121460354067839706f6468499c4029804204cc01440218002428c010814d0002428c781804921e2107402090f68093002c803803d0092001487990f10e0a4352024d0f100ca0004851804182a2008201fc07d07d1008681d90f5000a43cc00090a308c611847d590ef0872062c83c81bd0016401c07c800521e60084367925b03c10086005900701f2094c87840018016401c00081bb21ea03fc072854b1f56004c8778d1d0316076c378927d004243c401f8040804343d407f8fab002643bc0008d1d00b24acc1a98049000a43cc70683b500420f94299833c807f43d4878803f03fe105402a403f800a43cc1d792c5252643d4072800b200e0fdc01f91d91e05012687a800521e60d9c03990f1081603fc7d590f50a9606ec0059007000210dc7818049009901ce20580ff1f5643d40dd800521e600041d7801321de01cc87b84d707ee1d7c36d804913b501ce20580ff1f5643d42a580e50376000421d81290de201240ed406589ae43da02ac15521ed013601e8807258e3e5a024c18b1a3900a687780138026001600590070092428c00280e91f55001602490a321ea039400290ef0376152c01481db03161f2c781842500fd00a600290ef00521bc496293031e0601340e490f0809b001487786f1258a4c0c7819293007e1652024c00521de00a404a800121ea0124781806501c24c0c35280a9009a01548788487077a43e40a8903b01a206cc0e590791ffe43b423b870306ca062202ac02901de00a4026800521de012478187c526050136005900701f203ba024c16700510016014800b200e00147d580df21e243d403980db0326428c0b38f0303fe07c43528151084e40ea002c3b70052016402480050a0e0fa2002c00119ba11a40028059000248bc60288d480930164000922f19ba0edc70683e3072a0fca014c00b00523eac069804d00aa0124877843701690126086818b00aa0ef424390790382002c80380fb21ee012436380a9030901560148fab01a60134000922f21ee43c426b83ff0016401c83c80fb0316015487790f50a8e020428a90f9048608042d68c4d18dd04360148fab0f96034a014c02901fe428a014c0d3021a00a4099c0010de9043687b90f121ea105487890f721ea036c0a6903b0a8e11d4213867e81ff002c80380e9832601ca069d0f70016401c781803d0dc643d205ac3b71d9e470a039d0f501a643d411a8073076a02d487b90f50016401c021854708ee21f478191c300a610dc7674073816a43dc87a80db0016401c02190f100e6428c87a90f108ea43dc20a854710fa1264781876f084e053481d407381b615340a480730ee902d687a80d3016a000421d8236816b43d4781846721de02d42b886a50d5e118c37c90f301be43c43ce842701de428a06fc4350bad02d687a81ff016a08d2014c02921dd035634290ec80ab14fc79e8048808340ec07c8252807f135c27081e721ed00ee702851724e5008623183e300b23eaa009c1f721e9002e005801321de00ec87a4013a1ea0104878805521ee002c0008475082a00843b9876f258a300c7d585711e06051c0ac903b2146136c0db801280430104010803f00aa03542228b0681ab0104878805521ee05640a490a2807f002c00083b721e6347401f4021896643c40108f0300aa43dc20a80d502fe3eaa010d0f100aa43dc20a802101be296c0ac8ce2808343d406a8fab08c6010206ac0010016300a02ac0d521ea015487784c700aa43bc00580011a3a2c1c0748faa81ab143401040558076002e7068e0b0042002c7d5800100aa1042005c02100163292039c6db00e5002e07f802921de062c010907900163c0c2a290f521f206f406a84310ae2118c35286af21e602a437c92870a2a1b84238849881ff04d4010816103a21562020d35521e5005600a836e80271d6493783f1002604ca010d0f5021a43dc01080412146051481d817502ba102c07f4175a4de1bdc83c40ff81c211dc2a3867e808343d4086804121de008407f903b03a2102c0ba843721e2109c41c40ffa1ea0084205814700fe3c0a020c10d21ee43d40cd90a301fe40ec0a38f03032a010207fc0e520f203fc0ca87f2833741e408690f721ea) (ReplayFast.packedGroup 6 0x14ec44f404b825e022c0478089011a04c450c8a3f127e207c93c87430e8a1c6c37485cb1a8e358c430893d14d61a4c922804a826304c429d88d2826304c4047808d026a4d0450f41358116023463b4131a48a022c047808d18ee287c44583691c7e279c0258860804b14ec491401d8cca0074414852d1166254c01288e324f21d0c38d8d4703c6252a012c01d157e20a200ec8b3011602243158025110e19a43698e110dd61cac488819902620072012c133004a2442099c08b01123842098c3c7011e1eaa097c62d06a21c4c12241298a5a19946fc41219a7e2022077c0ef1431047e1b08c1a822f295c4b88d9b152104362029203205503fe3bc9203031d03e631383a881df4b8451f40e98e6217f2072c55f0491037e3158217102a19a415e821f0e8e435c14f40db85b62ce2008c011266503562b681a8818719340b940b38a1e07d2051c0a3016636dc0f740a394b6123406a8a4712c202cc4208845014e289c0518a1101b6296408e898726020644393872903a607548c4874f23da0e1c24282b9255213fc06140db9422035452380b3014e289c287852f01b6378498040db8166143c0898dd30646297206ac0b301aa143c0f740d595ba02ca061c00914c102ce0d58a6480971734059400584061744025800501673b4c6b888df076a11e2025ca3f143247ac30786330c9249cc10f804b13ee030c5b3404b93ee2e6a002c04b0406286400283290ba20a040598b9b18de302406a8509057e087c1bc812f0e3903565cd8c6f0c8e080c6048a3f0ba228643158a6b093a0ab43a787f924ea17a415e930c816717441018a190502012c52780d514d602cc3218645171502ce51f8a5f0ba20a045778a2f06f2036c315855d0bf649cc2c082ad043e0f1c39a869d01661cbc272821b14ed036e53b849d06e2045c1e387270d96474206aca1915de28fc0258203000a0ca428482bf23b6087c1bc86330d3a1c9c39980b301872e74060c5d5104d02ce17a812f14ed012e1018a4f06c228ba002c469049e17440d58a91234e1974309860f24e61604059804b000a044409b80b5850e17ba025c3792672178c0254005800a2a32059c435077502b62e885ee8157158c91f408184461584168825b0d3a489c39682610e36119203fc00f25d501f68fa807a80b323f402c84dc80f7181403cc5cd1da6237c21a83b508f24972039c45f0cd1016e5548acb07021282004c0090a52037a026c11d0941012e0dc85e880830f2c52d400980fe2a1c31780090c1a1734307858300fe140c05985811a82034c11783eb0082016c28783290c260ee466191e3078e087c2728a99009a25c494d8c5105a63182020c07f0a1e02cc004804b004e18342e685030772183c2c18581238e034c1f18041016a01f43178079217605b4188908100e501e603f80b30012140c02bc5cd0c1e38ca025c5cd0012183c2c0807f0a0602cc06983e30b061834317804b0bd247a433e82912401012e03f85030a1e02cc2e680090c1e160c2c091c701a60f8c02081ab1a8218cc30980b500fa174c013821f045e42ec0b68143079241fc061844d16be34747c9404180fa012a004c0b30b9a01fc28180410b02034c6a0805b0011012e9259200801301fc05985cd008216042c1804b00ae4984038850301a60f8c1da88b90772143c05a80790762100400483b3001a164464840798c5e188417c832880af01fc28180b30b9a010402588b900f60ee4317862100fe143c19485cd0b06140c0598027043e0efc16684e5001a19643ec872905c601e2025c5cd0082160403f85030166034c1f183b5238e350445c85830772143c05a807d0c5e012c03d8621004e42ec0b6822f00ae0b5c039c07f0a1e02cc01385cd0b02140c06983e3076a160c10f88b9016a17bc0f488af15e600340be40578c5e0b840a1817713360b9c8f4404b8b9a01042c0807f0a0602cc2c183b90a1e02cc8e380b500fa18bc0a090bb02f205b40608620808301fc28180b30b9a18542b4804b11fa0104298813d045d010602b804080b7140c2e68bd511f9015e03f86150c5e187428180b3009632fc2b28257045206ac03f81630226140c2e680b311fa087c28784e5041e015c94b8c5118c20a8c228913a80af01fc2878a9901662c7403f85030a1e287c59e8b29166611441e583ef22bd010603f85030b9a02cc02588fd043e1854317861d197e159412b82290ad2159c2ae83b90a1e139405a807d00ae00dc35481ab15320b1c02d8b1d061602ac18089f113ba010422883cb22bd016e02d8c1d185e26f40c08b7a80b70c2c0558301133a27541e582cf06e1015e2b2825704521874011805b05b219643ec87291086008c04980570ca60ba41a288d11021016e04888ff015620aa02bc091097e0202025c0d500fa02d403f850f0ad201cc2e68589045a016c2b2824d00ae0504114826d026202cc12b80db01be19ec22d806317e2055c23892bd0386012c0d589bc8097012c1498ebd015a3e4c98180e1056e49a206fc07d0aad036e2e682290bde0e4c38b40d580e617342c4822d0aca16742f7407380fe143c059802700fe143c2b281ab00b2159c0598503160e095c03e80730d6d034e9218582816b02cc03e85cd0c5e02d42c18d6d0c2a187430780531efa32fa05ac455016701f467140a98baa287a04ec6390ca501f603e85cd0c5e)))) (q (q (ReplayFast.packedGroup 6 0x2345758536807f286429c8b05007e2bea085c00916fd011e8f6848506c20b3c3aa87310d420e1c1c491a32396038c0dd8046813f002415e810b043e04c45248b0b17fe04cc5b4809f135904c610f8009057a042c098813d12c62c7c50c413d973613b45c74131843e002415e81310a2e087c00482bd021617341dd81e900c61de41e381690416152c5358a1925362782098c13117360f144cc413192c628641e28988825303541e385cd01ea01540048a2502320d3418e91bb059a184c8ed84e501ee0514176864509c6158c53e853b151d03562e680f500aa160430a861d01aa19ec19f8a2480ab04c402a80a281ab173409e859c807b00f416b834b1ae24064702403da1020d5c01e87d900fe1fe48fa8a9904ce3a2201ec03d26e2095409486d10be20352094c009036103563dd86d10b8a18ac2ea8b24804b0d2c3338025266d00f616b86670ba2330c199803d1652081c1dc403d807a08b46b8403d85ae03542b2864d0f761ca412f85d10c5e036492e821f0bfa0b5c19986671986159412f85d121020d141ba8255028e0ee400982ff0252178401e414798c248ac62841458012050651581378a7628ba08ac009021f14ec4b4410b96ee26ec58c8c19186640545f441098a76285207bc0090b2d03d628b82390b110356115821c817718bc084401d803a26a2023c01d194100a600e8b6a8043007495440138aca493c326865d0c9a004c0078d7109a205e401180210aca0f541ee8683198615fc06a859b0c5e036407b850d16fd00861fe8013004619343178565001e10d43308d7109a205e41ea83dd0d06330c07b8047062e3fbc0e680d106ae0f648f1844b001203d4014916080271594939856501760494003914101aa004c01084408177159405d8435249d02ee76983d9229e198400480ba802706ac3269035021645341fd9355021e10d421b8012821f45242309138802715942d58e630c5e198422383dd07b6004c30c80f7821e130a010c0071e4215fc8a6802122921224973402181c211d4035840b0b1649b43af9293236603dc16b8115061244348968021211d03de7318cc301ee1864048847a81ef0bac07b810f209e1af484741359b522dfa099cbf509e63022098c4071cf20a04062897482430f3415040e784463edc8d140cd930e047497c408f8b9a0332046c6550fb21ca434e89a3178204742d8408b882a028a044c38d1441012e3148668804b002429a401d8356009400e883c804b0094416804b0112023404781d103ae215c04586e704c2002442d88a71065022e025808b0112039c4248d631065039e099850f1c4d023e025808b0112065c09088370dca4754047821f234620ca047c6e523aa048441b804b026620cc4c391e510920afc42d404b81ce200a012c131011e0094025408f804a022c047808d026a002428e8025011e0234948892e826b24d42a089228263009407381310a72206a098c025026234fc3758539114618ac3344131804a007429c88ea824347d4099407d8c4e19a2012c865004a007403e81210116023444783371125048603e8025011e023493c812125222372090c02500fa49e400e88cd0262002409a8a3e80fb00940988133011e02343a187450e361ba46a385cb10c2048409b807d11b90486073801d112604844558009143104de0998649003a022c0448d63026e23c44858d3f220224f209bc08b011a174492e821f1a9904c6073808b011e023440788250262173c3a1871b1a8e172c411886124ba087c6a688088263039c00e808b011a203c19b8812804b04dc1a581331b2a04c499b8529004a24fa098c34b026204cc0738d950116022499b85290a56207c5358e11143104c60738131026b023c0468d3f0dce1bac38d8134826f0d2c073801d0116022440985cf2572239c70888928267039c414801d11e604cc4a18d3f0dce1c6c375808f011a04d44a941338012252c31380e710520234459813326f6221a099c8b3026624443188137127214a4045808d133631dc471413381ce20a409988b2826f150449340eb980a04ea073c869003a36dc0738077026e03ac192808b011e422a09bc0eb0116023c1bc8137028222dc1b09090828303ac09b8379011e0d7c736808b011a0bf419b413791de14ec47441358b9217c433441298c9216aa075c0e7086603ac046808b01ce022409488ef147e21e419b874304c2271414a82828253022c046851b210a3654316854b20ce1c4c0cf40eb81ce12242e9851b0116023484281290a96419c0758767256504a6045808f011a23bc51f893f066e48442e340e7826a039c09a851b026e04a42f9814106f604d404580891f161a147bf4141826e04a4984413784fe039c09ac1350b9e022c047808d04fe420c14585ee826b0d4c2e78fc11b2a0eac09b81350a72241431487e6826f022c047808d11de24ac51f8a6b11f60cda09ac08b011a1cf429c88eb066e235a00ec01d10d204be2878adc803b007409781350a7224e209ac1350a76245209acadd0a121444272808b011e150448080410ef504be00e804b9256150448d401d8116022400e862d15ba012c50c85110a12246c47b8a6b0e260cb440f8d6323c23712025c04b0c5a04bc389832d026314ec40b412f86921c4c95c812f026214ec480413195ba13940458089023a358c372877f097a38942888040825f) (ReplayFast.packedGroup 6 0x34046ff87010441002e00586750c16434c048801b012600b47fb926701320c8400d8093005a02447fb81ab0045002e20580130356009407880f3088a0b2400f82eb002e18bc316823113c6008c6608db902c6055c00540258356009c3398024804f005c1654013835619cc00980258426009401380290c5e005c31686310a7631e45998c4b09fe2b4a014c62f0c5a005c4f18631143229ac64c8c9d0566128a013c62d0d350096317862d002e278c1188673042601dc2198de704fa30dc0118393064237bc95883030102477a009c01301da4d54317862d002e08c44f18dff1bf6118c6804013802610fc06840238c5e18b4118805e803f005c21f862d065218bc1188deb0bea01941be83611c99004e2458278801f1094743400b9abe3ad469a40078da219a43fc8046800b189c33487310da21fe439a863d0abe1d4c8f68fa306c22f740d0889701fa17742ed84df0051000e0028ae9000638fc19380570cb900168fa85cd00f638142ce8003802a001430a80070016000c2e8858908d20d4c1ca80588017001430791ea800f00142b285670afa002c00392da801700140058e050afa023c4e2856504060b9c1bd91f501a9002e00286150c1e002c70282911bfa476c00485090a69002e2e880050c36002a002c00f06a6000e00a80050a76000c50a400fa3ea004c0078203000a036c70240138ba2004c1b683c080273094182803b0ba24ae400484c509921814086877908b9003e00a85d10406160c10f8005001e004a00ccc1b0a76089a009c6050a7629ec53e8a4b142a030451d400fa3ea144403c803b04060de42e8808f0bde04a40968054800f21ec4e24005802a002400240038012000c002d1f50009000e00182030c56174413a82d10eba087c6f484e50a7603144b2884d03ae153c6cd827b091e12541ae835b0041000e0018015035600040048a3f0406381415e80070c561b4410b874f071e075c8fa8104800f14ec5d44003802a2832000c009002a080c00084690ba2000c003800f15320f5c09891df1a6e2054089821f259e16241ef86a90dad003e00a8203001217440038a990262477c8f186d10cd234dc3a787310e8e04040e7835f0746037a001c00700020bac00a8203001209d400d802f017e03240118263017a003c042801300061de436a88f88007008c04a80910a26131c579800302ae102410582330a962082009c02f019202f40048d6d043e018c01188cf14b623fc44c88f909de0272007c007005e032405e8469049a00241018263018e0004175801504ea003c612861d0c1e004c221837b0205004e063837b2215003e2058023012a0244015809307b2091c461800f15e6000e0b58157000608cc10680e103e21a94357926f0df2029415d400fa20e45dc7e99115213a43248bd902501ae010c1588205038203ec05840078002005423480090ba218bc2b28ed31ae20ccc32680d3078e087c00381250b5601c421b84350bc231cc9738019001e004c30f852680331744639840b001209d40c580190122008c1238af080331acc03040078406174423480150002001c32685651da618bc17d82ff003e0fb46398019004a23140754025a56e1884144851f0196028200cc001066600246b8821f1da60f1c2e8856501a61934234862f0031007e00382fb1ae2159410f8ed3078e034c3268333001218bc013801996fe004e06c809b048e0062003c56501a619341998d711da60024317801300e2009c003801f16fe0094896830906f6031c06c4025889e1a148a8838503d1007e0bc80130c9a159431780230186144c05d804501b22dfa000c001045a080c00a8329035611a4004837916be44b45bf8023010e0374293400b84a24c5c29340018406005419481ab08d235c4967824f0ace000454c837916be002c896887b0b1e44ba001c0031daa3fb400f9002803322d4489929b10550056004806f184a005400c802500e2192401ec1ab152214ec53f402580de005400c8c25078e17442c1821f04fe0d2c1018009077600940d5803d00ea243c01f80b50bde0cfc30991db011a002404f88c1027d02360948114807f0ca42898c271c962a6201ec203004a4ce42c2402580de0b5c1a285d1016a160a00cc469049a11a412585d101a63094234825f003100560378c2507aa174406985830696080c00a848305be02d48dd401580de38542e880d304fe11a41018009015a00541be8335007d00560378e150ba2034c13f846904be049c01285d100de160c10f8e15001200f400a8c25078e087c046929b047d02b661283d500eb17440698583069601d414380ac81b70af429d81450266031407b901512c901be30e806f20fd031629d8a4a80df080c09a93390c3609fc8fa80c50a4e01ba062c34b0c3a434c30d802701b6181a037c62f13360d2c30e90d3001201bc15a853480df04d4101933923ea0024062806f0a2503160678203018a00240fe862f13364ce42b3861d0ba2051c2f480f502de048c29a41478aca00242e885ef01ea053c22e413d83562dfa09ac5650ba22fc208ac4e501ee04cc94d811512c904ce004810982122862098c63d143226345868aff015216ba060c63d0181042e5d88d1c80df00241998134802b0024037870b0029023616e84b70e961f7c03f8b7e807f18bc29a899a801f002410185d3043e042c0078635007e)) (q (ReplayFast.packedGroup 6 0xb4440a801300360262009c81523c61b4c3a587e70e7a27243a782d1002648dc00d80c88027006c0464011800a00440508063018d0046002800100f2013403d80a4801700140058011018d002e00580b500f9002e008800500fa478c04a80bb001602fa002c07d23c6001404e80130132004404a800b00e5004e002809d0012032c0008046800b01fc24b807d00260cac2a2800123c6012c368803f0da619a43a7873d0e96001408e8097005d001625d81af0936019c002404b8012032c2a2818b0d3a088c025802f85a21d543a38bab261a4a5462180e3036a0aa4160872103b5004e00480cb00260024017808e8027000402680130122088c008805a808f088c0094001800201f2007c00f08550006000807880170d7c036400180fe002c0508063008e00fc38485cf078e0f440658ed30b12030434580710172024c0558000808f002c0508063008e019406580251032030a032c0090135018e1a68062808f151403b83c7008e205429d80b2808f087c6b6800e80170f1c005807900ca01d403f80470a76023204bc091014e0b4400d4047808e01ea032c06500f101d650c80a5012e13fc38580cb043e35b2005d1e30022002c05e809500e701cc03a40b5801634dc00585cf016902f6008800b0b9e023c69b80b5823a0d7c05e80de80c7199c6fe802e80030004031813a816312e483e80ee808f047402340a78d3a02d41744015814e10b406e90890a3244ea008c011002a187c83f4015802a02c203dc53b00f502c613f80b0802b01c4008801501960d2c062834281eb0b3c320830681474494051912681db03b44cb89df023e26aa076c95b01da257a068c5390529008607c87e70042462450791ed141502d6048811d0129028629880d0805f01dc065802f04321394626407780ee00be333802f002a032c0388561016a0284313834d00220d0430f805908922b5a053c0f52289022658d87c1025e022405340f58a324232079c09f00b103b600f895881d7007c50c40e981d201bc0f940e980060772072c061013e1332070ca3300de28c2051c4130145037620c80a281b7107405140d9884a028a06bc42f014503561f780a2800b148c00240b18a4e0012050c52d0009027e295800480cf14a400240298c56180200ec0670039002e01482030142027c1af80d70ba6173c06a8bb901620014040800b233e0af45a340b18a8202c206bc203014203545dc8029013e0d7c95787f481ab0024040c081143102be36880ae810314ec058402980e200540658bb90ac21b3438d80d504aa00a491580048053080c0148015019601c406a8255231a2ee404080a10b9e0d2c0058a1903ae0e2a06ac011129900a6008827f095a00141a586670b9e00a429c8a1881a729ec4fe8a7901ca2852066c43d0412028a061ca19147e0a5440a400180060002056c0ff014500461a58011015a46ec30f827f0a4d02b6056813c817f02fc53540118022033414580c3069606b405680d18a5a04f2061c203002a2ee40568357018503360388255002a032c0668005231a4a442e9844906b21492066c015019601c4062c25510d502fe5248d9b00e902b62e7834b001602fa008c011018a080c0e88357002a2ee40d080a08023071c06282bd06ae00441018217015900460118551002103161018b26815b0314056404783ae011a065c1ab152d03260d582ee800306ac00040c78356477a044c1ab0111030e0d5811680b706ac02d40c183562a6205fc1ab077d02f60d583a2817706ac8e240b983562f6a05ac1ab12f102ce0d58bca816306ac59940ad83563032053c1ab12e102960d589e4814306ac586409f83562bfa04ec1ab1651026e0d58a90813306ac565409783562b8204ac1ab1785024e0d588e4812306ac4d2408f83562912046c1ab15a5021e0d58a7e810306ac4c6407f8356288203ec1ab14ad01ee0d589d480f306ac53940758356272a038c1ab153501be2db80a280cb06ac00483d1152d018e602800480c3129c002405f831e028a02cc5210009015e6d4800480ab13a4051404781720f0a022c4930145010e9098004807f18ac3f3403b879a028a005c00b030500be00583ea8057002c0cf402980162b22010c42b1b1a019200dd30d04ee310a00bc0e300410016014802f002e001457492d714d5001601580a3079612cc00b800506a207b419383a500360f8416282311506076486d402f802e02cc002402d83ca028a015c0171c7e00a65268a17005200ac00fc62b003d00ae00b91f5145900a600b800300522b1c6404029802e36dc0024027859e0d8434f401b8006005a009c29701d201f2002c01b00122a0c50b801b002606ac54480a70a1e28b43028005150900961e780a28047002c4cd401b80363dec50c401b802e000c257801723ea259c009862b0cd21d5400d8b95003f0014003401b8af628b2009c0131499005e0d58a888027004c00b8a8900fe1f6c20d86c2802f4914009c1ab15122b7428780131ef6000c0098017003631945cb845313b1006e5748003189d005e5748a69002638fc0518add09ca0f3c1aa8171059e28b2009cae91c7e028c50c89d7172a29ac0668c62801b038c0dd8020801707ac00b8631001618b431783e10462003404b8107001f06ac4f1400d8016028c0068ea91a461c049948ce90f7e003a006c00b014618bc316800d13c6) (q (ReplayFast.packedGroup 6 0x16c1d0801d002600b403b802f8a76017a016c007165d00ae0098a93003a004c013ca1d003e01b200ec0131466005e01e8140802700ec00685d5146900360548685001a0b3c31e80130e6a0bd402f84df003a157c315836a80270074006863d059e18ac2af931d0e523e8c089802d00be129402d80e4801b00ac0348027003a157c167862b0bb6177431e8361001a2f7400b874f263a137c009402b859e18ac01591cb0e6e1b0a015c01d059e00ac017807d00be00ce012855f00aa0dca017c01d005601bc2af82cf0c5618f402f80d50b321eb43d8931d0d42126c25282f7013e135402c805b22ed00ae00e855f059e18ac2ea863d0d0a0bcc39a931d005600b603e849d00bd00ae040800f00be14ec004855b00e5009e5a0801d8016175454a40178712005c1c34013859e017c1b085db0bba18f4009801d0b1e0bcc426800c803b017c31e83610026157c167862b0bb617740158069047a00345ee802712c60e1c11281c50e9e1e8c394931d05ca03f400e40278bb6017c31e8361002617740158069001a2f7400b81c5059e0e243a7872905ca18ac2af931d01fa009c3d18225047a007600e83ad0ae9005e0db8016801b1cdc3a88389001a0e1a015c55f059e0d8431e80f505e606ec39c87370e2a1d442cc838700d6005a009c55f059e479407387270b1e4012004c009001e013c26640018026000200ac15f000100460b280008013056c0004003800205a40184001807600bc032800900060004017815102960554021807901323c54843900d053242ba004c02f00a6016c0058008800700bc00081510296055401b80030016069c01683f30029000e20284070066033c0a14001806e00bc0328003014200040058035005600e4008829d21b60a5429d804c8023046403c80990022027201cc00b00c200ba015c00b02f2062c13a85cf075602541f0829d1e2e00ac0d2804480573c5c0bc818b0f8e05b40158fba806b0284001800b02f2062c0178231006a09d42e783ab00920a7478b8039179a01163e38fba807300b480585ea800700bc02d800100ca059c00583e1000629ac01c80f101222a2c1e8808b00e100e6017805b0002028403281670e02002c1f0800314d6062c178808500722a2c1e8904b21623eec86d81b718d2337a001c04500050286017805b001600040508009814600bc272801b001200945a740a38002006c051811d0211028e087896481430194017401180223c5204ec0a31e29011e2a080468137003c266408ba24a44641c190b080b3175c02c403f813600fc06b808b1e45026e793915501b6456a01fcf2901ba455a004c009007d00860048020800338ac00040498092000204cc0091449025e0048110812b37e40004093860a0002048c0091581023e8f58000811b142c0004089a3b60002043c64b0001020e324800081031414000407f8012294203ec009149101ee004895e80f300241bc40778012301a03ac009141d01ce0048c0a80e30024527406d8012294a033c50100010196288800080c71a4c000406180b60f8202fc0091495011e0338552800700042358001000600040178509008d01768728eff01b6438a02dc5090001014e287800080a3003c901811a809f1a64000404188de000201ec9c70001006e509801b0012292400f8a29007747d4000401b8002000c536400980020c9c000801b006e29ec71f800314f201bc004401b8a76000401e801b025e00ec56e84e5009e014201ec001003604bc56e84e5007a01040278a6b145e12740ce80b0808314ec01ec001003638fc01e803b15ba13944b28a671456067451d8041027101466558a6a809f022401e803b003604aa026c0d314f201bc53d404787c20a7489a403d800207b4925812f007a000c00d83e1053a08c486d90b106c644d201ece3f000100ee0008e3f0002000c000803b00360c9c56e84e5142a284c50d92370f021c3445f8a1d00de077a01dc01b024209ba01bc8bf0001006e5748000803303a40004011a406449406c912a801f000429791db0c9619243098611234e14cc33d867715ba00dc00d801102ca054c02885ef001e09c48dd83790032011a008c03b0002476c3248677002100de00091db0c9219dc01e8011850200dc008403d80022b7401e803b8076000201ec6770106495201dd1db0c9219dc2f3844509160dda01bc6770bee0332018c6050001003e00086050cee006c085867b0cee0a9c00d800f04720042007c0010cf619dc15382bd0732003c00d860504ba46140bd809f0a5e000c2648add07a600f499c85e710f611140a98031006e09a402386d5183603b405b812c80630004222815323b6184c018827300020e640018add0076084460d8a4b00972e2c0758c6c8077000456e86050006012c313803a809715045258361171900f600086050079011e0008add0222084453b403d8cee2fc201dc03d007500fe4b58a51151628c44418a1a807b000456e803d05a6295201ec897015e28d201dca1d1466294c00f8a92805f469c000401b8002133c8d391db0c92164c009c15f0159003e1a78013099e013c007401380a6004600091db0c9202b2007c05d00bd002e001800180021504043400180ae0002004c03b0509001603080f2800301fc0008203007a0024044800e80030014040807d000a0044005800123c61f9c39e89c90e9e) (ReplayFast.packedGroup 4 0x2c0048003000200ec00b4001800a18ac000800680130004549803b0002009c5194003800600f4000806c800700bc038400180020014315863d0026002c01d80030fe90006000801b001215bc2c5803b001a038416a400d807601945158047026d0026006855f000a0f44004849d001d002618c800900f6017c40c853b00e10036002800d001f007c02f400d800a0b3c0194009802612443fd40058002002c0028a131436285402a8c84800b2854084808d008d000e03f8361146100060208ad10006000402d80150135000600480050002002c008800d0046003a008c05b00a1003e02d801901a208c402e400d80b6003a004c081001e000c2668089010e00040118113012600740104005800a487c00480810889002602d80ac8007184402d8088800300ec0148001000601e404c80811835000602d800f0112184404180010999000e00180971efa000c04b80670011000e03c8025001a00ac001800b0059000e0018067002100b6025805e805700947be8a76801b0094049806314f600ac7be8c6d1716189c320800d0fe900ae04080088053016c004401180a2004401f40258a82015a00ec01d002600ac0418031007a023c272805b074200b401280070211009602f807d004a127491b874b00ea00a42b0853b00e500b6015803d0062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36844 : (runProg 6 (evenMask 217) (s36844,get4 s36844 0) p36844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h46 h47 h54 h63 h64 h76 h77 h84 h87 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u111 := (R u47 Z2401 47)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36844 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3966,(R Z7077 u104 104),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R Z5066 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),(R (R Z5621 u107 107) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6386,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z182 76),Z4236,(R Z7334 u77 77),(R u76 Z182 76)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5165 u20 20) u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u47 (R u7 Z1995 7) 47),Z5817,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R u63 Z3229 63),Z6608,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4555 u107 107),Z7612,(R u1 Z402 1)⟩,⟨Z1373,(R Z5340 u90 90),Z1373,Z1373⟩,⟨Z2280,Z6046,Z2280,Z2280⟩,⟨Z3501,Z6806,Z3501,Z3501⟩⟩,⟨⟨Z618,(R Z4942 u90 90),Z618,Z618⟩,⟨Z1606,Z5467,Z1606,Z1606⟩,⟨(R Z2607 u116 116),(R Z6216 u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3712,(R Z6924 u77 77),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4096,(R Z7163 u104 104),(R u65 Z23 65)⟩,⟨Z873,(R (R (R Z5086 u20 20) u84 84) u90 90),Z873,Z873⟩,⟨Z1829,(R Z5673 u107 107),Z1829,Z1829⟩,⟨(R u121 Z2964 121),Z6452,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z287,(R (R Z4280 u90 90) u107 107),Z7404,Z287⟩,⟨Z1125,(R (R Z5199 u90 90) u107 107),Z1125,Z1125⟩,⟨(R u57 Z2091 57),Z5874,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3339,(R Z6666 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z467 76),(R Z4604 u107 107),(R Z7721 u116 116),(R u76 Z467 76)⟩,⟨(R u76 Z1426 76),(R Z5374 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2342 u111 111),Z6088,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3548,(R (R Z6846 u28 28) u116 116),Z3548,Z3548⟩⟩,⟨⟨Z693,Z4967,Z693,Z693⟩,⟨(R Z1655 u128 128),Z5501,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2656,(R Z6258 u77 77),Z2656,Z2656⟩,⟨Z3763,(R Z6949 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4141 u20 20) u84 84),(R Z7233 u104 104),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),(R (R Z5109 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5703 u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6500,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4336 u107 107),(R Z7474 u104 104),(R u71 Z319 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5268 u107 107),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2167,Z5974,Z2167,Z2167⟩,⟨Z3386,Z6724,Z3386,Z3386⟩⟩,⟨⟨Z531,(R Z4660 u117 117),(R (R Z7752 u28 28) u116 116),Z531⟩,⟨(R Z1496 u77 77),(R Z5398 u90 90),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u63 (R u47 Z2413 47) 63),Z6128,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3593,Z6868,Z3593,Z3593⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),Z5013,(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R u65 Z1701 65),Z5543,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2738,Z6302,Z2738,Z2738⟩,⟨Z3808,(R Z6997 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4171 u20 20) u84 84),(R (R Z7285 u104 104) u116 116),Z87⟩,⟨Z1044,(R (R Z5132 u20 20) u84 84),Z1044,Z1044⟩,⟨(R u38 Z1925 38),(R Z5784 u117 117),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z3121 u116 116),(R (R Z6562 u28 28) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4408 u117 117),Z7545,(R u7 Z341 7)⟩,⟨(R Z1282 u90 90),Z5296,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u47 Z2207 47),(R Z6010 u104 104),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3447,(R Z6759 u104 104),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4909 u20 20) u84 84),(R Z7798 u104 104),(R u76 Z587 76)⟩,⟨(R u63 Z1560 63),Z5431,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2512 57),Z6182,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,Z6895,Z3649,Z3649⟩⟩,⟨⟨Z787,Z5037,Z787,Z787⟩,⟨(R Z1759 u102 102),(R Z5589 u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u120 Z2857 120),(R Z6344 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3864,(R (R Z7058 u28 28) u77 77),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4059 u90 90),Z7109,(R u1 Z10 1)⟩,⟨(R u1 Z830 1),(R (R Z5071 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1817 u107 107),Z5633,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2952 121),Z6408,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4248,(R (R Z7355 u28 28) u77 77),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1104,(R (R Z5170 u20 20) u84 84),Z1104,Z1104⟩,⟨(R u71 Z2019 71),Z5823,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3317,Z6628,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z421 65),Z4564,(R Z7643 u28 28),(R u65 Z421 65)⟩,⟨Z1378,(R Z5346 u90 90),Z1378,Z1378⟩,⟨(R u76 Z2284 76),Z6060,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3519,Z6812,Z3519,Z3519⟩⟩,⟨⟨Z625,(R Z4947 u90 90),Z625,Z625⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5473 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u116 116),Z6232,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3727,(R (R Z6930 u77 77) u116 116),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4115,(R Z7176 u77 77),(R u65 Z27 65)⟩,⟨(R Z887 u20 20),(R (R Z5092 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1833,Z5680,Z1833,Z1833⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6462,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4288 u90 90),Z7437,(R Z296 u102 102)⟩,⟨(R u7 Z1132 7),(R Z5206 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z5918,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,(R (R Z6682 u104 104) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z479 76),(R Z4616 u107 107),(R Z7735 u28 28),(R u76 Z479 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5380 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2377 126),Z6100,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3564,Z6852,Z3564,Z3564⟩⟩,⟨⟨(R Z700 u77 77),Z4983,(R Z700 u77 77),(R Z700 u77 77)⟩,⟨(R u1 Z1663 1),(R Z5512 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u116 116),(R Z6268 u77 77),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3782,Z6959,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4151 u20 20) u84 84),(R Z7248 u28 28),(R u1 Z44 1)⟩,⟨Z958,(R (R Z5117 u20 20) u84 84),Z958,Z958⟩,⟨Z1871,(R (R Z5757 u107 107) u117 117),Z1871,Z1871⟩,⟨(R u121 Z3046 121),(R Z6528 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4356 u117 117),(R Z7484 u116 116),(R u71 Z326 71)⟩,⟨(R u120 Z1228 120),(R Z5273 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2180,Z5980,Z2180,Z2180⟩,⟨Z3413,Z6733,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z575 76),(R Z4679 u117 117),(R (R Z7757 u28 28) u116 116),(R u76 Z575 76)⟩,⟨(R u126 Z1530 126),(R (R Z5404 u90 90) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u47 Z2461 47),Z6138,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3610,(R Z6879 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z736 71),(R Z5017 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u38 Z1713 38),(R (R Z5555 u107 107) u117 117),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6312 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3825,(R Z7020 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4183 u20 20) u84 84),(R Z7298 u77 77),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R (R Z5149 u20 20) u84 84),Z1054,Z1054⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R Z5792 u107 107) u117 117),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6572,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4435 u107 107),Z7569,(R u71 Z361 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5303 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2244,(R Z6022 u116 116),Z2244,Z2244⟩,⟨Z3456,(R (R Z6769 u28 28) u77 77),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4914 u20 20) u84 84),(R (R Z7810 u104 104) u116 116),(R u76 Z591 76)⟩,⟨(R u63 Z1566 63),Z5438,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2542 121),Z6192,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3674,Z6900,Z3674,Z3674⟩⟩,⟨⟨Z794,(R Z5043 u117 117),Z794,Z794⟩,⟨(R Z1763 u102 102),Z5593,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6360,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3874,(R Z7062 u77 77),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4068,Z7146,(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,(R Z5648 u117 117),Z1821,Z1821⟩,⟨(R u121 Z2956 121),Z6420,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4260 u90 90),(R Z7364 u77 77),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1113,(R (R Z5176 u20 20) u84 84),Z1113,Z1113⟩,⟨Z2035,Z5830,Z2035,Z2035⟩,⟨Z3321,Z6638,Z3321,Z3321⟩⟩,⟨⟨(R Z436 u77 77),Z4583,(R Z7668 u104 104),(R Z436 u77 77)⟩,⟨Z1386,(R (R Z5354 u90 90) u107 107),Z1386,Z1386⟩,⟨(R u76 Z2288 76),Z6070,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3525,Z6830,Z3525,Z3525⟩⟩,⟨⟨Z657,Z4953,Z657,Z657⟩,⟨Z1633,(R (R Z5477 u107 107) u117 117),Z1633,Z1633⟩,⟨Z2623,(R Z6240 u77 77),Z2623,Z2623⟩,⟨Z3738,Z6934,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4125 u20 20) u84 84) u90 90),(R (R Z7186 u77 77) u116 116),(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5096 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1837,Z5687,Z1837,Z1837⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6472,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4300 u90 90) u117 117),(R Z7445 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),Z5215,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2131 u107 107),Z5956,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3372,(R Z6696 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z514 u12 12),Z4630,(R Z7741 u28 28),(R Z514 u12 12)⟩,⟨Z1464,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1464,Z1464⟩,⟨(R u126 Z2390 126),Z6110,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3570,Z6857,Z3570,Z3570⟩⟩,⟨⟨Z704,Z4992,Z704,Z704⟩,⟨(R u1 Z1677 1),(R Z5517 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2664 u116 116),(R Z6278 u77 77),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3792,Z6973,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4156 u20 20) u84 84) u107 107),Z7258,(R u65 Z64 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5121 u20 20) u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u38 Z1879 38),Z5766,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z3071,(R Z6538 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4384,Z7504,(R (R u71 Z333 71) u87 87)⟩,⟨(R u57 Z1242 57),(R (R Z5281 u107 107) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,(R Z5992 u28 28),Z2187,Z2187⟩,⟨Z3425,(R Z6743 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z579 76),Z4704,(R (R Z7768 u28 28) u116 116),(R u76 Z579 76)⟩,⟨(R u126 Z1542 126),(R (R Z5413 u90 90) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2493,Z6154,Z2493,Z2493⟩,⟨Z3616,Z6887,Z3616,Z3616⟩⟩,⟨⟨Z758,(R Z5023 u107 107),Z758,Z758⟩,⟨(R u38 Z1729 38),(R Z5562 u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u126 Z2816 126),Z6322,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3837,(R (R Z7029 u104 104) u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4200,(R (R Z7302 u77 77) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u117 117),(R (R (R Z5153 u20 20) u84 84) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1977,(R (R Z5798 u107 107) u117 117),Z1977,Z1977⟩,⟨(R u126 Z3204 126),(R Z6584 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4447,(R Z7590 u28 28),(R u71 Z366 71)⟩,⟨Z1361,(R Z5319 u90 90),Z1361,Z1361⟩,⟨Z2250,Z6030,Z2250,Z2250⟩,⟨Z3471,(R (R Z6774 u77 77) u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4919 u20 20) u84 84),Z7822,(R u76 Z595 76)⟩,⟨Z1580,(R Z5445 u107 107),Z1580,Z1580⟩,⟨Z2564,Z6200,Z2564,Z2564⟩,⟨Z3690,(R Z6912 u104 104),Z3690,Z3690⟩⟩,⟨⟨Z798,(R Z5052 u117 117),Z798,Z798⟩,⟨Z1787,Z5610,Z1787,Z1787⟩,⟨(R u57 Z2935 57),Z6368,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3878,Z7068,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4088 u107 107),Z7154,(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,Z5667,Z1825,Z1825⟩,⟨(R u121 Z2960 121),Z6434,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z261,(R Z4268 u90 90),(R (R Z7388 u77 77) u104 104),Z261⟩,⟨Z1118,(R (R Z5185 u20 20) u84 84),Z1118,Z1118⟩,⟨(R Z2055 u56 56),Z5841,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3325,(R Z6654 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z457,(R Z4594 u107 107),(R Z7689 u28 28),Z457⟩,⟨Z1390,(R Z5358 u90 90),Z1390,Z1390⟩,⟨(R u47 Z2310 47),Z6080,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3534,(R Z6841 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4961,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1643,Z5486,Z1643,Z1643⟩,⟨Z2637,(R Z6248 u77 77),Z2637,Z2637⟩,⟨Z3754,Z6940,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4132 u20 20) u84 84),(R Z7200 u116 116),Z35⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5103 u20 20) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1853,Z5693,Z1853,Z1853⟩,⟨(R u57 Z3021 57),(R Z6486 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4316,Z7457,(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z5250,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2159 u46 46),(R Z5966 u77 77),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3378,Z6714,Z3378,Z3378⟩⟩,⟨⟨Z519,Z4643,(R (R Z7746 u28 28) u116 116),Z519⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5392 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 (R u47 Z2404 47) 63),Z6118,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3577,Z6863,Z3577,Z3577⟩⟩,⟨⟨(R u7 Z713 7),Z4996,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z5524,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2674,Z6294,Z2674,Z2674⟩,⟨Z3801,(R Z6992 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4164 u20 20) u84 84),(R Z7276 u116 116),(R u65 Z68 65)⟩,⟨Z1030,(R (R Z5128 u20 20) u84 84),Z1030,Z1030⟩,⟨(R (R Z1920 u102 102) u117 117),Z5774,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6548 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4392,(R Z7522 u28 28),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R Z5288 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u47 Z2196 47),Z6001,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3441,(R Z6754 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z4905 u20 20) u84 84) u90 90),(R Z7780 u116 116),(R u76 Z583 76)⟩,⟨Z1554,Z5424,Z1554,Z1554⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z6172 u77 77),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3642,(R Z6891 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z779 u12 12),Z5030,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1752,(R Z5577 u117 117),Z1752,Z1752⟩,⟨(R u63 Z2840 63),(R Z6330 u104 104),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3859,(R Z7051 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4227,(R (R Z7322 u28 28) u77 77),(R Z163 u12 12)⟩,⟨Z1079,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R Z5805 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3208 126),Z6600,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4488,(R (R Z7595 u28 28) u116 116),(R u1 Z389 1)⟩,⟨Z1368,(R (R Z5331 u90 90) u107 107),Z1368,Z1368⟩,⟨Z2259,(R Z6038 u77 77),Z2259,Z2259⟩,⟨Z3489,(R Z6791 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z605,Z4931,(R (R Z7835 u104 104) u116 116),Z605⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5450 u117 117),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R Z2585 u54 54),Z6208,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3696,(R Z6920 u77 77),Z3696,Z3696⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5061 u20 20) u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1791,Z5615,Z1791,Z1791⟩,⟨(R u57 Z2941 57),Z6376,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3882,Z7073,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4051 u20 20) u84 84),(R Z7080 u116 116),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R Z5067 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,(R Z5628 u117 117),Z1814,Z1814⟩,⟨(R u121 Z2949 121),(R Z6394 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4239 u117 117),(R Z7337 u77 77),(R u76 Z185 76)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5166 u20 20) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z5818,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u47 Z3230 47) 63),(R Z6610 u104 104),(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4556 u107 107),(R Z7621 u116 116),(R u1 Z404 1)⟩,⟨Z1375,(R (R Z5343 u90 90) u107 107),Z1375,Z1375⟩,⟨(R u76 Z2281 76),Z6052,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3503,(R Z6808 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z620,(R (R Z4943 u90 90) u107 107),Z620,Z620⟩,⟨Z1614,Z5468,Z1614,Z1614⟩,⟨(R Z2608 u116 116),Z6218,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3713,(R Z6925 u77 77),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4099,(R (R Z7165 u104 104) u116 116),(R u65 Z24 65)⟩,⟨Z882,(R (R Z5088 u20 20) u84 84),Z882,Z882⟩,⟨Z1830,(R Z5674 u107 107),Z1830,Z1830⟩,⟨Z2965,(R Z6454 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z290,(R Z4283 u90 90),(R Z7413 u28 28),Z290⟩,⟨Z1126,(R Z5200 u90 90),Z1126,Z1126⟩,⟨(R u57 Z2093 57),Z5886,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3341,(R Z6668 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4607 u107 107) u117 117),(R Z7723 u104 104),(R u76 Z470 76)⟩,⟨Z1427,(R Z5376 u90 90),Z1427,Z1427⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z6094 u116 116),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3550,Z6849,Z3550,Z3550⟩⟩,⟨⟨Z695,Z4971,Z695,Z695⟩,⟨(R Z1656 u128 128),(R Z5504 u117 117),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2657,(R Z6260 u77 77),Z2657,Z2657⟩,⟨Z3776,Z6950,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4142 u20 20) u84 84),(R Z7236 u116 116),(R u1 Z40 1)⟩,⟨(R Z941 u20 20),(R (R Z5110 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1868 u116 116),(R Z5753 u107 107),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z3032 57),Z6508,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4340,(R Z7477 u116 116),(R u71 Z320 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5270,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2171,Z5976,Z2171,Z2171⟩,⟨Z3388,(R Z6729 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z545 u107 107),Z4667,(R Z7753 u28 28),(R Z545 u107 107)⟩,⟨(R Z1497 u77 77),(R (R Z5399 u90 90) u117 117),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u47 Z2423 47),(R Z6130 u28 28),(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3594,(R Z6872 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z722 7),Z5014,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z5549,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6304,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3809,(R (R Z6999 u28 28) u116 116),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4172 u20 20) u84 84),(R Z7293 u77 77),Z88⟩,⟨Z1046,(R (R Z5133 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u38 Z1928 38),(R Z5789 u107 107),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z6564 u28 28) u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4415,(R Z7550 u116 116),(R u7 Z342 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5298,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u47 Z2208 47),(R Z6012 u104 104),(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨Z3449,(R Z6762 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4911 u20 20) u84 84),Z7799,(R u76 Z588 76)⟩,⟨(R u63 Z1563 63),(R Z5434 u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2518 57),Z6184,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,(R Z6896 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z788,(R Z5038 u117 117),Z788,Z788⟩,⟨(R Z1760 u102 102),Z5590,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6348,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3866,(R Z7059 u77 77),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4060 u90 90),Z7114,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,(R Z5634 u117 117),Z1818,Z1818⟩,⟨(R u121 Z2953 121),(R Z6410 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4255 u90 90),(R (R Z7356 u28 28) u77 77),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R (R Z5172 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u71 Z2022 71),(R Z5824 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,Z6632,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z422 65),Z4567,(R Z7646 u28 28),(R u65 Z422 65)⟩,⟨Z1379,(R Z5347 u90 90),Z1379,Z1379⟩,⟨Z2285,(R Z6062 u28 28),Z2285,Z2285⟩,⟨Z3521,Z6817,Z3521,Z3521⟩⟩,⟨⟨Z652,(R (R Z4948 u90 90) u117 117),Z652,Z652⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5474 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2613,(R Z6234 u77 77),Z2613,Z2613⟩,⟨Z3729,(R Z6931 u77 77),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4116,(R (R Z7178 u28 28) u77 77),(R u65 Z28 65)⟩,⟨Z897,(R (R (R Z5093 u20 20) u84 84) u107 107),Z897,Z897⟩,⟨Z1834,Z5681,Z1834,Z1834⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6464,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4291 u90 90),(R Z7439 u104 104),(R Z297 u102 102)⟩,⟨(R u7 Z1135 7),Z5210,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z5926,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,(R (R Z6684 u104 104) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z481 76),Z4623,(R (R Z7736 u28 28) u104 104),(R u76 Z481 76)⟩,⟨Z1447,(R (R Z5382 u90 90) u107 107),Z1447,Z1447⟩,⟨(R u126 Z2380 126),Z6102,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3566,(R Z6854 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R Z701 u77 77),Z4985,(R Z701 u77 77),(R Z701 u77 77)⟩,⟨(R u1 Z1666 1),Z5513,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2661 u116 116),(R Z6272 u77 77),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3783,(R Z6961 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4152 u20 20) u84 84),(R Z7249 u28 28),(R u1 Z45 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5118 u20 20) u84 84) u107 107),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u38 Z1874 38),(R Z5759 u107 107),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u121 Z3048 121),Z6532,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4364,(R Z7491 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5275,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2183,Z5982,Z2183,Z2183⟩,⟨Z3415,(R Z6738 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z576 76),Z4687,(R (R Z7759 u28 28) u104 104),(R u76 Z576 76)⟩,⟨(R u126 Z1535 126),(R Z5406 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u47 Z2463 47),Z6146,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3613,Z6884,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z739 71),Z5019,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u38 Z1723 38),(R Z5557 u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2745 u61 61),Z6314,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3830,(R Z7022 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4184 u20 20) u84 84),(R Z7299 u77 77),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u87 87),(R (R Z5150 u20 20) u84 84),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),(R Z5794 u107 107),(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R u126 Z3197 126),Z6576,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4439,(R Z7578 u28 28),(R u71 Z362 71)⟩,⟨Z1341,(R Z5308 u117 117),Z1341,Z1341⟩,⟨Z2245,(R Z6024 u116 116),Z2245,Z2245⟩,⟨Z3458,(R Z6770 u77 77),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4915 u20 20) u84 84),(R Z7811 u104 104),(R u76 Z592 76)⟩,⟨(R u63 Z1568 63),(R Z5439 u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u121 Z2547 121),(R Z6194 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,(R Z6901 u77 77),Z3675,Z3675⟩⟩,⟨⟨(R u76 Z795 76),Z5045,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1764 u102 102),Z5596,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6362 u28 28),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨Z3875,(R (R Z7063 u77 77) u104 104),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4071,(R Z7147 u104 104),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z5663 u107 107),Z1822,Z1822⟩,⟨(R u121 Z2957 121),Z6424,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4263 u90 90),(R (R Z7365 u77 77) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1114,(R (R Z5178 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u38 Z2041 38),(R Z5833 u117 117),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3322,(R Z6646 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z440,Z4584,(R Z7678 u104 104),Z440⟩,⟨Z1387,(R Z5355 u90 90),Z1387,Z1387⟩,⟨(R Z2289 u107 107),Z6074,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3527,Z6832,Z3527,Z3527⟩⟩,⟨⟨Z663,Z4954,Z663,Z663⟩,⟨Z1637,(R Z5479 u107 107),Z1637,Z1637⟩,⟨Z2629,(R Z6242 u77 77),Z2629,Z2629⟩,⟨Z3739,Z6937,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4127 u20 20) u84 84) u90 90),Z7193,(R u65 Z32 65)⟩,⟨(R Z913 u84 84),(R (R Z5097 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1838,Z5688,Z1838,Z1838⟩,⟨Z3018,(R Z6476 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z309 7),(R Z4307 u90 90),(R Z7446 u28 28),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),Z5220,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z5958,Z2136,Z2136⟩,⟨Z3373,Z6700,Z3373,Z3373⟩⟩,⟨⟨(R Z515 u12 12),Z4632,(R Z7742 u28 28),(R Z515 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5388 u90 90) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),Z6112,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3572,(R Z6858 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z705,(R Z4993 u107 107),Z705,Z705⟩,⟨(R u1 Z1678 1),Z5519,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2665,(R Z6280 u77 77),Z2665,Z2665⟩,⟨Z3794,Z6976,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4160 u20 20) u84 84),(R Z7260 u104 104),(R u65 Z65 65)⟩,⟨(R Z969 u87 87),(R (R Z5122 u20 20) u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1888,Z5768,Z1888,Z1888⟩,⟨(R Z3092 u64 64),(R Z6542 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z334,(R Z4387 u107 107),Z7506,Z334⟩,⟨(R u57 Z1245 57),(R Z5283 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2188,Z5994,Z2188,Z2188⟩,⟨Z3427,Z6744,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z580 76),(R Z4715 u117 117),Z7770,(R u76 Z580 76)⟩,⟨(R u126 Z1546 126),Z5419,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z6162 u116 116),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3618,Z6888,Z3618,Z3618⟩⟩,⟨⟨Z761,(R (R Z5025 u107 107) u117 117),Z761,Z761⟩,⟨Z1740,Z5566,Z1740,Z1740⟩,⟨Z2825,Z6324,Z2825,Z2825⟩,⟨Z3840,(R Z7032 u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4216,(R Z7308 u77 77),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R Z5155 u20 20) u84 84),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u7 Z1981 7),(R Z5800 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3205 126),Z6586,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4463,(R Z7591 u28 28),(R u71 Z368 71)⟩,⟨(R Z1363 u28 28),(R Z5320 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2253,Z6032,Z2253,Z2253⟩,⟨Z3472,(R Z6783 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z596 76),(R Z4921 u90 90),(R Z7823 u104 104),(R u76 Z596 76)⟩,⟨Z1585,Z5446,Z1585,Z1585⟩,⟨Z2576,Z6202,Z2576,Z2576⟩,⟨Z3691,(R Z6915 u116 116),Z3691,Z3691⟩⟩,⟨⟨Z799,(R (R (R Z5057 u20 20) u84 84) u90 90),Z799,Z799⟩,⟨Z1788,Z5611,Z1788,Z1788⟩,⟨(R u57 Z2936 57),Z6370,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3879,Z7069,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4091,(R Z7156 u116 116),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1826,(R Z5668 u117 117),Z1826,Z1826⟩,⟨(R u121 Z2961 121),Z6436,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u38 Z265 38),(R Z4275 u90 90),(R (R (R Z7390 u77 77) u104 104) u116 116),(R u38 Z265 38)⟩,⟨Z1121,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1121,Z1121⟩,⟨Z2083,Z5845,Z2083,Z2083⟩,⟨Z3326,(R Z6656 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z458,(R Z4595 u107 107),(R Z7703 u116 116),Z458⟩,⟨Z1391,(R (R Z5359 u90 90) u117 117),Z1391,Z1391⟩,⟨Z2313,(R Z6082 u104 104),Z2313,Z2313⟩,⟨Z3545,(R Z6842 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4962 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1646,Z5489,Z1646,Z1646⟩,⟨Z2651,(R Z6252 u77 77),Z2651,Z2651⟩,⟨Z3756,(R Z6941 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4136 u20 20) u84 84),(R Z7217 u28 28),(R u1 Z36 1)⟩,⟨Z917,(R (R (R Z5106 u20 20) u84 84) u107 107),Z917,Z917⟩,⟨Z1859,(R Z5694 u117 117),Z1859,Z1859⟩,⟨(R u57 Z3022 57),(R Z6488 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4321,Z7461,(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z5251,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2161 u46 46),(R Z5968 u77 77),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3382,(R Z6715 u77 77),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z520 76),Z4644,(R Z7748 u28 28),(R u76 Z520 76)⟩,⟨Z1475,(R (R Z5393 u90 90) u117 117),Z1475,Z1475⟩,⟨(R u63 (R u47 Z2407 47) 63),Z6120,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3579,(R Z6864 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),Z4997,(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R u65 Z1695 65),Z5525,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2680,Z6296,Z2680,Z2680⟩,⟨Z3803,(R Z6993 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4167 u20 20) u84 84),(R Z7278 u104 104),(R u65 Z69 65)⟩,⟨Z1032,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1032,Z1032⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5775 u117 117),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z6550 u28 28) u104 104),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4396,(R Z7523 u28 28),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),Z5290,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,Z6002,Z2198,Z2198⟩,⟨Z3443,Z6755,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4906 u20 20) u84 84),(R Z7787 u104 104),(R u76 Z584 76)⟩,⟨Z1555,Z5426,Z1555,Z1555⟩,⟨(R (R Z2506 u104 104) u128 128),Z6174,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3644,Z6892,Z3644,Z3644⟩⟩,⟨⟨(R Z780 u12 12),Z5031,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1753,Z5579,Z1753,Z1753⟩,⟨(R u63 Z2842 63),(R Z6332 u104 104),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3860,(R Z7054 u77 77),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4228,(R Z7323 u77 77),(R Z164 u20 20)⟩,⟨Z1082,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R (R Z5807 u107 107) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3209 126),Z6602,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4499 u117 117),(R Z7596 u28 28),(R u1 Z392 1)⟩,⟨Z1369,(R Z5332 u90 90),Z1369,Z1369⟩,⟨(R Z2264 u12 12),(R Z6040 u77 77),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3491,Z6793,Z3491,Z3491⟩⟩,⟨⟨Z606,Z4932,(R Z7838 u116 116),Z606⟩,⟨(R (R Z1603 u87 87) u127 127),Z5452,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R Z2586 u54 54),Z6210,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3707,(R Z6921 u77 77),Z3707,Z3707⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5063 u20 20) u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1794,(R Z5617 u107 107),Z1794,Z1794⟩,⟨(R u57 Z2945 57),Z6378,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3883,Z7074,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4052 u20 20) u84 84),Z7081,(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R (R Z5068 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u107 107),Z5630,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2950 121),Z6400,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4240 u117 117),(R (R Z7338 u77 77) u104 104),(R Z190 u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5167 u20 20) u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u47 (R u7 Z1997 7) 47),(R Z5819 u117 117),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R u63 (R u47 Z3231 47) 63),Z6614,(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R u1 Z405 1),Z4559,Z7622,(R u1 Z405 1)⟩,⟨Z1376,(R Z5344 u90 90),Z1376,Z1376⟩,⟨Z2282,Z6054,Z2282,Z2282⟩,⟨Z3505,Z6809,Z3505,Z3505⟩⟩,⟨⟨Z621,(R Z4944 u90 90),Z621,Z621⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5469 u117 117),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2610 u116 116),(R Z6226 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3715,(R Z6926 u77 77),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4107 u117 117),(R Z7168 u116 116),(R u65 Z25 65)⟩,⟨Z884,(R (R Z5089 u20 20) u84 84),Z884,Z884⟩,⟨Z1831,(R (R Z5676 u107 107) u117 117),Z1831,Z1831⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6456 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z294,(R Z4284 u90 90),Z7416,Z294⟩,⟨Z1127,(R Z5201 u90 90),Z1127,Z1127⟩,⟨(R u57 Z2095 57),(R Z5890 u77 77),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3351,Z6672,Z3351,Z3351⟩⟩,⟨⟨Z473,(R (R Z4608 u107 107) u117 117),(R Z7733 u28 28),Z473⟩,⟨(R u76 Z1430 76),(R Z5377 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2345 u77 77) u111 111),(R Z6096 u116 116),(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨Z3551,Z6850,Z3551,Z3551⟩⟩,⟨⟨Z696,Z4977,Z696,Z696⟩,⟨(R Z1658 u128 128),Z5509,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2658,(R Z6262 u77 77),Z2658,Z2658⟩,⟨Z3778,Z6953,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4143 u20 20) u84 84),(R Z7243 u104 104),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),(R (R Z5113 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5754 u107 107),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u57 Z3033 57),Z6512,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4344,(R Z7479 u104 104),(R u71 Z322 71)⟩,⟨(R u120 Z1223 120),Z5271,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2173,Z5977,Z2173,Z2173⟩,⟨Z3390,Z6731,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z573 76),Z4668,(R (R Z7754 u28 28) u104 104),(R u76 Z573 76)⟩,⟨(R Z1498 u77 77),(R Z5401 u90 90),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2454,Z6134,Z2454,Z2454⟩,⟨Z3595,(R Z6874 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),Z5015,(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R u65 Z1704 65),(R Z5551 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6308,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3823,(R Z7007 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4175 u20 20) u84 84) u117 117),(R Z7294 u77 77),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R (R Z5136 u20 20) u84 84),Z1047,Z1047⟩,⟨(R u38 Z1931 38),(R Z5790 u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6566 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4416,(R Z7562 u116 116),(R u7 Z343 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5299 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2242,Z6014,Z2242,Z2242⟩,⟨Z3454,(R Z6764 u77 77),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z589 76),(R (R (R Z4912 u20 20) u84 84) u107 107),(R Z7801 u116 116),(R u76 Z589 76)⟩,⟨Z1564,Z5435,Z1564,Z1564⟩,⟨(R u121 Z2535 121),Z6186,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,Z6897,Z3663,Z3663⟩⟩,⟨⟨(R u76 Z790 76),Z5040,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1761 u102 102),Z5591,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 Z2908 120),Z6352,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3868,(R Z7060 u77 77),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4064,(R Z7128 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,Z5636,Z1819,Z1819⟩,⟨(R u121 Z2954 121),(R Z6412 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4256 u90 90),(R (R (R Z7357 u28 28) u77 77) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,(R (R Z5173 u20 20) u84 84),Z1107,Z1107⟩,⟨(R (R Z2024 u104 104) u111 111),Z5826,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3319,(R Z6634 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z427 65),(R Z4575 u117 117),(R (R Z7650 u28 28) u116 116),(R u65 Z427 65)⟩,⟨Z1381,(R Z5350 u90 90),Z1381,Z1381⟩,⟨(R u76 Z2286 76),(R Z6064 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3522,Z6820,Z3522,Z3522⟩⟩,⟨⟨Z653,(R Z4950 u90 90),Z653,Z653⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5475 u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2619,(R Z6236 u77 77),Z2619,Z2619⟩,⟨Z3733,Z6932,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4123 u20 20) u84 84),(R Z7179 u77 77),(R u65 Z29 65)⟩,⟨Z909,(R (R Z5094 u20 20) u84 84),Z909,Z909⟩,⟨Z1835,(R Z5683 u117 117),Z1835,Z1835⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6466,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4296 u90 90),(R Z7442 u116 116),(R Z298 u102 102)⟩,⟨(R u7 Z1137 7),Z5212,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R Z5934 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,(R Z6688 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z491 u90 90),Z4624,(R (R Z7739 u28 28) u116 116),(R Z491 u90 90)⟩,⟨Z1458,(R (R Z5383 u90 90) u107 107),Z1458,Z1458⟩,⟨(R u126 Z2384 126),(R Z6106 u77 77),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3568,Z6855,Z3568,Z3568⟩⟩,⟨⟨(R Z702 u77 77),Z4986,(R Z702 u77 77),(R Z702 u77 77)⟩,⟨(R u1 Z1668 1),Z5514,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2662 u116 116),(R (R Z6274 u77 77) u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3786,Z6962,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4153 u20 20) u84 84) u107 107),(R (R Z7252 u28 28) u104 104),(R u65 Z62 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5119 u20 20) u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u38 Z1876 38),Z5761,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u121 Z3059 121),(R Z6534 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4371,Z7492,(R u71 Z329 71)⟩,⟨Z1235,(R Z5277 u107 107),Z1235,Z1235⟩,⟨Z2185,Z5984,Z2185,Z2185⟩,⟨Z3422,Z6740,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z577 76),Z4688,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u76 Z577 76)⟩,⟨(R u126 Z1536 126),(R (R Z5408 u90 90) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2472,Z6148,Z2472,Z2472⟩,⟨Z3614,(R Z6885 u77 77),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z748 71),(R Z5021 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u38 Z1724 38),Z5559,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6316,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3833,(R Z7025 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4192 u90 90),(R Z7300 u77 77),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5151 u20 20) u84 84),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),(R Z5796 u107 107),(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R u126 Z3198 126),Z6577,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4440,(R Z7588 u28 28),(R u71 Z363 71)⟩,⟨Z1355,(R Z5315 u90 90),Z1355,Z1355⟩,⟨Z2247,Z6028,Z2247,Z2247⟩,⟨Z3469,(R Z6772 u77 77),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4916 u20 20) u84 84),(R Z7813 u116 116),(R u76 Z593 76)⟩,⟨(R u63 Z1571 63),Z5441,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u121 Z2548 121),(R Z6196 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,Z6905,Z3677,Z3677⟩⟩,⟨⟨(R u76 Z796 76),(R Z5047 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1765,(R Z5608 u107 107),Z1765,Z1765⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6364 u28 28),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,⟨Z3876,(R (R Z7066 u77 77) u116 116),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4084,(R Z7150 u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,Z5665,Z1823,Z1823⟩,⟨(R u121 Z2958 121),Z6428,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4264 u90 90),(R (R Z7378 u77 77) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1115,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1115,Z1115⟩,⟨(R u38 Z2045 38),Z5838,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3323,(R Z6648 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z446,(R Z4591 u107 107),(R Z7683 u116 116),Z446⟩,⟨Z1388,(R Z5356 u90 90),Z1388,Z1388⟩,⟨Z2295,Z6076,Z2295,Z2295⟩,⟨Z3531,(R Z6839 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z673 u30 30),Z4956,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1638,Z5481,Z1638,Z1638⟩,⟨Z2632,(R Z6244 u77 77),Z2632,Z2632⟩,⟨Z3752,Z6938,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4128 u20 20) u84 84) u90 90),Z7195,(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5098 u20 20) u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1846,(R Z5689 u117 117),Z1846,Z1846⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6478,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4308 u90 90),(R (R Z7451 u28 28) u116 116),(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),Z5233,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z5962,Z2151,Z2151⟩,⟨Z3375,(R Z6712 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z517 u12 12),(R Z4635 u117 117),(R (R Z7743 u28 28) u104 104),(R Z517 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5390 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2396 u102 102),Z6114,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3574,Z6859,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z707 7),Z4994,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z5522,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,(R (R Z6288 u77 77) u116 116),Z2668,Z2668⟩,⟨Z3795,Z6978,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4162 u20 20) u84 84),Z7261,(R u65 Z66 65)⟩,⟨Z1023,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1023,Z1023⟩,⟨Z1897,(R Z5770 u117 117),Z1897,Z1897⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6544 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4388 u107 107),Z7513,(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z5285,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2193,Z5996,Z2193,Z2193⟩,⟨Z3428,(R Z6746 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z581 76),(R Z4716 u117 117),(R Z7777 u104 104),(R u76 Z581 76)⟩,⟨(R Z1547 u90 90),(R Z5422 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6168,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3619,Z6889,Z3619,Z3619⟩⟩,⟨⟨Z772,(R Z5027 u107 107),Z772,Z772⟩,⟨Z1741,Z5570,Z1741,Z1741⟩,⟨(R u63 Z2836 63),Z6326,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3854,(R Z7037 u77 77),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,(R Z4220 u107 107),(R Z7309 u77 77),Z141⟩,⟨Z1076,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z5802 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3206 126),Z6588,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z386 u104 104),Z4464,(R (R Z7592 u28 28) u104 104),(R Z386 u104 104)⟩,⟨(R Z1364 u28 28),(R Z5321 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2254,Z6034,Z2254,Z2254⟩,⟨Z3475,Z6786,Z3475,Z3475⟩⟩,⟨⟨(R u76 Z597 76),Z4927,(R (R Z7825 u104 104) u116 116),(R u76 Z597 76)⟩,⟨Z1591,Z5447,Z1591,Z1591⟩,⟨(R Z2581 u54 54),Z6204,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3692,(R Z6918 u77 77),Z3692,Z3692⟩⟩,⟨⟨Z800,(R (R Z5058 u20 20) u84 84),Z800,Z800⟩,⟨Z1789,Z5612,Z1789,Z1789⟩,⟨(R u57 Z2939 57),Z6372,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3880,Z7070,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R Z7158 u104 104),(R u65 Z21 65)⟩,⟨Z859,(R (R (R Z5083 u20 20) u84 84) u90 90),Z859,Z859⟩,⟨Z1827,Z5670,Z1827,Z1827⟩,⟨(R u121 Z2962 121),(R Z6444 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4276 u90 90),(R (R Z7393 u77 77) u116 116),(R u38 Z267 38)⟩,⟨Z1123,(R Z5196 u90 90),Z1123,Z1123⟩,⟨(R u57 Z2086 57),(R Z5848 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3328,Z6658,Z3328,Z3328⟩⟩,⟨⟨Z459,(R Z4596 u107 107),(R Z7713 u104 104),Z459⟩,⟨Z1392,(R Z5361 u90 90),Z1392,Z1392⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6084 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3546,(R (R Z6843 u28 28) u104 104),Z3546,Z3546⟩⟩,⟨⟨Z689,Z4964,Z689,Z689⟩,⟨Z1649,(R Z5490 u117 117),Z1649,Z1649⟩,⟨Z2652,(R (R Z6254 u28 28) u77 77),Z2652,Z2652⟩,⟨Z3757,(R Z6944 u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4139 u20 20) u84 84),Z7218,(R u1 Z37 1)⟩,⟨Z932,(R (R Z5107 u20 20) u84 84),Z932,Z932⟩,⟨(R (R Z1865 u104 104) u116 116),Z5696,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6490,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4323,(R Z7469 u104 104),(R u7 Z317 7)⟩,⟨Z1182,Z5252,Z1182,Z1182⟩,⟨(R Z2162 u46 46),Z5970,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3384,Z6716,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z522 76),Z4651,(R (R Z7749 u28 28) u104 104),(R u76 Z522 76)⟩,⟨Z1484,(R Z5395 u90 90),Z1484,Z1484⟩,⟨(R u47 Z2408 47),Z6122,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3589,Z6865,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z716 7),Z5000,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z5526,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6298,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3805,(R Z6995 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4168 u20 20) u84 84),(R Z7281 u116 116),(R u65 Z70 65)⟩,⟨Z1038,(R (R Z5130 u20 20) u84 84),Z1038,Z1038⟩,⟨(R (R Z1922 u102 102) u117 117),Z5777,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z6552 u28 28) u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4399,Z7539,(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),Z5293,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2200 47),Z6004,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3445,Z6757,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4907 u20 20) u84 84),(R (R Z7789 u104 104) u116 116),(R u76 Z585 76)⟩,⟨Z1556,(R Z5427 u117 117),Z1556,Z1556⟩,⟨Z2507,Z6176,Z2507,Z2507⟩,⟨Z3645,Z6893,Z3645,Z3645⟩⟩,⟨⟨(R Z783 u12 12),Z5034,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1754,(R Z5582 u117 117),Z1754,Z1754⟩,⟨(R u63 Z2843 63),Z6334,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3861,(R Z7055 u77 77),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4232,(R Z7332 u77 77),(R (R Z165 u12 12) u20 20)⟩,⟨Z1088,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1088,Z1088⟩,⟨(R u47 (R u7 Z1992 7) 47),(R Z5809 u107 107),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6604,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u1 Z396 1),Z4506,Z7598,(R u1 Z396 1)⟩,⟨Z1370,(R Z5334 u90 90),Z1370,Z1370⟩,⟨(R Z2267 u12 12),Z6042,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3498,Z6799,Z3498,Z3498⟩⟩,⟨⟨Z609,(R Z4933 u117 117),(R Z7842 u116 116),Z609⟩,⟨(R (R Z1604 u87 87) u127 127),Z5465,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2596,Z6212,Z2596,Z2596⟩,⟨Z3708,(R (R Z6922 u28 28) u77 77),Z3708,Z3708⟩⟩,⟨⟨Z808,(R (R (R Z5064 u20 20) u84 84) u107 107),Z808,Z808⟩,⟨Z1797,(R Z5618 u107 107),Z1797,Z1797⟩,⟨(R u57 Z2946 57),Z6380,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3886,Z7075,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4056,(R Z7097 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z828 1),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1816 u107 107),Z5632,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2951 121),Z6404,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z194,Z4247,(R (R Z7353 u28 28) u77 77),Z194⟩,⟨Z1103,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z5821,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6622 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4560,(R Z7628 u116 116),(R u65 Z415 65)⟩,⟨Z1377,(R Z5345 u90 90),Z1377,Z1377⟩,⟨(R u76 Z2283 76),Z6056,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3517,Z6811,Z3517,Z3517⟩⟩,⟨⟨Z623,(R Z4946 u90 90),Z623,Z623⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5471,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2611,(R Z6228 u116 116),Z2611,Z2611⟩,⟨Z3725,(R (R Z6927 u77 77) u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4108 u117 117),(R Z7173 u77 77),(R u65 Z26 65)⟩,⟨(R Z885 u20 20),(R (R Z5090 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1832,(R Z5678 u107 107),Z1832,Z1832⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6460,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4287 u90 90),(R Z7429 u104 104),(R Z295 u102 102)⟩,⟨Z1128,(R (R Z5204 u90 90) u117 117),Z1128,Z1128⟩,⟨(R u121 Z2115 121),Z5910,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,(R Z6674 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z477 76),(R Z4615 u107 107),(R Z7734 u28 28),(R u76 Z477 76)⟩,⟨(R u76 Z1439 76),(R (R Z5378 u90 90) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2347 u77 77) u111 111),Z6098,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨Z3563,(R Z6851 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R Z699 u77 77),Z4979,(R Z699 u77 77),(R Z699 u77 77)⟩,⟨Z1659,Z5511,Z1659,Z1659⟩,⟨Z2659,(R Z6264 u77 77),Z2659,Z2659⟩,⟨Z3780,Z6955,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4144 u20 20) u84 84),(R Z7246 u116 116),(R u1 Z43 1)⟩,⟨Z943,(R (R Z5115 u20 20) u84 84),Z943,Z943⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5755 u107 107),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z3034 57),(R Z6516 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4352,(R (R Z7481 u104 104) u116 116),(R u71 Z324 71)⟩,⟨(R u120 Z1224 120),Z5272,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2177,Z5978,Z2177,Z2177⟩,⟨Z3412,(R Z6732 u77 77),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z574 76),Z4676,(R Z7755 u28 28),(R u76 Z574 76)⟩,⟨(R Z1499 u77 77),(R Z5403 u90 90),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u47 Z2459 47),Z6136,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3596,(R (R Z6876 u104 104) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),Z5016,(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1712,(R Z5552 u107 107),Z1712,Z1712⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6310 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3824,(R Z7017 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7295 u77 77),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R (R (R Z5148 u20 20) u84 84) u107 107),Z1049,Z1049⟩,⟨(R u38 Z1937 38),(R Z5791 u107 107),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6568 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4431,(R Z7568 u28 28),(R u7 Z344 7)⟩,⟨(R Z1312 u28 28),Z5301,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2243,Z6016,Z2243,Z2243⟩,⟨Z3455,(R Z6767 u77 77),Z3455,Z3455⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4913 u20 20) u84 84),(R Z7808 u104 104),(R u76 Z590 76)⟩,⟨Z1565,Z5436,Z1565,Z1565⟩,⟨(R u121 Z2541 121),Z6188,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3668,(R Z6899 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u76 Z791 76),Z5042,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1762,Z5592,Z1762,Z1762⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6354,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,⟨Z3873,(R Z7061 u77 77),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4067,Z7145,(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,Z5645,Z1820,Z1820⟩,⟨(R u121 Z2955 121),Z6416,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4259 u90 90),(R (R (R Z7360 u28 28) u77 77) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1108,Z1108⟩,⟨(R u38 Z2032 38),(R Z5828 u117 117),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3320,(R Z6636 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z428 65),(R Z4576 u117 117),Z7659,(R u65 Z428 65)⟩,⟨Z1384,(R Z5353 u90 90),Z1384,Z1384⟩,⟨(R u76 Z2287 76),Z6068,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3524,Z6822,Z3524,Z3524⟩⟩,⟨⟨Z654,Z4952,Z654,Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5476 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2620,(R Z6238 u77 77),Z2620,Z2620⟩,⟨Z3735,Z6933,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4124 u20 20) u84 84),(R (R Z7183 u77 77) u104 104),(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5095 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1836,Z5685,Z1836,Z1836⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6468,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4299 u90 90) u117 117),(R Z7444 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R Z5213 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z5954,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,(R Z6694 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z493,Z4627,(R Z7740 u28 28),Z493⟩,⟨Z1461,(R (R Z5384 u90 90) u107 107),Z1461,Z1461⟩,⟨(R u126 Z2386 126),(R Z6108 u77 77),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3569,Z6856,Z3569,Z3569⟩⟩,⟨⟨(R Z703 u77 77),Z4989,(R Z703 u77 77),(R Z703 u77 77)⟩,⟨(R u1 Z1672 1),Z5516,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2663 u116 116),(R (R Z6276 u77 77) u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3789,(R Z6972 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R Z7255 u28 28) u116 116),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),(R (R Z5120 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1877 38),Z5762,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6536 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4376,(R Z7502 u28 28),(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),(R Z5278 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2186,(R Z5990 u28 28),Z2186,Z2186⟩,⟨Z3424,Z6741,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z578 76),(R Z4696 u117 117),(R (R Z7764 u28 28) u116 116),(R u76 Z578 76)⟩,⟨(R u126 Z1541 126),(R Z5410 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6150 u104 104),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3615,Z6886,Z3615,Z3615⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R Z5022 u107 107),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1726,Z5561,Z1726,Z1726⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6318,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3835,(R Z7027 u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4196,(R Z7301 u77 77),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z5152 u20 20) u84 84),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),(R Z5797 u107 107),(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨(R u126 Z3199 126),Z6580,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4443,(R Z7589 u28 28),(R u71 Z365 71)⟩,⟨Z1358,(R (R Z5318 u90 90) u107 107),Z1358,Z1358⟩,⟨Z2248,Z6029,Z2248,Z2248⟩,⟨Z3470,(R Z6773 u77 77),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4917 u20 20) u84 84) u117 117),(R Z7821 u116 116),(R u76 Z594 76)⟩,⟨Z1574,Z5444,Z1574,Z1574⟩,⟨Z2560,Z6198,Z2560,Z2560⟩,⟨Z3689,(R Z6907 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u76 Z797 76),Z5049,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1773,Z5609,Z1773,Z1773⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6366,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,⟨Z3877,(R Z7067 u77 77),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4087 u107 107),(R Z7153 u104 104),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,Z5666,Z1824,Z1824⟩,⟨(R u121 Z2959 121),(R Z6432 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z247,(R Z4267 u90 90),(R (R Z7381 u77 77) u116 116),Z247⟩,⟨Z1116,(R (R Z5181 u20 20) u84 84),Z1116,Z1116⟩,⟨Z2048,(R Z5839 u117 117),Z2048,Z2048⟩,⟨Z3324,Z6652,Z3324,Z3324⟩⟩,⟨⟨Z447,(R Z4592 u107 107),(R Z7688 u28 28),Z447⟩,⟨Z1389,(R Z5357 u90 90),Z1389,Z1389⟩,⟨(R u47 Z2306 47),Z6078,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3533,(R Z6840 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4960,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1640,Z5482,Z1640,Z1640⟩,⟨Z2633,(R Z6246 u77 77),Z2633,Z2633⟩,⟨Z3753,Z6939,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4131 u20 20) u84 84),(R Z7197 u104 104),(R u65 Z34 65)⟩,⟨(R Z915 u90 90),(R (R Z5102 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1848,Z5691,Z1848,Z1848⟩,⟨(R u57 Z3020 57),Z6480,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4315,(R Z7456 u104 104),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R Z5249 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2157 u46 46),Z5964,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3376,Z6713,Z3376,Z3376⟩⟩,⟨⟨(R Z518 u12 12),(R Z4636 u117 117),(R Z7744 u28 28),(R Z518 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5391 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u47 Z2402 47),Z6116,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3575,(R Z6861 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z710 7),Z4995,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R Z5523 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,(R Z6292 u77 77),Z2669,Z2669⟩,⟨Z3799,Z6983,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4163 u20 20) u84 84),(R Z7273 u104 104),(R u65 Z67 65)⟩,⟨Z1028,(R (R Z5125 u20 20) u84 84),Z1028,Z1028⟩,⟨Z1908,Z5772,Z1908,Z1908⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6546 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4391,Z7516,(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),Z5287,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u47 Z2194 47),Z5998,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3430,Z6752,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4904 u20 20) u84 84),Z7778,(R u76 Z582 76)⟩,⟨Z1553,Z5423,Z1553,Z1553⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),(R Z6170 u77 77),(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3620,Z6890,Z3620,Z3620⟩⟩,⟨⟨Z774,Z5029,Z774,Z774⟩,⟨Z1746,Z5575,Z1746,Z1746⟩,⟨Z2837,Z6328,Z2837,Z2837⟩,⟨Z3858,(R Z7048 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4224,(R Z7320 u77 77),(R (R Z162 u12 12) u20 20)⟩,⟨Z1077,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1077,Z1077⟩,⟨(R u47 (R u7 Z1986 7) 47),(R (R Z5803 u107 107) u117 117),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R u126 Z3207 126),(R Z6596 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z387,Z4487,(R Z7593 u28 28),Z387⟩,⟨(R Z1365 u28 28),(R Z5328 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2256,Z6036,Z2256,Z2256⟩,⟨Z3488,(R Z6788 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u76 Z598 76),(R Z4928 u107 107),(R Z7828 u116 116),(R u76 Z598 76)⟩,⟨(R Z1600 u87 87),Z5449,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R Z2582 u54 54),Z6206,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3694,(R Z6919 u77 77),Z3694,Z3694⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5060 u20 20) u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1790,(R Z5613 u117 117),Z1790,Z1790⟩,⟨(R u57 Z2940 57),Z6374,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3881,(R Z7072 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4095,(R Z7161 u116 116),(R u65 Z22 65)⟩,⟨Z864,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z864,Z864⟩,⟨Z1828,(R Z5672 u107 107),Z1828,Z1828⟩,⟨(R u121 Z2963 121),Z6448,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z268,(R (R Z4279 u90 90) u107 107),Z7399,Z268⟩,⟨Z1124,(R Z5198 u90 90),Z1124,Z1124⟩,⟨(R u57 Z2089 57),(R Z5858 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3333,Z6660,Z3333,Z3333⟩⟩,⟨⟨(R Z462 u12 12),(R Z4600 u107 107),(R Z7718 u104 104),(R Z462 u12 12)⟩,⟨Z1393,(R (R Z5373 u90 90) u107 107),Z1393,Z1393⟩,⟨Z2326,Z6086,Z2326,Z2326⟩,⟨Z3547,(R Z6844 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z692,Z4966,Z692,Z692⟩,⟨(R Z1654 u128 128),Z5492,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2655,(R (R Z6256 u28 28) u77 77),Z2655,Z2655⟩,⟨Z3762,Z6947,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4140 u20 20) u84 84),(R Z7228 u28 28),(R u1 Z38 1)⟩,⟨(R Z938 u20 20),(R (R Z5108 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1866 u104 104),Z5700,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6492,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4332,(R Z7472 u116 116),(R u71 Z318 71)⟩,⟨(R Z1203 u20 20),(R Z5254 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2164,Z5972,Z2164,Z2164⟩,⟨Z3385,Z6722,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z525 76),(R Z4659 u117 117),(R Z7750 u28 28),(R u76 Z525 76)⟩,⟨Z1495,(R Z5397 u90 90),Z1495,Z1495⟩,⟨(R u63 (R u47 Z2411 47) 63),Z6124,(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨Z3591,(R Z6867 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z719 7),(R Z5012 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),Z5530,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,Z6300,Z2735,Z2735⟩,⟨Z3806,(R (R Z6996 u28 28) u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4170 u20 20) u84 84),(R Z7283 u104 104),(R u65 Z71 65)⟩,⟨Z1041,(R (R Z5131 u20 20) u84 84),Z1041,Z1041⟩,⟨(R Z1923 u117 117),Z5781,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z3120 u128 128),(R Z6554 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4404,(R Z7541 u104 104),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R Z5294 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2202 47),Z6008,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨Z3446,Z6758,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4908 u20 20) u84 84),Z7797,(R u76 Z586 76)⟩,⟨(R u63 Z1557 63),Z5429,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2509 57),Z6178,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,Z6894,Z3647,Z3647⟩⟩,⟨⟨(R u76 Z785 76),Z5036,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1758,Z5588,Z1758,Z1758⟩,⟨(R Z2848 u56 56),(R Z6342 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3863,(R Z7056 u77 77),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4233,(R (R Z7333 u28 28) u77 77),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R (R Z5812 u107 107) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u47 Z3228 47) 63),Z6606,(R u63 (R u47 Z3228 47) 63),(R u63 (R u47 Z3228 47) 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4508,Z7599,(R u1 Z398 1)⟩,⟨Z1372,(R Z5338 u90 90),Z1372,Z1372⟩,⟨Z2279,Z6044,Z2279,Z2279⟩,⟨Z3500,(R Z6804 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z615,Z4935,(R (R Z7844 u104 104) u116 116),Z615⟩,⟨(R (R Z1605 u87 87) u127 127),Z5466,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2605,(R Z6214 u104 104),Z2605,Z2605⟩,⟨Z3710,(R Z6923 u77 77),Z3710,Z3710⟩⟩,⟨⟨Z811,(R (R Z5065 u20 20) u84 84),Z811,Z811⟩,⟨Z1803,(R Z5620 u107 107),Z1803,Z1803⟩,⟨(R u57 Z2947 57),(R Z6382 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3914,Z7076,Z3914,Z3914⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36844 ok36844)
