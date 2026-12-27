import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s37765 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105562176487478) (lf 891813892429758502) (lf 57349)) (node (lf 6509830161) (lf 954865381221548086) (lf 6509830161) (lf 6509830161)) (node (lf 14161600707) (lf 134703731245130) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846534) (lf 720657311219318804) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 221195) (lf 112159514787912) (lf 891820490707484740) (lf 221195)) (node (lf 101166882275464) (lf 8412580091001303466042) (lf 101166882275464) (lf 101166882275464)) (node (lf 13758980291) (lf 7305649318299359805448) (lf 13758980291) (lf 13758980291)) (node (lf 132507124760752) (lf 7231844335302459260950) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 11879456909) (lf 8855211860285916020764) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 8412724209487914467392) (lf 35737416622125) (lf 35737416622125)) (node (lf 1080987069898670284) (lf 7305577262904345001996) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3252619) (lf 7231844337501482516506) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603027) (lf 9371981903129110954012) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844155546) (lf 8412724220483030745172) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 105785658228184424664121374) (lf 792710507210866700) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195211) (lf 882806692772347936) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1138823) (lf 126453166161974) (lf 7674755353052736733222) (lf 1138823)) (node (lf 1335331) (lf 1144019866924613686) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 5903624711100845686792) (lf 125908377182403) (lf 125908377182403)) (node (lf 13282196226605860044900) (lf 7453250299084138692628) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 95117487743109) (lf 1117004865827602443) (lf 122058139566174) (lf 95117487743109)) (node (lf 12550758563) (lf 9150539925943575281722) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 7305676339897124077576) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 7453232285785140805654) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 8264979100320919928860) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 1008918473160097864) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 8781325796003048243212) (lf 1744981) (lf 1744981)) (node (lf 3211535) (lf 7305676349792728727578) (lf 3211535) (lf 3211535))) (node (node (lf 17594132414476) (lf 837764093523214380) (lf 17594132414476) (lf 17594132414476)) (node (lf 69823350956063) (lf 9371981937213971415130) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510329936) (lf 882782499758440460) (lf 6510329936) (lf 6510329936)) (node (lf 3244399) (lf 8191246169420499304480) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1409392645) (lf 981886979388424203) (lf 7231979454286396899370) (lf 1409392645)) (node (lf 6778363941) (lf 1008922871206674486) (lf 6778363941) (lf 6778363941)) (node (lf 6912811079) (lf 7010438362724686807048) (lf 6912811079) (lf 6912811079)) (node (lf 69826572574799) (lf 7453340371076686266388) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 385055) (lf 1035951068658057312) (lf 8191291221909447508030) (lf 385055)) (node (lf 103915460059277) (lf 8855473085556978401338) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989319) (lf 7674701293364533772296) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 936849887629803542) (lf 7986798647) (lf 7986798647))) (node (node (lf 85771907383428) (lf 1026906483658915868) (lf 85771907383428) (lf 85771907383428)) (node (lf 12550824083) (lf 1080983764853276744) (lf 12550824083) (lf 12550824083)) (node (lf 64876689539094) (lf 828750301761896460) (lf 64876689539094) (lf 64876689539094)) (node (lf 3195173) (lf 882790196339834906) (lf 3195173) (lf 3195173))) (node (node (lf 846763051944411276) (lf 1026915279751938092) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9371810785588751483038) (lf 9372026979807314968678) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15369789603) (lf 6272568606372032331796) (lf 15369789603) (lf 15369789603)) (node (lf 85770967253020) (lf 747687705076613156) (lf 85770967253020) (lf 85770967253020)))) (node (node (node (lf 73735) (lf 981890277923356683) (lf 855780693203468336) (lf 73735)) (node (lf 15503515811) (lf 1144037459110920246) (lf 15503515811) (lf 15503515811)) (node (lf 57729259986953) (lf 7674539163777948139528) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718383) (lf 936830093333495828) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695903) (lf 1117019160754192486) (lf 8191291226307494019142) (lf 1695903)) (node (lf 4228243499) (lf 8855355995265201438784) (lf 4228243499) (lf 4228243499)) (node (lf 62127843434569) (lf 909801898499457032) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438225983) (lf 891795196571336726) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214780937) (lf 8265123215508996046876) (lf 2214780937) (lf 2214780937)) (node (lf 34088820293658) (lf 1144046255204073544) (lf 34088820293658) (lf 34088820293658)) (node (lf 122610245066955) (lf 828753600296828940) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326257) (lf 828753601639006240) (lf 3326257) (lf 3326257))) (node (node (lf 14966595743) (lf 9150566939844758159404) (lf 14966595743) (lf 14966595743)) (node (lf 106115557105825) (lf 1103475377529241626) (lf 106115557105825) (lf 106115557105825)) (node (lf 134155788124324) (lf 7231817312605183361044) (lf 134155788124324) (lf 134155788124324)) (node (lf 1144000076588236828) (lf 7453340379872779288612) (lf 1144000076588236828) (lf 1144000076588236828))))) (node (node (node (node (lf 548869) (lf 9328721974) (lf 101166210678822) (lf 548869)) (node (lf 123705863954589) (lf 1035930175722176566) (lf 123705863954589) (lf 123705863954589)) (node (lf 1613893) (lf 5682227753418909384712) (lf 1613893) (lf 1613893)) (node (lf 1108016365720617126) (lf 7010501419716539875348) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1269899) (lf 119856096297032) (lf 107764488405060) (lf 1269899)) (node (lf 32438747504683) (lf 954865381221662778) (lf 32438747504683) (lf 32438747504683)) (node (lf 8043708269824413548682) (lf 6272640657369000624136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 8191075027137100775446) (lf 974899) (lf 974899))) (node (node (lf 14026940553) (lf 85766739247132) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 9371954901322555981888) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080987069898670224) (lf 666609717644263436) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3178761) (lf 720660609754202138) (lf 3178761) (lf 3178761))) (node (node (lf 120409073868947) (lf 837764092583657516) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 9371954912317672259668) (lf 12685107373) (lf 12685107373)) (node (lf 140202833862863) (lf 891813890684928012) (lf 140202833862863) (lf 140202833862863)) (node (lf 3342667) (lf 999900283084193824) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1204363) (lf 136347495350283) (lf 936839988938145830) (lf 1204363)) (node (lf 11208532131) (lf 123151745351734) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 7305577260705321746440) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040878283) (lf 7453277320681902964756) (lf 16040878283) (lf 16040878283))) (node (node (lf 112711552868493) (lf 1035944471588290644) (lf 7453367415764194721854) (lf 112711552868493)) (node (lf 26941055131661) (lf 8486484160886587736122) (lf 26941055131661) (lf 26941055131661)) (node (lf 936861435992506508) (lf 7453277314084833198088) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2040053) (lf 7453250300183650320406) (lf 2040053) (lf 2040053))) (node (node (lf 12013756563) (lf 7822284264148849655836) (lf 12013756563) (lf 12013756563)) (node (lf 16174817457) (lf 1117004865827602504) (lf 16174817457) (lf 16174817457)) (node (lf 46734747664404) (lf 6272586616372495335436) (lf 46734747664404) (lf 46734747664404)) (node (lf 3326223) (lf 765696606027989018) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397517) (lf 9371783753541599313964) (lf 88521223397517) (lf 88521223397517)) (node (lf 96114251527134608588390430) (lf 9371972933313251541088) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101321425) (lf 891789699013197836) (lf 15101321425) (lf 15101321425)) (node (lf 3252619) (lf 8191264183819008819232) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 1035930178205564986) (lf 7453367404769078444074) (lf 4630814725)) (node (lf 125905692565667) (lf 1117009263874179126) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 7674521149379438624776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194343) (lf 7674728321559367811092) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187979) (lf 1117015860944044043) (lf 7674737355146901635140) (lf 1187979)) (node (lf 103915460010125) (lf 9372062984415078187066) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 7305793433487435923464) (lf 14027448519) (lf 14027448519)) (node (lf 17114783975) (lf 7305766419586253045782) (lf 17114783975) (lf 17114783975))) (node (node (lf 954848892909928580) (lf 1144000075715379228) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 409620) (lf 1035951066443415624) (lf 409620) (lf 409620)) (node (lf 16644833492) (lf 7453205258689818394636) (lf 16644833492) (lf 16644833492)) (node (lf 3227943) (lf 8191264180520473935898) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 1144008871808401452) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 1103464381204840456) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859779) (lf 7453160227091591118868) (lf 1859779) (lf 1859779)) (node (lf 954848892238331932) (lf 7453250307880231714852) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1122439) (lf 1035933476472012864) (lf 7453376415266868084784) (lf 1122439)) (node (lf 12416508069) (lf 1144039658134208566) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874249) (lf 6493974564656153624584) (lf 57729796874249) (lf 57729796874249)) (node (lf 1974385) (lf 5903651740395191353366) (lf 1974385) (lf 1974385))) (node (node (lf 1140957193) (lf 1117024658312331376) (lf 8781650087062056714310) (lf 1140957193)) (node (lf 7449600047) (lf 8265096213702441074752) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 999873891047030792) (lf 62128917192777) (lf 62128917192777)) (node (lf 140204310388959) (lf 909809595080851478) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1269787) (lf 9371927859933582409756) (lf 1269787) (lf 1269787)) (node (lf 105016045559987) (lf 9150593979034708475980) (lf 105016045559987) (lf 105016045559987)) (node (lf 122060489244874) (lf 747674510937079820) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277119) (lf 8191102054232423186464) (lf 3277119) (lf 3277119))) (node (node (lf 12819095703) (lf 8855446056262632734764) (lf 12819095703) (lf 12819095703)) (node (lf 869299194305052832) (lf 1103489671851704356) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 57731273252903) (lf 8191048004439824875540) (lf 57731273252903) (lf 57731273252903)) (node (lf 94562832187399) (lf 8191237164420267802660) (lf 94562832187399) (lf 94562832187399))))) (node (node (node (node (lf 286739) (lf 119852807667723) (lf 8191210143922015158310) (lf 286739)) (node (lf 123708011454621) (lf 918839882200645686) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530505183301) (lf 6272523563778688778248) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498697) (lf 738671709728833556) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 24740957921293) (lf 125353654517832) (lf 108864000032838) (lf 24740957921293)) (node (lf 10994520702001000833034) (lf 1035930175722291258) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 42336231399437) (lf 7453232278088559411208) (lf 42336231399437) (lf 42336231399437)) (node (lf 64877763379250) (lf 7305649325995941199894) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 7674638256168252833928) (lf 1035913683047727132) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751783085) (lf 9371972915721065496640) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 6124994649384040972300) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 7453223280784909303834) (lf 3326217) (lf 3326217))) (node (node (lf 8043618171440365453450) (lf 954857684640120876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12684992669) (lf 9150621005030519259220) (lf 12684992669) (lf 12684992669)) (node (lf 1144037465621479630) (lf 101164465848332) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3260753) (lf 855771897110446112) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597587) (lf 139647305891894) (lf 828759099868315690) (lf 1597587)) (node (lf 11476983971) (lf 136347495497782) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276495052932) (lf 666607518621007880) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15973761226) (lf 855785094202769428) (lf 15973761226) (lf 15973761226))) (node (node (lf 6346382602072256233604) (lf 1008926169741606923) (lf 7453376422963449479230) (lf 6346382602072256233604)) (node (lf 26391299309604) (lf 8412724206189379584058) (lf 26391299309604) (lf 26391299309604)) (node (lf 1695823) (lf 909828288926007304) (lf 1695823) (lf 1695823)) (node (lf 8523817079) (lf 7453277321781414592534) (lf 8523817079) (lf 8523817079))) (node (node (lf 1946329107) (lf 8486367050803601473564) (lf 1946329107) (lf 1946329107)) (node (lf 1466419) (lf 1026937269984591944) (lf 1466419) (lf 1466419)) (node (lf 14295802005) (lf 7231817308207136849932) (lf 14295802005) (lf 14295802005)) (node (lf 3277083) (lf 8191147086930162090010) (lf 3277083) (lf 3277083))) (node (node (lf 103914386186381) (lf 8043645201829859950636) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200686117051) (lf 9372063005305799114848) (lf 140200686117051) (lf 140200686117051)) (node (lf 123709957996704) (lf 909804097522712588) (lf 123709957996704) (lf 123709957996704)) (node (lf 136348770959367) (lf 936836690403262496) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 13221568645) (lf 1116994971498381370) (lf 909820590197129258) (lf 13221568645)) (node (lf 125905692565637) (lf 1035947767908483126) (lf 125905692565637) (lf 125905692565637)) (node (lf 126457193447558) (lf 5903651732698609958920) (lf 126457193447558) (lf 126457193447558)) (node (lf 140203907735783) (lf 8191246162823429537812) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695889) (lf 1035953265466703883) (lf 909834883848290372) (lf 1695889)) (node (lf 846771849111306380) (lf 1008911876090298432) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972619) (lf 882780300735184904) (lf 14966972619) (lf 14966972619)) (node (lf 8121139304) (lf 7305793441184017317910) (lf 8121139304) (lf 8121139304))) (node (node (lf 253975) (lf 9150503880653881835548) (lf 253975) (lf 253975)) (node (lf 531458844581576726) (lf 1035953265466703944) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 2031840) (lf 828752500785184780) (lf 2031840) (lf 2031840)) (node (lf 3195179) (lf 936833391868379162) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 9150503889449974857772) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421881) (lf 1103463281961631756) (lf 106115691421881) (lf 106115691421881)) (node (lf 57181383442500) (lf 8781325800401094754324) (lf 57181383442500) (lf 57181383442500)) (node (lf 1008892087766876188) (lf 7305703376888051138596) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 1122313) (lf 1080969471201902603) (lf 8191264192615101841456) (lf 1122313)) (node (lf 12416508041) (lf 1117024657037197366) (lf 12416508041) (lf 12416508041)) (node (lf 50032947060803) (lf 7305631303900850290696) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129454063665) (lf 7453178242589612261398) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731785) (lf 1144050653250650123) (lf 999910174930747466) (lf 2214731785)) (node (lf 16040468655) (lf 9150539929242110165056) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298454544) (lf 5903624713299868942348) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140204243271902) (lf 999881587628425238) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 85231410240267290920763402) (lf 9150593952646429409308) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 103916399648923) (lf 9150666036628746534988) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 7453250294686092181516) (lf 1826911) (lf 1826911)) (node (lf 3195205) (lf 8191120068630932701216) (lf 3195205) (lf 3195205))) (node (node (lf 1318945) (lf 9150611975841031946284) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 1103492971191943216) (lf 4765294659) (lf 4765294659)) (node (lf 4353927054535982596134) (lf 6272613642368306118676) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 981879282806915083) (lf 891802893152731172) (lf 981879282806915083) (lf 981879282806915083))))) (node (node (node (node (lf 1138821) (lf 123154631229494) (lf 882796793409601574) (lf 1138821)) (node (lf 1008911880453079196) (lf 1026926274868150326) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 97926681079912863791333380) (lf 7453115184498247565320) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642341) (lf 7305658332095684329492) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 80999653353768227677749252) (lf 136348770959432) (lf 111063023288394) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 8855355991966666555450) (lf 102815948431523) (lf 102815948431523)) (node (lf 43985633099788) (lf 8781397851398063046664) (lf 43985633099788) (lf 43985633099788)) (node (lf 2007219) (lf 8781388851895389683734) (lf 2007219) (lf 2007219))) (node (node (lf 5570256915) (lf 7084387479601361141788) (lf 5570256915) (lf 5570256915)) (node (lf 132504104607919) (lf 9150666030031676768320) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916691) (lf 7305586270103599759372) (lf 14295916691) (lf 14295916691)) (node (lf 3260685) (lf 7453232287984164061210) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 1080958476085542956) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244527) (lf 8855446081551400173658) (lf 35738356244527) (lf 35738356244527)) (node (lf 1144037465621381278) (lf 855760901994168332) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3318163) (lf 8191237162221244547104) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 102259413696523) (lf 891813892698193962) (lf 872488965)) (node (lf 15235113123) (lf 1080976068271767606) (lf 15235113123) (lf 15235113123)) (node (lf 43435608825923) (lf 6124994647185017716744) (lf 43435608825923) (lf 43435608825923)) (node (lf 130857051963562) (lf 936849887495585812) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 7527046286980775231620) (lf 1117012563415990362) (lf 8781541996272953114686) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 8486529196882861523002) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 1071957875511640072) (lf 7449747535) (lf 7449747535)) (node (lf 8523800679) (lf 855785094336987158) (lf 8523800679) (lf 8523800679))) (node (node (lf 5704491029) (lf 918820090991411228) (lf 5704491029) (lf 5704491029)) (node (lf 417811) (lf 1144030862041055304) (lf 417811) (lf 417811)) (node (lf 6375923735) (lf 8191048000041778364428) (lf 6375923735) (lf 6375923735)) (node (lf 3211553) (lf 101165405372442) (lf 3211553) (lf 3211553))) (node (node (lf 103914386137229) (lf 918828887084433452) (lf 103914386137229) (lf 103914386137229)) (node (lf 140200551866527) (lf 9150666049822886068324) (lf 140200551866527) (lf 140200551866527)) (node (lf 6778806307) (lf 1071933684510949388) (lf 6778806307) (lf 6778806307)) (node (lf 85771235541020) (lf 828753601907441700) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 11074183301) (lf 105557948629003) (lf 909828291610361904) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 1026943867054456886) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 7010456377123196321800) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718439) (lf 8191264177221939052564) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302663) (lf 1080990361923141643) (lf 7674755370644922777670) (lf 1302663)) (node (lf 3288719399) (lf 1116998268757803072) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 891787499989942280) (lf 16040845519) (lf 16040845519)) (node (lf 136905708437688) (lf 882787997316579350) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10134634630) (lf 8486457122796149047324) (lf 10134634630) (lf 10134634630)) (node (lf 1531963) (lf 1080990361923141704) (lf 1531963) (lf 1531963)) (node (lf 51683154083866) (lf 7674584201973245181964) (lf 51683154083866) (lf 51683154083866)) (node (lf 3178801) (lf 7453223284083444187168) (lf 3178801) (lf 3178801))) (node (node (lf 6375858207) (lf 8855392013067104190508) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 1103492969312894996) (lf 106115691389089) (lf 106115691389089)) (node (lf 125909316706469) (lf 6272586620770541846548) (lf 125909316706469) (lf 125909316706469)) (node (lf 1116978478555529244) (lf 909828290805055524) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 9731907717) (lf 1144019867529101376) (lf 909831590682116158) (lf 9731907717)) (node (lf 12416589961) (lf 7527136375461634375738) (lf 12416589961) (lf 12416589961)) (node (lf 12175256455500754599946) (lf 720650714149552136) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129386946608) (lf 6272613643467817746454) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 5436088337) (lf 7527046286976412385308) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 8486484164185122619456) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353741) (lf 6493920523659648335884) (lf 132506252353741) (lf 132506252353741)) (node (lf 1148553160883421374) (lf 6272613645666841002010) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 87421711769747) (lf 9150611967044938924060) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911211163) (lf 8486484175180238897236) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338079) (lf 7010555458514021908492) (lf 6510338079) (lf 6510338079)) (node (lf 3211591) (lf 8191147090228696973344) (lf 3211591) (lf 3211591))) (node (node (lf 4362346525) (lf 9372062976718496792620) (lf 4362346525) (lf 4362346525)) (node (lf 13624713411) (lf 1103490773510832196) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941383) (lf 7231844334202947633172) (lf 135805726941383) (lf 135805726941383)) (node (lf 1116987274916986924) (lf 828759099599880230) (lf 1116987274916986924) (lf 1116987274916986924)))))) (node (node (node (node (node (lf 90117) (lf 105557411676171) (lf 909828290939273254) (lf 90117)) (node (lf 6510092321) (lf 981886979388424246) (lf 6510092321) (lf 6510092321)) (node (lf 15235342531) (lf 134705073422430) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846502) (lf 6272631656766815633428) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 352267) (lf 116557292929096) (lf 909834889216999492) (lf 352267)) (node (lf 101166882259080) (lf 8486367067296275890234) (lf 101166882259080) (lf 101166882259080)) (node (lf 14698520779) (lf 7453223270889304653832) (lf 14698520779) (lf 14698520779)) (node (lf 132507124760752) (lf 7305631311597431685142) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14026940557) (lf 9150359765465805717532) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446957) (lf 8486511185782886891584) (lf 62126769446957) (lf 62126769446957)) (node (lf 1008921229322190992) (lf 7453151215494289850380) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293443) (lf 7305631313796454940698) (lf 3293443) (lf 3293443))) (node (node (lf 120409073885339) (lf 9150666010240467468316) (lf 120409073885339) (lf 120409073885339)) (node (lf 846779546229620890) (lf 8486511196778003169364) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025195727) (lf 8781442889593360089100) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244363) (lf 891813892027105312) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204359) (lf 131948911968267) (lf 8191264187117543702566) (lf 1204359)) (node (lf 2617548835) (lf 112155286896694) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 6493920521460625080328) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282160193960349040712) (lf 828759098391920660) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112709673787525) (lf 1117004867103031372) (lf 1071978769453793374) (lf 112709673787525)) (node (lf 6862972516324592599178) (lf 9371900854828492554298) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 7453250292487068925960) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 8191102048734865047574) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 9150422815860589019164) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607917) (lf 1026932871938015304) (lf 132504104607917) (lf 132504104607917)) (node (lf 46734814781461) (lf 5903651734897633214476) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244303) (lf 7453250302382673575962) (lf 3244303) (lf 3244303))) (node (node (lf 15944663597068) (lf 7527109346167288709164) (lf 15944663597068) (lf 15944663597068)) (node (lf 69823216705591) (lf 9150666044325327929434) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510329888) (lf 7453376395475658784780) (lf 6510329888) (lf 6510329888)) (node (lf 3285391) (lf 891800694129475616) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 981886982677020730) (lf 7305766430581369323562) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 1026937269984591926) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5302181955) (lf 7231799291609604079624) (lf 5302181955) (lf 5302181955)) (node (lf 13503521126143398363182) (lf 7674701299961603538964) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 647199) (lf 1035951066443415563) (lf 936853183077679166) (lf 647199)) (node (lf 103915728511141) (lf 9150620990736868098106) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731143) (lf 8191210127429340741640) (lf 7449731143) (lf 7449731143)) (node (lf 974903) (lf 999900282413105174) (lf 974903) (lf 974903))) (node (node (lf 954848892909928580) (lf 1035913683047874588) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102266595197074) (lf 1117012562409111624) (lf 102266595197074) (lf 102266595197074)) (node (lf 64877494845462) (lf 7010483400919983849484) (lf 64877494845462) (lf 64877494845462)) (node (lf 3227941) (lf 7453376403172240179226) (lf 3227941) (lf 3227941))) (node (node (lf 846764701413179532) (lf 1035922479140896812) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1144019871287591070) (lf 9372063008604333998182) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1892579) (lf 6493929535256949604372) (lf 1892579) (lf 1892579)) (node (lf 85771235688476) (lf 828755800930730020) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 188423) (lf 1008911876090232843) (lf 7305793455477668479024) (lf 188423)) (node (lf 15503581351) (lf 1035953265466703926) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874309) (lf 8191047997842755108872) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773452495) (lf 8781587009179482718228) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695919) (lf 1144040757645852683) (lf 936857581124190278) (lf 1695919)) (node (lf 7449468971) (lf 9150503900445091135552) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 8781559980984648679432) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826908110942) (lf 8781541974282720559126) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 2214764553) (lf 8412697168098940895260) (lf 2214764553) (lf 2214764553)) (node (lf 34088820228122) (lf 1144050653250650184) (lf 34088820228122) (lf 34088820228122)) (node (lf 122610245066907) (lf 7305658327697637818380) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162431) (lf 7305658338692754096160) (lf 3162431) (lf 3162431))) (node (node (lf 10671579287) (lf 9371927868729675431980) (lf 10671579287) (lf 10671579287)) (node (lf 106115288670369) (lf 1103492969715548186) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 7305604288900155785236) (lf 1892455) (lf 1892455)) (node (lf 94567328563244) (lf 855774096133701668) (lf 94567328563244) (lf 94567328563244))))) (node (node (node (node (lf 548871) (lf 112159514787894) (lf 1071957877524906022) (lf 548871)) (node (lf 123708011454623) (lf 1080966172666970166) (lf 123708011454623) (lf 123708011454623)) (node (lf 42336097181763) (lf 5903588682303826657288) (lf 42336097181763) (lf 42336097181763)) (node (lf 9076870067985174806694) (lf 7305649324896429572116) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1400971) (lf 123154362794056) (lf 1071964475802632260) (lf 1400971)) (node (lf 32438613270563) (lf 981886979388538938) (lf 32438613270563) (lf 32438613270563)) (node (lf 1679437) (lf 828753600028393480) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 720658410730946582) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 954848888547098652) (lf 11879587985) (lf 11879587985)) (node (lf 91882494649641645491191824) (lf 8486529200181396406336) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1080987069898653840) (lf 8781316788803793485836) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3211529) (lf 6272631660065350516762) (lf 3211529) (lf 3211529))) (node (node (lf 6862900449933387776138) (lf 864785690750533676) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107357) (lf 8486529211176512684116) (lf 12685107357) (lf 12685107357)) (node (lf 140202833862815) (lf 909828289194442764) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178833) (lf 101165808025632) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335435) (lf 136348770959414) (lf 8781587019075087368230) (lf 1335435)) (node (lf 11476967587) (lf 125351037042742) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276964839618) (lf 7453151213295266594824) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040878251) (lf 7674638249566820237332) (lf 16040878251) (lf 16040878251))) (node (node (lf 112710479093893) (lf 1035944469373550603) (lf 7674728344649111994430) (lf 112710479093893)) (node (lf 24741897609229) (lf 8855419042361449857082) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362968260748) (lf 855785093397463048) (lf 114362968260748) (lf 114362968260748)) (node (lf 2007269) (lf 8191120063133374562326) (lf 2007269) (lf 2007269))) (node (node (lf 14161240211) (lf 8043645193033766928412) (lf 14161240211) (lf 14161240211)) (node (lf 16174686353) (lf 1144026463994478664) (lf 16174686353) (lf 16174686353)) (node (lf 5704810516) (lf 6493947545257412608012) (lf 5704810516) (lf 5704810516)) (node (lf 3162395) (lf 8781415875692177211418) (lf 3162395) (lf 3162395))) (node (node (lf 103914654638235) (lf 864785691287486508) (lf 103914654638235) (lf 103914654638235)) (node (lf 96114251522628260181950494) (lf 9371981940512506298464) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101321377) (lf 8781541968785162420236) (lf 15101321377) (lf 15101321377)) (node (lf 3187075) (lf 909815092638990368) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 1080966172666970123) (lf 7453376411968333201450) (lf 9463472261)) (node (lf 11611185285) (lf 1144030862041055286) (lf 11611185285) (lf 11611185285)) (node (lf 127007486173379) (lf 8191029983444245594120) (lf 127007486173379) (lf 127007486173379)) (node (lf 17114734831) (lf 882786897804951572) (lf 17114734831) (lf 17114734831))) (node (node (lf 1187975) (lf 1144037459110920199) (lf 8191246189211708604484) (lf 1187975)) (node (lf 846773498580123812) (lf 918839882200711232) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966989007) (lf 7453367386077380771848) (lf 14966989007) (lf 14966989007)) (node (lf 139654621749478) (lf 7453340372176197894166) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 116558702747780) (lf 8265060165114212745244) (lf 116558702747780) (lf 116558702747780)) (node (lf 294932) (lf 1080987063388209224) (lf 294932) (lf 294932)) (node (lf 1835220) (lf 7674566187574735667212) (lf 1835220) (lf 1835220)) (node (lf 3309863) (lf 909811794104107034) (lf 3309863) (lf 3309863))) (node (node (lf 4228128799) (lf 7822338316140471222316) (lf 4228128799) (lf 4228128799)) (node (lf 4362584112) (lf 134702523547656) (lf 4362584112) (lf 4362584112)) (node (lf 1859747) (lf 7674521155976508391444) (lf 1859747) (lf 1859747)) (node (lf 981870486713761803) (lf 765702103586127908) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 1237127) (lf 1035933474257109003) (lf 7674737344151785357360) (lf 1237127)) (node (lf 11208532105) (lf 1080990361923141686) (lf 11208532105) (lf 11208532105)) (node (lf 468418346611163204) (lf 828750301493461000) (lf 468418346611163204) (lf 468418346611163204)) (node (lf 62129856913489) (lf 828747003898052630) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214731789) (lf 1144046255204073483) (lf 1071965570348154950) (lf 2214731789)) (node (lf 11879702699) (lf 8412670166292385923136) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 1071931485487693832) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140204310388927) (lf 8781559988681230073878) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 50031738724379) (lf 8412724189696705167388) (lf 50031738724379) (lf 50031738724379)) (node (lf 105016045559979) (lf 9371954907919625748556) (lf 105016045559979) (lf 105016045559979)) (node (lf 122060489244826) (lf 8781397853597086302220) (lf 122060489244826) (lf 122060489244826)) (node (lf 3309887) (lf 747685506053357600) (lf 3309887) (lf 3309887))) (node (node (lf 14966579351) (lf 9150593961442522431532) (lf 14966579351) (lf 14966579351)) (node (lf 869299194036617376) (lf 134702523793446) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029808365607) (lf 693635713455046676) (lf 61029808365607) (lf 61029808365607)) (node (lf 94567060275244) (lf 882795693897973796) (lf 94567060275244) (lf 94567060275244))))) (node (node (node (node (lf 548899) (lf 119856096297014) (lf 855775195645329446) (lf 548899)) (node (lf 123708011454609) (lf 954868679756480566) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042054213) (lf 6493884492663606050824) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642343) (lf 8781388850795878055956) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42334217707533) (lf 126452897726536) (lf 1071965575314260038) (lf 42334217707533)) (node (lf 10994520702000933650442) (lf 1080966172667084858) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388872717) (lf 7674593206973476683784) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 7453223278585886048278) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 1080949679992520732) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 8855473088855513284672) (lf 132503030849709) (lf 132503030849709)) (node (lf 745555) (lf 6493929530858903093260) (lf 745555) (lf 745555)) (node (lf 3178765) (lf 738675008263716890) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539877081226) (lf 981879282806997036) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864795044787617948) (lf 9371981933915436531796) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1008928926708908190) (lf 7231979437793722482700) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342673) (lf 7305793446681575456800) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597603) (lf 864793387331960843) (lf 7305703380186586021930) (lf 1597603)) (node (lf 12013854883) (lf 139646433034294) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 5682272789415183171592) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15973761194) (lf 882806691967041556) (lf 15973761194) (lf 15973761194))) (node (node (lf 7526974222789667537028) (lf 1008926172627337306) (lf 7674737351848366751806) (lf 7526974222789667537028)) (node (lf 26391299309580) (lf 8486511182484352008250) (lf 26391299309580) (lf 26391299309580)) (node (lf 5436465227) (lf 936849886690279432) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 7674638250666331865110) (lf 8121147495) (lf 8121147495))) (node (node (lf 237589) (lf 8855301932278463594524) (lf 237589) (lf 237589)) (node (lf 450611) (lf 1035944469373550664) (lf 450611) (lf 450611)) (node (lf 1098995421161226388) (lf 7305604284502109274124) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293467) (lf 909828290133966874) (lf 3293467) (lf 3293467))) (node (node (lf 88521223348365) (lf 8265006130714777223212) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200686117039) (lf 8855473108646722584676) (lf 140200686117039) (lf 140200686117039)) (node (lf 1859683) (lf 936825695286984716) (lf 1859683) (lf 1859683)) (node (lf 774704900767711243) (lf 8781587015776552484896) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 10000375941) (lf 1144016568389681163) (lf 8781559999676346351658) (lf 10000375941)) (node (lf 1026915284114751620) (lf 1080983764853276726) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 126457663250566) (lf 6125012661583527231496) (lf 126457663250566) (lf 126457663250566)) (node (lf 132507192058031) (lf 891794097059708948) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302667) (lf 1035953267949748324) (lf 8191291225207982391364) (lf 1302667)) (node (lf 846773498580074636) (lf 1026926274868215872) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714443) (lf 7453376393276635529224) (lf 16040714443) (lf 16040714443)) (node (lf 991350) (lf 7453367393773962166294) (lf 991350) (lf 991350))) (node (node (lf 450583) (lf 8043735265026314502172) (lf 450583) (lf 450583)) (node (lf 531454995955236886) (lf 1080989262411497544) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1794139) (lf 7010501415318493364236) (lf 1794139) (lf 1794139)) (node (lf 3244331) (lf 8781587012478017601562) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 9371864818334892130348) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421873) (lf 1103466580496564236) (lf 106115691421873) (lf 106115691421873)) (node (lf 57181383442468) (lf 5903651739295679725588) (lf 57181383442468) (lf 57181383442468)) (node (lf 1026906483658555403) (lf 7453277329477995986980) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 1140924421) (lf 1116998269764829248) (lf 936845486496284720) (lf 1140924421)) (node (lf 12416589989) (lf 1144046255204073526) (lf 12416589989) (lf 12416589989)) (node (lf 99739700883462732043010058) (lf 7453205256490795139080) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129789796432) (lf 7674539171474529533974) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 3288473609) (lf 1144050654123114616) (lf 999913473465630800) (lf 3288473609)) (node (lf 11745452199) (lf 9371900858127027437632) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 6051198665889813790732) (lf 123709085573325) (lf 123709085573325)) (node (lf 140204243271870) (lf 1071939182069088278) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 85232590831888008332066826) (lf 9371954881531346681884) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916399583387) (lf 9372026965513663807564) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510338139) (lf 8191120057635816423436) (lf 6510338139) (lf 6510338139)) (node (lf 3227973) (lf 7305703374689027883040) (lf 3227973) (lf 3227973))) (node (node (lf 2214846493) (lf 8855473077860397006892) (lf 2214846493) (lf 2214846493)) (node (lf 5033730115) (lf 134703731900490) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 6493974571253223391252) (lf 131407143526599) (lf 131407143526599)) (node (lf 981879286095626284) (lf 936838889426518052) (lf 981879286095626284) (lf 981879286095626284))))) (node (node (node (node (lf 1204357) (lf 125353654517814) (lf 7674737338654227218470) (lf 1204357)) (node (lf 8265006124671624773776) (lf 1035933474257109046) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 97926681115943860034904068) (lf 8190984947447971807240) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454227529) (lf 7453232284685629177876) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81000833945388945089052676) (lf 139647037456456) (lf 999913478834339920) (lf 81000833945388945089052676)) (node (lf 11611234467) (lf 9150503897146556252218) (lf 11611234467) (lf 11611234467)) (node (lf 42336164282380) (lf 6494019600652427411464) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023651) (lf 6494001593950499291158) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 837755297430192156) (lf 10134659219) (lf 10134659219)) (node (lf 12953460909) (lf 9372062987713613070400) (lf 12953460909) (lf 12953460909)) (node (lf 14698569923) (lf 7453160222693544607756) (lf 14698569923) (lf 14698569923)) (node (lf 3293453) (lf 6494019610548032061466) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 1116987273641377836) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956091) (lf 9150593986731289870426) (lf 69823350956091) (lf 69823350956091)) (node (lf 1144036915530023070) (lf 7305793435686459179020) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3309929) (lf 882793494874718240) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409359877) (lf 102263910105146) (lf 909828291207708714) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 1117004865827602486) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56629748359235) (lf 6272568599774962565128) (lf 56629748359235) (lf 56629748359235)) (node (lf 1957999) (lf 999900282278887444) (lf 1957999) (lf 1957999))) (node (node (lf 253969) (lf 1117012562409111563) (lf 7674755366246876266558) (lf 253969)) (node (lf 103915728511147) (lf 8855464078357723643962) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302214727) (lf 7231979435594699227144) (lf 5302214727) (lf 5302214727)) (node (lf 1040503) (lf 882806692101259286) (lf 1040503) (lf 1040503))) (node (node (lf 5704425477) (lf 954848888547246108) (lf 5704425477) (lf 5704425477)) (node (lf 3959873587) (lf 1008926169741606984) (lf 3959873587) (lf 3959873587)) (node (lf 7986536471) (lf 693631315408535564) (lf 7986536471) (lf 7986536471)) (node (lf 3244321) (lf 7453340374375221149722) (lf 3244321) (lf 3244321))) (node (node (lf 720662262378037388) (lf 954857684640268332) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 864796144299262110) (lf 9372026978707803340900) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504023779) (lf 5682272796012252938260) (lf 15504023779) (lf 15504023779)) (node (lf 837755296490422283) (lf 7305658340891777351716) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 13221666949) (lf 105562444988480) (lf 936849889374634032) (lf 13221666949)) (node (lf 10847144912193109417990) (lf 1035951066443415606) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 40136939708425) (lf 7231817306008113594376) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 909808495569223700) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433735) (lf 1080990363735162982) (lf 8191264204709729747014) (lf 1433735)) (node (lf 4228259887) (lf 1144019866924679232) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 8781541966586139164680) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 7453376400973216923670) (lf 2007229) (lf 2007229))) (node (node (lf 10604437638) (lf 8855392004271011168284) (lf 10604437638) (lf 10604437638)) (node (lf 34638576115739) (lf 1117019159478976584) (lf 34638576115739) (lf 34638576115739)) (node (lf 51683154018330) (lf 738667311682322444) (lf 51683154018330) (lf 51683154018330)) (node (lf 3211569) (lf 7674584212968361459744) (lf 3211569) (lf 3211569))) (node (node (lf 10805829787) (lf 9371900847131911159852) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 134702523662358) (lf 106115691323553) (lf 106115691323553)) (node (lf 134155788370116) (lf 6493947549655459119124) (lf 134155788370116) (lf 134155788370116)) (node (lf 1116978477548142603) (lf 936849888569327652) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 79174032212100) (lf 1144019866924613643) (lf 936853188446388286) (lf 79174032212100)) (node (lf 101166882275492) (lf 7822284280641524072506) (lf 101166882275492) (lf 101166882275492)) (node (lf 120410416455883) (lf 6272631650169745866760) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507191877809) (lf 6493974572352735019030) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436219409) (lf 7822194192156302082076) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 8855419045659984740416) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556881) (lf 828743704692031500) (lf 123709085556881) (lf 123709085556881)) (node (lf 3187075) (lf 6493974574551758274586) (lf 3187075) (lf 3187075))) (node (node (lf 102815008792731) (lf 9371972895929856196636) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816351084699) (lf 8855419056655101018196) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701855) (lf 7305703363693911605260) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227975) (lf 792721502327144480) (lf 3227975) (lf 3227975))) (node (node (lf 6509830173) (lf 864793387331960886) (lf 6509830173) (lf 6509830173)) (node (lf 14161584323) (lf 134703328591940) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 7305631310497920057364) (lf 135805726941351) (lf 135805726941351)) (node (lf 1144008871808172043) (lf 7453277330577507614758) (lf 1144008871808172043) (lf 1144008871808172043)))))) (node (node (node (node (node (lf 155653) (lf 105562444922934) (lf 936849888703545382) (lf 155653)) (node (lf 87046201075363972919820304) (lf 1008908577555300406) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161633475) (lf 5460866824533992112136) (lf 14161633475) (lf 14161633475)) (node (lf 1071983720075411622) (lf 6493992585651732906004) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 614411) (lf 116557561364552) (lf 936856486981271620) (lf 614411)) (node (lf 1400875) (lf 9150449853951027707962) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 8191093033839028895752) (lf 14698537163) (lf 14698537163)) (node (lf 16174940336) (lf 7453205264187376533526) (lf 16174940336) (lf 16174940336))) (node (node (lf 10805715081) (lf 837755296490635292) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446929) (lf 8855446067257749012544) (lf 62126769446929) (lf 62126769446929)) (node (lf 1080978823360118928) (lf 7674512144379207122956) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3318163) (lf 7453205266386399789082) (lf 3318163) (lf 3318163))) (node (node (lf 120407194820755) (lf 9372026939125384740892) (lf 120407194820755) (lf 120407194820755)) (node (lf 855786745484361882) (lf 8855446078252865290324) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862875) (lf 855785093665898508) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260747) (lf 909828290536620064) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335431) (lf 131950724382774) (lf 909818391173873702) (lf 1335431)) (node (lf 2885984291) (lf 116553870278710) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 828743704423596040) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196226605860044872) (lf 7010555462912068419604) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 95118293082253) (lf 981901273039798283) (lf 130854232637544) (lf 95118293082253)) (node (lf 1417261) (lf 8265123232001670463546) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 8191120055436793167880) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 747680008495218710) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 9371783744745506291740) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 1035940071326974024) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704925252) (lf 6051225687487578062860) (lf 5704925252) (lf 5704925252)) (node (lf 3260687) (lf 7674611231267590848538) (lf 3260687) (lf 3260687))) (node (node (lf 17594132365324) (lf 8264979109117012951084) (lf 17594132365324) (lf 17594132365324)) (node (lf 96111964126363120197550110) (lf 9372063002007264231514) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332622835744) (lf 7674737324360576057356) (lf 53332622835744) (lf 53332622835744)) (node (lf 3309935) (lf 8781541979780278698016) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630618117) (lf 1026922976333217803) (lf 7453340383171314171946) (lf 4630618117)) (node (lf 11611185315) (lf 1035944469373550646) (lf 11611185315) (lf 11611185315)) (node (lf 56630151012419) (lf 7305586267904576503816) (lf 56630151012419) (lf 56630151012419)) (node (lf 110621361578709332299202606) (lf 7305793440084505690132) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 647215) (lf 1080987063388209163) (lf 999903577860980798) (lf 647215)) (node (lf 97318390243469) (lf 9371981919621785370682) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 855758702970912776) (lf 7449862223) (lf 7449862223)) (node (lf 17114800375) (lf 101165136936982) (lf 17114800375) (lf 17114800375))) (node (node (lf 116558702747794) (lf 1080949679992668188) (lf 116558702747794) (lf 116558702747794)) (node (lf 3355738132) (lf 1144034160575987784) (lf 3355738132) (lf 3355738132)) (node (lf 531476438579724310) (lf 7231844329804901122060) (lf 531476438579724310) (lf 531476438579724310)) (node (lf 3162407) (lf 891797395594592282) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 1080958476085690412) (lf 1302559) (lf 1302559)) (node (lf 1144019321196232862) (lf 9372063014101892137072) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15504007363) (lf 828744804740546580) (lf 15504007363) (lf 15504007363)) (node (lf 954848891969896476) (lf 7010528450110397169700) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 319495) (lf 1026926277217255488) (lf 7674728336952530599984) (lf 319495)) (node (lf 1035923583015338118) (lf 1080989262411497526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 693629116385280008) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773452463) (lf 999880488116797460) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7600842271574581133446) (lf 1144040758518464614) (lf 8781587036667273412678) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 9371864829330008408128) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 8191291192222633558024) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826908110910) (lf 7674755344256643710998) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 2147663892) (lf 8855419025868775440412) (lf 2147663892) (lf 2147663892)) (node (lf 32438948806682) (lf 9150539935839179931724) (lf 32438948806682) (lf 32438948806682)) (node (lf 122610245001371) (lf 7453232280287582666764) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211583) (lf 7453232291282698944544) (lf 3211583) (lf 3211583))) (node (node (lf 12819095707) (lf 8412724198492798189612) (lf 12819095707) (lf 12819095707)) (node (lf 869299194305118384) (lf 134700510019610) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61029942616135) (lf 7453178241490100633620) (lf 61029942616135) (lf 61029942616135)) (node (lf 837764092583575563) (lf 7305793448880598712356) (lf 837764092583575563) (lf 837764092583575563))))) (node (node (node (node (lf 286731) (lf 116553870131211) (lf 7305766428382346068006) (lf 286731)) (node (lf 106113677893777) (lf 1116994970222805046) (lf 106113677893777) (lf 106113677893777)) (node (lf 55530505150531) (lf 6051162634893771505672) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454243941) (lf 7453223277486374420500) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1663115) (lf 125353386082376) (lf 936857586492899398) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 1008908577555415098) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 7010510420318724866056) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 8781370837496880168982) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 981870486713974812) (lf 14027071633) (lf 14027071633)) (node (lf 11216124835161333678096) (lf 8855464081656258527296) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728595) (lf 5682272791614206427148) (lf 1728595) (lf 1728595)) (node (lf 3227913) (lf 6493992588950267789338) (lf 3227913) (lf 3227913))) (node (node (lf 8043492070650799079562) (lf 94562832269356) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559213) (lf 9150611997831264501844) (lf 12953559213) (lf 12953559213)) (node (lf 140202699612367) (lf 936849886958714892) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211601) (lf 7453340377673756033056) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597579) (lf 139647037456438) (lf 999890383721447462) (lf 1597579)) (node (lf 12013838499) (lf 126450682888246) (lf 12013838499) (lf 12013838499)) (node (lf 954875284410613892) (lf 7674512142180183867400) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040681643) (lf 792714905257377812) (lf 16040681643) (lf 16040681643))) (node (node (lf 112711552835717) (lf 1117009263874179083) (lf 8191237178713918963774) (lf 112711552835717)) (node (lf 26941055082509) (lf 9150566947541339553850) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713499443340) (lf 882806691161735176) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007253) (lf 828759098526138390) (lf 2007253) (lf 2007253))) (node (node (lf 7748434236364146507923) (lf 8265006121918684200988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 981901273039798344) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916741) (lf 828747003226963980) (lf 14295916741) (lf 14295916741)) (node (lf 3195163) (lf 7453277323980437848090) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 7527136367765052981292) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405487) (lf 9150666047623862812768) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025113761) (lf 7674755338759085572108) (lf 123710025113761) (lf 123710025113761)) (node (lf 3219847) (lf 8781559994178788212768) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 1116994971229945914) (lf 7674755355251759988778) (lf 10000343173)) (node (lf 15369347237) (lf 1008926169741606966) (lf 15369347237) (lf 15369347237)) (node (lf 113263053914246) (lf 675614717875765256) (lf 113263053914246) (lf 113263053914246)) (node (lf 16175194319) (lf 7453376399873705295892) (lf 16175194319) (lf 16175194319))) (node (node (lf 1302673) (lf 1144037459110920203) (lf 891820485338775620) (lf 1302673)) (node (lf 792728653582860428) (lf 954868679756546112) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 7674728314962298044424) (lf 16040730831) (lf 16040730831)) (node (lf 2039929) (lf 8191210135125922136086) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 8412634117704157593628) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 1117015860944044104) (lf 34638307581975) (lf 34638307581975)) (node (lf 16644833492) (lf 8191075021639542636556) (lf 16644833492) (lf 16644833492)) (node (lf 3326247) (lf 8781559990880253329434) (lf 3326247) (lf 3326247))) (node (node (lf 6375612447) (lf 8265060173910305767468) (lf 6375612447) (lf 6375612447)) (node (lf 4362584096) (lf 1103490769484300296) (lf 4362584096) (lf 4362584096)) (node (lf 1876069) (lf 8191029990041315360788) (lf 1876069) (lf 1876069)) (node (lf 981870490002604060) (lf 828759099465662500) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1368199) (lf 1035933476740448320) (lf 891809490222497840) (lf 1368199)) (node (lf 12416589991) (lf 1117019159478976566) (lf 12416589991) (lf 12416589991)) (node (lf 1663051) (lf 7010483398720960593928) (lf 1663051) (lf 1663051)) (node (lf 62129856913457) (lf 7010456384819777716246) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473613) (lf 1144050653250650119) (lf 8191291228506517274698) (lf 3288473613)) (node (lf 11879702695) (lf 8486457142587358347328) (lf 11879702695) (lf 11879702695)) (node (lf 101553901283135817486237712) (lf 5534689831825006821388) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140204310257855) (lf 8191291199919214952470) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 50031738740763) (lf 8486511165991677591580) (lf 50031738740763) (lf 50031738740763)) (node (lf 105016045559963) (lf 9150611993433217990732) (lf 105016045559963) (lf 105016045559963)) (node (lf 122060489179290) (lf 828755799320117260) (lf 122060489179290) (lf 122060489179290)) (node (lf 3350935) (lf 7305676353091263610912) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 9371954890327439704108) (lf 14966841503) (lf 14966841503)) (node (lf 869298094524989600) (lf 1103492970520854566) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 56631493189671) (lf 6051252713483388846100) (lf 56631493189671) (lf 56631493189671)) (node (lf 918828887084204043) (lf 7674737337554715590692) (lf 918828887084204043) (lf 918828887084204043))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154362794038) (lf 8781505954281794551846) (lf 77978150488493595035746308)) (node (lf 864779649745649808) (lf 981890277923356726) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55531042086981) (lf 7010393326728413020168) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243913) (lf 6494001592850987663380) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 42334217674757) (lf 126450682888203) (lf 936859785516154954) (lf 42334217674757)) (node (lf 102816082665643) (lf 1116994970222919738) (lf 102816082665643) (lf 102816082665643)) (node (lf 43985633099844) (lf 8191102041038283653128) (lf 43985633099844) (lf 43985633099844)) (node (lf 2007267) (lf 7674584207470803320854) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 1116978477548355612) (lf 1812111379) (lf 1812111379)) (node (lf 12953460911) (lf 9150620994035402981440) (lf 12953460911) (lf 12953460911)) (node (lf 14698586323) (lf 828744804203675660) (lf 14698586323) (lf 14698586323)) (node (lf 3195149) (lf 828753601236353050) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 1008900880973873196) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 8412724223781565628506) (lf 1564735) (lf 1564735)) (node (lf 1144037465621479582) (lf 7453340366678639755276) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162463) (lf 7453367399271520305184) (lf 3162463) (lf 3162463)))) (node (node (node (lf 7158066364012550996100) (lf 864793392365174842) (lf 7453277332776530870314) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 954875276826345526) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276964839556) (lf 5903633718300100444168) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15973564586) (lf 891813891221798932) (lf 15973564586) (lf 15973564586))) (node (node (lf 7527046280383705464964) (lf 1026940571136852058) (lf 8191246185913173721150) (lf 7527046280383705464964)) (node (lf 24741830492172) (lf 9150593969139103825978) (lf 24741830492172) (lf 24741830492172)) (node (lf 5436465223) (lf 999900281473581064) (lf 5436465223) (lf 5436465223)) (node (lf 991351) (lf 792716004769005590) (lf 991351) (lf 991351))) (node (node (lf 5704491029) (lf 9150449837458353291292) (lf 5704491029) (lf 5704491029)) (node (lf 483379) (lf 1080980466318344264) (lf 483379) (lf 483379)) (node (lf 6376022039) (lf 7453178237092054122508) (lf 6376022039) (lf 6376022039)) (node (lf 3326235) (lf 936849887898239002) (lf 3326235) (lf 3326235))) (node (node (lf 103914654638229) (lf 9150449846254446313516) (lf 103914654638229) (lf 103914654638229)) (node (lf 140200686117023) (lf 9150621013826612281444) (lf 140200686117023) (lf 140200686117023)) (node (lf 6913040483) (lf 8781587004781436207116) (lf 6913040483) (lf 6913040483)) (node (lf 774704907143184412) (lf 999887085186564128) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 11074117765) (lf 1144016569262653498) (lf 855785096081817648) (lf 11074117765)) (node (lf 1368103) (lf 1117012562409111606) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 6272586614173472079880) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203907735759) (lf 8781541973183208931348) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1433739) (lf 1117018059967332363) (lf 936856481612562500) (lf 1433739)) (node (lf 1433647) (lf 1035933474257174592) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 7674737322161552801800) (lf 14966972615) (lf 14966972615)) (node (lf 991336) (lf 7674728322658879438870) (lf 991336) (lf 991336))) (node (node (lf 86871553228934) (lf 8265096193911231774748) (lf 86871553228934) (lf 86871553228934)) (node (lf 16711688377) (lf 1117018059967332424) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 7305649320498383061004) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260715) (lf 8781650062872800903194) (lf 3260715) (lf 3260715))) (node (node (lf 4228112407) (lf 8043735273822407524396) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421857) (lf 1103475377126588436) (lf 106115691421857) (lf 106115691421857)) (node (lf 55531914428452) (lf 6051225691885624573972) (lf 55531914428452) (lf 55531914428452)) (node (lf 1026906486276390940) (lf 792723701350400036) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 4899020805) (lf 1116998268757737483) (lf 882809992917844030) (lf 4899020805)) (node (lf 11879620745) (lf 1144050653250650166) (lf 11879620745) (lf 11879620745)) (node (lf 12175202411205714526218) (lf 7674566185375712411656) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129789796400) (lf 8191048005539336503318) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 5435957257) (lf 7084324429206577840156) (lf 1071971067906293840) (lf 5435957257)) (node (lf 12819226795) (lf 8265123235300205346880) (lf 12819226795) (lf 12819226795)) (node (lf 132505178595533) (lf 6124985642184786214924) (lf 132505178595533) (lf 132505178595533)) (node (lf 140204243140798) (lf 6051252716781923729434) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 85232590957989897477251082) (lf 8486529180390187106332) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911276715) (lf 9372062994310682837068) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701915) (lf 765688909446594572) (lf 69825498701915) (lf 69825498701915)) (node (lf 3342661) (lf 7453277327278972731424) (lf 3342661) (lf 3342661))) (node (node (lf 6509830175) (lf 9150620983040286703660) (lf 6509830175) (lf 6509830175)) (node (lf 5033746499) (lf 1103492972131467326) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 828750302298767380) (lf 131407143526567) (lf 131407143526567)) (node (lf 1008900880973791243) (lf 828755801064947750) (lf 1008900880973791243) (lf 1008900880973791243))))) (node (node (node (node (lf 1335429) (lf 126452897726518) (lf 8191246172719034187814) (lf 1335429)) (node (lf 1008911880453079184) (lf 1080969471201902646) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747289283) (lf 5534689829625983565832) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500738633) (lf 7674593213570546450452) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017446539126980612) (lf 981896878281670732) (lf 114361558171728) (lf 81000834017446539126980612)) (node (lf 12550774955) (lf 9371864826031473524794) (lf 12550774955) (lf 12550774955)) (node (lf 43985633050636) (lf 7010528434717234380808) (lf 43985633050636) (lf 43985633050636)) (node (lf 2023635) (lf 828753600967917590) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 7822257242551085383708) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 954875276826345544) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 7674521151578461880332) (lf 14698569875) (lf 14698569875)) (node (lf 3326221) (lf 828755800259641370) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 1144008871808253996) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956087) (lf 9371954915616207143002) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 7453367388276404027404) (lf 1843297) (lf 1843297)) (node (lf 3342697) (lf 7453376406470775062560) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483101701) (lf 918836583665713163) (lf 936849888971980842) (lf 2483101701)) (node (lf 1351717) (lf 1144026463994478646) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 6493929528659879837704) (lf 5302198343) (lf 5302198343)) (node (lf 69826572574823) (lf 101165002719252) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385035) (lf 1117012563684425818) (lf 8191264200311683235902) (lf 385035)) (node (lf 103915460059301) (lf 9150611983537613340730) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989323) (lf 7305766411889671651336) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 891813891356016662) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108525670547) (lf 981870486714122268) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691405347) (lf 1026940568519524424) (lf 3691405347) (lf 3691405347)) (node (lf 64877494943814) (lf 8781343810401557757964) (lf 64877494943814) (lf 64877494943814)) (node (lf 3277089) (lf 8191210137324945391642) (lf 3277089) (lf 3277089))) (node (node (lf 846764701413228692) (lf 981879282807144492) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1144019871287689390) (lf 9372063007504822370404) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1876195) (lf 5903633724897170210836) (lf 1876195) (lf 1876195)) (node (lf 864776894657298443) (lf 7453232293481722200100) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 13221798021) (lf 918839882200645643) (lf 101166881767472) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 1080987063388209206) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 7305604282303086018568) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911023) (lf 8781559987581718446100) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695879) (lf 1117019160485757030) (lf 909835983359918150) (lf 1695879)) (node (lf 7449485359) (lf 7822338327135587500096) (lf 7449485359) (lf 7449485359)) (node (lf 44535523156041) (lf 7674755336560062316552) (lf 44535523156041) (lf 44535523156041)) (node (lf 1999036) (lf 7674737329858134196246) (lf 1999036) (lf 1999036))) (node (node (lf 2214780949) (lf 9150539909450900865052) (lf 2214780949) (lf 2214780949)) (node (lf 34638576050203) (lf 1144040757645852744) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033282596890) (lf 6272640659568023879692) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244337) (lf 8191093047033168429088) (lf 3244337) (lf 3244337))) (node (node (lf 10805829783) (lf 8412697176895033917484) (lf 10805829783) (lf 10805829783)) (node (lf 106115557171377) (lf 1103489670912180246) (lf 106115557171377) (lf 106115557171377)) (node (lf 134155788370084) (lf 828747003763834900) (lf 134155788370084) (lf 134155788370084)) (node (lf 1116978478823964700) (lf 101166076461092) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1138699) (lf 1144019867797536832) (lf 999903583229689918) (lf 1138699)) (node (lf 96768164659336) (lf 8043645209526441345082) (lf 96768164659336) (lf 96768164659336)) (node (lf 13893214411) (lf 6493992579054663139336) (lf 13893214411) (lf 13893214411)) (node (lf 16175186128) (lf 828750302432985110) (lf 16175186128) (lf 16175186128))) (node (node (lf 9731940489) (lf 8264916049926136627228) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 9150566950839874437184) (lf 16040583343) (lf 16040583343)) (node (lf 132505178579089) (lf 7010429357724455305228) (lf 132505178579089) (lf 132505178579089)) (node (lf 3195139) (lf 828750302701420570) (lf 3195139) (lf 3195139))) (node (node (lf 120407194837147) (lf 8855473069064303984668) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844221098) (lf 9150566961834990714964) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6376087631) (lf 7453277316283856453644) (lf 6376087631) (lf 6376087631)) (node (lf 3293511) (lf 8781442900588476366880) (lf 3293511) (lf 3293511))) (node (node (lf 35736342732817) (lf 102259413696566) (lf 35736342732817) (lf 35736342732817)) (node (lf 15235326147) (lf 134703462809670) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 7453205263087864905748) (lf 131407143297191) (lf 131407143297191)) (node (lf 102258474139659) (lf 855785095410728998) (lf 102258474139659) (lf 102258474139659)))))) (node (node (node (node (node (lf 286725) (lf 9060286518) (lf 999900283486847014) (lf 286725)) (node (lf 106113677910173) (lf 1026922976333217846) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235375299) (lf 5534653800828964536328) (lf 15235375299) (lf 15235375299)) (node (lf 1108012517094375590) (lf 828752501322055700) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1155211) (lf 119855827861576) (lf 999906881764573252) (lf 1155211)) (node (lf 25841543503907) (lf 918836583665827898) (lf 25841543503907) (lf 25841543503907)) (node (lf 14698504387) (lf 738665112659066888) (lf 14698504387) (lf 14698504387)) (node (lf 974931) (lf 7674566193072293806102) (lf 974931) (lf 974931))) (node (node (lf 11879456905) (lf 864776894657511452) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 9150593972437638709312) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8855446076609906966672) (lf 8191020978444014092300) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3350935) (lf 7674566195271317061658) (lf 3350935) (lf 3350935))) (node (node (lf 120409073901723) (lf 9372062967922403770396) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559227) (lf 9150593983432754987092) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195679) (lf 882806691430170636) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293515) (lf 936849888300892192) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597575) (lf 136348502523958) (lf 8781559997477323096102) (lf 1597575)) (node (lf 2886000675) (lf 119852807815222) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 7010429355525432049672) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282196226605860028488) (lf 7305703368091958116372) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 112710479126669) (lf 981901276328181844) (lf 7305793463174249873470) (lf 112710479126669)) (node (lf 26941055131685) (lf 8412697184591615311930) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362968260804) (lf 7305703361494888349704) (lf 114362968260804) (lf 114362968260804)) (node (lf 1108019663920054450) (lf 8781397859094644441110) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161207443) (lf 864776895194464284) (lf 14161207443) (lf 14161207443)) (node (lf 12953460881) (lf 1080976068271767624) (lf 12953460881) (lf 12953460881)) (node (lf 5704925204) (lf 6125012663782550487052) (lf 5704925204) (lf 5704925204)) (node (lf 3293455) (lf 8191120065332397817882) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397525) (lf 9150422824656682041388) (lf 88521223397525) (lf 88521223397525)) (node (lf 96114251527134608856825886) (lf 8486529217773582450784) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6510215200) (lf 8191246158425383026700) (lf 6510215200) (lf 6510215200)) (node (lf 3342703) (lf 7674755349754201849888) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483200005) (lf 1035930175722176523) (lf 8191210146121038413866) (lf 2483200005)) (node (lf 15369281699) (lf 1080980466318344246) (lf 15369281699) (lf 15369281699)) (node (lf 6912860231) (lf 7453160220494521352200) (lf 6912860231) (lf 6912860231)) (node (lf 13503584176538181550126) (lf 7453367392674450538516) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 81605370723245044590002182) (lf 1117015861950873696) (lf 1071961172301643838) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 9150666026733141884986) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448523) (lf 8781505937789120135176) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 1071957876451164182) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558232961156) (lf 1116978477548503068) (lf 116558232961156) (lf 116558232961156)) (node (lf 409636) (lf 1026943867054456904) (lf 409636) (lf 409636)) (node (lf 16711950549) (lf 7305631306099873546252) (lf 16711950549) (lf 16711950549)) (node (lf 3211559) (lf 7674755346455666966554) (lf 3211559) (lf 3211559))) (node (node (lf 2214846491) (lf 1116987273641525292) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 1103463281693196296) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 7305586274501646270484) (lf 15504007331) (lf 15504007331)) (node (lf 954848888546885643) (lf 7305676355290286866468) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 581639) (lf 1026926274868150283) (lf 882802290967740464) (lf 581639)) (node (lf 11879637157) (lf 1117018059967332406) (lf 11879637157) (lf 11879637157)) (node (lf 57729259970569) (lf 6125039683181291503624) (lf 57729259970569) (lf 57729259970569)) (node (lf 9372026984762097385646) (lf 1071938082557460500) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1187857) (lf 1117024657037197323) (lf 999907975907491910) (lf 1187857)) (node (lf 7449468967) (lf 8043735284817523802176) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 936823496263729160) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826907979838) (lf 8191264178321450680342) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 2147647496) (lf 9150566931048665137180) (lf 2147647496) (lf 2147647496)) (node (lf 279255615845777434) (lf 9150566957436944203852) (lf 279255615845777434) (lf 279255615845777434)) (node (lf 120410684874907) (lf 8191102043237306908684) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244351) (lf 7674593220167616217120) (lf 3244351) (lf 3244351))) (node (node (lf 14966579355) (lf 8486511174787770613804) (lf 14966579355) (lf 14966579355)) (node (lf 869299194305118368) (lf 1103492970118201376) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029942616103) (lf 7674539170375017906196) (lf 61029942616103) (lf 61029942616103)) (node (lf 864785690750451723) (lf 7674728330355460833316) (lf 864785690750451723) (lf 864785690750451723))))) (node (node (node (node (lf 548875) (lf 116557561364534) (lf 7453340380972290916390) (lf 548875)) (node (lf 123705863938193) (lf 105557948629046) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734412161093) (lf 6124949611188743929864) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 7674584206371291693076) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155085) (lf 125351037042699) (lf 999907981276201030) (lf 1155085)) (node (lf 10994466657705893576714) (lf 1026922976333332538) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921869) (lf 7305658325498614562824) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 6493992586751244533782) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 1008892084880850972) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 9150611986836148224064) (lf 11879702701) (lf 11879702701)) (node (lf 696403) (lf 5903633720499123699724) (lf 696403) (lf 696403)) (node (lf 3293449) (lf 828752501724708890) (lf 3293449) (lf 3293449))) (node (node (lf 8043618172539944263818) (lf 918828887084285996) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559197) (lf 9371972926716181774420) (lf 12953559197) (lf 12953559197)) (node (lf 140202699612319) (lf 999900281742016524) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244369) (lf 8191210140623480274976) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335443) (lf 139646432886795) (lf 8781650069469870669862) (lf 1335443)) (node (lf 15235063971) (lf 131948912115766) (lf 15235063971) (lf 15235063971)) (node (lf 1026932878448541828) (lf 8191020976244990836744) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15235375275) (lf 8781442893991406600212) (lf 15235375275) (lf 15235375275))) (node (node (lf 112711552966797) (lf 1117009265149542484) (lf 882809987549134910) (lf 112711552966797)) (node (lf 216197523944275980) (lf 9371927876426256826426) (lf 216197523944275980) (lf 216197523944275980)) (node (lf 114362968211596) (lf 891813890416492552) (lf 114362968211596) (lf 114362968211596)) (node (lf 2023543) (lf 7305703369191469744150) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 8412580074508629049372) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497320592) (lf 1008922871206674504) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916693) (lf 7010456379322219577356) (lf 14295916693) (lf 14295916693)) (node (lf 3244315) (lf 7674638252865355120666) (lf 3244315) (lf 3244315))) (node (node (lf 103914386186389) (lf 7822284272944942678060) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691405471) (lf 9372026976508780085344) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101206689) (lf 8191264172823892541452) (lf 15101206689) (lf 15101206689)) (node (lf 126452897726475) (lf 8191291205416773091360) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 11074084997) (lf 1116994970222805003) (lf 8191264189316566958122) (lf 11074084997)) (node (lf 15369281669) (lf 1026940568519524406) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177349128326) (lf 8781325793804024987656) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194287) (lf 7674737328758622568468) (lf 16175194287) (lf 16175194287))) (node (node (lf 1433745) (lf 1144037459983581280) (lf 7674755369545411149892) (lf 1433745)) (node (lf 846773498580123788) (lf 981890277923422272) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13893198023) (lf 8191237149027105013768) (lf 13893198023) (lf 13893198023)) (node (lf 8121139304) (lf 855766399552307222) (lf 8121139304) (lf 8121139304))) (node (node (lf 3691241495) (lf 8855355975473992138780) (lf 3691241495) (lf 3691241495)) (node (lf 531458844581576742) (lf 1144037459110920264) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 2031828) (lf 720652913172807692) (lf 2031828) (lf 2031828)) (node (lf 3162411) (lf 8191291202118238208026) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 8855355984270085161004) (lf 2080595991) (lf 2080595991)) (node (lf 4362469408) (lf 1103492968507588616) (lf 4362469408) (lf 4362469408)) (node (lf 57731139018789) (lf 675621314945531924) (lf 57731139018789) (lf 57731139018789)) (node (lf 1008892084880637963) (lf 7010555471708161441828) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 1630343) (lf 1080969472745799744) (lf 7674755358550294872112) (lf 1630343)) (node (lf 11879637129) (lf 1144040757645852726) (lf 11879637129) (lf 11879637129)) (node (lf 50033081294923) (lf 7231844327605877866504) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856716849) (lf 7231817313704694988822) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957261) (lf 1144050653854679160) (lf 936859780147445834) (lf 5435957261)) (node (lf 12819243183) (lf 8855392024062220468288) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298487312) (lf 5682263784414951669772) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140203773386943) (lf 936831192845123606) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 50031738707987) (lf 8855446047466539712540) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916399648939) (lf 8855473095452583051340) (lf 103916399648939) (lf 103916399648939)) (node (lf 120410617757850) (lf 7305676342096147333132) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178821) (lf 7453250305681208459296) (lf 3178821) (lf 3178821))) (node (node (lf 8191210140627843104918) (lf 8486529189186280128556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1597507) (lf 1103492970789290026) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 6125039689778361270292) (lf 61029808136231) (lf 61029808136231)) (node (lf 954857688331354156) (lf 8191246171619522560036) (lf 954857688331354156) (lf 954857688331354156))))) (node (node (node (node (lf 1106053) (lf 123151745204235) (lf 7453367402570055188518) (lf 1106053)) (node (lf 1008894837821505680) (lf 1008911876090232886) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97926090784102505085681668) (lf 7305541231908302716936) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755017) (lf 828753600833699860) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 42334217805837) (lf 136348502523976) (lf 999910180299456586) (lf 42334217805837)) (node (lf 11745468587) (lf 1144016568389795898) (lf 11745468587) (lf 11745468587)) (node (lf 360330306353922060) (lf 747672311913824264) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 2007251) (lf 738672809240461334) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 1144000075715231772) (lf 1812127763) (lf 1812127763)) (node (lf 16174686383) (lf 9371981922920320254016) (lf 16174686383) (lf 16174686383)) (node (lf 14295916739) (lf 7231799293808627335180) (lf 14295916739) (lf 14295916739)) (node (lf 3244301) (lf 7305658335394219212826) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 1026915279751790636) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 8486511200076538052698) (lf 35738356244535) (lf 35738356244535)) (node (lf 9371954918371161129118) (lf 8191210129628363997196) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277151) (lf 7674728328156437577760) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1089541) (lf 102263641669690) (lf 792726999885283370) (lf 1089541)) (node (lf 12013887651) (lf 1008918473160097846) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 6051207670890045292552) (lf 1630279) (lf 1630279)) (node (lf 15168258218) (lf 909828289731313684) (lf 15168258218) (lf 15168258218))) (node (node (lf 7527046286980976582794) (lf 1035947767908483083) (lf 891817186803892286) (lf 7527046286980976582794)) (node (lf 26391299260428) (lf 9371954898024021098554) (lf 26391299260428) (lf 26391299260428)) (node (lf 6376005711) (lf 101164197412872) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 8781442895090918227990) (lf 8121147447) (lf 8121147447))) (node (node (lf 696341) (lf 9371810766343270563868) (lf 696341) (lf 696341)) (node (lf 417827) (lf 1117009263874179144) (lf 417827) (lf 417827)) (node (lf 7986733127) (lf 7674539165976971395084) (lf 7986733127) (lf 7986733127)) (node (lf 3178785) (lf 999900282681540634) (lf 3178785) (lf 3178785))) (node (node (lf 103914654638221) (lf 9371810775139363586092) (lf 103914654638221) (lf 103914654638221)) (node (lf 140200551866543) (lf 9371981942711529554020) (lf 140200551866543) (lf 140200551866543)) (node (lf 6778806339) (lf 999876090070286348) (lf 6778806339) (lf 6778806339)) (node (lf 85765531074571) (lf 1071944679627227168) (lf 85765531074571) (lf 85765531074571)))) (node (node (node (lf 13221601413) (lf 105562176553024) (lf 891813893100847152) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 1144034160575987766) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453701) (lf 828747002958528520) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203907735727) (lf 7674755343157132083220) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1695883) (lf 1117018061242564708) (lf 999906876395864132) (lf 1695883)) (node (lf 3288719403) (lf 1080969471201968192) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 8191246156226359771144) (lf 16040714439) (lf 16040714439)) (node (lf 16712130745) (lf 8191237156723686408214) (lf 16712130745) (lf 16712130745))) (node (node (lf 86871553228934) (lf 8412670146501176623132) (lf 86871553228934) (lf 86871553228934)) (node (lf 16644571321) (lf 1144039658134208584) (lf 16644571321) (lf 16644571321)) (node (lf 51683154083914) (lf 7453223273088327909388) (lf 51683154083914) (lf 51683154083914)) (node (lf 3309867) (lf 7305649331493499338784) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 8265096202707324796972) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 1103489670777962516) (lf 106115691389105) (lf 106115691389105)) (node (lf 57181383196708) (lf 6125012668180596998164) (lf 57181383196708) (lf 57181383196708)) (node (lf 1035913683047514123) (lf 855785095276511268) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 9740205138888510980100) (lf 1116998270033264704) (lf 891817192172601406) (lf 9740205138888510980100)) (node (lf 12416491657) (lf 864793387868880954) (lf 12416491657) (lf 12416491657)) (node (lf 12175256455500821782538) (lf 8191075019440519381000) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 62129789599792) (lf 6125039690877872898070) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 3288604689) (lf 774704902646890524) (lf 1071978764487688286) (lf 3288604689)) (node (lf 16040452267) (lf 8412697187890150195264) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353743) (lf 6272559594774731063308) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203706269886) (lf 6125039693076896153626) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 85232590957989897410068490) (lf 8855464061865049227292) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 8412697198885266473044) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523620447) (lf 828759097855049740) (lf 8523620447) (lf 8523620447)) (node (lf 3162439) (lf 7674638256163890004000) (lf 3162439) (lf 3162439))) (node (node (lf 53330676293663) (lf 9150666019036560490540) (lf 53330676293663) (lf 53330676293663)) (node (lf 13356277955) (lf 134702925938750) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 7010483405318030360596) (lf 127008828350631) (lf 127008828350631)) (node (lf 1116987273641295883) (lf 7453250308979743342630) (lf 1116987273641295883) (lf 1116987273641295883))))) (node (node (node (node (lf 1597573) (lf 126450682740747) (lf 891803992664358950) (lf 1597573)) (node (lf 1008911880453062800) (lf 1116998268757737526) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125907840311491) (lf 5682263782215928414216) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642313) (lf 8781397857995132813332) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000834017453136398098442) (lf 1035940071326973963) (lf 1071971072872398928) (lf 81000834017453136398098442)) (node (lf 12550791339) (lf 8043735281518988918842) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082885) (lf 7231889363602151653384) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 7305658333195195957270) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 8043618171436002656284) (lf 12013707411) (lf 12013707411)) (node (lf 16174686381) (lf 981896874993221704) (lf 16174686381) (lf 16174686381)) (node (lf 981901281160872082) (lf 675616916899020812) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162383) (lf 7010528444612839030810) (lf 3162383) (lf 3162383))) (node (node (lf 17594132414484) (lf 7084387488397454164012) (lf 17594132414484) (lf 17594132414484)) (node (lf 69823350956079) (lf 9150612001129799385178) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332689952801) (lf 7674728317161321299980) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162479) (lf 7674737335355692335136) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630585349) (lf 954865381221548043) (lf 101166479114282) (lf 4630585349)) (node (lf 6778298403) (lf 981901273039798326) (lf 6778298403) (lf 6778298403)) (node (lf 56630151028807) (lf 828744803935240200) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856897103) (lf 1071957876316946452) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 647179) (lf 1144034161448697946) (lf 909831585313407038) (lf 647179)) (node (lf 95119232770189) (lf 9371972912422530613306) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 7453340364479616499720) (lf 7449731147) (lf 7449731147)) (node (lf 974951) (lf 909828289865531414) (lf 974951) (lf 974951))) (node (node (lf 117108525670533) (lf 1008892084880998428) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824099) (lf 1035947767908483144) (lf 12550824099) (lf 12550824099)) (node (lf 64877494943766) (lf 6272613637970259607564) (lf 64877494943766) (lf 64877494943766)) (node (lf 3326241) (lf 7674728324857902694426) (lf 3326241) (lf 3326241))) (node (node (lf 846764701413228684) (lf 1008900880974020652) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1144019871287689374) (lf 9150666050922397696102) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15369789635) (lf 6124994653782087483412) (lf 15369789635) (lf 15369789635)) (node (lf 864776899690758172) (lf 7674593222366639472676) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 1105927) (lf 954868679756480523) (lf 7453340386469849055280) (lf 1105927)) (node (lf 11745419427) (lf 1117015860944044086) (lf 11745419427) (lf 11745419427)) (node (lf 44535120453641) (lf 7453178234893030866952) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114718415) (lf 8191291198819703324692) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433759) (lf 1117019159478976523) (lf 8781560015069509140550) (lf 1433759)) (node (lf 3154468903) (lf 8265060184905422045248) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434573) (lf 8191264170624869285896) (lf 62127843434573) (lf 62127843434573)) (node (lf 2089087) (lf 8191246163922941165590) (lf 2089087) (lf 2089087))) (node (node (lf 1543675913) (lf 9371900838335818137628) (lf 1543675913) (lf 1543675913)) (node (lf 34088820293674) (lf 1117024657037197384) (lf 34088820293674) (lf 34088820293674)) (node (lf 423388398255423514) (lf 6494001588452941152268) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3309873) (lf 738678306798600224) (lf 3309873) (lf 3309873))) (node (node (lf 12819112095) (lf 8486484153190006341676) (lf 12819112095) (lf 12819112095)) (node (lf 106115557171361) (lf 1103492969447112726) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099004218327990436) (lf 7010456383720266088468) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1144000075715018763) (lf 7231979450987862016036) (lf 1144000075715018763) (lf 1144000075715018763)))) (node (node (node (lf 106507) (lf 112159246352456) (lf 104465953521726) (lf 106507)) (node (lf 101166211170440) (lf 8265006138411358617658) (lf 101166211170440) (lf 101166211170440)) (node (lf 120410282221763) (lf 7231862342004387381256) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175186096) (lf 7010483406417541988374) (lf 16175186096) (lf 16175186096))) (node (node (lf 10805715085) (lf 8412490002516081475612) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 9371927879724791709760) (lf 1450033) (lf 1450033)) (node (lf 132506252353681) (lf 7231790286609372577804) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227907) (lf 7010483408616565243930) (lf 3227907) (lf 3227907))) (node (node (lf 102814874558611) (lf 9150620974244193681436) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221082) (lf 9371927890719907987540) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8523604059) (lf 7674638245168773726220) (lf 8523604059) (lf 8523604059)) (node (lf 3162443) (lf 855785095008075808) (lf 3162443) (lf 3162443))) (node (node (lf 53330676293661) (lf 918836583665713206) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 1103496271471706186) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 7674566191972782178324) (lf 135805189808295) (lf 135805189808295)) (node (lf 102263909990454) (lf 882806693175001126) (lf 102263909990454) (lf 102263909990454)))))))
set_option maxRecDepth 524288 in
private def p37765 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaa414987530ea21d5c3d487ad0f321c34390875b0e3601dc0638309060e026404e81f9096219a4270848b1d0a3b94959c10d0a094abe7999079254e4abc80152b18f321daa956c2e500ca074492392ad23394abe172806503a2020481d8ebf06ba045c918d19d02ee48c43a552ad8e921ea43b352ab8d3a1bd2954c56d142a295c1cd8a03070a1a8c31b52a7a0064a961a68ebe8f131db43c452a38f561caa950c07f01da0ab40218098a53f1ea43d687430e921d6c1218259253b18341845219802a48643a5529b8112079c945529983ba055294bc1dd01c947de8fb8292a23b014488e52958d7a1a428cbc0c70cde465a949c2ad01da466a948c06504b14a3e07d84b7018d1c9639280c6a51b043c26480e4a517043c944c4cb01c946e68dc809c920b24141ce8918a50f0c5c07252858cde13b2941c10303854a063bb8708a4ff065410a527d854a0c1a93dc0c70f021c8293cc3f508f146ee8dd80c6a4ef0b7c8ce5275821e49c2939c7790f031eb43c0527181160bac072526f82020392936c061018e1c7c3d5870900ee001c8cf4325864a0392935c10b042d49a61f18214a4cf01b417680e4a4cb0f24493526380720272930d1eb0ea5497e07984bb0e01496e259806107ea496a92ec06124b7117c224525981e613042f48700a4af1e2c276525585be47ba929c1010d091ca639480c6a4a3031c38f87ab0e1201da922c0cd01a649121adc35b0d21493e2cf9128a49b47ac3c7470188c2018438049b78e3e031a4cfc99f136e0e8c4c55197a32e0c328cfd19f04b148fe91f80c6a49715cc530524980b20502923c35d0749491625280b2a4870f2418652418b3e13c28ddd1bb04b548fe39287698f461da28d5c015018e46ac37e523d8f321d5a91dc11b246d48e60718508a46f01ac0f581568ee71ea43b95235823647fa919c76b24631e6439951b9a372031a917c721018d46b61ae80c7235a05c2894c0c709e244a438f522d85e219f2915d1eb0e2d0a361ae828ca453144c2b98558a44f079417783c0a44b020c146522387360f2a910c7a30ea9487e3c9876d0e39487604c921b8eae1e6438d47058e0a1e4a90cc7990e05485e2888526a42b1ac436852138e4e031a908c15d0691454e19a83488e9f1d3c8a98306a41f089c8eed1dd2339483627c8680a4171aec904c5770dcd481e0f283c4a40b0cec1d18360a40703fc8ca5201899a0392383c0fd0e0d47fe03581e902a947f61ec8105042947ee19a8346a3f30a3c8fbc0c723561d428fac7ab0e9d47ce0f680e4a3e3089c2f7825ca3df031c8dd919ca3db1ea43a451eb8f521c328f4c59d0409479e08691e58b5e08728dfc751237e0c228f1c04d22651c563d68714a333466418451e180aa02c28efc08300ca089c8e691dd851e476e3a391d98f5a1d428ddd1bb0e91475e10883eca3ab01948e651d3838e0664063809b23731c7c3d587128ef703b415683088e0f021c02580b08e0b031c38387288df71d143a586fb0e0a1c243be91b88e471c8c0634701818e1c7c39186fb0e021c243bd91b9a37201da8e8c7a90ef5473e3a587990ef947361138258a39707a48e4c06b02b5471e0d98214a38b03940148156a387026418391c18e2a46fe3d6875aa37b023426380e4a3771ea4391475f8e0a1d7a8dcc0090891465604381b3232946de3d18730a36b0be41e251a3a3461d128d9c7ab0e8946c63d6872ca35f13442cd47778f561dda8d6c72d23571eb439051a98e621e8c3c2418f8112063a8d3c3c505de0fb28d2c11b02a9468e3d58708a3431c143a5519f8e96031c3828726832702240c9519d844e095a0c9c1230325466e1839199818e465e3ac87ab0e3d465602980b0a327033406783c4a32314c40a343bf8112064a1dec3bf01be0ef28c7c6510de5463611982350d4d3b8e7718e9f0bce3b828c5c6c50db31aa41aa86d8868b04bc11e8344a31307ec2d15187814e12ba8c2c16b033d460e17f83caa303043410d517f8a1e149a8bec6a90db145ee1178034a2f31af4373517784060f328bac5130ab145ce0ff83cca2e3054c1a8516f89fa1a028b6c6c50de545ae361916982a614fa8b3c2f50545459621184a68a17120c25345018a020344285434f8d7a0e741a751638a1e14928b0c01b006210b28afc22b057a0a8a8aec4d52269456e1d8837ea2b3047c0a0512587fe44928abc11b02814556184874522a71eac3ac515187120e0a8a7c0cd01a2164a8a6c7ab0ec5452e1c686dca29303440708216889b01bc2265147820a01ea8a2c0d701ba00d2117c22d045e1a9a8a1c06f099e11328a0c9f707122b1a89fc069021a01ea89ec10503ba085289dc67d0d0a0bc489cc4d901c944de090851ea26b07842c95133820a1e56034807a843f1eac3ca4219843e033410c51318b5a44be2658508a25b0f84895c10b065d44a63d5878aa24f0bc43335125811a133c244511b811a0fe488d51238992165603783f7089d16462ca80e10b2144860f085ad0996165a88fc0690992113a88ec069021201ea88dc49f098e122288cc4c90899445e1c886dca22b0e3c36e511384620a8a888c5fd2201443e35a86d2a21b04ac0c6510b8d6e1b4a884c5170a3200d2883c6d30d120d1a882c3030cf1440e19d839706bd440611882f304c943fe2b990fd8a26155a87dc303056143e627284e916d1) (ReplayFast.packedGroup 6 0x7740ad472b810607441ae872b02e1110e7fb8f1908863d941e480f706ba0b6c801808304ee3ef411282a70e9e0a4a221c06b03ba055400d8442888f4874148444380d6451a12cc2590886403c82f90451d9641e479d87451f1a073c040904901ee111a824c2a704ee3f82223c22705b20194034828f23be1d442f187ad0e42031c22384b108a642c23a2c7271b2a1d143a5cfe104ee41e23a2c2d90102089c154828f0ea21eb43ad87530f521d0c076804323be0c24121860d217d1c9e02591328887110c7968ffb206a3ac404081d106ba045c1728227069a0a4c20587510eae1eb43cc87650e66491c1d58171078e07e42bf81951eea41c408281e10429110e16d830b232a41247918ea91ae202040e88117069a110c7e482772075110e076806500d2088c156804304ae1d2c3a287990f561c9c381871b0eb2031c00a809d06120fbc22184df20964464826504985b6020c11390491ce2346c1ae82930ea61d443d487ad0e861d243ad8ebf055203b4113806504ee3a4c02191cd0612090c3068ee8a0930d34113808300ca0b6c8248d3505524772824c34d044e020c03282db06ba41228cac2db1fee3c647508d65010607441ae811705520a443ab87990e6605c40cc819b1eca478c70d512180961e52854cfbd0e6309dc801430b809601a407e807a84b30c2c12c900f20be3cec8228cbf1d96019416c8081044e03cc0e7816102be3e3472080ff0e611d8e36e838d04291cc60d99195088a0a9485e828f0ea21eb4390875b251e0c1c85d83c70c8316bc10c440b81021d8a12cc30b04b23fec7fb8c911e323a84041835d03a2045c205817702e21cc4320476b8dbe1642398c19501060b6c07f87310ed61114811476b8ea21eb439090a88e63020c04382930522089415291e11f79102e1ae808305b6102a320c1611ec913762bf857d247e0eaa205c7310f461d54148816102be0a947b292031c350966185808700ca0b94205834d1ce23ac46238ea901020744079835d044e0a4c3a987510eae1ea43d687990e1a1d2439087390eb61d943998259018e178c25884dd0aa61dac77391211d0a0f2492183a7060e19a432086df054a0a9c7758e930cce015406780df0162165c0ca91e8a243074407f81e122420f1c10a919d810206540d98171022a3722890c1e105ca0e9c36f85ab0b2d1dae07980c7251e13047728edb22463b4c01f807708ce3ba2396c5af0a111376040817702ea044c08a81951b92014c0a0440b85ca01942058c5f1e4639c4041822702c24674782874902be1ea46f2875324060a94147440b85ca0194040920f010e40d47548ca302c203cc7b780ff2076057c71081b300a602cc222840b0ed608642d784a70a62052a222c1e10b56085a205c72d25510c2e20584dd0aa611148ed8ffb1fee324478c8d6505b6020c1ae806101e6074401c82a905221d443ab87ad0f321c843ad87650e36031c9318099032a06647b290a920460c2c1e3871e86170b6c1d3830b0dbe137c8909020a15303cc03082db2151476e1a692b51ce1111620591db0816137404081d1088a3fec7fb8c911d42359416d835d01e600e415482910ea21d5c3d687990eca1c6c92383ab013205842bf83c7032a3d94811871f8b560862222c1d101020194172871f195240d47588d7d06ba089c08b80e900720a4c3a987510f521eb437f87490e42005412e80c707de11142f184b120d341a422ac06f08a91c7e172806501021c7c907c35d044e412614987530f521d248ce471f85ca074404085531d52328c6b8816101e63dbc3b5920f207600e4827871f0dea1b141ab471f81e615fc0e882e502c23dbc0328081087220b42d7904d251e12dc38f91bb0f5614e42f18709209601dc232845107ee41223b5c2e503a202042a983c70ed6413c907c1e10b5648cc2c9476b85ca01940e880810afe0ea43b587990e4e42a62be80c6887315fc925440ba01e417c79d9045197e3b2c6ca806505b2020411380f3039e045c01c82a9051e477c3a987510eae178c3d487ad0f321bfc38687210eb61c6c00a8077018e0c2404e840b0872138485490b1224642ea26ed2b909ba476e78c8f2d1a6a3c8c03282e500fe0aa490744dda5724abc04081d1256e074404082e509ba40d4758835d044e045c3b1c1770e57488414944dd85ca01940e8808109ba0f1c39580f3255a476c6b8816100723dbc0af872d24664afc36f83a90ece1d8c3d487ab0e1a1d243ac807704b60c3430a9050a57f16ac95ec1e10b3148ce03284b109aa13648dd904b0bde414a918d1490b311cb61ef83810ada454c501472b83a202046518c4706ba491c08b923302ed137617281d101024aa426e872b255a476c08b81611ede07842d58219043a065406881730b321cb436f87ad0eca0ea2395cca318320d7415489fb13160e241c044dd85ca01940e880810792476c08b9231194635c47b780f3007207842d58219043a06540868173209a1cbc396872b0f521eb43d5870d0e421c4c03b80c709ba026a918c2e500ca0744040835d2461476e172806501023aa468d835d233a0aa48ed8290a5534aa431b869b0de94aee32586f6a5734ae478c834d1ce14ae604081d1256a4ade7fd8ff71d42359416d835d022e0aa40bb82912443488439852b583a2020403282e5069a3ac46238ea91a3603cc1ae82270072)) (q (ReplayFast.packedGroup 6 0x492e5ef86dca1530bf40724047808e3d9403d90a91922058c70d923502c23a82923c103094a02d2812c46920494596029814b028202c405c802f0206459412950a9808e3d9407b82d706163594154819921521d2602182250e63026490d828e8523020c153822502b1011e03d80471aca077c1ca92471f7a0a4470d87310e923242148d003072a35949238fbd01da0aa40ef82d707b248d413b8ea11922073c01c924b019e0434810902507760d64234829124c201da925c03900c603b415482d70106085410e819501321c5c389871b23d61e7c3af8077061213842d79020a48f03b415481f101060894922c3cd02b1405e1fe83fb0d4d1d6e0e9879e808f011c648807b03be2fb43ad84471c351d6e0ef874982be4724750404780f6077c5f687491c36011c80144438e861d4a023c06901fe021c0ef82d704ee3ef481282a7044a011c221828f0ea647643a1875b04860c242e780fb202e44748105243833647f2920c2d9247f03b402182ad2385412e0868502802b019412b91a10e1e484c2588077002a10f41f7904aa41f16ac2d7904f096e4132825c44d2095111e02984468ecb0a4c8ec8764a3fb045439551f184b6473c22444dd83b213720acc2d702b1470e03f91c2a3d301fc94951b980fe46e28cfc065233d46ee03291baa3a703ac8e951df810a497a8edc2d924b11bee03386fa8e570b84395428d81060a328b3c4b72481457e16d9242936f021493c47ad80ce47c23d5c06f25191ea625a925c8f4f01fc93147a585be477a03bc06100ed05c6040817084af019412b409d80fe0272147c083051d05ce040817282ef02040bb444980ce112204cc07f013111d6042847482eb02040ba425d80ca097212dc06504b511ce042847288ef021423b409b80fe026a04fc07f013d1e8e27384948527020c1494479810a11e2148c08305211bfe3d486fe8e871ea43a1479f8f5626da3cec7ab0f3d1dfe3d5877e8edb1db43d3479b8eda1e723c9c76d0f251dd63b687748f331e643d247978f321e6a3b8c7a30f2d1cf63d1873c8dfb1eb437e47418f5a1dc2381c7ad0e81005638180148dff1bfc00a46fd8dfa00528aec35d03a20b841d2515980ca49da3a8c1c70ea1450e02b9244a263077c8fe51198116459a889c5ab22b9444602c9158a21b022c8af5101821a44c2244c08d091102e604380b8816b021c05a45dd8d561772858c06d2221099603682648547022c151505f8116444a059c087016502c604380b0816f021c05b415780d6055a2edc6ab0bb5178635585e08bbf1aac2ef45338d5a14ca813c08922190636044818c831702240c5419181120642228c06f08a1114e03784528eaf0ffc8a1474f80a244ca3a5c06d22011d260258447836647a2221c66d0ce2409c810825985fa480203dc25900f6403c82f8f3b208a0b64040822702b63e3407b84431b2a0aa40cc828f0eae1e6438d80990072010c3a58cbe8887056c7c690b1197e058c3868e4082b31d3c14740c78d821a4203dc25900f6031c0ac8f2d1ff640d46be808103a20b941ae822705261d5c3cc8733088642fc88c415985b6056c0ac8f191a6a3c8c782807f0552089c8ed4159888e05643a48ca282b30b6c0358227232a0562223c08105b63fdc6488f651aca0d74079819900720aa422351cd83ba469603591a4818f09640638f2d1ff640d404081d106ba0b9411382930eae1e64399815522333dd43a8870d1c511d460408115032e05c20aac06b03ba055400d81132465031e03d8259018e328c0ad87499ede058c3868e208e43172401a470d8236113e0358158818f01ec12c920f00d6491c0638c5f1e0a058c91f8de4818f01ac063923f2231031e16d8083044e0d7414987510f5a1c843a987a90e921c3437f81d100ca0454395819718e603cc01d80c7239a005403b84b10bc60fbc21d844f1f39446616d8083044e0d7414987510f5a1d943ad87210ea61ea43a481d100ca01ac6158dfd01e60f2406391cd24860e9c25885e30cd218fc36f8e5d0cce033c06f911902a9491e0358c911eca058c70d923f823605628f4c0ff010e02c410a91e9071a0b2a919c0ff010e1cac0ca80b1042a48761c686dd0d2a18da907c15b04b147a607f80870162478616486dca233044c00d835d01060b6c04382930e561d440ca87ad01621d6c93e407b84b201ec7968ffb206a02040e8835d05ca089c14987570f321ccc8588d7d088642fc7ba80eb033244641558fd304ee416285fc06b2531110e0408113023605c40cd8e2880f7096416d8443217e3c8c040815b1ede03dc1e490b11ae206648f0807b2075478601b804f1f920ab48e1407b80d6478408d8155019a01ea8f0cd711c4201047b78f23033203dc04091c3055a09dc7e451dd80ca1d4c94f8750a17f0b6c041822702b642c485f8d351e0a0aa48edc28f0ea21eb43ad8306a17f089c16d90bf1b163e1407682a9033244628cac11302361cac8abd1570332065c68151579a92066c6fe50bf844e42fc15482a7228f09dc6ab50bf85b6020c1ae82930ea21eb43ad83071a9203b488c819b217e01346fe511981060d7414987570f321c6c395800501310c1e16d8306a17f06546a4819b22ae37f2183c0f707920c1a858c04b01fa01ac03d5049851e1d443ab87ad0f321d6c38d830701320f1c93f474585520a9c6ab415b80d6) (q (ReplayFast.packedGroup 6 0x472c68d52c985b2089c854815d1a06013408b9147a28e089c0e380f705b20a441e381f924421e541ac9261819e03341dd4db19832311c02092351855368e6d185e91b6142a607b819920a70aa43985049808e0b64223807b20a63c8c69a8f05044e0aa407681df051e1d4c91e91eb0e3642a462f803900ee1e9c8df84e5209204347a350a984ee44c478881950e91414e02382d900ca111c03d87271ae23dbc07681df2152328c96483d903be02040e791e71ae200e4826905324bf1e7c384926100ed414e0ef84b1241e12e425b905324be413a964d1c91d5142a607682d904ee44c47e4819504460ab402180990e2e1c6c3a191ed0ebe090c94883090c1a4142023cf19008e3fda223c07b061642a4654844724963dd294cc4c90899492e0b181611c5248d4758444797e245942238eb102be38a2854c30b00f642a45f78ca32496388491a8ea9088e05847b7528d8ade166a930c46920a1111e0ef8446a497492c0b18f6ea49745940af8ea8a2cb077c8e450a9861601ec94692c90c7f42a494680f724c201ec31f9299246a0584774923500a6040c8b282a5016206e49255165844e0b5c14787a5237e1d4c2f185e90c2a47ac76d8077224600fc76950a9a15203fc185807b25964b2485480ff2596498403d91650c7d4ade1fb844ca2cb071c073822700ca4b3491a816117be3b9495b8e9325a20a949619164a5a3089c8df86711dd14b3e019842ea59b03340b1816123923722965c7271e0942a6185807b251a42a4964cc5f02c6379491a81611ce142a6946926100f618fc854801b00a647fc0b181611b914ade16b8083054e00f414791bf0ea647648f5922f09c201da854d299246a42a40b08ee8a15348d40e380f7044e019416b8083010e058477284690ce246fc15280b50916495c25884b5097212dc76d8eeb21523b9a956c6a90db94a660b1816123963722946c30b00f61c9c5f18c5f1e0a077c2238de52392057c738515585b2179c3369155252149860238f18a4af1e7c92b4daf85fa199a31fc727008e01ec6d7863f019e033407e810319ba48d4623811700a603dc0e3822700ca0b5c041929924261e7c91e875f0e6e0a3c14982a5054e0d649468c8307760f1c8b2830d032a19bc1028ce30b3e498294cd235188e045c0e3822705ae12dc25c8cdf19c61bbc946c3c507860d641c3838324420d040ca81408c7f01ec02387271b5e4a345e7805301ee071c113806505ae020c95692c919ba48d46238117179e18fc64192b703724a6231fc4b1044e019416b8083054e1e9414791bf0bc61d4c334863f19c60bf433386ef19be130466991231996115402483ef0dfd4b265e78053010e089c03282d701064aa695492ada42648f414782a5258602c2954c4b1096e12d425c8cdf19a6338c854c1ed00de42a2946c0530f2949f62d48593089a10042b74daf9b5e033407e8c2b02ba4aa2930c6ef19bd47d695683ba9b5f4484615815d2396311a5ecc6370b7a172c1294727808e089c041807b072a1c9c0798bd9251a2f64393804700f64984067810d01e6089c16b8daf212a362c1548039051e46fc3a9923d23d61c6c03b84e50f4d36be8fa80f3044e0b5c041839507b248d493e81df044e01946d68d1b039e045c95c808305261d548ec91b7245e05c425b81950e3e36ba8fac22705ae4b2c6c582a9259247d414752cb83be089c16b83d9258e4b24681815f2392346a964c7090e2603cc15480390f4e02648df80770336139472b52c7844e47d4960c29325730d641dd526197b21c9c023807b24c2077c079822705ae41246c581df044e019404183d9246a087468d81cf0b5e16ac6d68daf096e484c8d0929382a6095a930c047044e1c9c03d81df20922f649308d8aa09303cc16b8083055200e4824526183be0f6410e821503820e2c1de83bb06ae0bf45f9c6c50b561bc25ecc72701e6011c03d8bd9258237f493080cf019a040c7d392351d0a045c0e7822700ca0b5c0418bf3054a0a9c7ac9165032a4b1c1498359078a0eec1e3929324261d7c95c830ca58f1d548ec91b7245e05c425b84b906b23ea47d692c58dde0f125f9c22700ca0b5c041828f02b246fc8ec83c70cde48bc5f983c2a4c32f6403d80470e4e4b046fe8be724c24b0e0dc86dca4c3014c5f380f3044e0b5c05892b7054a3d64147803d24c14b060af91cb1d0948860b8922105254ae63388faaa56f47848b252b59f4e4a4e25c8bf3896e3eb43778fa897b31c9c03d8bd901e60e545f992931fb20b2436e52af845e094a5ecc0ff03be0f6410a81b3036e47245ec815f2495498e8f5807697b32f6436e5245839e48bc25b85ab1cb1367636e87458d520d5a393c047044e020c03d83950e4e1d146a482a901da49123a2d26301f603b460c8dad223a36746c5822705ae09dc3a28d57051e01243a987430486173c6d85263844e020c1ca926324fa3062931c395020a498c94fc04f0f291c9e393830b18e51c9e03d929f01f61c9c66e8cb101fe077c1ec91e4a55b0bf4378529f80f60e543939293253e320a954d1c9188d4a7e1649299979e1b72949c3cd05214a3e07183baa51b352493ec2a9248949e617e927789ae0392931c227079a020c14881590552355a8dfc2d7237e0a3a930d1dd1f550b2602a80ff059206dc058525f8dde166292ec6ef05fa0f0a92cc02f04a5) (ReplayFast.packedGroup 6 0x7b493e504985de043c33d9049065d408e910870d188d320e6588cdd25b232fc16f8c8302024aa2641c2df1906071c81192a9a5e23062811cbcf05be089c0328083010e4aa2641c05300b230648118c82a5b3071c113806523ee12dc66f92212476311a910c22705be0d7414987550ed2045c1a6872b03f245728a3cc73038e30ac984815d24424c2a7bacfab1f3a3ea42f481d31ee93d96023807b020e3d94896c04d0f29408e0cc87489ecb4b6413a810705be09e4890915720453a8603d82df044e011c0858ea11eca478c62f912d2646451a994c2ef065d4c8e16f822700ca020c0e281df03ba078465f8c4719be4b5e1ae9071822e0d34812c4dd08153d9608582271eca317c812819526160f6c9955025a04a32c27b2d2d902163d940ca827925ae0bbc1ed81df22424c427b2c10b04f241c2750c047021601ec16f822700ca3d948f18c5f19ba3a848969147842a06540d98c190e92320c1398cb0a25b0f6c65f876586ba1d948a350239b161d247ec4f65808e01ec7b28cb1008e01ec7b28f33008e01ec7b2932320464c3c17783db03be0f0c0e08391225a192c33e5023a046011a992d2d700f54c8e0859071a04641c49875023821644827b2cf65204309e462f4f6587c62fb4085822700ca09e47508215043a065498582ef2396311c0e785ab19be12dc9604ea1838a077c0f08cbf264a337a70dcd950e923f826abc72b1aae04543a48d0297db337413c909480f701ec6488bed1eca058c0b08e1b0e1a3a827dec40308021a9a5f6c07b19222fb40238fbd01ea03a48108d6520464c9c70d50238216057c8018ea107c6403e0ee91e49f7b400c023807b19224c8c70d810b07c64ca46b29023204240940ca8fbd201e4cae0ef91e49f7b0b843a48fbca04b0f8c320502380f632440238f1900c24c8c70d93291aca0f8c085902303be08540ca8fbd00720aac04c871723d6409403b5023a65235941f1810b201e3ef40e882e1044a1d248fb8195096e08540f09022a6532fb4993d04924054c9625b91f6a647057c0ad8ea0a35b020c17091aca3ef020c170835d23ed4c868d19290a63f473468d531d854a178c3d24d9d87c636728a1c08708ce11847ca8f9d22861eaa95cc19525714c6e80b842ca6330f8436e4155844e055298bc1b70db94c562e78442a38f077c8e353139b1603ac7c2531183820e2c1dd530fa0f2089c934530d84f24c2e65f91fd18554c26615819718e54c1e32a86f0a60b1a6c8be530384f240ea980c4b70f3d4bfe0ef83baa5fb01ac0f480e4a5f711a477452f987ba1b7297ac15b1ce149a697a8d8a9c1b07749344d579aae490c70652f79a36490c6e452f5a48638da979c65f0de13d3626284b71e9a19ec7a35221988e32c491a92eb18560d6408a9220a5e306643a4827319054bbe36e82c701614bb62de85daa5d707a417783d707754ba63258634a5cf071c0e78e84a5cb06dc0ef83bb217e04941c152c185be089c0418065242648f496052e383a6425a970c22725bf073c08b92b9a572488296ed2d918bd4b6e1f18f32a5b309e479952d7a0f2089c96ac72b022a38da969c31b0e0d4a5e0359296a5a307440e78ecaa59b07440e38f8ca597037c10a52c98b6a1752925c0e30a05451e1e383e322ba4734953513983da0eea7dec2731f7942a61ae81d102e141c61ed906f83be085203dc07b20050ebe1d780e4a0b30bbc0f6928aa0a707b43984443844a0a3c2218242a0930b1c36e50358cce3fee2e186369fa71934072407b84f2011e03d804720b13dd6260919e9d631db43a6425983d201ac12c4e2982ae36be018844c808f01ec023903a9afb405c218443b89b210ea654c4d508a92fc616c85e70cda190a398c2fd22711c9e26a84528c7f16f431b44df8b86181a023c07b1e66011c11382d90c7e0aa4147923d0e3603b4041806500f61c9c0e381992152484c398809f008a32c4841911d212a137c8df463f80f63ccc03d863f1b151d7e1fb844789aa113221dc6ef1b5d01ee03d84470ebe3fec81a843b1eea2fc49258ca897e335f47fd82df1e5a3dd40cc80eb0e9209dc7e9474985561d2221dd0351e5a02046be8bf107b2412465480e90072414c71492351d62073c08b843b20d306d436e443b83be089c16f8065043208542d785ab019e03448379071258e12dc3848723233e01dc37f85e308760fbc834505383be057c8e48eb08e6300e40748730a0930f640ef903505be35f40828277226208747e9819505561d2407785af20dd1d7e223807b008e0b64824875f1e4634d411390531bca48d4738914702c2317a8a3c0f71e46089c16c8d3505520a3c13b8f11008647747a5505381ee067402090528ebf1d7c8a3816302c2388491a8ea8a53b0cd41af514785b2089c8a380392151451e0b18d03246a058468d4db189924ada3afc0f71b6235c4651819904ee1d7c0218fc8a0a3124c04d475f85b209dc8288fc904460ab404c87170e361d0c8f6875f04864a749484db1838e020407b82d900ca089c9648037000a4b2c8a38db0a5974b2401b822701ee0b640ae92cb183230ac1548199008a0a3c665923d0a621c6c0a3809f0062122c21652cb800a00dc11381c7010203dc16c8065228f451c1548199008a0a3c8ec922f01ee0aa411382d9051e48f438d809f237e137c24a52c9844e0b648548c192592)))) (q (q (ReplayFast.packedGroup 6 0x1b7c1d381f902ea39062a985929c3716a46abc4cb0b311dae11382df06ba0a4c3aa87691d0a045c1a6840b0756154c2d4876a82330b7c1138065010604641778d57019a07140f481ed1c3605847728ebf24423b9c1eb92130f3e48f43c5828f054a0cbc3348ee908d2459a70dc0831f4e39047c2872323d609cc7ac8fab007a11a403b4d5782322fd46ab91a505de4b9c72e81611d7e488470d4e5d85de390472e4d5797ea48ec08c82ef05be089c9738d571d26058470d8ebe9d270bbc72ecf851c370f5c9604d5785de355c0b08ebf1d420f5c37783c29aaf12c497382ef1d0a4ad408b8f8507ae0f042cd83591c3504665fa870d0231137626e84b70982436226ed0ed096a436a08ccbf50232038496682df044e019472c81ef06ba47dc2b882930ea647b426e81611dca12d476d82df1cb917ce2f985f90d4d137611382df06ba0a4c3aa87691f4e3a1425a8117069a102c1d586bb0a2614f208cd1a5259a0b7c1138065010639641ae91f70232488408b8161069a102c26e8fa88233089c16f8e5906ba0a4c3aa91b7259a01948fb85711aae3a4c0fc872b02ea04642ab4e93844e0b7c1ae82930eaa1da42588e85022e0d3420583ab0aa61b7c2cd4e599f1a05847654d5785be089c032835d23ee0a4c2588755236e1da48ae83a7069a1b7c742859b0aa605dc0ba856f022606540cc85150286014c68d4bf58eca355c8e5876505be089c0328bf506ba0a4c3a991eb1cb2037c0f58e93022a058c01d92430e563eac6a48195228601da749c22705be2fd41ae82930ea647b4966806523ee12c48ce8e5da3aa178c2294e59a59a2fd48fb84b106ba043c3b2806b1cba058c9218d491cb2021c7d480e5098a0bc47d64e5da59a2fd48fb84b106ba1d9472c8e29233939662d492370b26044c70dc5530815355e032822705be1d948e58765259a2fd48fb8e1b03d6355c0b18e419f4e12dc7d44e1b89621d940358e1b02c6490c7d38d490972021c0808fad05e2039270dc4b10eca01ac72b8d570972397491b82f1005249bc8ca4d579aae395a5face4102c63e323b2c7651d0a058c6e4476582be05846fe4749990601ec16f80470eca2fd46f28e591e8e4b6c3a4810b01c2077c0ee81e11e7639c47a48e1b1e9a1cb272ccbf51bca0b7c96d8e591e76077c3a44e59a5b60b7c72c87498e923cca72cc1e11e9212dc70d81dd1ce1386e16f8065010607541a691ee8e93042c10a8195036609cc69a87491e212fd60af92f48ecb011c0858c8300f62fd472c87652656011c03d8c8317ea1d9472c8e1b254a07140ee81e120f20b7c113806501060d749539097204a3afa70dc10b05be4a9406f81c503ba078474985af043206540d98e1a9d270b7c113806506ba47dc149875323da3d947738ee9098a13047758edb23aa19ec2f1832f22460a941398ed31d2600fc98a4f65844e0b7c1ae82930ea647b47b2476585be089c1ed87649cb3011c03d8c8317ea0b7c1138e5903be3f8481191a51d7d408e08583db03be08540ca82ef25bd3f865fa81df07b60bbc16f810b042a06540d9923525c2408a72cc10b1cb23f8484c81c503ba07849229078a13308540ca9079044e1cac089811702ae3afa7f0c2df044e01940419099038a07740f09245217642f425b9213247a0a3c15292031b2a09cc1558fe0a48b0b7c113806506ba47dc149875323da3d94910509982160b7c10a81950366386c16f82270e56045c8e690239a361d241398e929d433b9425c8eea9cb30b7c113876587c61d9483c4bf58216396491981dd17ea0bbc1ed8215043a0f0c922931097eb396491981dd1d422fd408582df044e019483c835d03a247dc14984b10eaa46dc71b9099204649a271bc2271c6e49a272ccbf502160f8c99583e3254a089c0e281dd03c2396408a815f1d961cac2d781950431396616f822700ca020c7208dc925ae3962812c11720494a9608591e4a33b390472c8e4d03a213048fb50998216037c8f24bf582160b7c5fa919d05de0f6c0ef821d078649146c58039258e1c2403b909508d24262922d23305de021c97e84b10b124b8c17792c0a4673a8475f519d97ea089c83c926917ea41e40858e37233a037c954519d97ea41e471b8227021608540ca92d49c6f089c16f835d05261d543b481d1078e0e949528e3703ba055c08a801b24653a860af8e3697eb042c1f18bf503be087417782df22ca3a847728dc900764b1c38492fb00ed3a860ef81cf02be395c2d592c11aaf12dc72c4bf585be089c0328bf51aae39046ca819b1c3709cc70d4d5787c6042c1ae829323b23a8497b8e0d032a09cc6ab4ea18106057c6718e57032a491410c4bf587c6042c5fa801b1d4239040af90bf1d953a8616f822706ba0744954829301be1d4c3aa821523da46dc7b2815523392fd61f1810b05be089c0328ea1255239045fa815f1d964c5c70652a985be089c032835d03a247dc14984b10ea61d548f691b71eca408c0ee81e124433b9425b8ee6a047021c10a80e500d646727b2c34d22b13a8608580df05e208540db8ea117ea1b72750c1d123ee48cc08a8e5709723972671c11702be1cac7204c8380f60b7c11380471d423d9462f8c73228e32c462f8c8305be071c8118cbf25520f5c6708bcf05be089c0419221233e179c8248ce2a4432f3c258904919c613142618cdf19a6) (q (ReplayFast.packedGroup 6 0x3ba444f88d10ad21a5c34e86f5072a346c79e88c291a32364774889f1a36230c2c28e0d0dea1bc41ca862911a2237c3548f3d9e7a1b727a3c13903453cf6040808500fe126471b84db0fae3cce2d881f10341234636a808500fe186446885db0812126a774cd1b118616147748eeb890615a2774c4831a36230c2c287af00fa15b434e86f503ca1bc417e86970cbe1b74072836d09f601cc10785b09dcf020404285130ab93b961ca83cc9db71a543184e71853a18ca68dc59d1ce221ac74988471a363b4e36e86ad0d521532765c5bd0bb93a4e04080831c3539c604080831ce239d670d88469ce338341c383b10dba1bcc35486ab0c96237c46888d91cbb1ad430c86d09cb30a741be4e378102020c1c58e2186c6211a70dc33506c93676042807f1b39383636288df1bfb1abc3694dad86360f926cec4e709313526376837e99c7020403f8ce29a37020403f838b0fae338e0ff81a09907132c27f80e4983314442ae4bff85ea0de49034bf580ca1df48e891a10e4600349484bef810e03fc0724bed80ae02ca5f3cbed039e2f9a5f6cbed1cda075c79e4bed83aa07440ec8e7497cf074c0e88ecc97bf0fd42308bcf88924a0403b47a589aa076c05d8563041e164a3b5c1e1021a4a223b4ceb508c23aba3b2c19d01311d2601f80f30887119c03b43a58b8618c20aac2db0792484c95883a48177158c813407b8cd6179432140738316063c0958568808f0a9c11291be802b011c0398ff72606328c00a8f6f02c60584710870d1d5100ee0718504802b40ec9818ca3007600545f780e9264e35c200ac03b002a47347544015a606328c791803b00f635c401c83e3021602045f781cf022e02ec00a904503be04668348214802b0b9400a40bb844609cc7e4407b87c6042c04092030366471c1628e0d208a3f2475492d105ca088c01e8117002b0d3400a403ba606328c710815f1d523c8c08583e303ba08742d5904f03a616bc82680f51c1a483c710803b0102019403d81c107164bac82282e524bd01ee0858e0d17de4c5a039c04700f6046407380bb01e203d403980e902aa3e9c6a48f85044e1d240298be705be09cc7d58f59258602c405982a5094a110c2e78f948e933c143b28dfd0e923e348ff92eb003604948a88383071602c23a4c11502661caa0f7c01b089d05560aa81ef1e6607bc3a48d8b0eab480c0d98053058e052c3a9c6ad0db91d260f792331b1607743a490791c6e47923a4c08703ba01ac17783db04b2416410a81b707861bc4205c6930db907be1f181ef1a6a102c6f2815f201e39c20f7c3e3044e07bc205931f022e16bc10e821903be06543958d948817480c1638d9c83df089c80785af043a08640ef819519c637248fe8eca82ab36b45ff81551dca057c9938e5682ab3d1c16f916502aa42ea05dc04725ba02ec08c807b008e07bc2058cb10232039c896440b81ce09e463980eb1832014c13c8bcf25864bba0f7c2df044e451c13c80e70f2a012c98940bb83de02ec3d241ef81763ccc05d811901ce01ec02381ef0b5e102c1ed871b83be0872205ccb1227e012c98741ef81760464023874903de039c5ef81dd07b60bbc972821483df046405d8bdf008e02ec658874903de065499241efa5a644f205dc047204202ec8e68047023201ec05d81dd23961c6a05dc749023202ec073807b05be089c02383e303de478c623811708160bbc0ef92b90429102e08b8227197e102c39581e124fd07be1f185af043a08640ef81ee8e930464023874901f22fb23a4c0470e921d4c08c807b008e1e9405d80e704f20f8c6238cdd022e03bc60c81b3238e11142054753808e1d2408c807b008e1d4c65880e722422f7a3a9c0bb0ea61dac08a8bf503be078413c840b85be089c65f8cdf06ba0d34149840b0eaa1da42bf83aa97eb1d4c08a83e30176039c16f82270e36085417792b88e931d247c24bdfa12a03bc6c547a5a3c632c23b5c279188d1d4e13c8c2a8e9309e4639471b81ce089c1f1821503df0654986411999061d2408c8f0502c637940b0870d1ce104663a48c8300f6011c5fa811903de1c6c91a82df044e020c973875301c21e940b08bdf1d7e3b9c1eb8ee91a36467c2f485e70ed5346e5ef84c509821dae775876b1db51e963a980e125ce0b7c113808317ce3ea47c283d71f563dd43b58fad098a179c8cf476b85de043c33d832f0a0a0a943d290490bc6448c2564753a5ce0bbc08782df0ea6058475f8ee707ae4b1c9608713096213142608eeb1db619ec3d5832f0a0a021c152848b0f4e346a3a9d2e705de043c16f822701063ea47c283d725823dd425884c50f563eb4016867b08aa4c74197471ba476132c0f682ef25ce1c6c0b08ebf07ae4b0470d86ef1dd6130c93e8eda8e3707b474985a9099607b42cc86ef1f5a130c93e8f9c83df011c03d8c830e9204645fa87530e361c340f7471ba34a4b3408782df044e019472c835d23ee0a4c258923d0e361dac0b08ee7098a13047758edb05e219ec3d580870a0a346c24580390332026a3b5c35d05be089c03280831d0a41c47d447538e924b34023807b190604645fa8e5d03d639643a9876a9d43137c333475382c207ac11382df06ba0a4c3a991ed09963ba48ea85e30bd2114c76d47218b961c8272ed1a509964b3416f82271cb20d741498755236e1da43b585a91c36) (ReplayFast.packedGroup 6 0x65c9444f1d9032021c0448f1d0f720e3c0df81f1243b15cc2d14f1d82d648a440c4bd986ca3c746f687b902d62f643f14f1d811a022c04488130ade1a8431b4bd9811a021c00c808b01123c7469682ab17b23c3a6ebc08d011618fc043802d0032375a8d5c16b24513f3e324867e9def37d46ee819919f50d961aa8ef706ca487488587e29baf10c4256487d90fa497c1ae8dd69f8b021c04582ce9df70e34043808b06460b3a5eac33317a93bd619983489d53021c04481c086cb0d5477b83651c4b442c3ff4ded871e021c04492d297ab04cc1a4436586ca0e3c9689152916b19143e6c79924250d96152927d011a0064045802b116a0f8c1ec83650f9a37b401480190282021c1ae813319fa0aa471247cd87be00a400c8141011604cc5ea86dc86cb1ee419d87cd06ca0a940468019011600ac6f6cfcf25823c2a3e6c08d0116054c3e6835d0c7e37b23e6c0c9011a022c0448ea9088a15b475585550f9937b615280870032022c01582530faa09046a98fc4916b023404588b50c7e1f54691c24123f522d60148019028249f4043808910fa22d496c8ef51a1a05746914d438482349245ac0290032050443e80d501a6021c1ae8d43078a0f5c1e888b51a7e4b5a45ac16b005200640a082a5011a021c045802b0c7e04cc12988b5048237b40cc8cf288e311bc23891aa9deb0aa4155819d1df609cc77a52d9810e022467782a90556376c1398dd49baf021c0448dd724bd35e615582a71af14b5e06b80d3011a022c044856f0ada1a842cc86390dde0fa27e7c08701120aac1538d2a9aa7354c1548fcea5ab023404384f9095534fe04680890b0a15b243ec08b10fa34fc0cc819b1be134fe43e8087011633dc0cb8d3ea5a708440df52d1810e022409781c0a573023404492b8a59b04cc09b87c8a58f0cec961c6c322e13bde4288ef725861f740b588bd10560234044856d0ade15c4286916aa58720ac19d838f256b021c04481c1255304bc1a44f0d810e02240df4ef7810e022477b87dd071e4b0c95a87f9255202340458f0b048218fc46b4f0b810e022c0448d251e160aa478652c3811a0064045802b243a4b0631f8252a57314542b752b5871e021c0458089059a4aa61f181be9def3bdc9548195010e00a400c808b011205040998cef1baa0aac6ec52a9832a021c0148019011602241398141026633bc6ed82a91bb13bde3fc808701163bdc3fc838d010e022c13982ce9baf375c1a68dbb1cd206746864ef786360b326ebc08701123bdc6eb819d1a4d4876046808b243921f6043808b011234a477c819d1bb1201643e88310736201243ec397074621f2953c03917bf12ec5ef52a5811a022c974525f810e02246a1925ea49b1adc1a84d43a49a37dc0cd8d42a4bf497c77f5289810e022477e8d2d033a3772940c509095549fe1cb83cca4fb00a40698156a4df06740cb8d368a0f0e3428352698c961a0292fcddf033a34ba926c197033233f2922c0570169490e11b82390d4d48ce7d483910165489604284bd0f3d488617281d90e45486e35c86e4a41f042c903c1df01c947f62b5911aa3df042c0f080e4a3cb135c22951cd85d60ae48e3c22b054546fe0ef82ef07b60eea8cec61d0c322d628cac6130c2e183c5a9516780ba35f2446c415081e22328b2c48f091a33fa8a3c3030795450e08680ff1a0944fe1539224a27b155423950ed855243b2890c059028d43b604c921b244942f62fe8264a17719ac5ac5099839e045c0b8503b808640ea83cd24d09d941c604582f501c9413e09483bea09b08941559224a0930b5c11282a7051d411626185e5089140ee24782ad013a0c268e08308a04b19bc186502383c64086091815687ff133c1ff500f83ca0de417a83ba9fef0de488c4fe1812e127246fc1010169230e05781c2915716d434847d78b6a174a283c31b07d9052e08e818a828b052c00d8144892f01fc28387d7010206840d1849703f6230a24bc5070fae125c46f8547026a22aa7e4c6a10bb539d610185a28a0f141c0408083071639d27d6c2f72219141e24b92ad11bd10d6081850687ff0ffc22a442b8856007c21a4fa9820602d27d3c3f908593e56199834691c715d42d14497892e1ac44714f8d8a2a14ca7bac39b06c53dbe03f808311b13d660c181c09e9b108c2994f49865219fa79ec5710dc53cce199839d06a13ba635085dd0bb601741fd842c9c6f108c2ef4e21853a4542706c5bd0c61346e34c86dc983308441f348d1830615aa45bc5c10069156e2ba855a913f02040428c188d631ac436948958a4e1a1c369481f8406169a3d7c5c10b7e00d232bc5150ad1195634e8568864b0c4c192455f87121b7224bc8d11a36230c2af84970d3a21aa24bc8d11a36230c2af87af00fa0204042881f1156125c3eb8c19116e15ac32b817d0caa1bda32bc395092e1f5c68d88c30abe0204041856b0306388232ac6570caa039442384ff0b61125e40f88ab11a2346c461808500fe383426d84f9112a227c20784969c1b346c461855f010201fc799486b8c961bc2423c20f0412039240fc81f0d5a234468d88c30abe211c36e864b0dee21ac2d8868103be0f54085821490d7021403f84db09f2126444f48478d5a1b741c7838b1c6e21ac1cb884691b30c0c159455f810202142b88585116e144c2af48d19a36230c77388b70b0a))) (q (ReplayFast.packedGroup 6 0x1bc0358069189a1174622532d80de01ac234845f26573b840b08fa2a64f01bc0348c7908ba31c2992c38d06460fb298ac06b00d24c52990c6bb0dcd43de287916890d34c841aa876900d245f487b88692647117c22e8ce8a643201c0a9806b0db20d5476190f781ba036487b531f8d7218f437150f78d8a16623b4c0dd01b21da42cc90f6a62b4c4498a8c2500d601a498ec15d187d4c56035931100d231aa989c023002e051a988d31102c2058c6e253119bea057c73e530f98924c360ae8c2ca5df057c76050f78a964bbc956806f00d2008c00b930921ee335c6748c77205e14c4667814108b20e3c98150f7a61a0d5487b530d80de05847da8fa108c24c2e0a98806a5df1aa403586dd26124bbc76181611f114c2606c80cb043a0e3c10b52ef80d232d287bc06f00d63bc476f8e8908c24c0a817c06b00d24076625901d18ed40b61aa821ca03b057461748c3996a3b0c0af8e3a90df21bc816901d0bca40ba437c86f21ce179c874486f8bd217bc87b486980de423a432c39d22f120561c888c28ed34c243b486c50db2200440a82030d8a0374065806f00d601a4445815318923114284844125ee230240ac6c50db24c244008769102a21a4037806b00d2215c0a992ee902b1b1436c930910024b9c97b886510de0374065806b10ae14240a9861b1ddd200640a820310014c263b480d901961b1436c821d01ba01bc036806918ce31e463a8c710bd24c2440e92f70a114c2636280d901961b6410e876900d201ac0a98c349b7f01bc036806b02c2058c6df8dc70bd2373a981c88b0406215a3b4c7690a954bee0b081631b954bd610185a48ed3036406586c50db2087406e806f00d64bd428492f725f61da44608869103a080c0a98e8b08c23a0a3b4d2fb01ba032c281850900de01ac3b4930308823b82981d2fb01b2032c10e816100de11047d1476981b2032c10e806f08c2119c3b481611f2614c497ec15f1bf51da623384610c2201bc036806b1dbe3a0c7718ed10cf61bbc21187691d920f2443252fb81b2032c10e806f00da01ac4458857100e224c10181531cee3a2c2f48e82a5ef01bc03686510c114bd606c80cb043a01ac97b92f51116215c403820302a63a1a97bc06b1dde05847d852f581b2032c10e806f00d6118476e92f182c23e7a977c44118894bae1c383e8a5cf01bc03692e58b76181a971c13722fd4b86316862f0c014b7e16c919ea5bb1bec94852db87120dfa96cc22325af0b9c94852d389d64b46931878ea583135c22a52898b8618e292fc0e101a20872914c65b238b170c300518f894643b61fc84889f4f04540cd81728e67158c1df417186ba0aa43998171000a00447d347338e6646dc91e8719051a001c04c4ffb81623f661c586dc9f5b15540bb4fa785ae43b279bc06303ae484a12ec2df04b93c4e09381569e1f06b40a54f0b8eda190a3e6c7cd0c8539ce0d7814a9c4b084c27d85b09b93211c2d84957826604dc4ab47c5826604dc3e248e180d64712467c16b0ab122ce1c386dc915f1944453c6c90de1228e35986ce913b104c294868b0ba921f60ef9070901f16f431f8fad0c611fce2dd85da8fdf18443eac5b50ba11f262ee85db00ba3e9a3e1c391015e0b3a3dac05701711ec6046808b1ff511c6046808b0c7d0a2e36486590de504d699080768127024c09a8e2510a1050e81f8d910552417209ac365012b11c48be4093a4fa203c0498ded012a0a2c3da808d00520064044854702861fbc287813502a645ac6dd8dc90ae215542b687f285170d946f6927d051602340168019011618fc3ea85470f921f0c218815308263aea145c365119e37b493e828b0aa605ac04480290032151c0a192890b5e16ac3d88f369033023404384aa8f63032400c8795011a00b404580890c7e375c00a843102a622ca145c365119e37b42a38dd7051511c6046808b0d3618da145d27d010e00a400c81430516229c44e8097026a054c676428ba4fa0354069808d011234fc2b683c50b5621f20b7c13522fd02560498ded101e443c1b287f90fba02540b788bd2572375a0b7cded0fba05ac3fc808d0032022c01580890c7e235c31b85c311322384308825304823c4a04ac08d010e022c04488a3012e18fc04a918f1179025646b88a301aa034c043802d00324ae469f88af08660f1447984150746364a049d10f10320d947398f0b11464ae445e87f90f620234043807d0032022c01580890c7e235c12982411e1e35447ec8fc302da05bc04a809305120a2c238518f82d634b2785d2b9117a1fe406b80c9011a021c00c808b005618fc31a88d709561d4c284838f0cf61f74129816b04823c2a739d10f1032203c19d88af1ce6023404586370b66170c34886c111c13c76364918e9ce70234044850d0a2215bc45e4d6d855a35b2737c3290d09345e27286729167021c0448d17113a22042aa8c331ce61194737481986ca22cc2b88eab17b22062755c08d011215b268bceab1a3a123468b4eab891e124476a48b386ca203c4598bd98d8a45f2459c36524fa035c06a80d3078a166445948cf81aa00ac13288bf8d8e45f2459c08b01123cdc83e835d02a63aaa40cc819116615dc45f48198ae615fc467481389ce1682407c365011a02245ec88191e3a204c95c880f245215c42b65229810e022428785a303e2149c09781bb0f72) (q (ReplayFast.packedGroup 6 0x1da42f484c11002017c1398c3d05b24b7c29b872523760cf439e820507920d425edc06b00d222a45ed932f18911d0e38b874304852f6e3b488a900d6117c2308eee91531da4973845b08be118445490d50ed24c8c973876908c2116c45485a917b54b9e3b492e726474ccc2a852e791521da403493550b5214e4667845919d140be288852491534c8c40087690c124c9c463815f11521b7499c812f0aa24cb40348c750b5214e481748a9918e009c00b843111524b9c36b854e915301b40349349115217a464991d318cd22a609b88a8a69301a467391d318f14ce62a393338a721bea993c15d0c114c8e304815d26461da446386dd08be4c2499353238ed2117c03493270b5614e4991532d87be0d5a97ec5a91c814bbe3248604a21b15940c650cb86d644325fcc08100fe020c06d80d900d2008c0128bf9181230441b982a30722062a5fcc081010a032c0348017205a48cc2508c5e97b714e486b4bcb918e2fe2400c609025e4c54034876900d6200461f8bdb08be474c977480180d218240af8bcb025e4c548e9880119652fe60658017094a2fe27e4c15f1d792fe691986dc8ed32fe446386090ed23f248e990caa5e30f1c1ab50cb82be01bc03590ca97f33f243b4806f17f2474c6df525586060f3a8e9c5af267136fe6df846508ce438a5fec2730bb92fe603788c717fa119c5fc4fc98c123f2409792fd0ed1432e76e84691dc140b606c80cb0046005c0d892f101613f263b481630c112f1e0ce80eb01351da6034806f0ed233545e3860900d631146578bcd02a605740a88c710b56335c25b86dd00da01bc0348c8f01b60364065805f004a0f7c10a81b707160e4460b82a300fe03bc92a8ca08ed32f1c034806f00d6311430485af0ed13336350853297af108c7e48532978f01a40378609195e01a4037806b188a0364065855102ba40b4638476982ba31c2304c0dd01b6032c037806d00d601a402f8023002e00943048bd7265a1da4999850309162f1c9a48cc9188a323c61481d7267231c436e90cb199a050460b8195071606bc03f80eb008a026c1518c5d0e26328408b92a305be05cc2be91d2a6672f5c996806f00d24d549998cc8a6ab4d04668845719cd4cce66a846319b11da69968bd700de01a49998769195d4cce996806f00d22f1c9aa93331851432e66690caa6674ccc36e534188ba4d025e3c0690046005c3568147178d4d563048bd7265a4d2629c806b00d2310c99bc45918994cce9ac9313071e151c1ab532da65a119c9a49355266616bc99b53598046005c0a0535782c23af2999d32d08ce4d24037933317fa4ce47d15333a65a119c9a49332a6ab4cb42338465269201bc8715353855a0272996d34917ae01bc9968dbf9b7e4322996c06f17ae4d240358ed117f24cb40b093391f254cb60378bd7269201ac76885af26594d460b08ed8a693118422d860917ae01ac29c8ed897af2f5c9a4534f80d601a40e681d718694d2603493490c1201ac29c934d983a11846e7470588ba30c2277c70509dd4d26037806926922f5c460ce4f118230a29a5c1ab04294d269a58bd700de01a42d7806b18524d246e3534b97ae231c037806b1b8e01a461486dd26124d260b08dfa999b008c00b8ccca68f089c8cf534585be41329a1c5e725b1475616f91d4a66f01bc7d1933380d601bc0b08ee0a5ef0a1488152f18712062a8dcc2ad233110fe16c8223055a10fa865c0cb002e4cca21fd1b9013a10fc38b91ed25213b5e1dd8cbc999b0e440a048c7804e005c35686ab0861182697b860900de01a44638ccd0b52335c674845917ae333a666c609118e3b5c66690cb08ae01a45eb8cd0a19718244638ed7199a01a46734ccd80d2117422c8bd719993b5e463860900de01a466a8ed708c62f5c6644ed7918e01a40378cd8918f4bdc463845b08ce11940378ed70b52439a76bc06f00d6438476e85ab25e1231e30488c725ed36fe23490cc97af14c498948c78046005c8c8806f00d6231c22f90cb1da216ac99648c7918e434c76a85ab02c23e5a463c5a90b5e3b5c0b08f988ed332dc22c8cac8c1301bc03487691852182472788c188d2394a304c769268601bc72880dd01b2032c72985a90df6231c28486170c1223023b4d34301ba032c3b4845f08b611845eb8e611cca16a42849337118236fc36e476980d230bc97b80690b521da461653438b3a4bda9a0c45919994cfe2dd85dca67b02048e9533b8f021d1a99cd3090db936fe6df93091c014cde06e80d90c1349cc2cc46058c121a6c3024bd7804e005c35686ab08622f5a99acebb02c23e02999c1b901614cc681c82a920ad1a263448f030336351a344c19d032e34ca29ec68f0d1214f2996c1611f254bf6037806b25fa3a0a985c4830c614c0e11192dea5ef1bec2a852738d924bda746d27b08e539de939847298430e2c1e04c0b981630846028199183d302e73b8c0b0336314273bc19d032e3022434c2410bad20060378069195e117465b476980de01a4618845d18511bee400930b265a200406c8869019608743b4930301ea037406c806f00da01ac7448e8b1d0639dc2cc84b50bd21bec5e78e8d25212f3e0098007179d3a3617382e51d1a1bbc73f532d9002036443480cb043a01ac034932d260630d2996c153100e200606c8869019608743b4932d264e4cbc0a98800a65f) (ReplayFast.packedGroup 6 0x51661c5945906fe077c0de546386fe0e04045945ca8c302240458380a8bf0324069821d1e19517619f83410069516e1d883e6a8b306f40e080ff0439515e25681030a11515617b86f2a8a718ac353545187621bd2a27c26922f951362bb85a0a12f1aac36e4d8fa12e421c2488d8ea553143434792a8a5cf15fc973544b8c0e180ca24c4d708994aa69548532a88f05a42ae53a38a264e8aa22c4230fe5510e3558fd8a88318ec33a543f860650f60ff83cea31315dc8c45403855a0d2a9b3c6b90c7a500a999c38726ce4ccaa1dc6ad116550e602980b0a86f108c2ed543585ce467aa19c331069150c61378604a85f014c08080b0a85b1a8c1be542b8266068aa14c3f9284f016c21745c18b82091c2ee54258eae1812a11c0f72605508628a941f80ba507602c8532a8370e741e553ef85fe4fbaa0cc7990ef9505e0a381c2a82b017421854138d661b4aa08c241220d503e20a8528a81b03fc058540b8d3e1a8c30054098a72341a999c3b12665501e3cb877ca80b04e429554038aee1b8aa00c18707724aac2b540c78666031a9ffc32b0d0922de2f085dd084e22da8c1c395230548b69168684a4131af41ce9208a7fb08f42ee53fb8ace1a9a9fcc38b25594fde19580e4a7c30e2c0c193e0a7eb09049ba53f389f216c29f8c169072a0e129f7c1f1079d4fb635488b2a50f0cac94353eb8d8a1bc29f4c241068d4f9e30786d0a7cb0904964529586664a529f1c2411f294f862b593df8d2e1b7215ac0970569126e04b849aa7bb0ccc9eb53db85fe0b2a9ecc2cb059e1a14125810301654f5e11e8346a72f131c9cb53d58a3a06242b553d38a1e4f4620a8524a79f15dc2d1537387f24dca999d3330de9222e02f888aa79b020403f8f46a7170e349c5521d83fe48729e5c6bb0afe1b9a9e4c1fb0b4d2f060468bc100694f1e0fd892ea78b03841e14bc187f22f029e1c38d25594f0608e8140887f03b421f4bc1828214ca5ddcb61178218445dd53bf826e485a9dec31f05a54eee35e839d0dc94ee6018801f028d4ede27c867ca76b0c9434053b38272454a9d8c6c90c154ea620393a8a70708e49c153af8c26228a9d6c3950dc94eae0868508a7530fe42ed536787624d9a9d3c66b0b4d4e962da8608a74715fc2ab53a183fe06929cfc5b50c1a17429cec6a90abd4e6e14082b904fd4e663638600a4af03ec92b539789a61a029cac0df04394e4e35f8690a7230e6c55e538f8736482a9c6c41322c54e2e18d82d2a71304e444a53878d7e22aa9c2c4f90d094e0e11585dca7030174257537f8272149a9bec2510bbd4dee31e921aa6f3076c0725377847a0d2a9bac13906954dce12685dea6e309342f0536f849a17729b6c05f0f81220e02f8882a6d707fc27485a6a6d307fc2d353678c5a1bda9b2c6c50de94d8e08e8148a6c307fc58c421b83b6086a9afc31f0d094b4e07a92d282e30b6c0b851ad83a246b28fbc1d123ed470e07691c282b3020c0ac4d798c1e228a6a9cd791aa51fbe20887eea04b03ec812522180ca488203dc4c300f540b626d902c8e63021c398535380864d4a9a0c46126813eb60e98faca33b183c8ce505181de4142907c2ef241d0a36170828ca2bf03dc8af535d897626da3d6c2e30f592f2e2598bca8b2f079c2cb510d83ce44325e3c041178d4d6e30687d6a17b0bec85e525d83da4972919c10324651e9e07487a6a2b70e1c8ad473383ce1cca865c2f5219502ee0f380baa0bf0bcc82f535980aa094a9aac2790d054d3e2f78bcea693060c2b653398ad61a941c1533789b20bdc07253338d3e0df2997c6b50da14cb610885b0a64f060c61a5323a2fa180c30084d5256e09a42ef530984820ad2973c6bb0dc54b7636386d8a5af0ec437951d38d46181a8d4c103016d0c1e1538306979f2f3c96e425d844e09728cac05902912ae630c8613157144a630d86150c3e2ed2816c45f1b7d3c5e306861b0c322d6a711cb55232a2d42399c12b0e651cc603480fd0e61381e11182e504ad30de03280671e2d30d628a856a97f3079c0a54bdd8d4e405c5edc5c700692f2e1f9848d08e510661e283c3070e0e0a024c04908c6173c20c459789a215942cb4bc98b92120431848c783d20f0a454c22904c9200614e82ca8f8b388c61282751c0d1da616d80fb0ce244a23b2c0570161182619986908a6f17bc96b405f80be22a43b4853708b61f1436e45379152017c034806b17921b7202fc8a90ed201ac034805f08b64cda02fc05f261201ac03488a90ed2182406e80cb0a6e30d462187651892140c5e5848b093e301c623804109760fd45e387130efe11d23b2c8a9265d14de035845f08c23bbc23086db00d6474c29b405f91521da43048bdb0eca017a3e2c06b118e2f723b2c4610b5e01ac29bc1631d15017e5ed85a90b5e01ac03488a90ed218245e48c3518964d3c36e853717f2017c6034537898201ac03480cb002e2f2c919902d1886122c2508c3307e2311c08a81970aaa11cc8d4817280bf01ac03488a917b62f243b486dd0b5e16a4625934f186a167430480d900460104075819d189a1164621805f054a0e441c487650f8a062c389852d18664a8c8fe8fa7067b1554623405f80d222a4035806d18721da42f484c11792200406d80cb00be30dc1119303233e30f417392f9065e19ec627405f80d222a4035806d1872))))) (q (q (q (ReplayFast.packedGroup 6 0x1b403585e50bde3a92779c06f00da01ac7714ef180d617bc2f48ef29d471b2446e882702a61a4c34e86e91d4615cc45c95950ad53a8e037806d00d63a8c76f85e91de1565e44586af00de01b447795970d961814accc63b0dc5565e2bb88eeab2b036401188b30dba0e3c0c555938aee20b2ac8c1390691563e29c9006ab1b057c0ae8c78ab17192c7065589864619fa72cc3891cb1561e738829d2859486611192191c0d409616e9024aa5715c4a955585815e12b2398c1ed0e6120061c48800a6a703b49a9443f80ce10fa8eec2d923b905560e58154a6471b1c9915403a8060f3a188c321062203922e2c5c50899560e36286f105fa4d92ac0c24d267d55fe356854eaafb1b2433286f2aaf7016c21655798b1616c2abbc10d240155d6109956eaae70f94ab8c2f123dd55be1da83b301c955b62c285b0a8b70e1ca2d556b8aea45e2305c63320be182a7e1cfc32ad34bb4211854eaacf0e6c3725565810e02342565563811202342b741b183621b72ab0c4830add53fe04480870192034ca7f546f8d3a1a7c0964427884e51ba7e1c6ab222e3f0aaa5c0fd016954ee2df84210bb505c60768170aa5b17842ee85bf08594a9e07492a6aa530324a864fc39f864bb261ec16302ba30f27e1d53b2a2e3f0cab286852a5213fc27b867f288617042de95150c9e1774a969561047a558a7e1d53b2a2e5594a2185c11f8619fc342950d0b7a5454919954b021a176c88d95370a6206040dd4fc3a8861aaca9d911528be3f0aa8bc42928dd3f0e2de85db0bba1084214823d048e3f0cab180350a62545aab2c317065654eca2185bd0bb617742149245047a091c7e19523090a5584ab1c05f23f620daab0d2b92a6e03942989339030207840dd553ba88654eaaafc0d30b3155762fd86a6aab70e3c10881c2aab314442944027802e009c2165459a8ba5162aabc1090501555628a8519077d5166a2c8034aaa7033c9ca555183b60efa890c1c3037e0474890554f80b6051aa93d527163555360ef81baaa97032c06e850282ff00d40bf9462aa93138ca26531d9fba3644155903e98d74c44635931d1849551e21184aeaa630a9c1e5552f8842145c29950318c9218ca7e1d5232a5e54b411595309adb40c46b68fc2aa8b41d484386e1211554de0469536aa8707b41bf4989873a0e6c4c4533983024ce2aa0c2eb05e218caa9dd53b1d9554fe17582a2a93b0334a4e4fd7a0aa36141568fd6aa7b01742ed5051808a4142a9dc5bd0f92548aa9cc1e5077d54de1fc8034aa6b0fe4a99d397091154c607182a2aa5f16f431986370c9a54b69d48488aa5712f426e4405880a1222a72c0cd29c954a627c8fa882f305e40de81dd02593cce35e8f32aa4f2b241cb8a74aa4b0e6c1e655238b7a383431b822b2a295486289850f16f9544e0be856aa8b304f40bf9458aa1b1a14a89867eaa0f541ca86551f873627f2a8ec1270d4d546e06780cd0781546622e8469195d545e0c09474aa2b18dc32782a2a48f015c92349e393da15cc4f15513899a140aa88c4cb0a05543e17d8264aa1b2a141d18a1eaa170e6c37355098d961a9a53dca7b0746284aa83c39d073628325b9cb6109c62dcaa82c11f02421a9aa81c1df0781540619a8333140953fe10e81baa9fb16f49b754fb87364dea99cc51d0ad50ebe1c885bd053a18cc9b983af03064ce492e8380875f0ebc14e8391015e093416853738d56452a1d7c29d0b7a18dc31984d326e612221d6c3ad075d53e61c880a506420b3aa7bc05501693aa60148ea8a9eb054c50754f3830615baa78c0cf019a0f0aa77c0cf05de0be4a7544ef896613baa76c3f708a153ae140929f04f52efe3088bbea2d315fc8b454e985de0f0a8b4c51322d1537e20a94de9d5300640a38ea8a9cf09044fb54e581a2166aa71c39d26f553861c583b902f60dfaa6fc4131651537620a8413163d51561db945506f9536e27d84f301c953660978ef4a8f71a8428b944a97b717145ed45c78b8e51eaa6bc41d0a65535612094b4a9a715c42d154b586960d1c097868d296a14caa68c20302a639f2a67c3c305fa0be430254cd8c1e1f5aa65d21f09d51b56883902f0b9e1b52a64c651115e19fc82c867ca98f03ec33782dd233151fe0b4947e913b04dc44e54c58afe2daaa61ca4d073a2e72a60c3330d861a42a5fc24126b552f610194bb89ce169aa5cc395228d52de09b834aa96b10242ea54b38ab21a3c1a3547d89d219cc31d947d27d551061819147072a51048b654b185ee45b2a57d16d09b24d92a56c58d08f615b2a55c4d10b2549de0379276a95300cc28f54a7840652962d185711dca4d92a51c18328b152867de8454a93f054c51b5465a8ca15baa4ec0e10a054c8e2dd9322a93718ec2b893eaa933049c227549586065252a4bc6c90de5525633b83cb0c760e548b6549389ce513233bc3030ced524610193cea91f00740178146a91b15c41ca9364a917015c0e0516b8a2615cc8b554898666520aa43c40f0a4952161818674a90704dc1a4548181a21662a3fc12f037951f62b885a0a8f7098430354798ae21bd2a3bc571115d51d60de81c101fe02d2a39c01d006610b2a38c05104f951be12785e0a8db1af437252df8bde4b7a940c087011a032406b9280912f017c8878896a8d71134302546989a2134c9f554678d6e1b42a32c4d10b31) (ReplayFast.packedGroup 6 0xfb469983dd07a230a46168c2b1846309c03384b507ea123c16d8e8c9a67058497d845f1b8d34a60ce9153152934860b08dc69a27062c5e0c01b178134466f18de708be307a1f6c3ed2046377261bc1eb2391237646e8c3d18451d866dd8161183d0fb60f88c6a800b564c00240c181060204694400583e2569c08480fd0a62556c2d8875f020e0f1c2ce83ed04e209dc00293550c0a30dc06087611a22072475a8eb31d5e3a6c2f4845d2175344603f8d111c5638147168e151c4e12d411185e9286934460ce815d040a3ad47578e8f1d361cec2f491ed25b11d8675b815d1c5d03060608d1100ca0b643b08d211a263952690c19d02ba490474c4d139cc6384c25a91e88ec30b64032807f1a26130c3b091e91d2a05747074d1385b20194689819d02ba49047484d139c16393c25c91e89a2334446898e1902ba3a7a689c2dd00fe019c26191e90ec23efa688cea702ba387a3b0c2dd232d030630280c30392348406090250cde1d8468987931a2213c422e8ea49a2718146e38ee3033a25f2060c1c901823a546898dca9a4307240608e991ba2344e0ce923e9a2317bc33781f312f930de3028c371a220b646998d13039234746908d1f0cde11742f78b589a2333d40ae8d109a27344c25a84c31b6934ce68c815d1a01344e6898d0902ba347a689c5e9092e2fd4981845d1ab130de6898d7b1afe360c6c08d5f039212d422e85e505ce2fd2002c1f12b4e04241f680fd0a62556c2d88107019a1ab40028c371a4b0f4436e4d0d99f233cc1488cf6986f014413b83e9070e3b2c0c7818b0aca12ac5e0c031085d00160f895a7021201441f685b104ee14c4296810701fa0f1c2ce86ad11661b743428c3707a22f0476586e90dda10bc24584ab0c5a343469281c70332081439c91b10e2a026cad480051c0642a47044d259bb637641488dd49a1b06745e387190e7a08140ae81cb038e39b261bc1f12b4e042402883ed04e216c43af827701fa14c4aad852d0a8e041c1e386ad11661b7434283d117821ba43768ecb085e12ac3168659202e4b1469b8c371a1a34ac6998d251a52072425a95aaa58b065c0ae8d1d1a32347c68895a308ba388a80bccfd19da33bc67a8f6519ed1bb601980310dd92f0606880cf29ca199c2b7933f090e558421746ed8686405a1f6d5a70212041c0f885b107da0e1c1f580cd019e4b14ad3810901fa041c0f8852d0a6201442d895af2b660fb41c3838d07d6556c06680cf00d21ab45e0911924861bb41e24bc18c661a8c2e5812d178156ce0f883ed070e0e341f585b1019e15bca7286ef2b6308e431a55af83e20fb41c383eb2ab60334067818f2ada0f12ad6c15d19f556ae04182d7054e466aad4c1990086026aad3c0510f2956961c892ac926325b41018930ab4717a4ad0c9430c3625f2acfc10503ba0872acec04d028d566e082821cab27472422780cd29a7006c3ca54d18bce4b643a6879b0c452fd65fa8449001e004c8cf5479a8f22c240fd8936a8f3080c0fc8972a72f16142b549a39346274688789d093a712cc27649ad80ba094a4d1c9a3139652244c743a78d8a0d441d3853e9347268c2a389cc9347263c4d186d706aa26b4101920913a64a168bb839529a61bd24d1c6a917b2274c4c792e31396151c4e6920b07460e744d188b3135949462688488a42b041410b51f38a1211f42565169850a4a72496d3970c9a18c2487c4fd23e51f4649687d111fa243c8b4896f250a25c490a92510c3225b499f896aa50b4b741aa917d12da1a6c2ee896b048218347ee5169921e3b2c4b583290fa245a449f86110c3a25b496e8970a2d323f490a897106aa45a414187072639243e11e8f95121d49463099214a49b443c4b847d1871a0c6ca7e896b0fa225c490a8d790c3225b47e7896e8fa31f4444592dd06aa25b41f283ed072a077c9bd896f0d0a19fc17e9576a2d34b741aa874b04f53de607d84b723353a8e02e9536886b128421a4e898bde179c8484dc383b6062a6dec0fb250935260309250987f123402448ef822a071c0b94239854608e431848dd82c605846e148739ef23dcc29c8e7a905b16f431947678c9619fa0fac64b0c65037646e80dd03ea054c41686fb0ae21bd41ca86c306660d421d3c39528f10806079807683eb037436f88dd0a9a07d40a986ad221e44546de41f582a6017c44580d9019601b40358069043a0d5c98a8e7d187e3a7409785310666080c0fa82011d7621cc01f924d22a60b941d392630ecd237602f880690f304bc7c640dda21e0372426c23d04fd209e2e18e7081bb222c02f80dd1d461bea06ec82702a6037406c8599111623bc2a6884d1b79209e43c88269173057c0b18e8890f3222cac986fa909b1aec90583a3109a4c9c8b488b8905b23748878879105a1beca6848d18d3e1a740c188d107163522a68c82711160364065806b29a120b646e910f10f2222c06c80cb00d620b441394d1843a0d5ca68482d91ba443c43c888b0aee1b1441680d9019601ac10e820302a61b5c73e4879911621cc37d86c50aee21e26fec39706c123766fe88dcab2f04e477a4361866a0d82779c45b21a93bc602f8ea291bb222c02f88dd0df61b14751c577113536f644580d9019601ac01180170fb2050410b81fb026636f246ec82702a6222c036806b2b2e1b2446e8ea31de6566c7788ea6ab37)) (q (ReplayFast.packedGroup 6 0x32f4474835d10a222cc2af8877065e1fe41818ca690171bfc40595631037035c069859a90170354069808b01121a7435291c510161bbc20c480b811231740458ca1197a0e1440546ff8112317404686fe90170d7442847e38d8e45f436392dd0fc6178c0448c5d0116328406a80d3003200ac6478607044e4754351874723b2202c6408253054a45441468ed69017022c6508227011231740438c1701aa034c1559345051a0d6476b47e381a600a40ab8c4501163284043826d04d2329c1668c81054e054c3f1409581a60324016802900324f6c45e80951016206c1aa8157188a2094638821d25aa10ba412c029003205748c88c289037034c014881b01a600a4306815711ae2092405c087182e02346698cc9092212b4405481b82ae235c40d480b81a600a40ab880b11af054c62248bd91ae184444c46ff8ada1bfc45e53db81a600a40ab8c4502a620829bec03300620d0a666c423199a38da9aac0350312518a9a7c5bd00620a741a08e710c7e4544269818909114d36214937ca6470a741c4880105a204040594131867204c41a452cf820a4a7a962c5711dd54a2e77d8092a4c71aa4abf524189a615a291fc565226947f63468346a3e3128408184c70a091f463e88972a3d3088c8e7c2d92521470e2528beca32f08ac75150bb891e4b4a818c97102722e1a80bc13712b93efe726867c9e53170c3194f018c9619f4709867e9d6f4024762834d20fd3ace1d894af26ca45b41c38eb29d6b0d546d64eb3aae6516a757c39722060f2c14293da9c3f4b7436485c30cb238bc70f86330de6098c1b591389d4f0e5c1e54ea58d5a445a74fd50500693a6e2b085929d3319642e186c90c053a561d883e49d2318ec3394e8f8cb21802746c01d259d395602980b89ca34c8c9f54e4d89b255c2717c65927d538b624193489c4f079caa14e1f8d9219643014e1980c2018c0338c44840b167c1024e158a2a5582709d3eb20b245b2025c04b2a95382e02a8fa89c134fec1c14de9853a0e041be86a3025234b688686369a23170c81845b79bd23444696440d855a004c00487470e2a1c0c9a982430b6e10342e84e058942014c7d44121823a04842b54e038c920e926f4c19d1a593776172825a9bb717a45fa4dd58bd20b948f84dd1a39e47526e6c08301023ca2541cb1715060e8c50d4dc789864d3a6ddc0e900ed36d60e580f90e51360e26484529aff55bc37a4d4586a21a3c2a04d319a62066c0cb8d449a6334c40ce8f009a6734cc6804d5f9bc206646fc4d339bf606646f14d2d9a82065c6964d1183363bf261ece011a1206646f54c1f833a066c78448ef91ae09043fc474380860ab43a19352800b14c400247518072470a39cc02f028111be016842e851316f414443ddaa0a050219ec11702e50a26aa0928a850f0e3c0df41f3a4860a8a002c3dd01d600140f9815d183e1ab414385a9186e07c41e3859d189231ac14481cb1a4a3102144c04101d6081439c91b10e2a026c245848f188e134487685530aca3e9c61942878a5a0f74075800503e6023caad80410b3a0f1c0ae8c1f03e201fc35685b11b620a1c6258c4518d6073403384c1040a1ce439b91b10e2a087c3cf8099051230cc19e846f18761cec62082db25f2237239dc1e506f201ca237c2e1055231041eb88dc867b073488d92f90aa630f42c082db05521b7c6208bff18750a26625816911de47f419e428783e216c46d8852d07ba03ac00281f3008216741e38c1f00fe408c8fe8287038e081439c873723621c5447787510136026423786ff00ce0a243cf46ff99ae1554669446f88de337c2608cd285130a941ac82d505121bfc652855519451bfe151802f089d0a1e075800520460f7460f804103e601fc1e3859d0d5a318c62e8c5f039a019c1fa82050e761ce439b8715244a026416a82a51b761bfc110828718aa22cc1514c1f82c60f760f98c1f0a8e34441ee81f10b621d7c61b8d329a43398422f8e5287bb03ac00281f303e2307c2a38d110b621d7c1ee4d11811e556c615d10f128d307e2d48c1f038e07346af90231bd1307e075800503e6023caad8d11183e00e41e3859d040a498c39d4c1f8b5230bc2968db1185214e460e9023183e30d48fe8c2b1279344607580051a22408c2d48d211afe348423090231b6234a66948dce9a43408c6d88d209a2336c40758005011e556c0f983c70b3a34440e382050e6e087c6da85a9186a39442a3911b1c9a12f46c14db5878e03ac0f9859d000a34440e382050e7246c46e3934d022e05cc2a9911b0b5236d26e3c3c701d607cc2ce80051a22071c1028739236216a461a911b1b6a05cc6ddc113089d36d66da8461185e30ae2aa8c2a9b6b39942aa8e5a9b0715544b386b10b0134466d88d109abf07340e48dcc9a53399429c8e52984f154c0c64705a48644620f9cc2701d600140f987050a6236c46949023033a357c690cd211851357e6af8d7f983a14e46174d5f88c235660b08dce9a5306640ce8d11983e378c2308dea984f16a40f94c23839639b24d0c2e50f3d1c16356852d0a8e22cc8a587050846443c4e394d516a91c160ce870522a62a1a382c09722a626821f6c0cd01c214120f9c0eb000a1ab42a38531221e07ca1eecc290e0a30b20f9c19d03e216c43af8199032a03ac03f88b30dba34a468881e72046063c2a9856503e6) (q (ReplayFast.packedGroup 6 0x8681a86348023004420c882b00422f543ee40218022106441580d30052055c06a875110ee0d5c0108f0d071621441dd83970ec33dfc0b08eb880430d5c43b882b01a600a40ab876100420e2c0da8851072e3ae43d0c15f1c610086010802d00320224a318851072e054c75c47619056034c19980d507760e2c95a4751832a004420c882b01a600a40ab807101aa021c045802b078e1e141c78f0d07b20f6c14082650bc61d8481c90571b120b5c15487508ec30044046808702a63afc9538d14883310643dc87a10ec222141c58f0c8ec3034c0148157019200640448141042a01c43b0815f02c639a23d0c7bf01a600a40ab87b908320354064801901120eec3d08141042a206c96688b90fc21ffc0af8e6c8fc30064014814110aa234c3f0481b811a021c03e808911ae33bc6f28ddf1bc6374c074803905c2072c23084bb1a911e8606a841901a60eec3df802902ae1ee40438019011222140dd812f028e4ae445c881b0f422154418839702a639b23dfc0d30052055c3dc841900e2021c04487bf110a3c340dd838b025e236a3dfc0d3019200a400c8089028208543df81330ec31d846e947ff87360e743ff47b98832035406980870052006404487b9110a3c340dd838b025e051c1dd92b91172206c46d87a122a621523d0d15301a600a40ab87ff10860e743d048dba2a620d245cc88126c9222635e83a322e1221620c802d0032034c064821d0a8e479c40c842d10b64b8c442485b88c236fa3dcc41901a6032410a87b888330354069808b01121b643c2869f0d8a10623dcc0d701aa034c06487b9259a238495c8881011a057c0b188b91d0a3a0c2aa88888f7300640148141011a021c04487b90d12455c46d846110b60354043802b03f233c4074803917be178c2f482651bdd1ee677a87b891b7034c014835502ae4c42444c4611111235e0458df102c23702469c0d30192022c044819503f204cc10a8dd31be20d746fb48bd8bd254940b08ec89103035c06992b90a8e164a436c5e919b50046238801090934cc46c446898d1234ca3f1c7e3109230341538c1290930aa41558c7c904b16ec3638607289e4cfa410c53920ed1e860a9857f1d991e1e13b85dc8f0b0d944124011819200643ca80108ef308f48fd409387620c6c049443381aa034c04983ba851b1a7c8e94175803203243ca409599e6173c67f4015811a022434e856e8023004404a8175086617a414688e510420354015826501ae034c046808700fa022c04486670122005435184bb083223a41c2886d10920e74a928c1518b232740e380eb05be4d1a219c0d50056099406b80d3011602246448c53051a199c04886a308323234474838506ba20d43ff839d10a90a36046808b0c6905d606a802b04ca023404586df02ea0a346448c91193212ec1fa85e505c6191c46987a125d2474446d861b08910a3636f80d3011a00a404585e911a620840ab828d02a630ec6238c4f05be12ec1fa8647283241120bac1750bd2234c2f4882101a60234014808b02ae0a340a98c3b188e12ec1fa8dd108910a3630d92a511b505d601480d301aa00ac132817502ae30e20bac0d5005609940468c9107ea12ec0438c0f0112314c0458c8900ce035c0698117039e14e464a86ef191a0d740ba85930aa605dc39a878908f105d62d485ab1926319c077819923590246046808b0c6d004606a80d30116022437f801101221a7c20c409180221bfc06a80d30116022404881750c01024637f809101ae0354046808b206905d6351841881230a340ba809100221bfc04a80d3003200aca678efb25ba23bc129853919090a3637f801101aa034c046808b011215bc35284188123178c04a808d010e00b400c809124fa301c62381750aa64ae41468c431bae10ca146c3f5097611642488e77089105d637f881a812349f42f18095011a021c0168019011230cc6038c4b188e155426081d307ea024423987830f0a47448db84491f4e116460e8c430a6210c2048c08d188e021c603802d0032122c248842f1885004637f809500ce0234043807d0116022445e927d11e622045f387791866301c61d8c4b188e155426083f508f20b842aa835d0f0e1e143c4923d236e1ca47d68175012200441464881a4fa23cc06b80d310364ae45e688d70b32022c0468ca3010e30440168019086216a44408c9e91af206c95c808d010e00b400c808906ba302462f88d7086216a462d888189524d044404bcd9036035c069859925720234016801901160224218856f0b521a949a0838510751de693e88f30bc6021c014808b011214e460d8c63194a0d741708bcd0ef247648d8904d213232140ca819b249230ba5e6c08d19be0fd425d808918c6021c60d806701ae034c064802d0032112422c845d199e339421784310916151c2988509185e23a4020821d267a31da479c8f3188214e466148f3811a32fc0438c15005a006446b8547086216a49a08cbb09522206248888091af035caaf48bd917a1bfc46b88f291d31fe494548d790560d9443b839d105649f40a98c40917b1bfc479882b117a209443b48bd873a32aa412c7f91016024a3fcc08b01121fe2405c38d1b590d96045808906ca1fe61c383808fc7304463d82ad19351bfe36485c31d1d025604a87e3011231740458ca1179a035406486ff10161b248e286ef0ca2) (ReplayFast.packedGroup 6 0x117c6e34c3380223422617c66d0bce0b643e6800d25223c2c3a647cd85b201943e6489b8bce04d444d4c1d84ee33ea09ac003001a04d2608c1e109aa01bc68480110cba30440724c1b810a12cc9364c119a12041460285fd19ea178c0f08bd1183633f46088ced0ebe0d3467f8ddd23461d2260dc4d5182f1bbc95f4c158966304e3ab8d029823055c78981250be51e761c581c28af3055c67641f79d624a4203dcc11204a179422e82dd096a07dc224877d0f3201ea0fbc00f0cde0b7407d845d096a019c03d876d0f3a1ca43c584f103ee15e42d14c1185ba1d643ce807a981b33e416e80fb08be371c67a8c0d181f09a467d4c0d99f234242f2845f0cde03ec679803d00ee1c3c3cb910f0c49302626186291a152f9e0e291c8979b408c6774a8386d60e4488c4a8186561a140848282941316dc77b4a07a7222c3a4e9ca83158a0e5c53749a994d22c441cb8abe933f267c50c83a31501267e1ce839b140d2676541839d073628224c4c99f131226741cb89a891f722a414148f3aa0e549a474ca17074629fa446c38911192396099813711f5238699a8cac91b7459472448d791ae395c2488d0491af124c2468d0291a703d496888b8917b1624983414980b6052245cc48d13a5226e173926c8ea31d44168489387f210c2446d15103ca0df2445c40509124df43534887826e2562442c1f91f2121fe11e880090630e6c1ce8a04802f005c2d488310a95215e2d4810d07be078410e48558252062a428c1092259210e1ce951e906f292c551839715e520c600b87ff0996151c41b8591293a079c70a47ebaa8214ee327867e893309cc7654017802e19f4324863b0ae214ec2a387eb09323cf23f5c67d0c921ffc59c8b5d0d7e43dc519453b802e19f4324863b0ae2152c3a987ff0a762d3c2d1820303f62b6c1c789488a771b8c24cc6b90d7a28b21f0cbd51465005e3428499002e036e08395a6802f005c33e864d245a1a14324872707c2126441891ef0fd62144230845d18ea036c298930c81b719f4324872707c21ffc42181ed0fd62144230845d19821a14916849901b6324c2f4834d0a7618ec2b886e314dd210e33e8685093220c4326922d002e4fda3f5c7eb0cfa192439383e11086118422e8c4890871fac33e86490e4e0f84421845f18991fae33e84991062193491680170ffe07ac3f580e490a3005c33e86850c921c9c1f084991062210c22f8851198a0cac82948518cfa192439383e11086117c3428851069a325c1368cb690a319f4324872707c2210c22f8cb7002e19f4326922d0d0a192439383e1093220c48f7884308be31e40e480f9096a0cac136913b192e079c63282e5010211048dd4843802e19f4326922d0d0a126441891ef19ce3ec49ff913b03d6058477747eba9ca1fac2cc44998cfa192439383e109324d0427790d508b6339a277c45f08ae334224cc6850cfa192439383e104f2126484e84572111126622c845d21090f861f080170cfa19349168685093233646df883109de4fda41bc5470b3120c600c802d08e2220421844ef87c2126466c81eb03c24caa24cc3e10d0a09e484843e18d0a0f84083879504f20144840846321190f8600b867d0c9a48b4342801123de19243ff866907c23354638846301f2332495684990b2216742a394e50b36036c82981c503d6079c6478cbd1c32311462e82e5010213bc65782731eca3b2c650842b105718b425544ef858e463c02b80b519a6122c27744998ffe1a1433e922d0c9a192400b91ef18e21fac24c8c8f01b614c42cc8c2903d6206e0ae8c448fd71a1400b85870fd512663ff86850cfa48b4326801723de31c424c81e70fd70cac89d449998ba126424186290c5a328411387c10a62166461481ed022a065c3958cbc8f831f2421544998ade14b42a543e18d521b7400b867d0c9a48b4342801123de11a47cf8dbf07c214c437d43e1802e19f4326922d0d0a00448f78f9f07c210ac3e0843107fa0fe425580330c6e0b0424c47c180b61bee0b18e4e893310ac354843107fa0fe4255951502023fea1f0c6851d9609cc84640db84ce3b2c1328027803a00cc218401780be4ab437d85470ffe226c00b8685004e01ac0349313093231ac40383e101b5126601380170d0a1ffc44d86a925f2201c06dc86510ad005e37d85a900be1bec3ff889b0d7613e443f84db004e036c06c806f00da01ac0348017004a1aa495692330f82215c24c936d07223f6415183c1106e34441cd88931986404445e90c48933226c42b806f00da206c2af87eb1fc2025c3738db71b4e359c1ce83f10dc6126425f8dd49037226c42b950b106d1f0644d80db01b21aa41c3914b071e201c41b83c50fd61f041d180971b2d009e37d854700be220c287881b09f2009c43f92ed111a149240dc6fb0ffe206c8be805f113615c406c80cb0d521a142d892f903e2085442b8fd92a4a20da40dc5710ffe206c02f889b0afe221a40dc69d0df61aa4956856b2b2a20ac40d85b090571b5c2a385af26264c5240dc0d901964d2a37dc7ff0df63bc444547ffa54a192c78093eb0cfa15c42d486fa8fc3099413e47bf811a022c04483850d4a15ba3dcc4232ac9004688780108ea3006401587508f630f641b24751863e094a008c01101ae00b43d884548c4f0c7c33f4419811a022c94440d58072189c6dd879b0e21)))) (q (q (ReplayFast.packedGroup 6 0x1dbe0858de48ed30b9c25c80f50442467a3a0c02b004a075c0e481d51a0e33c467e84d5241d1c962f185fd0f523402024c2d9191233c407b84d70392019439285e308aa0ffc39383ef07ee340c6838cff244a45943b780491a111c9616c80f704464a443a391a10e821c9468384b71e6e0214609472589ae1d5c3af844d1a0633fc1f78c3f1a111886178920085c733dc06cc083054e466204ac62105c6025468280d91a0203842328dd085c7025468282e30966340c06c8c4685c70b8c310cc0501b2340407080cd089a112600f879485c7112467882e3010233bc0f18dd285c7025468280f50c421da467a81c505c649b2224c0951a0a03d4310876919ea071422481db03be30146778cfd01020b9493640f581ea03e470a46218bc6036468080e108a50b8e17282e319f903663b48cf501b233b40f48cfd05ca025468281dd19e203e43108c0508be12d45e785ef1a16025468280d919da077467880f9096a078c6778081038a1da467a806503d233f4172879f0f1607ac683859f0c42301422f84eb0916328c33487250ee2038406f85e30cce1b7c2c085530aaa340c6a490ed007e33fa310c0d92b2633b206cc0951a0a12d43b48cf500ca071406c8cf101f214e468381ed03ce33f467782e5069a020439191ed02c230143b48cf5019a4a7c44d40d983c2502204ac09519f2036462f8c04861b0d34703409581c2033418683ed0ed233d416c8d0901b2301488e8795253e02542f0801f006e33cc111862125221d1c3818243054e33dc256862d1a1651ac3368bb28c43178c2f4879a861b03646028c8919e203dc3b48cf505b2342403281c5019a19a460e8cf30c42088c88e8795012a178400f888f061a1d743ac91ed0f3e4a446eb85e30f37447c680430d99e203dc3b48cf505b2457c1868cfd03f207940dd89408c4319a406c8c05223a342404a876919ea33cc11182ff04f603646028c8919e203dc16c8d09019a33fc22c8d010f2a007c88f85e325221d348f6879b0eba188418686cd25e1226e7038cf281b3342444d80f119e203cc67c80e1019a036468585af17eb19ec284489b91361da467a81c51bde34042f4846117ea0b946f88cfc9bdf1da467a889b038a1d5c681808501b2342c1718cfd1bde33b4a248031089d37be172834d2376178c8f2489b9136341c2608d01097a304a6ebc0c50ed233d42f484c104b6341c0f581ed19da0d3467e4dd58c5a340a44dc1eb03c237523b4c1c50ed233c464481db03c2077c6028cef1a0e33f406c80811a1633ec13682691a1233e467980f305b600f4736846911351da66f781c502c203640788ced1a1633ec0f481e303d609a41368cfd19de341c6848cf319f20b6c040803d1bae1da4736cd051cda340423084c11a9139b62fe8d828ed3018423484b70ed1375e0b08ced19f609b467c81e919fa0b6c68481eb1a0e03c407080cd0b3a167c6828e6d1bae457a736c061038a1d743ac91eb244a1d246818cff093e527270cc0f701e638566788c89180937c60f481ed281233b26f1d2b71a01226e25b8d4881b337dc68481c501c2033406c8cf505ce179c44d8ced02c233c40ed81e103be33bc6838cfd01021b841a6825b23761d3407a876d1a0a19142d78dd78cd2142244dc2e7038a077467880f11be2226a06cc06100e207146f180d905c633b467e81e303ba33bc678808101e21e7c67d87591bad37de26184bf182634026f8c46108ce11a46808cff1b6234126f1cde303be33c40b08def8efa30126f1c77d180a378c0408cef03b637960b08cf09bc7301467e82e9038a058467d8cf104da09a40f08cf91a1233cc68380f30cda00f426286e11e6e35243cc846108ce11a43228d0119fe34142f191229bbf33e46eec26d19f5375e1368cf9079219b418642e383be375a06cc0e1019a036460282e305d233dc67e887d1baf07a46eaccf11ba705846764dd1a56e33fa6b3c06f0022039483882d505f20bbc67b8cf519f2089c6b392910e9a1db45f8457b85ce12c426a84c9099e19146838d051a0611a407a8c1b0af613c26e3c0f51a9137062fe92c09b7f042c94b4d8989660fcc23a462399fe0fc43114c4f84de313c67c4c8988921df61388cfa889336fc2248d891a0111266448d070e9e33fc6df8cf51a12004408280690bd211641f884c108921df48e891a10f1e475467b82f71b8233b40ee92972aee134c6828d0318be33e407d86711171370664494089b7f1d3c6858dc119fe342467a85e7259e33cc04a8dbf25b2118c3a68d050f3616bc31086cd0aa13706684866d18c536fe679809529a136b62338da788aa0fdc67f4d89a266007ca244d67802217a42f38d0124f2342a699c66f24ad337e0ab81252a3932fe0b08c0487af0f5c92e4ca782c215e2652c5390af1328e25b924e994307b4377862d2519327e60e8cf2993b01a408380e49937072c16d879e992b020c1708722992712d425984b7097234046818d071a1602341ff8e4d182233e2648c2d905be33e493a8cf6991b133437785a90b31322608281e10b561114acd838f1da5320622e8d0898fb112463dc5e91a112f360eb81d3179a33b2633c0f500ed318e67c8c5f84f233ea62cc0fb0ce213c2629c5e92521313e03d8d088c47179467f809508b24114a038622988f1d5c6804c4181064d1a61dccf7201e33ba61cc0fb05ce) (q (ReplayFast.packedGroup 6 0x47bc1ed925e82ef16ac06780e3257e44d41d98181043503161d48cf50c8a340412d8cfd018a0bbc17a82fd19f233dc6858083044e4b7a062c0c502ee17d468540c5875233d412d8cfd0c8a340463d83a919ea044c67785f719da018c062802f1882467c67b822306f23fdc8078cf3239a0a941e3919b19f1096e3228d010bee33b41d48cf5069a096c685817718f603141d491bb19e9096e12d83a919ea191468080c50bde46ec2fac6451a020ea467a85ef0c7611e4683811319de008c01480950106021424b8cf71a0613442b280e529ca18bc9d8425b875233d423c8d07022633bc3228d01012a038c12d8083010a33dc68182f70aca342c2cd862f0bde4ec424b425b875233d42fb8ced00c6031439191ed04b6342c17b915919ed096e3228d01018a17bc12d43a988f2341c2fa82f319ee020c06282ed19f238642fb8ced00c60be467e81d50e521e243d492132562038c04a870119e20f240ea859b0dbe054c1d447a9822633bc3228d010aa615949ae8d028e0317d41798cf7010603141768cf91c3217dc676806305f233f40ea87290f12038c23c8d07022633bc3228d010b561c7c89a8d030aa64d722fac11319de04ac094802f17a217d438087a9180a19146808ddd181917d62fa8d0a8f5319146278d008ee3136460b471f89a248fa380c4791a0e17dc67680230052025468284cb1b810f460118029012a039c07a80e5099634120bbc083010a375467b41558a723402089c6451a0217dc67694090ee20f4438085f702d251bc3228d01022612ec6818c090c0d044e38f8d0b02aa33f437780290ee233e43d68023012a38643d480e50bee33b40e7808100c60314089922f23620f141ac81770aa653920aac77119f21c0467a85f719da0d340aa47718e3e342c2fb8ced004600a404a82f10ee21ea638f8d0b0bee33b432287a91a010f4638f8d0b0bee33b43228d0107a21ea626c940888f3191468085f70a7233b21e8c6451a0217dc676809502d21c7c6858cf90f5a11e43808cf5069a33f467d94090052008c018801b0dde49741e283d128ba1ea41c1447999f2055467e871f1a1617dc67686451a02025429c8d070876323434241558f5a386438f8d0b0bee33b40e780810c8a340403180c5004600a404a8c81245e484c0aa8781256214e467b8d07113603943168d0307ea11e42a994e50b261b7c2d583a9079233c2640c6451a0217dc6768023005202546e847ad9c321c7c685870119ea17dc67681cf0c8a34040628113012a038c17e82f719fa33dc1a6835d190205540bb84c10aa6341c330859a8e3f1c0467a85f719da073c3228d01018a17bc261871f0f5a33e470c8dd7069a359c67e47ad8e3e038c3228d010e0233d42fb8ced039e044c04a82eb05de33dc67e835d069a14e43d68dd71a0e1d1c07a91b11a0a4bf40bb471f8e3e17dc67681531baf191468084c30bee33b40e780c501021c0467a85ef23751c7e3228d010bee33b40118029012a039c07a80e51a0a132ca044701805e1c7c3808e1919f236be17682648e031c7c6d785f719da073c04086451a0203146eb8d0b19f609c46848c050bca1c026ebc71f005e543a6d7c6451a0200bc261950f1a15223e37794e48e3f223c68441558c8a34042fb8ced0102073c08980c50a72341c0319213256248bc8d890a906ba45740ca8155078e1c7c678488f82d2191468085f719da008c01480951b5e0bec4478dd1896212d46e0cc3f01c9223e2fb864502d236bc17d888f0bc617dc67681cf0102191468080c519f609c43808c049b5f51bca0586010d4204b26b3c2ef05ea33e467b8e1918811df63be8cf4997f33f48388cf68f3317dc67680230052025482c810f19fa499c1a68cf48c8b00c42288daf09aa341c2fb8ced0962075c2648d0501ea03142678d03010a018c394879324261e6426b8d0b01a2006c2f18795180a3424234866b09e215dc32242018402001c12b4c5f98be342a651c135237532862348d089923377467a4c818e5e47b41138c7d869a095a62fcd671a1126de68185e307fd226e25884d709b2134c6808d071a0615544db488f804600a404a80e701ea03942668d048bef02548e441278bee17fc35340c5805e2f4416a80c5111e342c132889b19da049409382de913700a416a8023012a223c685802f018a099432d80e50cb2226c6808c5f012a14e468385990b5616a46ee811098bf322413895ad19e130fe68291430212304e65f8cf09137031444d888f1a15226e0188dc0911f031416e8dde8beb099416fc5f52ab9031667a82df19ee0b9467e889b06f2223c1738d0b012a031468387a98dde328428e859a818b33d416f8cf705ce342c3168d0305ca33f444d837919de0d6444780230f52341406281130aaa3eb439a878908f211dc1fa8de322c9226e67a82d919f2025401482d5111e0b9467e802301ca0b7c67b802f22320c841dd488f99ea0b9467e82d5012a223c1e282e71a16134c68184d71a020fd426c8d0700461ea468282df19ee0b9467e80c502260d641bc8cef1f5a1cbc8e88c8118f9223e173865f1a151ea61738d0b012a1334648479b8dd6514a3b4c6f10d3618c23a0c1cd194515ee2f382e725221d343c9876d0af5009601780950af2178c012826119e900963a0802b004a02543b48083010a33dc68182eb099e1dc664e80e5180a) (ReplayFast.packedGroup 6 0x301400980e7194201da023c5f719da30fc009c07b1a02004c02384d5179a341a023c07b1a02004c2fb8ced03aa33f40618095039e33bc044806f03ae341c8298c5e8027044c68280c300f63404009804719ea0b640248c051c3205dc67f803f08ca352409a8085136d05de03d8d0107ee01ec680844d02263414061807b1a02004c0238cf51c32135c2678d0b1a0619bc04284510bc61f320b6c03f08ca319a089c0c300f634040378013008e33d416c8049180a38640308095099205b4684801101ca0bdc67b808302261c8c62091eb0bc61d248918cfe822705b403d8d0100de132404a8d090022039417e811319f905b603d8d0105ce096c6818d0b00f63404264809500de0b5412e907119ee011c67a82270186004c16c802323aa1d1c3a691d90f021db4149864306b219a4282848b08ee154c0b6817685ab096c681808500f6340426480c300de004c0238cf505b2386404a82f318820b5465f42f380f63404173c5e31b050b560618013008e33d416c8e19004602542fa91ba84bb33f4264809503b2072c6838cf10e4e44042d68f1d0b31096e03d8c46818717dc67684b100f634040378049180a02546fb8d0b0186341c25b84bd1a0a340c8de83ff02c2194c3968cf0818737dc68585f719da01ec68080130092304c60891e480f7008c04a825b0186055c03d414f804602540a7857884b7012460280131c32011c67a82d918f618846844151804602540a8857880f7004c0238cf505b201246028e1919da33ec12d85e31a1218848ef84c11a06341c609807b1a0a16b438f88570382111212dcced0026011c67a82d91c32096c68585ef0986125c0a991ba84b733b403d8d050026011c67a82d90092301468484cd0bd2125c8ef91db1a06341c60985ad0c5a33dc8ea91b30e121d2467f849f0a0501ee009804719ea0b640248c051c32117c25a8c7b179d01b66068d00808f01b41798cf705f6342c0098e191a1219b4607804719e501b6036809500f634148de8d0304ba096c680425d80f6341403680950992097212dc07b1a0a01b404a825b1a0e132c12ecc3301c9096e03d8d0500da34240098049180a025400880e5099a342c2f282dd179a477a03dc06d00260bfc04a8d090022039429b8049180a34240098e190046025403d8d010bfa13542678d0b1a0e340c130815704b611e203dc01300f6196c685425b83ae33b2009c01319f103d624f850480d7117c633401380263422012cca719e1004e6488013002202542f385e91a163404178927680270124602802500d601b40378ced04ba33d4680846101ea20741a68cfd19f609cc679803d00ee1c24009825b1a1503d667d802501ea01bc03686051a0201ac676825b87ae502207ac049180a01b467a806f1a020974011809519fa0b9431084b5194e33ec682825b19e1009616a8d0b0022012460280950af6009467a860505ce0c1c93880e519ee0ea4177808323aa33f48f680f50bee33b40ea834d1bee328a07ac049180a119c67f875f1bee488468340258af60b5468580110092301404a9267004a34041338cf304ba188a012c4b105da004401180950f56112c68280f5006e00948a240f5809230141768011012a1eac68284690cd603d4633870f0e221e5c3c9862509e21b34322c59d0aa115ee2bd8c908c470124602803d004602545ef8d0309a23294683457b85aa342c0248c05012a0b9c183927119ee0ea48ea91b30e1215ec68084c30c4115ee0248c051b5a01246028077007e369a183c2e700220124602809501c612c418386211a021eac26a84cf1a0a341c681866b08d2306c2bd81d303b2089c6778cfd19ee0de48e6822319e518862308bce860f01241d442d5802201246028095018a0bc468280e501ea12c426b84d309b234046818d0724b602148e88bdf007a33cc1338cf50cbe01246028023012a488467e8ca707860f6c678404998c6307468486211a16004403480491a0a042404a830709920394679877d1a1219b416a8e19191233c42f38223252245548f682a70eba33dc8af82f519f91886684801100d201246828109012a0c1c26480e51c320bfc6448cf105ee0bf467e83c9183a34322fac34d0af10c1e0248d05021234240088c8919e201a404a8d010bea188468584cd01ca0bec17b82fd19ea33dc67e91d523da1d741838c9e8c4334040248d051a1219b460e911d0c4517d60848d09002201a404a85e90bca33d468582fb240101263be8023012a15e416c8e191a12322467881c90092340425a845d1bb501266448cf10392342470c8c1519f630bc13b8d0b009233ca2c9c4010a6514de67c86711c320994114823119e6011c67b447988d2018404282dd096234cc6a49165006e0fdc8a243d18ebe328467f83ff007e340c6848ddd19f219c44694013a3661ddc29b801320890ea6602825d81e233c470c8cf901ea341404a8cfb04b70f8c8f34177877e33ba089c1d517ce33b2062c10f0c41008e5e886451a02044c67781290256008c26184c1097612d46858d071a06341431486a70dd216a42cb4023875233d423c8d070c8a340404a802301ea38641e88d0519f2038c2d4879905e20bac2c98d0b19ee17bc12e933b0f51008e3228d010bee33b41d48cf508f2341c0898cef004600a406281c903aa33c467e8c890b561dc46028d0b02ee1dac6828c3919f2))) (q (ReplayFast.packedGroup 6 0x50022c9c3f70b252cee5a285771675319e3ab8db10955318e47d828082ef15940bb4c5f80b245ea627c2d918a503d626380f4988f03b48dc4c4187a61b72184c0ed0612026245ac1d90dc222d261fc69b0d4615ea5edc13f027a2f6a61dc36d244d30e61cb92c698670e5496145638d4a1a74a28856322b530be31e867298431b1c99f826925c930761c78752983707849184c198746482a60bd12105a5305636385bb267e513ca254c13899a01d2260c2470981304617d828097eb16149f5414f871a053a3b0c42b0862015c25546fd8ec232aa206c4cd17e904c61118065008601fc3a3840d0e2a1bf409892a0981f163c2b6856903ca1a7437c4c0d81ca163432f856d0ad201cc34e86a128a21be4807863898133024072858f1afd30262c692f2980b025c15b4be78cb20e925efc6370c620bdc3334bd19f7e1a123c4c5310f112f3e04191f8979b042c10e4bbfa6fa3ef25dcc15306a52ece0fd89b782a6059211dc2a1047524a67b08e9d02c2322a469c2f904c922de133867e8f331e6437a489b87621e64a28488789ce19e242bc3871d2920ae8fe85d2903b030c35095608f9b070c0dd838b2aa91eb639086368bf738447af815d1d2d0b7e2fd82df231a0d0a3d5c2fd03da1bbc3d586ef03da0bf426c859b03060f123d5c1bf050e30823d4c133026e24a23d2c6c90b12198c378479987ce0f9472686f28f2f062c0c881e70ad11e2602d93b908611df604782a91ad91dde01c8043008a31fa3b8cfbd08991dbe17c91388e9b033c9654735805e00cca3988b708611cb602d8d7c8e531b1c8be854704e24ee42e1944a8e4b04cc443471f81fe02da38cc6c90de91c3e8fa86f48e032a341018a768d1b0e5c1d18ada8ca7131c2444643897a44f2312c1bf00a606f2311c05900aa0702310c38d0ea5187608e818c8bef353c2488f9a8beb04740ed818c816703fc02980b282cb04cc0b2457b9f7a1142168c63705a2134c8c74025804a44a42bd861d0c2e2eca2bdd1290af62ee22d6c5872a2515ee2e69129177d15e601982a305ee2f2229bc48325d1133e2e580c289831ebc2ef44b1853a0e2416844a39d960174976447984964ef223bc64b0de50f5e324882687a30c8c34243a98c9e3f4a1aec4250a650d160fc83cc860f0e440de42f3a0fe40fc1ae8f3885cf20ac16642e38062007c0a042d5826e04cc4ad4293826e04cc4a9406b80d636046ad82a71ae90976099898284b73b0471c815f1965089e2bb8b968403076c90a417783ce52aa0aac1e7077d05461c78c18829f0c8c1f241358d1a16cc2118e37068a14ca089c33301b34f5c76540cb853a18da061c4830c6d02c608180b0812b0e2c3a9407b896e07643cf407585fa481a037ce6b03323452036c38f07d1002625b80ef091e15540b98735236e1e2438c84730012026a035c06b206e0aac7ea406b855a0aa47e5404983ca5532023c2f10cf60cba01ec0f926010096711919d1e2e2d7a011c66709a618da009c5391cbd003e23e83a4800f128c92240038bee33b40248c051bca000c009810b19f20b6c67e82dd1a1617dc67680071a0214e43b88d06800f000c16b8cf705ba342c16c90b119e9000e00980cb0006001c6499142800f17dc67680491825000e2fb8ced0046341c0aa80230006001c67a800f002617dc6768049180a0584678810b19f233ec1ec94f104d233cc8a180e700c20d5c9f58d09216219c417140238006001c67a800f002617dc6768049180a0584678810b19f233ec067809507b20eec1348cf32286039c03085ab24ba0864685866f01b233dc1ba8c0d2946444c680400f809230142fb8ced19f6004c067809502c233c41ec83bb0216450c0e781d719de341c1bb925d001e01b4685400f8026450c2fb8ced03ae341c0e78cef009230145e883d10f4a049a003c5f719da001c679822300461c248d9825719f6000c00980e7009230140308161029e33c43cf83d9001d008e0038cf30092301401e85f719da004c068816119e2450c0b6806b1bc633fa003c5f719da004c0658049180a008c0b08cf122860094384816d19fe001c8f680470106021467b91971a05011e0248c050026039c03081510e45001e00985f719da0124602816119e2450c012870902da33fc02e9293009230140b68cff0026032c06480230442001c01a806b07ee3402012c003009230142fb8ced19f6058467883d90026039c0308bd12366003c3cf814f22b233dc86586dc801f020c0408c3a800717dc676801300923014001876f19f1000e00980e70092301403085f719da33f40ea80030e4647b43cf870901a2003c67f802519ea0d348dd8201008e178c03a806b0b2a3402012c5f719da33f40ea8049180a018400980e700061e7c384800f19fe009401b803d19e608a400980cf019603240248c05004609942f180352a6e0fdc6818d0123be3422012c5f719da33f40ea8049180a018400980e700061e7c3848023012a329c678806f2285000e67e85f719da004c0658023010602140068cf71a06000c679822b1d4633fc0078709236631f46078cf4801f004c0248c05004602540b691430049000e17f8049047a09f4009807b19e2450c0868049180a020c67b800f00060bfc073874b0bc63424338846900ee1c2438787770f2e1c9431286832216208a03dc049180a17dc6e9406f8092) (q (ReplayFast.packedGroup 6 0xa141ca879b17ce40b481acb1f1cd62a1a816d035167a2cb45a08415205940d68138f41082a40b47358a92a05b4e7c94e8a90a04f39ac5475025967a4f4c5964c0398063d067358a889807144409c940f0d9f00945aa8b510d661b3a541d0d721a215547a046cf8d9e2d523cdc2f508562a0c1518239046e1bbc32c879b0d52300a541c395050a0a6c81286a90dba2a0c94e891aa04b10ac81286950c621bbc32c8c03804a30045f28c0317f6155459e94dd1659409636e9017a21e1afa68dc3891a35405602f956103123bac24183790f5a18d482984fd0147028c2555011853a50b40654fd581721ed402985329fa702e43da80550bc13f2eaa08101065d10ee21d83792ac110ee24180c30c6a170c21d4e2d9dd638b4350873a9f7f2d1c51493e3137d1cee24180c30e7615b27d9cb3729be2d527d6c5850d421a6c2b486291ec93d661c58f589f4f09044a047218e421a9a7bec34102811c8602f8720904f19644134f658b0a1bc279ec48518193c4e0bb86309e1b0edc33086f29e17196437f875707493c062e492509def514434e93330ad13bce3258f488983017c26048a78cb2229a44bc379031d017e02f88969bb70e3c8eb488382c2376a0b9c11702e5201e2a9848882e7154c0b940dd816a06ea02fc0dd1106017ca4488069de348441a84ed7a18e40542f490b89da70e5ca9891029d930e441654ebf872202bc16940dd8a8e037275ac5c30cb24ec2150c2a107053ac602d948a9a37346c7104e9f8a2a409a0f9c6a706f607ca44dc3870762518444d4ce7a24e18ca3ccd56f0f3113be2778ce71de6438a74ac6310c6e0bdc0f944efa05a13bc66c4e8f9d1e2a1c2738a929d1f138c2748a989ca319647284e8b986e472c9b24e8583f23802741c48f0f4d39de85090911ce314e47624e6d9cda066c0cc8dfe9cdb000c0cb8d4a9cd705ac70d4e69958e186c54a4e2381124de270cc19902e138567d8815d1cc138467088d8d01f635da708c0ed01de416a6a8c2a71aa1381e37883c49bef0fdc068844c9be3369486c8491219137be07d8dee9a6b01fc0428d348ac3158426884049bdf03e47b94de987120df22fbc5f71f55379658d857f15f90276259848f09d6487c04e4de3a21214ca6efc51d0a3600d22cdc6f30b3513c625c866f09e1377608583db065d376e7db8fa30bde3daa6ebc5bd19fb33f45ef4149a32a05242ef4dd58196134c7384c23958e2c646788bc483ab2b5c4a281ff169507462e5829b0c65071e0e381cf0392075477f41c79846071c0e88e7e9847308c7344dd38b5214023d0c7a1195537460c4851d0259370604593368eb702043ad492583ca0ddc42a4917819a03842844905920a245c4924d8187620e1c1be406980d2013474f429181da0a42683c5830ad933de3798e4d0de91c8e04182d70e452576041807f1add1f7634284ab02021d923ecc69f0d46180a3b2c4ab0eca129a35fc3910d7e4b8c4ae46bf87221f643ee86bf12a233dc6c08983128e341c29986a10a2a145c6e0897f0fde25e42ef934d04924422683c3910712341c4914dc19a22380c15d95329b030e444a383911b8225e467b86bf12a2104430d84e51b0225fc22090d51b0643326c0c3911b8225e430d86bf12a21394339863b082217441c4839112460e3449a8d81130e3ca41cd91689b834dc467bc39119ee24526dec0d101c2085267bc39119ee144c2a986bf0712248c19a838d126a1b0c34891030b660a1431986371b4f134c8764cf787120e44491838d126a369c1c88cf712ce0e24491851506c205a49cb8c35130e36b62b893208d7f33dc35f8c9f863e4e1235fc3910712248c1c6893513061afc4c3839b193e1aec37286e70c7615fc4b384830749327ea7d897e8d7f0e446d6897913060e244918335193e25fc35f860d11561f5420492a8993f360464f4dbb8d86245264fccf7072236b44bc8c9f09b6251c30d8e910b52229a64fc3911b5a25e436d8dbb0ba2102425782c1015a36f43508c9e9b7b1b2429981410b8654126ddc3911b5a25e430d89469b5b108c9b84cf7872233dc1c6893507120f344918da7872e24526c0c3910712248c1c689350b66196431992f7122933de1c8838d19ee24d26bed35323821dea6b3c843152d307e60f8d4f032e34ea237c01908dd356e10192849a67446c3184d158cda0f2a686c1df0e1d342e04382cc9a1304dc099895e9a0f04bc8a94d0580520502681c1f912b533f632e83a4920b245c4824245848a092c01a4917922e33f449b4d01a2c2052267fd18d0686049a67ec3a3120d33ee0b58133033d33e6099901699ef080c4b8491787360e5c48b4cf59c0256347454cf399e63ddc3368fb299e719c43358f7c99e307e4a924cef9c623dfc0ae8eb899db0b941708ff4997f2eb49b08982994f54041a44ca5924e080c49f49a98e96099417d882c933f267c4d44ca387360d82650c12523fd327e32c863298fb1aec3618a7498270434609478585ca31f2049c0930f0913be22e84ee99270e246f44c91871a3ad263dc4b91b7930ee63d8f1c82e307440b843d387a630ea61fc695187d1036087840c808f043c02345f5807236ea21ac4c7086902ce0d980b283c7069c2fa40c180fe03020c9c1e30325323608191c282ff0e2c0bf4c898972531a640c6c70c0531fe076903a98f749cca644b458b1e) (ReplayFast.packedGroup 6 0x2cb659a86a9222e26ec2418be720692c9e09991528d9f02bc3678b1c9643120ca2b850a937318648c589b8927b34fc49e49b99372152a4e0c4830ad926e630c86c5015e161437a8395121e2c8430c80af163a243c4e08b270a1e26e42924b2797ea143c31d8673165a14924e0c6c50b0a1bd41ca86a916a62b4c287937f1282445c8a389c0963b2c748c58618964701cc2b64b1d96462c745938b3496434b1c5174b1d815e2cf42b8858516422c744098b2e96432c8c59093d315952c8659180af167a16142b893d31cea2c8259ecb230c32243c9b28395167a4b1c5124b3da6ca0e549e992c714452c8e30c890f015e2d4c5918b3d0ae216144098b46967b4d941ca92c71455186648780af163e18648878b37167a15c42c28b4d0a1e149420485a109b6142a59eca3106762cdc28786c31156229c5ad4b2d89b6102428546cf8b0a120c7d68eeb0ada030c34e900f0de9186658f86190d9e2cd230ccb1f0c322c9e9e98b268c332c7c30c8a8ba7a62ca230cc61928ce4f4c51149bd820212aa49ec05f0d8a1614ac193651c4a0ed46bf94db28d2341c9968072921f4b8c54446d180be4b5427c858b064a49a2057c0af0ffe1b4244ac241296d02be0578891a21e2cda36ad477119d02be05786d5167a2d0ca0889bc8dab1b4445180af01721b543e1cd23138d02e65aa8891282630ec5a840af91461b4405c88950a4e02bc5a193891279149e02f8391222e0c7c7e287c30d2a1a4c3258477125a0a5c340890f0de102be288902f0a4e102409780af066a564454540af872202bcac281c108da511a44acb55271222544a0812f072202bc18f81c1059e05a41428e1a963f443c5aa4a8b928e441c99785cf0a49228e54a87d7a21627f23cdc38f25591b46451918b11461aa43688b2d15122cc4566879b1276445c4dd82411f2a28923cdc16b16b11b463cd87d70da22a2ca448a26951740bc4dcc5cf23f51f5e9df8a8a8f37228c59f89b90fae2cf45a08acf137a0904a42863b0f351f5e3eb8b5311162712305c7570c151f5e2888be5163e2fdc3eb4b1f9356222e120882a8faf522428886a9163e222c120846d0fae2f9c5164be595a62704445948508da18ec8b6839517ca4a724dcc6a9222e26e49d9893c937352244dc8bf782d61444467857126ca0e541b049b98d5226e25f2c2850c692cfe09b8ef513f9228e97188a2964b2a3c30c8a92963f26344dcd1171211228e59a86cf16611e6e87d85d3050a16cc31946cf9cba2cda347ca2f0c3228c22ebc05f117a320c9da435b85ea08e45fd870481730d6c3ff80b8880f4ba478081f486b70d6c60085d686b702e47799025080e0d6c05c86cf166e35e459988af1c063c74688857108da0e5414285570d1e0d7a367c407082a02e4325867d09b61acc23684948d67017c325867d0ece4a943b4863120b21a6c23b440786b602e4569876705fe3a9c515435b951e2a2c8168a88817302e41ad86b30d9e2c742038bf7163d1b3e1ad86c50d9e1e6c36c8acc8f371b3c05c86b302d22d62367c0b906b6101c81b46b381720d6c2038b3f150d101e36286a91c5e170c39981e7209e1a9a1adc0b906b619642e186c90de21bcca9c803124a218c21adc0250f36009474880250d9e101c20a86b281730d6c5fd8be706b6143405c8b25150d02e65f28b3f06b62fec34b850d204e40dc5968b3516622ccc2da88a3137640e45668d43137619848e382a30dba00741c780b9137224ea81cc60d273e5254246888aa06f1b4420386d1205a2d02203c415205a101a6a1d16d2232300e01794a8967f2a3c59f8a8897cb2f94600c6ff224a2f9a5f2c0250f3600945f28e9097f71a74202856125e52f961ad850d27a21b3a592cb2317ca2c925accdfd14492cfe20a8bfb15251b469df8b3c880f4e7c59f435b86b6101c368488ba90a526c2ab4407a8d2122420386c50d52222a4dcc09702d6350a451c6a90dba0e445ac46d191462ca45938b230c321b4435b8a2291470d6c89286ff18020094748902d0d9d0d6e1ad89391146300c8138b2713722c94a5f8b22a04f24e46018c011272409c8168b35137640d6a5f8b32a05b10548175027a77e2cc27a0c65f27d5300e35486370dba16cc1c88b59163e2a1c58e8bf796462c942888be5866a4e1a5accb59167a2cb45a094dd0a1e300a5accbf716b22a2459983350a264e4a5acc511082a300c5498be516b1300e9cf89430a5304e42944bfba73e2a425fbca8f16622d442888be5866a4e4a451c35b127200943cd88a31273170c32c86389147009436793d31d211e6e59488a316490d6e142879b05160d6c35486c522da4d9492186610c5615c415186dd0d4e0e441988be5163e2a1c735893897cb30045f28bf71e82144420a8bfb119e2a4a5fdd39f119e2a425fbc93b1286143c9c34be5a04e25021adc79b05160d6c2ebcb29164635e4592435b8f360d6c14580250d9e3a4420a85d70d671f545ac45d7a73e175c12089c286b70a141ad903506b62f9c6008be7050a300a1adcbe7004a2fec58f8b29150e2c745918939164a14441c886b30b6a1b745f2835b17ed300659e8b2d16822cfca6e939e97f72f9c816802508562fec600502d8d7e0e444a293af12852fee5f38bfb1d232cdc4518b3297f710545fd86dc980300945a9894107221b743498c0117f61bcc2468e908f37)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x228e2da80c69137188403947f9951e0bb4368cb2712811b3e8fd8a948b471624368435b8aa201cc1ad86ad163e168c2af910f1d461a3e099834a8b47443c039835b152a1a3c54a8ad91bfa28c21adcc2b05db01cc3568b1f222e3f6436788a283ab0d6c203419f833e2f540cf81d50b460bb43fc891b23f63e9c47b8c91072a4b1a3fcc6c50e030d5444d419f8e0207541768909145207ec099819f02d22c9c4fe943322b51c0603985470b451a3e0b4816b150e2d0a2d1cc11163e1a3c72e823997aa28c20eac2ed00e608e40ea8ad315ae249c5e4854715a207ec2d194bb0ae215cc56593651c5a2b3a0eac07304721c042a382ed0ff2075459081f9079a0e5492a9365192626fa3fcc0730e02151c17687f88e0330443478701047201cc3568e5d03f249542af89c68e032c7c03985471ce908e63808bd9047107560ea8de316951fe649f8ca529491a3e1768e4d128108e6176823917920bb411c902f0ff230e4347423984722a3a5e4cad71cba2b62543c515272d1c061768073150e151c380892715a253d40fd81648e031c0481b8909164228a2543c2ed150e2f247758b1e9e3b442c5154eeb8d1e442c8134bc9950e0bb49979026950f2a1c81780250f4a19645e44a8785da01cc1ab8547206a15c47758f1d206e2a4c5438813151940de1cb9036a06b1b149b2870f03ca30d481a892714ee2b448d58acea06b4d943628395206e40d278ecf1d145d40de19a83cd069232940cb8360a06b356c546502795b22d344a3902722e500ee067803aa05f0bb4817430f861e0c74072423995a628ac1cb8238a05f4cbc56c8947204e0d12816d5a704f92f265e4844d0dfd409e54a8ad9072e28c2812d2ff0ded3efe2a382189ce339c48504d8b8cbe1bca6c3c3db19ed12367df8d8b091e12346c34d8ba106124c6c54fbf9b1a425424890849d23007415142ed85da0e3c748443388662fea79ed539077e162c37a47c38f862a5279cc3bf050d3bde9f18a0e9ceb529c5a34d1b8306346a608d10f16bd0bb6176809500e50bb660882ed1e7226ac12091fb14ed0bb66088ef705da1c0479c8fbf0ae23cf41208f951cea28a27dfd365072a45dc7df4f3d9872263279ccea500e53c7651494bd14453c06376842e8e032a3438094a49def0bb42a380729dd72b5c565881315a130465478ad3187228aa592c70f00921bd244cc27f112209ea06dc27f01b609ea448c1070f290bb617685508ff32c9454a42ed8ff20bb4145802490771ab4130890f05bd130e9be877085db01cc41d88990ff222442c2858b027a0efc0ab813f0b1206541ab907f1d8a3ce403194f5022e3bac067957d0f2a1c9c65b9091182242942618ef70e960bb481f905d01e646b277bceb720123a245164c1185e23042775c8471f160f2482e8c9d02c232da44cc011265e226241dc89106ae30dc41d86c9004a16ac775483b8ff20d5c41d86f30cc23bda41dc08901160044179883a9def1fe4379889106ae30dc2c488471dd619640124eeb9c7a3b140ae8f8a8ff30d5c448858b0ede0eec06787f89d4709044e3489180e6224438c86f50dee00948f2869d06ae428484885391d8a49f48e4870d2046037c07082090a6606ec6a18307248d22464488e91036a16c44288ea30d920d5c8e580251d673e2c65b81611d893a8e03988911d2206d42d888510a5e04f41c886ad0de2011c17e835705020b7c47d489186ae472c44881df00920c2c6354e918ea601ca6bfcd43108e4a0c072489186ae53bc1dd47f985de53aa039c07311220ec43fc854f06aa35fa726c9471cba2512711c5851ded378e2d1948d22e5224644886a925c62b340398fd91bc624ea709c101016d378e51289b783f226da448d2e31121017e02f8de29b83017c6e04ddf80be388a3ccc05f0f31372602f8dde9137017c44d4c5f80be317a67bc05f19ed091602f82449aff017c7594bdb80be2f6a609c05f1825302602f8c0897a3017c5e84d7980be4a1a3d6c05f0f591cd602f87349a87017c6e443a980be0ea2683c05f2379320e02f8ea2818b017c062407580be01d261dc05f26a91ebe02f87ae981f017c6bf4c0d80be384a144c05f05110c4602f831097f7017cab74bf780be55d25fac05f2aed2fbe02f8e4c82ff017c0bf4be580be51625eec05f2a6d0eb602f83ac96b7017ca6d4b5980be51725a8c05f17b921f602f887c9683017c8f74b3f80be41c259ec05f241d0c9602f8324965f017c5f7484780be211a596c05f19051dae02f876a963b017c8294a8b80be41624dcc05f2535039602f80e4806b017c01a490f80be4422343c64b053a1a1a40ac64b27d51b4e20a94048d0f101c378453783f20f3a11cc345128102e67ca8ef5047a04bc75f93ef102902be2c28eea80e701cc3ff80af00e61a1c05c805f0c964a942418537137208e46078297064a45bc60640b9921e1a1c039852701721b3e88787c28473192c2418537261608e434d82f508ed1a1e4488b1f0d9e149434386d3151526e602f80e301a2038479e493d8c964aec378869d0d3615ac80781f48cab19547b246cfa21e3eca30cc64b0b0a3d947d692bb0d3a07d4807939680e702bc30c8b1d13722cc4367893d0f3601ca367c9b916622c7430c80af159a1b3c5978b2d12762c860ff94a480e72cd42418be716664e7c204850b1642245c2c680732959) (ReplayFast.packedGroup 6 0x20c68e9883111d14776a618af49a43348461842b3812e0aca2d6c5ad01c9476e34e8532a33b170c319905f0c050df61be83c306fa07941c14c3f8e9630fc8ce51d784c209f28d5c15314e933d667a91ab1861470e8f291579b0619f2829c3a922ad41068209052a3830ffc8e180332381224e44984aa94f34a7c13a8a78a083410465d8461214d4106233845919793f7e8968dae94f313fc34249ff93fe0e8c1ce8a7893ff27fc1cd8a109f2312bc25689170212341a6c9d0411fbe0aac6c94ecf998a3e440b08ecea3ab443c47950c78306146c243856ea173038c9e24cc7a18e42e42308cc6a373497c95f500d8bce179480645798b9215e48dc51d3956e2c241cb8a60a3a3033c0688666a38317248e04e4785e20cba113c2271c8d46b666290c308be42da5b6d1ad16da2e3241bc83714f729ec1cd839d140136be1418daf04fd2db6207841316d946b6208841316c943e687c91aca39f1a84048890ea38b1b1c2a8503b81c640ea8e1c45525820ffc07195b0a383545431851bd81be033419751bb8c1a27d28dcc4810c6d468e2e48638974351942b54227844e15cc5d04e47844e2eaa6fdced908ae3b823d0c7a11d71045620884131395002608a800899c315546704d599f62117c7d14cf599ea058c6ac4de188aa13ba626d1a31899236e3448c0b08b634c40018dfb0332378246bc8d711b6391a6fdcdf908b637ea8dbc031086146be7cd935119a146b65af8b2909ce2d328d5d58d1899468e77784651db146763ab919c87a30f44992519f8eae47947064d49804a39da64cc75709dd03a66e38d4901d23632647c757289218e2436c86d191e179464c519da3ca18e2011c0230c65451617b82a280b7016c21843d19df60f42436c5e710d92cee06780df042d216e7de91450ee11ade35b8b3b0ae62d3a277c85b09dd4656134944aa2e345c48ca846908c632b28caccb708ca4222826d04d2329466e21185008263088c09891cea32f14e48495195996e427422f9090a3231c9c8f293eaa303472c61b86f4a2f7054c52f517989c62dc2852d093201617a48525177a2924eaa880d04d220145c684e8cb308ce4212345c4130ba21a2c292516f89d24f22756cec71d8219bc756516589f2168c2d8515d85f61bca3a8c08b010e1d4416751598a26031a8abcd790d01450e2b281e7235d44f611e812f199926ce0fd89b2a27707e44995135a04631aa894c44f18d51ebe09f813d0f5d44960398b38814b029407240dda392408c38680cd03ba03720bcc44f239204940bc4c7d88461782499c933040625ba4b5c96b03f24f1c5804433876210ca278c0fb09e11ad635a8c7c8e6b00ac39a420581f208126a2c69f1a89225e0f28896a24713e42575011871240426eec2ef1bb92d5e0398b56a07316fc81c4d35810234d288fc51729ad0b461688632a213019490c443f808610fa64dc22323b91df617f877c8e6b007439a4c3b81ee326a01ec1cd007900260e980088f7f1efc61d4205839a0812144c4710511440e1f691c892d724bc101896aa203422484884572139414e85b8cc508b642ba6a2c6a520a64e5a623c07f188d343618192229583054c6a24abb9a1a1bd2143c2112ab60474143460f9582183c55d48df82a63cca162c2c511bd43de8e491cb03ba0f9a23cc4cb099a381a050c0a108f143660c389d30ada1a9471349d3830e15ba4cec99d13a543461ab8c62844f15fc1134dd186823742854c32915cb0a0c14088a905f619fa54ecae5072e2a72850c5871af142661368682916b131445a50839286184c4a25071945a184c51750598c763d22829c58520a5415ea7285b0a0a7249437a485b90b64d04664846319a94136a8c8cb308c242320bfc39502fe175a72ed3391e25176635585d91cb941161c89096a07703441974ca9a58232a43785039883e176a81bc82d0c7e197c2445035815212aa817c05500b2070a813c5bb25ca0fdca254fa79b9215a2789c24f048e00d2775c46108ba30b2751c64d21d939d60fc89309cbb14b43534c13a93a46021e8d58907a2304c0a744f589fa13d40724e4d863e20026f1c01b0169189631280b5050d359e281904b021e0faa689cf8d1a2630d2649c0cd290130ae324867c979316640f3856e963f3b040b08cb28b8b181430184d50b892b3e02e9470950f18ec3724a7789921dc24e2c1ed01c9270e289857f119d160e2c184850ad11996332866301c9250609e803480bf04f402f407b85b601ea493c3892b0d246e9f189c48ff30e8cab546d58daa28c43fc88f797aa251a3fcc6d516aa28c43fc8ea511373a8c7ca47f98daa4b8c59b47c38c923d2236ad10b00e61ac451946b78afe2cea346c57f22f101b6108806c8cbb196c32e80e48baf101c50784070d1a29da203cd67072e210c519416583f205921adcbc100bd075632581d508ed067e0f28c3480e7067c3ff807285db1b14325847727d607b42d1864b254a11dc20382f50bad01ce039835b28760bb2305c64b08ee4aec34f869b1e260dfa176c2ed16aa0d6c03986ad22961f0a176c35b00e650ec17687f906b6067c039889b11ee1adc30593e70da923de513898d0faf1454a6a42ed85da1f5a36ad3e31385182e32586c90b86182c70142ed833e1fe403982ed0d5a0d6c8a588f727c6242412085130daa533451648f791ee263428986d51386)) (q (ReplayFast.packedGroup 6 0x8a48e289a88b1f4bb41fc84c70d5616f476590ed0f8214542c38c35045e11349778503021e042492582890d961b5c631422f8d4e08bc0948c828b0f02342de85870512355c3f58b2c8b0f131c97690ed0b0e5272295c52b106d0a2695d864b09a24bb433e867f21da163c1444623838606fc08e959c8c1724c44dc81fb160514ee49981fb22762c120bdcbdb0a6502ae6588cb50aaa315a02cd2010d650156055853b0716425c968801f00ba016402a902f1eb2448c107820901161b7490083a91db502ae29d838b212e08ac9ac91a91eb24b44027801f25b226b414f80ab071608f4045902f0c4607c40ed8ff70c1605ec3298649258213bc8838b4316c6238c5a6465384564b4402782850d063d2417f8273135a08f48b882b113562634a0d89c882f7194c5fa86310d424a1c2a440ab87164b6404580ab09ea3f0c0bd862325a102ae0558fc325a148063169200a5b31aa47ec853b84560a8c8e6853aa5734ae422c846718e14b461158252994705a4651473b8c7e1cec8e3515183061b7434c91508987130c22652cd866a520a391c0ed0e454b2e1bb83429807300c11752c783be07849b24fbda4be47449ca866699533ef465452c5a6ca45b42c5923e9b8716ac6e1856a9cdb1dc453b8e6c9d6b24e43ab8eb48edf45b43b793eaa5733e4c2308c6e997b11a422e8cbca56b184403552a58cf63032825d25f209507060e192a5038146de00d91b6a563497c9d5524b819e492a177c2ef22d93a1e6ff8c7502be3a1a652cca503f607e4568444988a611440688448a553164c228440d881a3032378c72723ca1bc2953c4cd27d549be26686669f6f00bc00d82529e0f0b54684863d0e4939b626a85b099e733cc7d88fb70cde3dea60bc391182d25be698868908ae39b47838e6d24de379a4a5c93f129625ba70ace151ddd4a960ed8bcca5370914166529387fe360ca7684a6a52308f42f0528d8b82109c81c8034a51716f4a1b5033855640ca944c7cd0a654a1e12989ad28394a1627a84aea5072f742555259875219f2088c0a9022147ce8f985008b270b8c2c9522b8266240a8ddd1bb13ed447e171911e9d6304fc7588532a41f408c9418ba0a3df10ac277517984822722058c055016143e612089e698cf1d5c63384ac96bf43e45d6917916bd2f0e9078bc2974314545d051a980b2094a8d3c65d0c05460e79486370cb6101256ec41308222b728adc019005a10c4ab24d0b8116342a829c10b1bbd11f6104820f036e12ac046847d20a502ae0559380a16f48ac2fa501587164f7c80a45838d3a160a82bd1a707cd40d626a84d70ded405624194f2a023120c0be856c8c4b454ca3f8360850f189414383be9f4f0a74a7c4f39871a3ce26b4cd690bde36a2716d0b70bde404a3d6c331047a38b2285d2d509f2120c79c850b0956015c05482c705821a0440e87ad030a0ea2737c4f91cdd3ce624186dd0d2e1a542b4856f2616079c32783a909ea40d221dc48301964044350843a9ceb14549624e7380b249640a0423b867e08ea72ac46d050a18da595c073165538b672c91831001388641391ee9baf09041584d138b6a09042e94093864e0c5404980e48b97173479c423b8b9608ea260c01d09812b063618ac0916b0ba445a474181f21d024dcc3c71ce910ee80a843b1c59130601584c08e77038c6eb4293832a0a4a222c21308890cb661a8e731a250c6635987670c960c8c18c832d0cfa341c1da86f325761a7c34989b90b1e456c39d45ad9bda160c2d6418d853a4c8c9368c690036007c7c68e550d4606347104e558196375424447b58f6a46a438f8e55016e3e3482b4f39882a10448924ea397ba3e9a04ec0ef0139378e2de86371d4620b23d7c6a10f5e14ca143cde3050d1896108838f0c490526a82814895032a04a86428784220a1c79c528383d630d293ec3ed031549e63d286590d922f9c7b290eca4ef11b470652758c9620b25b5cb4f09ca2daa1f4c3b1070e16f4a2d8bfd07d10b461c4829d05a149ce2eb8441133949c683b907b08be32aa936d32300ae12c2933c46d24ad496e2969508a4af18ec706525189de01ca927cc032319490e32c882ca3ff133426586f6911b48fc31a4687853a47fc343418d911a063291fc6610cbe0392162c055058948ce1d9957ca46311b431f52278a1e144c4a9522589a22f9a910cf5f1d2e0584643521f821e140a90cc3b503151a2e30d868aa3df196479488a7292e0a5c8f7521596b612aa908c4f50d09483e2208b62a06f192c9db4fb3a6521bda5ded04d00e52db65b68fb2940f281c5de494b89d213944a54d5fa06e0fe431f4d319a62357c0015207a5f64c3a8aec26511a64572900c6530cf947fe34d81f4a3f31a242308c0aa3eb007413251ef8b160eea6f9d2371be5474e0ef86f48df30a8c88c80df01c619842cd86f89cf718cc31a85c9091137ce8ff86f4831f063c0f281e70de931a699180530961237646e8df318d2057c73d4c0782ba058c603494d881e104c4a64091a3a602428efc035090e1eb2545c64b254a11dc378867d15161d9a474c20311d117c62da85f0a3a71a84ab14ab98d9219642e186030cb21b24453876f0de5183e55c860e8e77192c0ea869b03ea18c432587670cfa54fc019865283ab192c0ea86f0815f16147d680af0e764aaa47ec6c90cb24672474c1f911f9) (q (ReplayFast.packedGroup 6 0x19c4342816e80ef11cc6b08dfb200a075c80084b500ee034406780c919160de47b08b411ff2064c2398c8b1ac23b245e580771bf6401406480d1019e0de47b08b411ff23b243c7847509ce4afc934816e88eb37ec80281d7200212d4764877e86f307c41bc447380ee03f407f837887eb0e541e48c3b07d621621bccf611b92322a0ebc1d7189a35820ebcbeb01a201dc804875f1ffe3b246fd900501ce124c0eb8ff90216041c645837908e6402c1fa83ff2942400c37488b90cd2449a239c4b90cd50fd67ff8dfb200a124c04780771d92039c5f585f3051e400c25984eb0b3a196464943799ec21e3438a8bc71ab10a3e257856083af01dc6fd900517d603448048ec905fe19c4393877102de17e434141939d9237ec80280e7201217d4338907880ef01dc6fd9005200e167c7b0810502160a02091cec9216e1e9a03bd007112e40046268d6100ee3d84082812308ea400a091c105191600e42788dfb200a12dc76492d302163fe40828c8b00fe019c6fd9005096e3b2407380cd092618b47ff8ff505ae048c8ec923d245e3cdc0e98e9d20423c52091c2a905ae019c147904904423ee46418bcb0e46074c0eb8f1502463a7203bc07f00ce37ec8028ec900ee1d0462b8c8b020e37dc7fc407789e237ec80284b718ae322c0838ff905b60b5c7fe8ff500ee1e343c0862d20060fd4247864308e614e478a85531d3a0de40c94c5780e207c40668cb089e3402c2788ff902163d840838c8b019a14e462b8e9c9d8f033467c44f180fe019c6fd9005096e3b2407382dd09e21e2c3cf875b1cbb075c7634df78ce24022626c10101fa0a0244bd0071da2225c8018c4d1ac204046fb4c4da00e3b4444b9003189a322c0838df79ff20b7416b8e5d201531366fd9005096e31347fc810b1ec22f1c0b18e16989b3b2403b878f179747ac2fa4bc780e203345e548979bf6401425b80cd1daa1e343c08715112e3fe4080810b020e35847b0848f178e31325e5d1a51251225e6fd900505b60b5c7fe8ff51db6358444b8df71ffd225e5e590510aa615540ca88971e293b6e07e80ff19163d840b18929246a385a76acec91bf6401407384eb091e3584080877f1ff13b466fd9005200e12dc764800b1ac203f408080ff1ff21dfc64580611bf6401425b80e70f161d6c4948c59a0463c5203bcec91bf61dfc802400b9bf6401480384b71d92039c068807f00163a7403181d70f3e3b42005cdfb200a401c25b8ec901ce034406780c900163d840828dbf19163fe401c80770e221e4c3bfcc59201111d664580391bf6401425b8ec92175002e03f8dfb200a401c25b8ed50efe00f400587572006123c23a4ed59d9237ec80280e701a23b463c584eb09263b42764cdfb200a0344764900908c63b4695b8ffe9d9337ec802900108ba4022763cf1520463a7272ec62d1fe937ee084810f0501372649481632476385a3a4d1eb0e924022626cc4d125135665e38e1699f33d846458cb19252315e0b18c4da34a385a608c6c527d644e43794b9197223b2a5fac4f509552f6e1068dde9723120c39d4b53a5ba2e0a10ed2c704392b0e363854e8b372cfc6e0859a92ff2e44356897f1586157c5a54b1587121d4a536d403034927d611e94b492ff2d4c58a89f512fe29b41cb8bd1a3f608f41e5929d05fe0a1476449f593ea2d4c58a91fb1da629b25c8d2e3172125fe593897e976b3e9c1d64b618312477a5a9cb4b16a618845c84b53a91229b25a5c9f514da2d2c0898a6c96974f8c5da455d850a48c42ae4245a7164ee41224b35893e14042a3842a965b428c8cb8ec69607443c67c4ad7826e04cc49d45298a2214a24e2c4cb13892a4e298954e887f0b64156807f00ce12d48cc84e5087d28be5178a931bf63bba549c45908ba3b52517cee11dba118c768437d82a6097e12f844929da11446c18031089e313212fcee102b61c34ac98fa31ca6058c66c423384be08cc1be49b984d23b2a4d6c52d08611ce600e87388d671acc4d6846108ba31d24d6cf9f08d231c2398c7310f5519ae33584ec928b443c538491b8aa61642168c3d50b6105be60889ad16c20b440b7920b169505be48d89450a8e05bc59a491b8d523f645818a9285a32b5c5a98a2f123626b45b08a2f073a26e2061c5bd075e0a742f082d1018649b2581c9ad16c20cd44448a2e95af044c51749b9872a324456b49ad935a2cd4a448a2e935b28bc4d68a930a8e2d2c5d98095128926b636289ad0db22b5a4d6cc39145d24ce1c7909687a30d541e849318b86380c329c757273106d60da83928a572d8c56c839b152908be046822f275214ac24480d101c24962295c22f0d0a0ca4329852b0b0e0a242cb93a9011a397418f89310d560e4c36e49318ca614ac2c382890b2e4ea404693d51e251ace6ac8c788ca708bc2ee86290cf914ae2de85dd27520234295856b0a3a3c4a295c3290aca3b2c11790970cfa18a4161862d011a0a242ed83f900ba194c0f5838508122f4416283931e2609d413981bb025e04f429586fc870b2d641c2465389a202346bc4587845e0234342867d245a134c31485db0bba43b402e85870aca414c2d84587a14215ac1238dc8845f023426385bd25da3b2c2c390ed07f208bc27f87c10fd630d468381851e25163e8e6867e845f4bb476584c721da161c2de86ab0f82145461a822f0b1e) (ReplayFast.packedGroup 6 0x322a01ec029200a002c7b0911d10a216bc2a885af007901ee32b854a807b152c8ed917c8073002c7b08039036e2fac36e4039805240140058f61000200e42d7821680730c2c6458061005240146468fff00163d840e281db03c2077c0ee8f15200e3ff474e808102be385c3aa80b31ff2122c25080f305b6400c1f984bd24f6190a014c001007a002c7b080390052085201cc0392002002c03d8f608053026401e802900163d840008beb0416027c64580e92406503470b801b02be055c74e40e997d600040058f61007a02641058762813f1d8c3834099807240040058f61000200f410b807b83ba3a740f0958e807b00a40058f610366385c01e830b005100e6014830b0052136c0058f61191600e403d8e170eae129c059407b80163d8401ec03d191500e6014800b1ec200045f5803900ef385c01ec15f02b63a7201cc1b324061d8c07092b6805300a47ff803901c24adc0058f6100720784803900100ee14e474e403980523ffc03b8e9d00163d840008beb007a322c0af8e1702322fac000800b1ec200a47ff803900ee3a7401e8c8b02be385c03d8531013205440a2409980163d845f58001222a085a03dc3db237e3f6410a40778016056c7b0404182362a4a01cc0291ffe0a04005874f1ec100a60148463201100a66b08493008a01ec04c803900ee023480183f3082e14840148019028e010203bc2ff19160184249804501de002c7b0807702da4b4c385871123d6167438a879320a21e9c2768195054a19a49358ddd038a3ff464a884d056100e603d8c8b1ac21dd401c409980f6322c7fc8d611796124c38b87830f1e1e9c63d82a920163fd43168d89200501ee6b0807b0032013c0268fb91c2e40242e78493008a002c7b0800129d601dc04c8773026e106a04cc49301de002c7b087170f1e41442758195033616741008f1480f700043ca4077897212dc8058bef200d010609b8e168017010474e815d1c2e002c6458001225901060058c8b0002534c227403d80a2226413a94ea80731c442fa400b80e207c40b18e170e1a24a2000c0cd00ee00046b080fd19f1000608f900700ee3d846fd90050b3e12dc76480e700fe01ec275878d0f161e4438a873d0016081404d8001008600e401e8fb9191609d47fc8301013d002e0208e1700ee3d8400580cd032a06640c9407b9bf64014249807b1ffd01066fd9005023e401c03b8f610b3e12dc76480e7008206740b98fff00f6532c04d407b801637ec80280d10916123c876900280ef01ec70b8105191601dc0af83791d3901ee005811f200e078c78a81d300ee01ec11680cd019e03445978d6100fe0414645803902163fe46fd9005023e401c25b8ec90bea03a438582db05ba0b5c38a8ffd20163fd41ba82a30c5a0a94741900280f7033406780d1165e358403f8105191600e40858ff91bf6401408f9007096e3b247dc85f501d20ab438582dd05ae1c548058ff51d0618b4801400b823e01dc35285530ad603340058d6101fa03fc67c400b80ee002c0ca8129019a062c1bd8ff5010624947fe8ced023e401c0ec807b191604147b0819d03ae385a03dcdfb200a047c80384b71d9200e46e3400b9bf6401408f900700ee3b2407381231ac201fc0058f61020a042c6458ff900c200e410f83791d3a12cc19e8f1508e60fd404c8ffd00f61c4a259cbcb0e5d0fd60828c8b00ee24940d3815f1c2d0de609290be843f047c80381d31cb9002e0918d611bf6401408f9007096e01dc76480e70b3e002c7fe8ca11d3a05cc1bc8ffe82e7124ca6590508017047c8038dfb200a07c40918d6100ee0334005820507923fe40838929024a055a005c11f200e07346fd90050b3e01fc25b8ec901ce1cdc39f821f0f26160427586e1091e402c801862d19da002c3cf80672001048e6fd9005023e401c25b807701ce03f408080ff19163fe47b08061024632847fe83c905b6081439b875b18b1048e07f80fd1251047e09183f5023e3d8403b80cd01fa35840b98199033a3c5470b885503af01347be417383ae3ffc6fd900501fa358424981071ff20fd403b811f1ec212cc76490510e261c74951879318f6402c2788ca1124a223c74e81731e2913c60838ff907ea01dc08f8f610d461a7c0668beb1ffa0fac1e48cdf1d3a11d60a9890687eb075c7ff811f1ec23b246fd9005032a048c08380fd1ff235842499051230e1c743c98c7b20161cc47fe83eb07922b2a0ebc077023e3d842598ec91bf6401407384751916041c07e80511ff2358403f875f2002019c25a84f10a9a075c70b81bb008211cc04c871307ea1e7c7fe82dd0f56402a2a6c11f1ec211d4645805101fa3584278810700ee3b242a68ca106f23a722a6cff91ec23ff41f5926489e306540cc819d1e2a385c29893628967072c0e48ffd19423a7223ac07102473b1c08fc0770d461a7c06880cd17d60414645811f1ffe337c74e815f257e16ac70b853117b2153208fc0cd019e03445978d61020a322c0648b411ff201dc351869f0d4a2fac66f8e9d02be16ac70b914f023e048c15282ad05523ee47fa822d18be444486382a2824737ec8028493024511ce03b86a30d3e1a940678beb054a0aa40f98ff486f301dc1bc810508e63d821bcc0771916057c1bc447382ba0de670b81d7823e2a4a0c9c61d1e2901de03b81071ff23b246fd90052012)))) (q (q (ReplayFast.packedGroup 6 0x3d9434e9397007234fc0d980e481d300e469f810b01d246fc0ef8b3d06423d9446882148643077c01c858509a609169a4821481d3042c2c286f50dee1a74178856909a603a20d6c0390b0a067c0d6810b048a425c1c491bf0dee0bc48228dbd01d109167238fb2835b00e42c281ad0ada15a434e86f5201e18fa0d6c585035a00e437b8f650d3a4e5c807882c8367038c6de8183204906b669f84d30cc2211c05785bd01d204140a585470f91052e01c90d081d334fc2c28ddf00ea4aac9cb40399a7e16140d9803904162fdc10980e50cc21bda01cc585114e55b40d680e91c46161406684ff0212389426d82450072462c2a78c3502963e342048cf506420fd420b861f12fa2dbc7f089f2882f420c5ea907087eb184c30b816e86432d2c1908615128e271c7f08b28864327dc5b88fe1130506b607480af0b0a09140d984332ada4aec28240e9aada1614074806d0dea1bdc178810f035903a61c780e908163d92167c153141903a637580e9183a153a074c38f2ada09140d98433020606fc16785670b0a3eb499c86a90a8e03a4353801d25950b3eab68245036610cc2c2810f1bb6195c1aa854e836709142c28e2301c6034407082cf2ada131c27991ff099a06cc59142cf81c216147118211090a2c8a122c5851c460fd412284170ad212142c28e2307ea091420b85691a7e0e3436e86930dea03fc7b28c0917ee18b4190956d02060b3a188cfa31f36116c63c42458b0a34fc99683f502fa0c441d9838d1c46106c6bf8f0f2672452c35682448837160c23c44178d3a147490c86f487eb4e5c34b914a862301b48ff831087e721fc1a343d392e22f5452f4385826629b21c1c96717aa2952116c22d13350de6376942686df14542b58f8d28424f021a0c64912610c9688e929f0bc10c0628a8ee885bb0b7425e84c521bd0b7686d84bf21d10afe56b84410e490ae640d8c70853335346a385391a1d0a56220837c850f11847224251968615fc5b14249aa7a17720cfc19f09f21a1418f82490216067c35593190b7a13e436e84710bb6109c33e847d083e49643ee839303be076c12842498b7a067c35586dd09f211c49f98249063e176c213867d06520cac20f801724b22c747e181e70fba0e4c128c62d070909269c2819f8946092434284ff0b7a3b2c7e786ab0dba067c31b880f27060dbc12886a7050e1d2c36b94ea850f1d9c3654251a39e3ba20cfc2490cfe11c434284ff075216f43f585db0b0e1f04a9a89c5033d092612882490d5631042c34251849216f476585db0b0e1f043a990cb03ea20b46f183d324ba30d2124ce031c1a16f47658637057209d416291cd0cf60bfc5fe864d0b7a176c2ca904d0c963b2c02a823d0b7a176c2e6866904921b342a38d0115ae000c71e80d50f89092676585bd0bb6017423886ab0a9e54ec5ac925a846b163c416411f934e27e41cd89b481473bd45334091823e120c048881d099e18d45b081870c9e0ea427a80a2845b0904533421f8db61a641c1411f8906087c36e83730ada15bc28a811f046a12aa08fc11f043e3f6436e83730ada15bc28a822d0eca08d627c80170a9108b608084fd0d09087e04586970db61a6434989d30ad2087c11684aa843f1a5c2b489d30d261a6436d808b043e08b627c84f528aa355a10fc69729e6047c9298764823f0e2410f811f21b2425c3a8831f045a0b4c16580a9052a370427a8680845b047c1c486dd212e1d4486c821f045a0a5415f8bf4845b0c7c34c83890ea20b3c6f480a9163a19fa102cb1b176207fc4c3411f843e0e242b2847b023e1b741c48699063e389c96d8383167e02a427e8204823f087c23f847b0aca02341c4802f00360d043df8e2707062cfc192829501520b4c9429097023d087e755843a840b0e2416782d3095e0a6464142018426082c91987a501c9078e38694990a6505e6386949902f10776a1b84230f721eba0ebce5323ca399a0e9c30b225a06ea0d9ce07050e06b634e85ac833b46b465e90b308c233020cdc74b05f6099401782351a5905ce9198172833316f4065824904a24d3c2438034832713ec8c3418ba4f24bb2029c053023a06b40a041738b76490c8e385dc829f017421740338066007c1294123922618f4488411f8ea6505208cc12302322ba496e8355029e275c1e88bd922fa047c34d936f170104660b98955078e046410c814502663a120b9c14f13ae0e4495681228233048c354814f13ae04645c486c50db22ba4520815302ca445c4aa411982322ba40b9839d14810466091814f13ae04645a94173948251b40a789d70c76189c68a8b8482db1de4765414f94823e549f1823d1d962e0208fcb8317122e14a5f89d7023e048e8878b86823f2e0c31e86b9275a324208ccc9107a20e549bd8b848073408c61b803881ff16147b282fd0de903a61c794168133026400040b3a05243d42f790e2813f40ac2f490e481333a248524077a2be30ec3ac403d9792164201cd4990ad500a615682dd0cda0c22005c5532235000601e8c8b00163d840008029200a16bc03b821703be086459d80391ac22faca4e89170916053c98c88b31ff202643d3935305523ee48e38ff48133002c7b08001005240142d78077042e2fac10c803d1916077474e815f1c2e4c647fc81450a623ffc3a4871680ef002c7b08beb20d2002c7b0803d00ee) (q (ReplayFast.packedGroup 6 0xb0410c809d0b5e12aa04ec01b1d4a0e343a68dbd0bc6199c31a82c1057a2f7c2de80250b921a8410c859d07120a940f892b3221e16ac32b80db0a6604bc8f181a505fa1ddc128809c81b71d34a8184090e9e1f5429083f4803753f41c68ea50432006c06d818506ae1b542d7904c830b478c082835d0f29036e752838d1b7a08641c480db0b56370c61a81850659036e876848905c614ca011c69b0c6607d40ad83570dd2352200dc01b011a3a941c6874d1b7a08641c4869d0a2a145c28c84050046036c13f829b967a33da13fc08d0ece4a6c59791f105e1036e31680ad8b564092011c6a1071a3a943a68dbd043202b49c2802305360b0448784250b5e12ba056c2bb063e339a00dc08d071a3a943a68dbd04320e242e186ff2a06159c31680ad02162d041618ddf186a006c34e85192306181c41d826f0daa475421290408037006c1ab827f01b6150e8f18532815b1bfc2b3862d071a3a943a683892a06170c04682190a86098400d85150a2e14644879183015a4a6a2a1c35704f64b3c140401b8d5a0b7c1ab86d5003616bc89985428acf170c1c686330c020af415d869d06ae0a0c8f181050acb1e5402885328ac3192468882bb0cfd153688792b311e649c22a1d1d524e114a6306861102dd1486503819c85e3162c8e9957885df0bc4177447583f611d228ed2c723cd13f60d3814489eb4b1cacd44f191d226cc47a44ed853221cc1548f6d1ee214e473c415f9d0231bc0af8df889d7017495744d3a3fa175216bd10f1335065e1b0819722a5089616b8225227d133e2de8615060642445fe906c89830f2c8fd82ff047a45a4165436f8b760dba1bec39d28360f34182837c897f1b1c36b919f209912e6274944c86234ae418840c388e2030a1fdc3fb135912ce77d8f3888ff00e479e42ed80720bb219ec125089d073e0e7833c88fb00bc260400f8cb6003a23ccc23130511ce2ff8cfe88773aac7514427855a4e820bcc1791d71106e14290fa882f2d345b18a95271e2b620bfc3f502fe05bc20b841b02da27f220dc9091d9616f4976823d049a10244c6825f14460244a1b8a270a52289220bc6ab1d9608f47ec91fb13f905fe1fa8809082e106c2138a2320724a34a7e802f003626343cd8a0f060605fc1e54427882e28cc2138547292628a2213c3f5082e122c20d86691d9616f4a7e87c927f21cea20dcecb121208f4347441794661ac451843f594560fd4a448b3087eb2d5c1fa8ad314563c745aa854724122d1a1fac3f528762a3a1faca2b0da21b5435483f5222a2b4a1facb5707461af419a8ef12a490f9e19992c286fb0ccc9dd88651f2a0d3c26281cd260508d611a8eca864b0424192436f8d8e409c2ef41738cb21b2496b817284bf0ad472a849a83331854220825e818706640614321997e0f3c58c43018b5e4ac217ec2191b7a16bc6f042fba9120462122c45529da16fc2ed41ad835a0464a448a04835b0914037c06f048a2ac40d68ab3151a18445598a05052a2a3217cd483023109168878ab4835b281496e8a7f02a605944908a051f2a0904ad289a482971b1c8be81418fe630841fb8c1481ff110430a837c80df2a34a9d8c151566110450281530d862b042a183950ae201bc9b28355106101be5ec8a0502a606b461b8eb9106203fc4908c1b026639f41f383eb02820e345fc942f00dd03fe0d68591140a054c61b8eb910620e3c1f38207174203fc0a541ada6ca28140a981ad17aa24820d6cab7035a2a942bf907d1d8620c41c78178835b483c61a86571d723b0c3ab88310dc22cb41c784d307ca0f9c1788bda82972814a4481190d5205040998921071e0f9498c83e6828328140a98dc5186e408c9b28e3b186a2adc2bf8aa481ff0e3c0be81a720ad004e72780131b9503a64ab861b05a900e62c288a7007102be62d845918b900e60a5858502824d9407486c52ada00e40d680af01fe4ab40a040ff86da1c3a057c1410b0a03a4ab680ff0ada02bc69f958326ca06b40728103272e04245ad8fad0d521b1466f91910a8e06ec18087c100e6236c67a81b3836656844ba41b38c2218544bb41ad83ca27041f64141807206b405780e92ada34fc2c2835702820bec2a781b31f1a031488e88fa828303a4ab680af0b0a05040d9c0cd0a9e30d432b8f8d03ca4aec07a414180720d5c0d680e92ada03fc69f80c50282555c07241418cc206b2090cd691b7103fe2c284c7099a1952057c58501d255b409080ff007224f40578141028a49f461a414181fe050428a814482833eb407f8d4502821aa436286a6828306b42c280ff01d255b469f8b45018a198442881211526153c0a0836f003a1f820d6c58500723eb47b286f70d3a4e5c807863281ff03fc34e9397035e102a07fc5850dea00e407f81e503061c3a07fc5850dea00e49f0926101fd052e01c861881ff03fc074956d0b0a15b468380390c323d94074956d099a16148088504813b43c46db809d21e503a601c86191a7e161407486f50dee1a749cb81db247e03a42c286f50d3a15a41ff9365035a00e4086810506ae2ef2074c1ad01d206cc067820f021a04140a58547232201cc05791ee8367077c01c8d3f0b0a06cc03a82fd09a609141dd41b383be06b407481b305f20edc2c293eb00720d5c7b2869d272e408c2b483ff04f6026473b823d12fe47ec30741b38b0a) (ReplayFast.packedGroup 6 0x346c46a88bb00ea23c441384970d8202f447388ab273e0d242868511081204bc29988ac817b149c343407d801a02040418489071600349f1909711a9003603d8121001901d604080850ab500369fc800d00ea0204042807f077a01f405e88530ffa0e7479d83811b2902f603a807d010202f46fe882e817b01d403e80b78102020c7ba407d810220cc05b887a801b020403e800d106602de9028802801b00342b8807d1d2621943fe407d80ea00342cb88cd10a621ec354808100fe0ef441783971a5e4c5c1018efe801b01d403e8083016e02f4006807f1ae606a47b88075017e080c43d40bf810602dc05e800d00fe35cc0d48f71017e080c41940bf80ea02f405b86bb2a16020c1de88030746411a05ec07500fa01d405e85770102020c1b18852817b01d405e857700f902f643d8853072e20ba05bd5a5017a18bc316905f1902417c1ff80b6817b0e04006c0c10c5a030403a95a5010201fc317800d1a723d5405e8f4f0cfa3f2c798866f11d621c442586bb2a1502f63178435017a1fac748400d8182569482f808100fe05dc006953f05d6043c00e832f0682125c19d80bd89423ea2006c00d0cfe10d2006c00d017e02f4040807f1a4e34f469d8d2b17e2179c0fb4177818218bc03a95a5010201fc0bb8d371ea608ac33e81b11f960d9c797422b80ea01f20bbc0c10c5e569403a807d02ee19f40d8c57711d505de27381771ede21ec42e8575261621820bbc7ed0ff64c2c2ba87f0818302040418f27018201d4ad286a90102020c98b8ef900fa167c79284a11c0a012c6ec816318a901f6040808310c623347ba81ac80eb569403e8081010606c4a34817704564d949f586290c5a3c9c93080751df2030404080830c9610d47e58f251e36167c43187f506062312115c1770362569436286a9045608dc8b6808301023c7c06084770c524c5c7e58ef91e360f2470d8832846f06c4ad2817704561bbc04180811e5618cc04080830b86125c1ff8f210bca3732115d4690d8a1aa4316916d03da3a6c3824177836205dc9b2958303ca0eea0d8d5a50d520dfc0d8822b2b4a020404280831e460bd4ad880850102020c79195a50456446411b905f1e32196424b86c50d5202040428ca91e8617a47a5422bab4a0dfc36286a901020214041916d075a3c8c79d91450c5611dc11593171f963c447828f2d07921f9c120938310cd0eb6ad2837f07031aa40d8437f8d8a1aa4042807f010635c469a837f26ca45b4399862b1d290dfe03f8085010635c48078d3486cf19b47a84121ab4a048219dcd271a7a179c69d41218a8e4ab41c5833b113e3a4c42087e5107200e4090850f033e521c5c8883c86773a4c41f412180fe020c9848e93108901ee03d81210a8e020403f92e30f3650ac3e342af8762525a090c121070e11e2090c6dd0d5a22b409093cd0fb5048603e808101060484157914b0d2a12246ea8bb4855f1fdc49988d527c620a2090c07b00da0bfc03f808306361fdc15782411266235203dc07b02420cec04290fe86774b8c4528811176630743e5412180f63b9c458407b87020eb4971807b070e1aa43a9880d17aa44543e3407b80f63a4c0d68853097220e203dc07b11d6212c411808101060cec1d18366816f125c03f8083024214846ae8d630c5a17946b5407b8d5244541e8801700f60d5445f917d016e125c8e0869b0fd615341bf84850a5515364548329150114ae24b808100fe020c09085211a4e35745ff862d1ace19f2090c49706fe01fc0418d750c5a0482290c07f0bce17a46d5862d12b90dfe042807f1b46359203dc48300f502de38f8e1306fe02da1d6c3ad0fb6232423c9015114214846ce88e68a43060c1c7807d0102021403f808311664f8434c8be117c62f4c268827f0c5a04040818680875b020403f85210fee3d1c45681a3075a21e2290d3cd0c4222b2244ce1b109d0e068c5838108f33a4c42743ad8812021403f80832612235424d842311410e061c383b10ac60eb43ed818329e623441c0862d0de50eb6040807f0ea63d1c456432d865a1f0c19486850cfe42a453c84ff0c9e1e548fa827a86ff464c1f5432d8aa21f0c194917d0d3a1a142a590a905fb214488e853285f700646824009941237d47c38f891a823bf40048f84837f28c456c886516c503f68f1879501fa06fa161d2071d0d0b0688789f6857b2ccca448a2c84ff0eb41bf4251a9320cf4353424b819e48e20facbb305f502b603289a0813b04cc09b890a80370e3475282191b7a008c2a3801a8047164c226401b803607d49af401ba9fa02b400d809d17ce0e3475282190e9a36f40fa84ab05822cbc01182f0815b006c04e838d1d4a36f41c492b3015a0af4967880f0c6e01cc2e484ef049610ba056c01b013a02b431d8ea5071a2f9c10c803907120a940f8910f0d7e0944765827f1746450412e918484ff01cc0128d16815b0e3475282190e9a0e24056425196ce33ec54d409d80360e34752874d1b7a08641c481f1013a07d42d5865700420b04255910f0d7e25fc23c85c3074a18ec128934d04fe281c161852b0c36345a161cb27153509fe1e68b1b1bca4c82128cea5071a36f43a6801b00420e240fa9133013a0b04887897f2b0212ac3a695031b7a0d5c2a686d483eb0e34752864081b7443c23c409da02e006c752838d0e9a36f42f186670c6a))) (q (ReplayFast.packedGroup 6 0x45f434d85db00aa09d402c91c30012067c84784bf0d6d01560238d3280133b2c0f48329001209cc8be869d0656067c02a856b043606ac956405583d209cc8be869b033e0154a1b854a80ab07a41398bd904ea170418b814b04ca0ca4a7e86cd033e1734334828900aa0ef493980d480ab07a4a7e827322fa1a6c2ed80090652067c03d867d1b4e015410c407b833e1aac7ec8c12801300240f4832900b253a40f280d3077a0c5c46390b9086e0cac2e094fd0d9a067c35585cd0cd20914a8b953b121e025461a8ffb16b200d43ca807b025a14c4945921f09dd00260f484990011035621b80d48013067c004854a81ab03540ce8047198e12dc113832481ab1adc06a405580aa18fa06eca93225100260f4917d0d36177413a85db049210dc195832929fa067c2989437016a08bc635902323920374a4e904d194a0022192ccc308c24312122c19f0a9507a6342832503d21a1433f84cd1b621fcc12241e98cfe2094572835503d2128c32583dc8947067c945854a87bb067ca8694f1045d07a641292ed29fa067c3558ae50dae16f476584a30c7e548c02a83dd0a962f5c0f4407b8d6e01ea06acd971986035486244c5a9fa0ef41179522813f027c2f385e5203510ee9ea843a839b08f463e40f7a7762194262839d06660f2c1e68f95069e03dc0e684348a570d5419644b7a01a38b21d8c0fb096e0ec2293c733037511c62938aef08e22bb45668615052a284a238c4711426054c363917d0a4e2bbc566852b15d6186c2e181210a9a56940a287a91b9d15362938aef159a2bac30d89af04823a5c01991948a57044c50945278a4e443c3ff8af080b353f402c45278a4e0464295854d26be136c2d0454d94263e5411e89af04823b2c575452b95e6149c2bb81188a4f11c4354852b033e2bac2938aed193e445c566842b15ba05143d486111c9514ae0cf8aeb135e4f8c5094527868211c68878af086df09c41b743a78d86054c1d342f5a06a1152162d16302310a261628101248a178211ac2c319ea1acc234845d103630a20f4c4292a76067c2ec82732a522d620a4c46108b2333a03dc219194a31dc7da80d5053101663258f490292562c9d4927525da108c02c92752b160a2480782f5186a01ec89c4149a4ea0524765805502890526ac593a90c96562c2de84711d96176c33e8149046a1d9c789849f098e37446bc81e9045d05262ed911b0cf902b63558148801b0034056437d801a0df203bc00d00ed148600694228973003445a44a1801a30ea24bc00d1b691226006910888f300347bc4443801a322221ac00d26050f26006879e8763003490943af801a46621d6ce8f03590e068e8926f099a03d467e437f8b12166a0b5c16b0aba386a062c0c50c090d9e139917c816f1b7c3ff80b683cf07940f3936485e322f427c92d5270a0bc46bc43638d8a45f445786510b5242642e2433b818a3032149c29314a6151ca448b7a852706c43628b99067606668c581b0816f0d9c05b819906fe0d8c35495a50abe254c54f829322a50dfe345822a86c708ac0d8861b06c60dfc11584130c3606c4362939f0ba2277c2d986591c5e4e648b681ed09aa2f643018e2922261d7c13891ae86ff08ac209861b10d10d8ea2089d4816f06641b183670456186c05b8ae71362104c434436386c60d9e1158199271a2dea1b1c19906c608ac5738413280a56944954363833202de2e681b10d8a4b8c05b8701153d06660d88bd906aa08ac1b1861b033208aca3e81b0833308ac2a381b106c62bd4526815302ca25840cc93f92b4a23f20ccca4d02a606645cb436394a6151c5cc8bb312ca4fe45558c390f362bea19dcd5b15f50bae5cd943d15f90aaea7e8072846f20b41428ecb047a0ac2115c1b100e6044c51341f78ae230cc9b241b183622e948858a56836306c45bf948914ad06c60d88547173a295c5d9879b12d106c62a38b9d15fe1aa452b8c3917662abc7ec896883530aa41568fc6834735b43be82ab1f9905de24f957a807f00fc22141218e8a0942060cc9719b217bc67540bf8b1a490437b40b796ee0d648878b7d06aa4b745bc935b297e08f44ea831b1922141c0ef8bd9236a09ea042c4092ab1020e35588b2810301545f4407f869635f49d0407dab221eb49ba407b8d561b7493a958b06d60a2203ac1450d5a0f72006d10f00fe003409980810345003600687b7001a01d43d98f95047a090476587d280eb0034042808300ea01ec3e590ff0f9d01ee0418ee717aa204203ac07d0a8e020c006808100fe01ec03a87cb1e8e229203dc00d00f6020403f80b70f7901d6006808100fe01d444f87c6816f3d1c42f408381062f5405b4083817e3a4c04180c110a502fe01c881700fa02dc74986a900f6157c6718832816f01ec00687bd01061f7c01c87cf294e01f2041c08300f602dc05f875310be00349e687bc810702dc671808301834e7403e40bf871202fc6718082817f01ec05f40b780fa1aa403d80b70abe02fe7498832816f01f49ce807d001a02dc3dd81ad010201fc7a38547107d02f632986308107003403d808101061eec7ba87bc80fb01ec43a800d0fb6020403f807583f20682006c00d00fa1fdc03a807b10ea01fc04188d911ce067c98488d480fb01f468d800d1dce22ea03ec00d08f101d60068829001a232403e87f7001a3a4c4278333075e) (q (ReplayFast.packedGroup 6 0x202039c07d010202e42a380bd00e64494a448a32817b052c03e40b9810201bc03e8a2d0a8e5224599409187361302040c07d01224b74048808102fe2b4456d8577141e1af403e86e30c76170c05e408182fe03645198b4f00fa1aa4199808102de00241fa80b9129245cc1a384070abe45e205cc07d010205bc00483f502fe03645198333068e56948bc408181b205fc5198333068e05fc06c83e1129202040fb83f5146602e48bc408181b205fc5a783e1129207dc1fa8a3306662cac2738347047a45e41c88eaf152e02042d08571264e1ada0fbc17f01b228cc199809127ae4cfa06cc0d900de03da06cca2904064f3c514409180de2d24516817f16ba152c0488c1901b105fe03e80731ca208040378ad5145a152c0488c3901b30254548409180de28b45a48bb3128501be06c806f146605fc56d809103ee0e441c48949152e101c0cb927e83ef0364037833302fe2b6c36081f707ea0244103816f273e22ac77a84090a46143409785331671081e7ca823d1c9a3abc54b41f7a9fa024206cc0d903ee14a40b7863d0d720244152935b185e1b94371823f03b217c433a806505ca086c1d880c32342095a0fbc09129fa0fd20bfc07d2786024206cc07d0d72024403783d10c4e18ec06c939d00f903662eb86e4812301f4048800902de07dc06c83030b9a01bc0bf94e317aa25249fc8ea7152d036604881f700de272403e800902de173406c409187ea01bc04883f5040e07dc4c682178d7216d43048f33041b14d4432420787ea07dc2f1807d1a260904103820d0c7617942f3867f05fe375c14286330c6a1a6c1ff917d06ce09b47dd420d80fa3e5435c921b0dc6210c1a5820d0aee28a2106c6a90a8e3f6404e41f780de07dc03e852b041a05bc0fb82170fd201bc4e48529043718f435c86e50ce61b8c0ec85f10cea0b9423c421780fa14ac037807d040e08361fa817f0db23e5434d93fc840f14a468941f7935607dc77b83f483ef01bc2e6811302fd01be1558207040201f4039800902de083403783331dea04bc5eb854715962b440fb881280df0834103807d02a61b142a3816500de356c4df406f80fa01cc004816f0d8a0c0c7538d5b00de025449f420d8402081c03e86c5141e151c6ad8a28840f081c9718a24840f080415581bf00fa01cc004816f0d5252244dd83031dea3a9c56b8fd9151108068c5807c837f522423840d9818605fa048c9c927c628ca040c5cd00e62ce42e5916280fb443c03e808115b205bc048807316c628c4061d4e306f9017e71b8423049e091c02f8f128103020411c89468123044c518408192661b5203ec081146202440398b630d7a01f45a1833301b22cdc28886908103030c04883f5010216d41eb897e81b3030c5188ea511ed030e518809111360fd2048ca31012201f45a1819f169a3bcc5b186bd0aea4164371409180b2067c5a6807d16862d8c2ba81be81032a5451886d500b2067c5a6807d16861fe45b1407d80fa271c06180d907ea09041008183012202545b6842b1fb2020410f420180fa271c06c83f504821b3a06ccfc3018728c4089894700fa271c1fa93f50fae2cda03ec07d0722425c36a407d80fa2a5419a80d900fa251c54a833500e62d8cac88b3719e2188456c407d8712080414e807d15b20c8c8a893d880fb080406183f51a36251c03e8b371c9a14544fa42018402016403942018966142c048841683d3348477588c083cb079401c8b770a26443c5c68a4306660e9a0f2c119221e2e3406a86d91ab611c20d1c0fb075d067619f82a082b303545454143a9720a2a06ad2e301a904b6199915902a60d4c2f6854081ab0354362910f02262922027c04f07d1035606a80390d8a1b24357910f12fe548452493a5171903563628548817f493c8ae404f809e4b7402786c90cb21bcc1ec83d50832361c45392330ed60804887812d041a02fc93480d514e22f544c140d583e2056c75680d522f504b636486590832229c9128798809f013c09683d902861ec4103923f0de61a4c1ef86dc825b050c02783d90f6204b4105923f0b561bda096c143009e0d5488783d903e2085c0f092bb0259050e02783e3021a49a4106821306aa443c0f8812d817e0f4c06ac0d5297629c206acbb32976260a05fca3b16d22ecc4a840b584822af2027c04f1d964b3c02785c113521aac98c8280809f443c5ec897f009e0e3418d8fc510160ecc1da8c63020a2fec91f81d104ca02641ff80d4809f443c5ec897f06320f1c09680b510ae417405f819d0502012c0278d9104a64b440768221207e050c0ac419d847a08a482f9359028627c49ad89f6817f4174141827b1fba012c82f8d91052240fa05ac12d17b2443c193831507b606747ee88ef1b0e08b434e869f03461d2c1328d81003a00bc05f80b505e64c744d341a382b63ada0cec12d0066099c0ce802b0032094a0cec3db062a443c5ec897f05ea424404c865f17de36fc738412d97b20c6401240bf9bbe02fcaa840b39ada068c6a88d76813f027c05940d589aa1da2069c4270695002600b8008818321b4060407b896e3b5a00ad25f252d00260f4832929fa1aac0048ecb04e645f400a807b01221b749469339072501ee0f48ecb04e645f434d85db0012093c2e0843b03d23b2c02c83290989015666b8edf02c23e82004c1e929fa0ca40a58ecb04e6) (ReplayFast.packedGroup 6 0x1b14072829b2af2079c0df92a50a0a0e4463382cd29fa151c0a28e8b022201bc5ec838d04da47e475a81b286c7151c0a28e8b00de236c717838d036706cc03742cd84f22f6215dc4ef00dd044615d81be81531b1405482cd02220b9c7a08d0b01521b14166811105ce151c9f586f500720d8c43e95790c5a21ac7178505017e40b425642e78072162c1bf41118152342c088810905ce12bc68580a902220b9c1d843b5a912244a1d8d371021204149af854700de034401c86c5037e05bc60b818f01d2051470f896f244e0ec44ac895b01fe242a1d8c94d0a490ebe833845d20c50b9e03c854705ce54b421542e7819a033ca7e9215090210c2088c54701a202a416683af06ea0ec421584fb02220b9c5f943758d8a03a4149837504fa42c48b643b1815201bc36284ef0b521bd406680cf09624f0c1dd43a7887a10d21b1c0e5167e52c2054c547061602a410ac0390d8a0d8c1d340a98152151c18583af085601bc1c1821509de1e948c843af80721b14ac083a7817e09f210ac06f061610ac277880101d31b1417a40a99a16327c0b78ebf015208bca7e80e9258e0852074c54700de0c2c01c86c504fa02fc3b7918104c242f43329579191a0c441c683a701d200e490b8058874f0794238861b1a050e362a3814519e90e0e2d48103254e14120aac1bb02aa151c8db41eda7d616248b681ed105a2cfc930836b25590df636295a500724fe437c8d5e86f300e402c40bfa4c602fa1b3d26309d50d4e9318f0084a3498c128433fa4c62efa192d26306f10c8e9318a768633498c7364315a4c6300a17ad26309850bce931916685d7498c39041d5a4c60752172d2630af50b7e931885a857b498c69242aba4c64aba0f9d26303e50a86931847280d3498c0344295a4c63102149d2630ee10a46931872c8513498c16f4127a4c6049a141d2631c1109ee93186ec84cf498c3824257a4c64c6a129d2632a09093e9318b508493498c4594245a4c6463211cd26323c108be931914a8457498c3534227826604dc48e422186c206b2103c6c3177106fe93186dc82c33b347c78161198506c68d281570a3214ca0ccc2e32a5d05fe264802280bf15e402f414b9c06192445b9424816f498ca0f92ae80ff498c88a405980de066403f817f00b2002457d80b715f2185414a8a14816f05fc0a58059833201fc57b926300fe066450a833302fe02dc0d880591fb2222453e40d3a20201ba03fc20700fe22541208f95147e081c03f824123f63e5402c8095140501fe03f81bf241201fc101820702fe4954069421f8c2a01ba03fc17f00fe087c2a38a4c843f01fc113822102262e5203fc22702fe01fc3348009043e034a03fc07f0456089ca44817f02962dda115c1bf25c62dec5bc94e3147d089e1138221040e0904037889d1f2a28fa113c20704823e545264207844e081c0df86df078e29348ee83e684534b8c08c4227a92206fa103c20713260884a4489d4837f498c0bf81b1016e01640df8227222e2772113c1bf044e05fc0048293045606c402c8e512b4a03fc4ef4227a4c6016488b8992837f05fc0d880b704561b140df8a4f01a6394452886f10882133a0dfc1bf24c605fc0d880b700b230e47ec8aa68443151c0bf421fa9122dda0dfc17f0362002414981bf1ca208ac07f8c391551086e13b8eca842f498c7ec4207a4c6445c02c4201a4c6445a0bfd10f02fd07fe12084d283ef104403741bfa88601620ccd263222a01620bfd26300b2445c4f08a551f2a4f8c11e8ecb173d03de272806e81b3104c0374059a21e0162069ca4f0012294a02cc059070502f627c8c2a80b302f402c407fa5c628fa02cc0d900b2002403f80b712c62f54527407f80fe06c4069896124122432069c1b117aa462452640b9842e03da03fc0b9142a2f5449540598172066402c910f1735016606c807f00b2443c0d8896703fe4f3a03fd10f12ce02e406c8669173e0bac8b982db01a62df409c86d300fd034e887896701720bac0bf8aad162a278409980d282ff47ec06c910f12ce05fc5cf824113c233c418f81ff036249a426d85a682ff03649c78059036103660bf81bf03ee036455580b915f625940ff9525052507de0df81f7040202e4115916f1255080605c81f7037e462449541f782fe06fc0fb891f187224320fbc1f726d608aa0fbc1ff0186549450141bf82fe25840998ca682ff05fc5ea817f149a02e450a8a5303fe45cca1f8395132639641e7833105fe0fca0ccd10f15f905fe48680b9125625940618965017224ac4b0822b09d2207a0b7d2630abd03668878ba28173443c1c180b9017b151c971895317aa28fa05cc199017215dc36f8591017a04cc4868c1902a6247c1c3835521ee3b0a05ed1891dea243205cc96117aa2932056c0ad00050206234806e80fb11840374073a21e25fa037c08100fa01cc2a3806f25ba0af2039c0b9017a01cc971807d12764fe454440bd80e6036403e80810a8e02f41fa92cd144a4f8c03e893b2b4a26ea039c07d0102065403983350a8e2b5c1a4407380e601f4040854713fa565c544407380fa02040398547037e283a039c16f00e601f4040806f01ee151c512416f80e6036403e806f0d5202f41fa93f501ee157c4c640d980e601bc56a80d9073a28b206cc06f15aa02e4599807d026e0d144a193f922a62a4205cc07d0a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x46ea1e9d10f29cd0f46887922a8773443c5af43b3a21e46aa1d8d10f1cd10976887825c875f443c43b438da21e23b21c2d10f15090e0e8878b0686ff443c58c437da21e2d921bad10f14750da68878ae286c7443c5b8435fa21e2da21add10f12a10c768878982862b443c48142f3a21e287a178d10f13d50bb688789b485cf443c4fc42dda21e2eb2168d10f14bd0b368878b1a857b443c5e2429da21e2dd2148d10f15910a1e8878bb08507443c53a4267a21e2a6a12cd10f134d095e8878ac68473443c5064235a21e2a8210ad10f126907b6887892283d3443c4c341c9a21e24520dcc61100dd064e99c8058831f145402c417b9cea0162065c22b1baa032c202838901960a7414141559f1a01620a4c17b045504562b48058822330d402c410380b215fc4f140ff93fe2a7207cc40f00dd02fe26e84bb05b9028e0fc838480b7028c02d82171579029e1ab909080b7016c5878a67072e029a051c0a312f1016e051805b12f1028e09980a28153552403740a7866a0f2c8fd83cd03e20d7c31282a7072227c202dc3c700fe2c3a019c02f06b500b676991fa803b01bc00e80a700b613bc05392ed005a02fc02d80a90e4e1624223875700660dd449c40a9817e016c053801d00de13bc3938bd904da3a6202dc0bf0b12162c0ba805b05de327202dc05b17b202fc39382711d31016e5ec82770616029c00e806f015203e402d8547005a01bc08a80a71346103c2f081e481f303e4037801d014e0c2c5ec82770152151c01690d5219203fc22086ff25da27ba07fc61b24d208e207cc547005a00e402c806f003a029c1858bd904ee02a428980bf0b5603fc02d857102060ebc07c89a308ba366c247855681f32f6413b830b00de36847f590cd01f22f641388e8b203228bc0e4843e8207118c08a84571b523fc483684930e86088c138901e8153040c054846308ae36a47f882ad20d902a61d780a908ba36841568fea8207040c088845920ca3f9c1568d9e822341cc7f982ad1b65040e6d2906b055a3fb207fc0ff1f3e3ec422c8f9681ff03fc7cd845d1f2503fe23184571f45029e02d854728e610ac1be80bf0a8e016c8b092370ebe16ac00e80ff07fa10ac053878717b103fe037842d00a2040a053c10300dd016e02d80a7019e007440c802d0d8a06fc78692c507660e4a02dc05b003a01bc25384af0eae0c2c277405b8d8a02fc05380cf05ce007440c85890b1600e402d918f1119016e05f85ab27f201fc0538547003a00e436284ab07f2198402d81ed02a9029e2a3801d103202fc2d585890b1600e436280e501fe029c0c993f909560fe402d81bb02aa413c39985bd0455016e02d8a930b7a094a07fc54701fe007440c80bf0b1616240728e8b0b5601bc08881491932129a0a4c1450ebe08d2088c30b00f2224c25740ff817e16ac00e806f0a8e03fc3af8bd91d16086c081c145046903fe05f801d00de00b425787f30e0e1c9c27740bf817e4bb405f8bd90d8a1b6400486f5003a151c01685b11bba2aec3a780ff13722b3c12b8369037d03fe004806f2886107c0a28c15233e07a416a809d01fe1c9205fc6c50db2560c36286f5003a151c5ec80bf117a22bc8c882f1085649440ba8d43022102fe36286f5003a151c0168039020616c46ee874f028e38bc05f4147959e09f41fd82aa82074fac362801d0a8e051c2d8820f15760e2c7548102828f1b140a38e2f0de1051e5ec86c50dea00749288111a26216c2081d2c7247d02be26b82f4803b0074057854727f2051200ec103007202bc2a393b9226e16a49f586c50dea00b4133801d0d460444148911b0c7d04460a284cd0b521bd431481bf00fe06e493084ad0a090076129822b028e00741a141038b522052057c5af0b5202bc9f98102815f04442d493eb099a560c36286f50b5e01bc016803900b2040c27d82bd010e491c18591f116b609649fc81e705ea33d418880af08ce058c14341038d8a16a49f584cd0222040c01686f5031e16bc2a3829b0706012c7058214815f0b340a48555015d05260a48cd6859b332c22c8cd2857b06ec024808916b50a6e0e1838b1649040e6f68c0f0206556a088c02d0d8a16a437a93eb031e16bc2a3803917b2472c166829b19ea23740088111057a1b6416882ed05e6291c4db895a85e74efc02c42ed943a522457742d1860645fc23842bd85aa0c0c36c87a8853700b42a388e526ee0a6a088c5a927d61334ac186c50dea00b427f92ad057a0444072429b805a151c1688ecb05350b462a3802d059a1b142d486f523964fac0c785af00de085467a861b04710b3601686c50b521bd49f584cd2b0605d408486d901ca0ee4163c393037d0a6e0f29489132d08e64ec94891331063e266810f0866011a088c3b9072502a67f282ad1b35017662d8555199500b6016805d04ee2f6202ec02d049a151c016805d0b5e08e408880390d8a0c5405491b705e605bc1a1411187224482054c2ed0d8a01742d48039005a16bc054823902de063c1b140a99c5e464202ec05d23221e9441380e880bb00b411c802d00721b142a3831500de02a4277842b00ba46dc94140a9849a00b6054831d0152044401682c7037d044636280d701c216246c5833b037e16c416883911b7900b60378547022200640168175089a0a6c21684ef0b52141433d93ea853753f48ad411185de) (ReplayFast.packedGroup 6 0x1b1c008890f1b62171a050c06d05ba0d04036852d0142132c2a38917166a39040a58406814336c403682dd0a8e028410c88bf07be4ab2050c18b00da0b7436386d900da151c05080f48317052c88e81110016062c103807d1f3a1554781420798a21554639414b80da0b7436385470142245c74f814b184e04a40f7c5c30455062e63b807d1f41052e03682dd0a8e028448b8e9f166a04547858d5681eb25ac209853a814301b41a082dc810701b416e8547084a0d04280406d85ba0284036842508520fb402d8db10826020c12a8945018b0ccc103408380220314567406d8296108c05082dd00760fb42a880f503de01b40c58083078901b62a881ef05ba043c0848261021a108c0509581248e00ec1f6806d25d6062c76582a3047a0c4c6e9875723920c841a584ed000a301a130c24723ad03d6050814b084603d428284cd1c19052e0a583f9093e10ba0a5c05b0826052c2a8822f08d1052e050814b00223a34487805b07a652d20f7c4690aa1052e050805b0aa20b74008841d02960f4c0f7890f296907be27d84f300b60984a3591fb07620924023835729d5052e05082dd02de2f9c3108ea501b5028605084f70aa1028616e814b1b620e040508fcf04da07ba050c14b0852016c212801f00720b74a4e85031aae0cec2b080a08677136c204833b031e0454236839789a612541f1414b872e0b741ea805b02964cfa1eac5cd17823a345ee8e02872f0b7424f8e028703181433d8ace8677201c70142dd86760e04233919b00b601cc20482dd27ca08041ea42dd9e2e0b7418e8bb312890e061c0833b007211947e181e917aa0a0a1c0c381067601cc23384db0812087c23282dd08463f0c1af94fd249a3f84178432185ae0f4477a431b85fe0c7c18d83208703136ca26433b86760024239846709b6447423b83810072054c1cb8b1102ca30e44bd8095157d0e5e0a983971e662c021cbc0391766482c1ce899f012a24ba1c0c1b900720e0458b8bab18722ecc562809513010e061c08bd512da3e5475290f8870315dc1c0860b0b490e0601c8095133a482a19dc46723362cd419d86d90d361b141c086308677119c8cd846b08f20cec239846b08ce466c5dd8b35122e14b46ab81150afe219219dc39708e6119c8cd891708d60044362833b0a3a14b488e91c90552051cad2816f0a761c3c897926102a639fa1cbc46b08ce466c23c8473122e136c008839d072e2eec362833b0a5a447415481472b4a05bc0d99369035911e658981b9161911ce235846708e6466c23c8a6488e711cc88e847786aa42a2239c46708e611dc004803909b611e450c8a690aee4bd223cc1b908e511de00481b914b111ce235846714b629ac01c8a6f0aee136c29592f5143511ae235866908ce087c20985010846298a235c66908ce004410f8413122e14042118ba70a5a14c488e91c9176606cc2358bb70d8a0cecad282a9028d11ae5d386df0aee482c6ab88c3073a0d5458544678a8e01cc232846708d30d5c0f74467843e067c211840906c6136c310807f05823f8418e446580e606e402d41ef8a6216bc88e8c6b03de151c00885af0a624474635846700b6104c23284f90066113a232d11d18d6408c232803307da055a233c19f0846440a232c4a5141206ec18e4463882e01ca230c4312139117e2a78ac322f911760f08e4088b7132c72044598afe15cc143445791162742220c18f022910fe32f83fb07e61da2037c46b00dd10f622b806e88771174037443589c201ba219c45b00dd10c622f806e885b1194037442788c601ba20fc45900dd106e233806e883313a40374417888201ba209c61b00dd10462a9851e877f154c1df41918aa6064202cc56b00b1103e2b68058880f15bc02c440588f601621fec48300b10fee242805882fb05f402c4187830e01621fac48700b10fce2c680588313062402c41838306016213fc51b00b10056aa9801484670e1c13f4231846208ca0bbc3f902ed0e9e00e84f48053010c014421d803a08721d2c0091f8507960f28b8e8627548c39d42af80de186ca1b805a854f196415741a98482521431d841b1e5105660ac81a91ade0a9c6bd41a9835240ca14cc3a500e50126084911d009209e48be869d020744b42994049a23a00240848039225a151c037844902ea0c2c94f95931f1a0164299869d0d4245f436c827107ea12b433f846d0c5a0ea40e28299042e0124081806b0626364c6a9845920850c4e87f8830820716440818989215a42d422c90c48533164410c831309da21cc14c810307e603b47ae8f6908820e9a1fac92d0a050fce10c859109e2040c7d043e99a262742188c31100dd0dae89685330a950c4e4b5860b256a13c2154c24522b900e63ff80390aa1075619a8333047105667e38d5505523f4201cc64b02b208bc01c920d02de45942d18313204900e600e819f00b605641178e2100e616d41f4803900b20dd428994c082b3192c1f4803900b200740cf805b02b21d4c81b851306ea0fcc45e847703aa0dac73d43f3803a1b24451807287d300e4245801d033e016c60080730fde01ba1f3cd1100e50f8e12089d087c3138c0374181830201621eed32700b10f6e887903080b7443c02d43d9a21e36ea05ad10f016908b6887822c859f443c1674321a21e0c8208fd10f023d0816887820487af443c5e143d5a21e)) (q (ReplayFast.packedGroup 6 0x3f4c9268097015a54ec22a85010772105c6d240ad85e20d7c926809707b602b206ac085000a013c19a851302d6493460e82f8810b02140b6804e810b013c1ac805b157201cc78b83e903ee4e7a027c0ed01aa02140778139062a0d6c0a18073297e016c0278215228e0e540924143854e050c10a4139842e03ba076c0850072082a06ac0ed010a2f5416b80a305e502b606a85bd1fa602b2076c00501da2f5416840ed810a07ec09980ec824b0c0c07b86770cf218ec10f949700e503be042825903aa08e41a381130169032e11e8241033902160b780850ea6405c09980ee810b099c09280d5046a144410080cb010a503c02d4125a9fa08bc02d813904ce049403993d3046a00e412b818f04724e7c20494d90a65049602d813904ce06341bc81ad0072095c32c86c90b862f9c0e8846d024a08d420a87a2824b063c1158343024a0b3c1ab8ec4831b0de40d6803904ae3c5c36485c317ce1bfc74c846d0f46102420a8235031e14cc12982a08273016c1bc8039042e209c09c8f17063625149ee88008273016c415823d1002063417f831b02723bd41ba888705a104e61ed888702710b267208d8b12350ae629781a701420452157c4311f9238d214ac29500fa10ec659429588c232da147c28b195a10c4840428b887a10b465741c983920c7213fc37507c63e52124c3fd094d07260f481c90186085209cc37d02720d6a119cf7f19561bf40b191a51c61076e0ed8c26845b3d44879855521dd089e6168e6100fa393a108ccdd0aaa3392105c21104160c72109cd2300b50846109821100b5084e10b82571a460b02108c21702da095a105cbd51289032e0f68139046902162de834906960cc411e80cb0bc2021411a4207811a101a0d2c39d05ad0676765805a83070e2c0c1818f1d620e2c0c181a5033a2504a3a41bd80b60b9c05c82d6834b09fc1fa8406814b0e2ca2f8183031e101c0ce8eb107ea2f92043c0870149028605090948317060c207415f823a309a0a8ce5b1cca15546f5414da9320162096c23d267e08b2076cef5034a0b5c04b837480db07541a4400580da092400280ed01df3bd411c40ed800a454a05dc0ef01da38aa036c35500da376c14a815081274d5c7c1406d8a8e4b741aa800500770514010ce3d004238cca768e3500fa10ec612911d1c710086213841f1c72360c71a4005800a01fc5818355065a01fc0028b03013a007468492dd0e4a0d5478382d5043e00841ca83a3044e0e1c1f282ff0ce9008603f800516064b74392801d1a123c1c90d400580fe151c002819f0042016c10381f700761f0c002403b80e611943ea40219cde0016097800500da04b40498547004204bc002806d03161aec01d8c6b029a408c0888513051614fa01dc03b025e001403685470042097404985b109f6447494f85330a0e3334350815f07a100ee01080930b6204bc002806d0a8e00ec1f68207017618843da81bd223a04242998d07031e0a2c6c741bd825e472463540938a8e0084097800500da097404985330b5e063c0de820701ee426c096828a837b04bc04985330d4216bc0de90971c6e0b24aa341bd8a8e04bc002806d012614cc11783d104ba1a840afc2af1116016a05dc12f000a01b40964093825e0014036812d04260084ad3820b0a8e04bc002806d04ba14b42d780930516044408a902304b603dc1fe8206812747244614021825e00140368445025e00842a385a9000a01b40c586bb012615c405d85330812057c31081bc840f04cc1ad41bd84ba062c1e881bd02661b8c1ad863b01ee49dc24a41bd80b6104c434415f825e151c002806d012616a405d8533081209747a6805b082621a428383d0817702ec29685b7051e12a4246835a812704bc002806d061630dc2228c6a80db556c108838f061644d40de4021800a162c2c4812d0126376a002c207025e00142d8806d067a408c8e594992392113c08883650a66037c06680e1005e002c119822f00fe0a8c096802080db00142d88547025e01b4299869d0d421a940c783230572307412e818b0516057c1388607263e01ca15cc5190d3a04bc0969451071e11fc0de406d800a16c42a3812f223a01b467a428b8afe062a0afc05502be312c0ae8c7682bf04bc219816302bd09866748ce118c9001661b800484ab09547cf8fb100fa31d212ac255086210ec63c425598e202047d14005825e16a400285330d3a1a9418c8255058609840af842d087a31c2130c16302ba310c21e8c4484ab04bc00285330d4a1a7418c86a10a8e16a413b830b2ab609742ef825500b605742098ed91dde10f477042558bbe016c2098fb11f3610f47d14005825e151c2d485710ebe0954ad3830b00f22244aad825d025a062c35a80052b3233ca002c15d000a347468c843b1a3d0956097875f0b5209161618cf5010210ec15c420787be06fa096c54706f2144c09981c907b2081c02d937302e604b403942078a8e04cc0e483330072097496183950c420f44a5f828b00e5062e09981e882b3363482d82ad1fb5052e760815d1f0d028684d85551e69020e2108c14806701b42a380330012466a019cdb105ba170c03680a10106052c16e86c70a8e0044303824525ba0d0401941298fc601f40ac4035998601f485a4033806a00cc1154035883a1402019c0350252094c1808033094a06ea0a5c2dd00da) (q (ReplayFast.packedGroup 6 0x8ca048c54f001e019c0c7808f1e2501de2a78067031e01dc047c089040d01de2a7813d1e26003a039c067001e153c21180b080bf085c02f4067801e01cc03383a5012e013c007819f08b24b9c04890fc80cf01cc0478077060602d4039808f009e019c10b80bd814607a205ad2e7014f003c31d823680ef013c00780770579025e027800f033e0a1c90e81e8812311b492b800e811f013c00782e700ef144c2bf86bb0dc6499c2ab4073aad2003a036c0a30639019e033806d05ce0964039804e80db019c0368077005a0a0a03bc04f00ce01b4039c335001e153c1a4913d23f501b6007854f052200e4027851304ae451c1ca806d08da43f42b886f50e321a7411c8073026a031a036c303001e153c21184ad011e073415b406782761b7c35d857f01f5009616080c305ad003e036813b004a4754007405b8eae1102007c09700ee0094033800f00b6024414e81f709a62f440d440918a9e025c0338ca30121025e2a7807700da009402d829104024f2c0d2825880ef01b40338077068a07b203bc02500ce025c03b81e8812f019c67880ef02f501b602d806d02de003c13f808783ee07fa036c02502de06f4033c13b00da05bc1c28067014d01b602d813b05da01b410b8d23070901b609d82ed00b609042a7813b042a003c1b482b5050a535409d8025059a153c352818f279615fc06d93f122e9003e2a8800f004a02d4043809702de016c05e8413004a05bc06d82a5023e01b40958513025a155c467846d052204e4973412d83b2016c012882b047e15f42bf838d052239ac1cc8bce823f00940b780db00da01dc9e58290801f153c007814281b7009409d8215059a270c1c240bd8276036a007c571012e003c2a78753202e04cc29e8348816b327c04bc097010e0c8204bc08700b6090404b80bd11160d2c209825c812f016c12084651055021e2a88201010e025c0d491fa812f019c043922305fe1aec1cd8097150e483204bc067010e080410986bb07360b048fd86e50c7a04e403983fd0d1a04b2043c2170402096405a809680cf080410b813b070a0cd402d93e905d9003e007821700ce0e440128087027647541de83b306ae05e2043c087001e085c012813b0d6a03ee8ea86e6810f019c007854f0ae203ec1c8857f08820444046817d23f608f41fd830f05a60b2c14b808681f7009400782170276019c1c891d5077a04ec1ab82cf02f1025e7ca823880cf016c03382411056107c26940918d761b9c2b8857f0221019e09d800f042e00942a7811f04b20b9c35d86e70ae215fc088816906c1003e012800f02de016c033806d164e0a4405c823880ef065c1e6406d82de07a480b809103d9019e09d816f042a2c9c1c2400f801e009402d813b0a9e019c0368077042a0b341bf8369111609040b68c050cda4b9a03bc13b004a028c0e4406d827600940ce806c80cf01b4007813b00b6063403b82ed073e0e8409d831513a20bb4334809703ee14dc4e8806701f612741cb84bb188d03ee03384b50345025e0fb84d280ef0634036800f00b6153c03b835b048205b41a381ff274615fc19c8337092252cc395930880ef003c02d807702e6003c02d841f08ad01de02d81f70cd201b4033805b012e3f8425a807705660a1421d87d507cd025e036805b012e019c7f084b5034209047f082b5180a175407d85b923ed06360078025031a016a036c00f004a016c036817b031b0a740f482e7035207dc0c641a9804a0b9c120805a831b016c0c692c900e50636701846d093505ee0c6817b00b5063609d818c80db04ec02d806d02f606361768345062905ee0e5854e80db04ec01282cd057a451c173400f80da003c0c681d10276009402d817b059a0f5c15e8413035105ee0bd854e83a300942a782e702f71aec9e5817b0dcd072e9e581a5831e53520c6c463004a380c05e846d031a0ff2007c00f027601b4012805b1116067617681a505cd003e036843700b6104c03e841f001e0f4c269400f88ca02f40128465033a153c32492ef001e50c4136891b08b232d20cecfcf08c901b6012813b02de01b421d91d500b6104c09d8025033a0af418f9385040a169c143419d82de016c209819d0276482c0e58c9f06fe33c418e41cb827649346788382833b0ec4905831f270a06b2036c13b004a05bc03691d5004a05bc14893cb0a9e050c0128dad052101b609d806d014f2c9c10a406d804a04ec0b791d50982405c2a7806d00362212036c13b004a05bc1de40258072013c03680252526029c039406d80da08040ce88fc80db06740e581bf00da405a0e5c13b058d067678582170a9e00e403980252552029e09d8417014d01b6099806c801f003c0b5418d88b243f20b9c3e309a505b60c794b482d7063c1fe803d02870ff4220413b800a154209cc63b0c7a0a62075d1fb1f2a03aa095c30503fa0f3a065c385019647ea075c1cb06960ac415b813b05c203ac04d83ab229a1c4a092c3fd095503be80b84c081db04ac20840b187fa38342de863705ee177c12484ad238e085c05840d58f2e101a042c629080d013e322804e80df105c10f806e809f021401c80d5009e47ec11e83d30339035610080850072013c12e9152815b14cc0a4813d28160a843ec4085810a013c0df8b27202d02160278085000a0bc41098085000a0bc41af803902e601cc06a843f00fe) (ReplayFast.packedGroup 6 0xa412d854b0432497c29782b9034e11742034037806e01060148cb302c62c7c71c80410236034c91b87572046469405080e102224ee4226403782b63e1a014c00f000a00a4ac9814b1c7201347c3912d0616224406780cd1b1a416c01b801d0a8e5674a478145023a3cd407e839107160f04151907b1c3240f201bc00f061636340149593029638e42a58531210a0114297804d1122416c89680e701a203340ba8ec100c63e1c5ec909d0b32107c84d908d089a114c011875700621b1c0a481950882123484a80a1077e026c25e83770e26128483d4029801e041401487952b4e007c8428547006e423422f8450806f107c84e40298616041401480370f2900a600780051b1a567c76080632b36077c83d81e12136497c08295531bbe3cd40e28219032a0e9c08b800104d609bc84e8fdb20b638440ac92a100520b6c0b883090e26427c81e866907923ef42fe862d2a55045e002959f1d82566c0ef907b24be0414aa98ddf1e6a045c3a7908502324a7c7ed4119869a12241f783f1089a423207cc41916e5036e07080d101c6132c06d405b8ebe016a075c0050722070416940a5800a0292037c0eb00de2984007800500122ea458493e302a627b40b28ea512e503ae007806f001205ca037c005175e01bc5d484131612232c07589ed048252141819255079644141748435092e1db42e985b50c8d03ae100813480df2ebc07592ed0812108c5b5806f01062eaa075c135032a04640b982c5081203e4a7e89ed000a2ebc5848303228e495494880ea82e704645d4816d81b2458a09ac973000a51e409a8bd514c104d62d38419176629ca095c00f000a3efa054c547001d004e00980a923120462054c005001e02a4009847116420462054ca4b00262ecc08c4013801e0074009807f94960ccc684834880270514009800f00122f540998a4300fe021c8f28a45082e06e472940878682003a03fc00f0012290c31393b71322021c51a4013800a01fc23881f917aa04cc05481450026291420b863d043e075a009c005028a04d40ad8dbd0b5616bc09580b11a5210ec0094135801e38042098141148504ae002800f1b7a16ac2d780b11ca6104c4128a4281634adc3ab844d003e100489980b1022902a600281451bea056c6de85ab1b8a38ec29c8e3508be114a03fcbd5148d0016007835525c60014054811902da04ac09c807f026a257c9b38958826b02a403f8139000a04d408c816d028a04ac09981fb1c7a37d48a48b3b0cce4e9c71f416d826a001403f80a902da04645238bb312b505b60078005027214ac0b6817314ba4624539417382da02a400281f482db003c295807f0769059e6988689083e307c61e413997b2003a05ec43f0179030e13081390876030a09cc13919ad050e39a847c8277047402983bf080a12a209cccd30aaa317209ac52b001d04ae96e800e8153003c1aa80a88107020c00740fb806645dc67a40a9801e4f0c05440cb917e003a054c00f019602a488e803300fe151c0959177122e47247594097852a53b404b40a9815203ec007807f0a8e14ac4cc89e91766240207dc00f0152032c96e94ed0a6201fc2a38669026a108c07d908d00420a543a79593029504d600780cb00fe151c09a89e5132e2ecc47f41358812104c09c939f13cd02a600792dd019614c403f8547078e14ac09a86d908461b1401080a902661f4420c909d043e51344c040a982661f444a780a9130904d6007852b25ba032c298807f0a8e0f1c01081350266003c5ec81b30fa204e620c909c826b04cc4bb93e3122504b60178fb71b5d04ae00792dd08ed03ee07d811f87c203dc4f440fb931e27345d988f881df103400740db9a0e1102065c00f00fe0d5496e86d917b21a7434d86210196036c1f593ed0bb614cc8c98e730e723f7a06dc00f0db21a741938103001e188436c869b0d3a4b741aa807f0a66176c39c8e731b5d032e00786d90d3a0d5496e807f0a8e452422980cb24d60ca448b854301a5032e007807f0a8e2cec36c869d25ba0d542a18c62818f3fac7f9843d1fe102f6a2b850081631d5c226805d0062076a053c0a70102109c21d8cc8814f029c668843d19b1017605880b500ba02f420d80c38422318205ed0cf0aaa3cfa02ec081084e017205ac0b50102109c66740b599ca106c86940b184c22a0c216822c814f10b421890cc8147422c84f843d2125025e0338cae8127024c033c29500ce4242049ccb7195e00cc14a409187120e2c2784077826e059a039d4ed1b0641d4216907a80db296c2bb8a6e80cf0204846405f883e106c657404f80fa024a025c70f05924a3c7204025801e0024280400f804a53f40074025827600941d7800f0a9e012c1b48423009e1ebc02f404f8276009410a8bd505e5012e09d8025001e122c02782cd0096067c05483828097009409d82ed0096085409d82170195012e09d837f075e0654007854f033203dc7f084090096146478985e08097003c2a78533025e4a441a54025801e012c2a8819f004a019c07b806d0581019e039800f0aa2067c033836301860dd2012c025001e15440cf804b062a0c7418180a70ced0096033800f0aa2067c051802480cf01cc025804f017a0b9a025c00f1d96153c007953b0a9e019c0c78073009e04ec03b8095012206040c9840709a24afc0dd804b29ee0334a8d835723aa)))) (q (q (ReplayFast.packedGroup 6 0x2144038911d00423aec20f8ec48043017c03988510196057401040719d7a01c47c140738196017c2248029012242442138072812310ec21e8ec51f1642240ae8531004101ce75e90811f0614c4038c15d1c69017e635878911c2017c01484271d65017e635878911c2032c6c1805f1d65013e09c804e80cb012c092404f80ca013c065800100de080c20b807314d206e47c58071212101de037850101f200a2039c41702a63af473e8071834e114a032c04f0196000409c8a6f00de080c0a98c391766152c73e8ac51302018c761814307b9018601c850107fa02f2027c04f0272039a027c0cb000204e40a980bb00c245ac9718165031e105c08a8ebc80774b8c0b24037821e04d2018c9cd0832273a000c06500620074000844908a6082c0398caa800302a4000803700620afc000801d1d7a41dc0d4825302ba3e0a01bc0a9000200ea018c0a90002051400e8021004f342404e839d04cd00060008027012e16bc2d4806529da02a463580dd1d6605dc08e8193009e02aa013c065000202a401380fd0d3608042ed8c6b291e46a46d74027800216bc01482090b56019407e80a70d3a1d5c22881150062017410b83be80030194224830b02ea02a400e8027006e00041c586230b5e083c01482830462082c59e94ea806f0194224801d223a569c01481a920ee10ec83f402780ca112418580a9003a00dcad3874f019e041c31183910716073412c8849004e0a8a01bc06508920c2c05480010716188c2d7820f0052011c01b40658152117a023c43d084e424201bc07104fe10ec8444001815200740a6800104ea224422f801f08a200dc0238029050609640489080808f224400f80a908be1144083912d04de00740a685af0402011c04c81cf19dd000600e814d00e202a400085a902121e5400f929900ca4bb40488ebb210e14e413f40659d72208483e4001803a053418580a9005201dc0eb912d2b3a478ca4793b908a2033c08e85b10c4609940e3839100020a8c03292ed002e3edc8e880b301460734221905480ef0c2c2578076850741d421e907680ef0c2c14192cf06160a0c0f88201005200740a6830b015201dc83a8d851c623f5c2498137139501de00e8071015201dc0e54283803a05342d881bb19de450c24680fe812f02a422f80968463053411888d284ff4204ad38cae84d7423c84986e120ed01160d48044822b1d5c3938114840b038461340d992960f8420c894e804f036401340ff81fe081451e424781f201ba0a1c5730afe01ba06cc247028502460e580d903a100160028090809700140254267800a1ea207ac00501e9003ea53800e80930124007401d803a003a074c0e9001d0976177800e81ff001407f425b800a0a6a12cc00524e50026004800e83cf079c0074257800a412a129c00520dd0926002864084870014aa9423f800a0e9c0074239800a11d20a0c141001d08de0028300846b00142784233966a003a10ec00f000a0872118c005046106d600281b4845f0014608800e845b00143054227800a3ef210cd2c7001d085600294fe8427001455c4211800a46f2105c0052171081e0028830840b00144ff41ff800a391a0fed191001d07de002896a83eb3a2c00741ed800a36f20f4c00522550786002853a83b7001448241d99842003a0ebc729001d0756002870e802f005c00741d1800a267a0e7c005133907360028988808f001402341cb800a20da0e4c00510090706440800e837b0014a3c41a9800a53c20d3c00524bd06960028a7a834752bc00741a1a8d2003a0cfd3eb001d06769b2800e833300144634197a2da003a0cac0050725063636b800e83031b1c007417d8d8a003a0bdc005120d05e6002893682e700145084171800a20d20b2c00508e1056e0028ade82b30014570414d800a0ef20a5c005161904d6002832e824300141dd411b800a0f0a08cc0050431045e002898a8217001450c4105800a287207ed17d001d03ce0028a1681e3001458240e7800a288205dc005162d01860028b08802b001448c400d800a27ea001ce610006001400a8e4f001a30b420d80e6802b10dc0018226801b0054001c02904e2387413b8e0f0446003471582d91cc20c2c00180bb055a4554731803f23d2313c2f191e51c9d00fe02182ad0e8e47b4381875d0486104c3bd4015801e001400e800d1c5630b403080f31cc2089c20d8e4929da0fdc3af92b70bc6512472f90b91cc6390c33684b8801b003c014800d0a8e09e46168e6101fa089c20d87571c920fdc3b0400d801e0014014826d1c3a09cc7078e61007e1c248d993431cc6005407891c9186e472c0e28e5f1c86003425e86d7024218a472b40f1805209b470e82731c1e00fc38491b3044609e46e587851c860b0c0858044807f001400a802904f230b4730803f044e039e72492b701c2497c8e482c2802b001400780291cc200441368e1d04e6383c13c8c2d01ce03c46ff8015179a086492f9553008a377c10e8dcb03c206547218de71cbe0d341868747236210e40e740fd844e003c61680291cc2106c724814129d90286002903a8137003c13b836e8027004c4854063800a46e200ac00502160052022c0050e3501068118c37029900de00793050bbd00a60148cb3006e1d5c0334037801e01047c380370052096c02285470b5613f4050840e808b00140208f87006e) (q (ReplayFast.packedGroup 6 0xc4202ac001016601bc060831100aa080c0314055800e01bc059802f0ae6078c02a82590b8e01b42978cf500fa107c667406d8a66052409e834280c707240b8402f822205540d781be800f01bc2ce80011236132c649816b2a210006037859d0002246c649818f000e569c1b5400781660004037859d123600bc61b8c93057614c4003402f867e111a003c18f0a66016c001d5a701210006059806f0b3a053400086a10d4a14b429794990a32063c28b80030ae600bc18580bd000e512c0c881db05ca059a017c0b519e9001e0a6806f0b3a02cc00086a10d4a14b4297818f0a2e000c18580bd0f9a12bca2580e1100e03fc172825907c237c2001c063017a512c172808d02864312000c06f00da000c000807b04aa0aec0fd853103b602440209023239215cc0dd802f060e03340034091848a0264161407b80da000c03bc0b3017a137a000c5e3016601bc0a6807b01620c2c04e80bd000201dc302808d017a05d402895a7019e0334068835324223a8203dc07b04a9000e059806f0b3a053417a80d101c2472400180910a62569c1618ecf02c202042cf8c6c81230dac031400381661d5c17a80e12392034406b80af088201b4037859d0ae6000c1f080ff012214cc1b5813b00b9024629895a719ea020480e400381663ebc776820302ba08e40018531015901b6059806d067e1142036c06f029a0244299806d04aa01ec12c80bb0df6335205dc59f0132058c66b407b80f6167c8628071216901ee85990c300fa3302036c0b300de0534ac980b12b4e0c2c04e80bd019e03443428ea1018a01ec03b806d218210ec85a406d8b3a15dc0368ac5187202ea048c0b300de16740a6870d0a620aec058836b013a0c2c05e80cf01a21a1475080c500f60242062c1cf04b2027c4378ee302a610642bb8a7280df01bc05482068183132417a406f8152030403780c50d76050c37340c5822205a411040c18ae24c8403740a792363ed42fb809a80d701ac11a4097812e18f406080c514ca06e405340c5812e18f406094fd1d964bb44cc823d23f6282c04b863d0bc6031410b8122818b10242de825f26ea28e42118a46814f029c04b863d018218ec5328d131332080448981f919e2282c7728926818318ec05385e3002e19f433f80e705fe02ac43786e10795029e04b863d0c76030408280090c4e19fc0858117014e02ac0dc82411f8217bc7f840c1812e18f42f1863b22ae041204bc0c50bde179c35c85e3012e1b841a685450a1a144c08a8ee1186e439a04bc3330d720d4404b85350dcd025e04b85b52529025e31e85e30dbe18ec06e8113029619fc33e8317016202ac06285e70bde005c07380c121ce1b8425b8199012e220c77140e789920ffc22a84030c61037619986b901ba17ac799820d0d210376199834e813715cca62400181360002069c21b0001032e0ec8000817b09c400040b3831a0002058c279000102ae1368000814f09cc000409d84ee0002049c2690001017e0c0805f023209240f6801d015216ac0a280b101261d3c2e186010c76028c04e802728da3422051c0030133026421d80811851026661884311ca5025e0ef811a812700040c0805f023209240f685ab01620aec13884de80bf080402f409180ee02360468427083e42ca046d0ab0876429a03bd0131b323f8c098906080c7018c03b8427085a331203bccc10836430a031d0ab19760204857405f8002060403185ab0b5e01dc044820f041202a42e1865d00be0244300827104c61d5c42386390316112c02e80ed03e50226044808d02ea00a2048c5c30302197402f860120be0cfc647407780c6083c10485af030202a4030842b1032080432e8217233901c621d807d19c900be061802f21e601f48704067825201aa031c1a7010e170c11b80630402085c47e81bf036e0494255846d21fe019a031c1a70a960804038821d0426018c064818280e300042a58087046e170c0d3824300c2060403882f50c023a8413882bb0a5a2f041444073848e169a038c0950a95019e037818105ea06b410386010c7651b407986bb2acd018e10c8e41114d01860a0800080bf06042e191a680b3105c116404f8cc613540cf4047803a0b240ce4031899a067a010c11f0061000601080cb00120004ac991c9089e04b406f831f18c501160258060805f030c218808121ba439c2aa8f4480530174207402180024724070844f01fa06040fa80df0cce00bc132869b0042318c108939b0c650086ac98000803710641f081588003032c00d8045049a00240008047009e0164014824b0041016600d8045049a002461f845301420a02014c29500520a2c033827e809f011c000854b003601141268009019e03446318453006e00a4049828e808f00042a58045003604e400492cf08924a7c185810923a206a46499547005201dc048826a808b3b2c00d4021806e318a00dc01b0076013c00d8001292208a200dc04f0dbe032c0008021034e0114229801b008e1e248f180d2808f00a40d384530dbe018c1578059044e017c3a780472a89017e46187a10dc232e202cc45301fa1a1434e832b0a661024ad3829504fd006e00081190dbe01140d380630486095c08680fd012a377c205869d00b2006c0da81850f42230c2ba82068043032c02f844900e6214488e807100423e0420f8f8a8043032c02f844900e6) (ReplayFast.packedGroup 6 0x2da00cc00b122e000404a8017001e006400d8531005e0c44116821f03c1006e0058017122e116c0008095001e000c01a8533046600cc00f822d037a07840a1931e8033000404a800f0006408c0af80410a65002e00080952552002c007902300960062005c0170072246c0058d830eae53b402e400b802e00e448d800f0032006c12a800b0066007e7da8fab0aaa3c2200dc0170072246c0008095001208b40fb8143082e06e487340198002025401c8009002e003c0178311045a06e40fb4017802e11041ff80010222062400c801b003e0084924802587fa00840128053001e0c44000921f18d206fc11a837300cd009624f80252851008600180010a6600d4059849f0466487c0df867f06e218a4115401f802e11041ff8111001e0aec29890230121006e00b83fb0881005e00c800f002e135406d83f309b209540de822d082e025c87590e50102336a00bc01f0b3207ac0b580170035007e001801f080e00e461b83fd0035007e00081bf07120064001808f0312061c1b6910d0b32065c0cd817d007237cc00d928d016e09f407789bd03fd006e393800f1ba6015200cc0a50001003e0008095025500360a1801e800700040548003012a0462001c69d0a5e02a40c7852d0002003c48d800d002200640bf8035005e0c440fb81b902de050c116823528f6024c120800280330044006818f0d3a02a4007891b0a3214b435282bb0eae0a4c102802880230254000400d8a5e0004185879d00361a7400680bd28f6037c070800f016200443428667031e02a448d86a50526145c00c8807017e0714350852d013a177c18581b301b2031c053902920e6027c290401b801a038434e80110a5a003c0c785170032201c05486a505260c2c297850d02ce05a42ac809b0266235a008c69d001a02f4a3d80010152245c0b78048801b02c4185800d015214b4008810923e60ea433f4019861614b425740118d3a0c2c29787cd1d3e14b40d886a1013a177c05880a9017a51ec25786852552059c0d9802a801f1a7429780a9031e14b4350803923020044007830b013a02f42ef860700361f3400c8e9f0342059c0d98021094e00ae06c8e148043116c018401b8d421a74008800f017a181c296809d0bbe0c2c8c080390a5e02a4352800101be53840f3816703663e4406c89171c29006634e80bd013a00340c78001008e0edc072823b00f2243a008c69d0d4a07f40278292801f1a748c080390a5e02a4296800105760c4401a809501ea33d2006c69d0152063c28c852d0d4a00ac00c80c901ae00440e0817505be022401780390a11000e7f48c8508663fba000c001000606543a94003a9fa000a000c003000200e400e8ea503ba0034007803d075a00841f0841900350086010802d146e03dc52e400f801a000c00080391d4a077400e800f008a054c4ca8a5d01ee441410f806114b5011600e949e80372a6461c8a38801f00340078000801b000c000803903ba007400d803d008a00340b9810501e652ec0ae9152808b044c001401b8036056c07b80f0807b000c000801d007a05f48c0804505ea3b74777807d01a6312202ac2bb009714c4020404581c6038409081a2808302440198cf48007000400186ff0002013c0744003800200e400e817d03fa000c020850100960aec11f830b02ea0154097852f027a04fc0224055800205f4299852704b5012e0008039003a010428081f503fa05f4192827b0a5a053c21782a9159e014402b825d01d607a40484041800200e400e817d008208042968531084a012c15582a9042a09f412e80ef026a08440808064800700040fa81fd0072007400180410a62012c07d81190121012e000801d02fa0c2c88e95a7019a0192020c00103fa010415d830b095d000e00081fd007200740be8501000614c429782fb05c61ce415d806906d6013406780cd278208bc0258084800700040be8003031e0554154827b178210bc74680d5159e0d0c12e822b0c5208ba001c00100720074280811900aa07d40fe817d009603340f3800300720074280811905760c2c69880d90366435202ac00103fa00e400e817d0812010415d823f061612bc02a804b019a079c0e9912d02ce03640d98fb100b2438a02ac001081201040fe82bb003a05f40c7815506d6013406780cd045e075402a8bf9010a01d202ac409000205f40fe80410576063c0aa804d025e05d409e8045a8660baa020c001007200740be8917008900f60ee8024806b2f5c012402f9236050c87390d7086633a2003c18f0eae001c220401f803e01c4870808119ad007e8798ce90862439a00ac91b02c6030a003c4d50eae00f2000c00100de167408c81a7257a001c02f814d08a6007c2b98014803f00d485a90c50e9e107c85640078002001c037859d03e2069c08c92bd11c6005608881ab037d001e037859d000207c400381d1001204640ee8072800f000402f806f0b3a073c0dc81190402222c0e64001800200bc0848795003e4a64059911d10a2055405e830b000e01bc2ce85730082080c0fd80150a664a240e186a1122e0e44303804880833e847da841f1f3100be003800100de00bc298803319ea0104811800b02a209840b185731f6900d601a90c4805f0004031800700de053410181fb00aa005401781e30ae6058200ac01502f230640bd405580aa076a031c0b30182))) (q (ReplayFast.packedGroup 5 0x1e000821700250016000803a8007000400e854a8003004400380e10046002c043800102de000c007800b030202a4003891704aa0014008801f046a00840fb80f50b86090412885fa8007001c066800500061592003c00d02ea002c0c08003000a0054000835d0022447c003400d8032000c00280150a66002c0c09445000205bc1b3800d002e0044054800f04aa07dc07a823504823fcc7f88431190d00660018005002a14cc0058181288a00040b7835d0022447c00692b701ae03440508b592b4e049c0a34015800a002c0c08003000214cc00a92b707ee035c00c902708522d640934019800600142998015256e0344ad3801117da016c0068017001e2f040ab8c270586001400880a9001e036467a8081181500560018011000200540b78fd4802b00040b78003000a14cc00b800b030202a40078001003e006404580211782006c37f85c324520a7c97080a304aa16640f9801508810086030800a803f000c0058181019602da00cc003000a14cc006801700160604007801f178211bc00d85c304aa181c0558018803f020c005401b801606040018051049e002c05e828c8033004405480f500d5005e006800500160604054801100060004280911f06ba4a04003cb5903dd001600880a9000614c400293c1009a507c00382bb002e00640af801b1aae0094220401b8016001c37f40198022002c00293c1009a14c400382bb0152021c48b4017802200149e0804d0a62001c15d80e102be036a003c00500220b8c3ab844d088e1104070815e800b002c0088007004601dc00581810022001c0118531037e1fcc0008003071202dc054800f05760c440fb80050482003448b80f5234a4882006c0870015001e0058531037e00041c4801105c602a4068912d2872001c94c84cd098e47cc30284ad01565432003c00b00220b8c29880a905761d5c027844700ba001a005c0a90016005c058800c802f000c17e400d80160274185800d08a600440008019045a005c20b8ff11b5241b41568235000a0b4a00cc00b013a0c2c0068453001e006c00f8f5b1eee3e7c6a580bd0031007e005809d06160034229800f00020d6421d8d471eae3dcc6f78043055a19c405e8f6319360b64111822518fe45547b68f9d0c5a3e9200dc00b013a0c2c0068453001e3e8c7bd8f5f1a9e02f47b58417026100667b382d9044600fc6294017843e06e40f0800903ed0036005800301a2569c081400b8002005c059800b05ca360c3ab94ed08a24794393805d06f6468a005c0170016006448d800c8033002c15d8531001e02cc8c08090801702cc005800300021404125816f006e0064154827d2516) (q (ReplayFast.packedGroup 3 0x46003816d2912298a000c0011489003e0008b8a801700045c940078022004c0b68001000e00e400793e3001608044ed400f8002003c0b2401380020044004801302ca003c0f2401380221b042878153082e1502008c00725c6000401c8a4b012e1ae400986e5042e0692007c09727750036043800680130024003400b800201fa003c0010016000c0038d09026e292c0b28c39042e2a8a003c001001604dc0b2800711be291a003c001001604dc0b2800d02ba3ccc0008007140200040098165040234344c8400d8002002c09b8165079a000400581370006009c10b81ca801745fc77a80010026085c00091531401) (ReplayFast.packedGroup 0 0x9001a004400180070016003c00280b90001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37765 : (runProg 6 (evenMask 217) (s37765,get4 s37765 0) p37765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h43 h46 h54 h61 h64 h76 h84 h90 h91 h100 h107 h108 h110 h116 h117 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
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
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37765 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4318 u91 91),(R Z7590 u28 28),(R u1 Z3 1)⟩,⟨(R u12 Z776 12),(R Z5421 u91 91),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u65 Z1700 65),(R Z6666 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2660 u116 116),(R Z7080 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4472 u100 100),(R Z7741 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5515,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u117 Z1903 117),Z6799,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7194,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4934,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,Z5632,Z1184,Z1184⟩,⟨(R Z2077 u100 100),Z6894,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3322,Z7299,Z3322,Z3322⟩⟩,⟨⟨Z632,Z5050,Z632,Z632⟩,⟨(R Z1497 u125 125),Z5768,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2425,(R Z6990 u116 116),Z2425,Z2425⟩,⟨Z3663,(R Z7445 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4352 u91 91),Z7618,(R u65 Z24 65)⟩,⟨Z811,(R Z5442 u91 91),Z811,Z811⟩,⟨Z1746,Z6733,Z1746,Z1746⟩,⟨(R Z2688 u20 20),Z7112,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨Z285,Z4547,(R (R Z7766 u28 28) u116 116),Z285⟩,⟨(R u117 Z1067 117),Z5549,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,Z6822,Z1954,Z1954⟩,⟨(R u121 Z2961 121),Z7221,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4972,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,(R Z5656 u100 100),Z1222,Z1222⟩,⟨Z2136,Z6916,Z2136,Z2136⟩,⟨Z3384,Z7336,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5223 u100 100),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1563,Z5831,Z1563,Z1563⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z7014 u116 116),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3821,Z7471,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4391,Z7652,(R u1 Z40 1)⟩,⟨(R u26 Z882 26),(R Z5466 u91 91),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u43 Z1773 43),Z6755,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2833,Z7139,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z314 7),Z4654,Z7788,(R u7 Z314 7)⟩,⟨Z1110,Z5578,Z1110,Z1110⟩,⟨(R u7 Z1995 7),Z6851,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R Z7252 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4996 u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u121 Z1280 121),(R Z5684 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u43 Z2213 43) u44 44) u171 171),(R Z6936 u28 28),(R (R (R u43 Z2213 43) u44 44) u171 171),(R (R (R u43 Z2213 43) u44 44) u171 171)⟩,⟨Z3489,(R Z7375 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z703 u110 110),(R Z5252 u100 100),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1603,Z5867,Z1603,Z1603⟩,⟨(R u121 Z2542 121),Z7041,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4074 u100 100),(R Z7499 u116 116),(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4439,(R Z7703 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z947 84),(R Z5493 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1828,Z6774,Z1828,Z1828⟩,⟨(R u117 Z2866 117),(R Z7165 u116 116),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4704,Z7824,(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z5605,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2036,(R Z6872 u116 116),Z2036,Z2036⟩,⟨Z3231,(R Z7276 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u12 Z551 12),Z5029,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5706 u100 100),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2332,(R Z6961 u28 28),Z2332,Z2332⟩,⟨Z3551,(R Z7413 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u71 Z740 71),Z5290,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1646,Z6246,Z1646,Z1646⟩,⟨(R (R Z2612 u116 116) u118 118),Z7060,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z4120,Z7533,Z4120,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4324 u91 91) u100 100),(R (R Z7595 u28 28) u116 116),(R u1 Z7 1)⟩,⟨Z788,(R Z5426 u91 91),Z788,Z788⟩,⟨Z1712,Z6715,Z1712,Z1712⟩,⟨(R Z2664 u116 116),Z7086,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4484 u100 100),(R (R Z7746 u28 28) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1025,(R Z5522 u100 100),Z1025,Z1025⟩,⟨Z1919,Z6806,Z1919,Z1919⟩,⟨(R u57 Z2941 57),Z7199,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4954 u91 91) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1205 u20 20),Z5637,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2081 u100 100),(R Z6899 u116 116),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3351,(R Z7305 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z644,(R Z5208 u91 91),Z644,Z644⟩,⟨(R u126 Z1535 126),Z5773,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2435,(R Z6994 u28 28),Z2435,Z2435⟩,⟨Z3670,(R Z7450 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4363 u91 91),(R Z7625 u116 116),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R (R Z5447 u91 91) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,Z6741,Z1758,Z1758⟩,⟨(R u117 Z2757 117),Z7122,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z289,Z4570,Z7770,Z289⟩,⟨Z1079,Z5561,Z1079,Z1079⟩,⟨(R Z1972 u110 110),Z6833,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7232,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4981,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1226 84),(R Z5661 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6920,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3390,(R Z7341 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z680,Z5234,Z680,Z680⟩,⟨Z1578,Z5842,Z1578,Z1578⟩,⟨(R u108 Z2485 108),(R Z7020 u116 116),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3854,Z7476,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4404,Z7661,(R u1 Z45 1)⟩,⟨Z897,(R Z5471 u91 91),Z897,Z897⟩,⟨Z1788,Z6759,Z1788,Z1788⟩,⟨(R u117 Z2852 117),Z7147,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4667,Z7798,(R u71 Z318 71)⟩,⟨Z1119,Z5586,Z1119,Z1119⟩,⟨(R u71 Z2010 71),Z6856,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3055 121),Z7258,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z5001 u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R Z5688 u100 100),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),Z6940,(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3501,Z7385,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),(R Z5257 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z5962,Z1614,Z1614⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7047,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z4084,Z7506,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4450,Z7712,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z998 84),(R Z5498 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1837,Z6782,Z1837,Z1837⟩,⟨Z2878,Z7173,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z335 7),Z4724,Z7831,(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5610,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,(R Z6881 u116 116),Z2047,Z2047⟩,⟨Z3254,(R Z7281 u116 116),Z3254,Z3254⟩⟩,⟨⟨Z599,Z5035,Z599,Z599⟩,⟨Z1474,Z5736,Z1474,Z1474⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6969 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3610,Z7420,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z748 71),Z5295,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1656 u128 128),Z6370,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2623,Z7065,Z2623,Z2623⟩,⟨(R Z4205 u100 100),Z7543,(R Z4205 u100 100),(R Z4205 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4339 u91 91),Z7602,(R u1 Z15 1)⟩,⟨Z800,(R Z5432 u91 91),Z800,Z800⟩,⟨Z1724,Z6719,Z1724,Z1724⟩,⟨Z2669,(R Z7093 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z261,(R Z4492 u100 100),(R (R Z7752 u28 28) u116 116),Z261⟩,⟨(R Z1047 u53 53),(R Z5527 u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1931,Z6812,Z1931,Z1931⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7208,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z386,(R Z4961 u91 91),Z386,Z386⟩,⟨Z1210,Z5642,Z1210,Z1210⟩,⟨(R u57 Z2089 57),Z6904,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,Z7314,Z3359,Z3359⟩⟩,⟨⟨Z650,(R Z5212 u91 91),Z650,Z650⟩,⟨(R u126 Z1546 126),Z5781,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2448 u107 107),(R (R Z6999 u28 28) u116 116),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3692,(R Z7459 u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4368 u91 91),(R Z7633 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R (R Z5452 u91 91) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u100 100),(R Z6746 u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7128 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z294,Z4623,Z7776,Z294⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5566,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1977,(R Z6842 u28 28),Z1977,Z1977⟩,⟨(R u57 Z3019 57),Z7242,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u26 Z446 26),Z4986,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1235,(R Z5666 u100 100),Z1235,Z1235⟩,⟨(R u108 Z2177 108),Z6924,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3446,Z7350,Z3446,Z3446⟩⟩,⟨⟨Z686,Z5239,Z686,Z686⟩,⟨Z1583,Z5852,Z1583,Z1583⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7025 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3966,(R Z7481 u116 116),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4416,(R Z7676 u116 116),(R u65 Z65 65)⟩,⟨Z909,(R Z5483 u91 91),Z909,Z909⟩,⟨(R (R Z1815 u100 100) u107 107),Z6764,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2856,Z7155,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z322 71),Z4675,(R Z7806 u116 116),(R u71 Z322 71)⟩,⟨(R Z1127 u118 118),(R Z5591 u100 100),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2018 71),(R Z6861 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7265,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),Z5010,(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5693 u100 100),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R Z6949 u28 28),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨Z3519,(R Z7390 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),Z5266,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1633,Z6030,Z1633,Z1633⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7052,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4096,Z7515,Z4096,Z4096⟩⟩⟩,⟨⟨⟨Z141,Z4459,Z7720,Z141⟩,⟨(R u84 Z1004 84),(R Z5506 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1876,Z6786,Z1876,Z1876⟩,⟨Z2897,Z7182,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z339 7),Z4731,(R Z7840 u116 116),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),Z5615,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2055,Z6886,Z2055,Z2055⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7290 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z620,Z5040,Z620,Z620⟩,⟨Z1479,Z5750,Z1479,Z1479⟩,⟨Z2401,Z6976,Z2401,Z2401⟩,⟨Z3633,Z7431,Z3633,Z3633⟩⟩,⟨⟨Z758,Z5301,Z758,Z758⟩,⟨(R u1 Z1663 1),Z6510,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u179 179),Z7070,(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨Z4223,(R Z7550 u116 116),Z4223,Z4223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4344 u91 91),(R Z7610 u116 116),(R u65 Z20 65)⟩,⟨(R Z807 u76 76),(R Z5437 u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1735,Z6725,Z1735,Z1735⟩,⟨Z2677,Z7100,Z2677,Z2677⟩⟩,⟨⟨Z268,(R Z4508 u100 100),(R (R Z7757 u28 28) u116 116),Z268⟩,⟨Z1054,Z5539,Z1054,Z1054⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6817,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2953 121),Z7214,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4966,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1217,Z5650,Z1217,Z1217⟩,⟨(R u121 Z2119 121),Z6910,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3376,Z7326,Z3376,Z3376⟩⟩,⟨⟨Z654,(R Z5219 u91 91),Z654,Z654⟩,⟨Z1555,Z5820,Z1555,Z1555⟩,⟨(R Z2452 u107 107),(R Z7007 u116 116),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3756,Z7465,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4375 u100 100),(R Z7645 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R Z5461 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1766,Z6751,Z1766,Z1766⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7132 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z298,Z4642,Z7781,Z298⟩,⟨Z1103,Z5572,Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R Z6847 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3029 57),(R Z7248 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4991 u100 100),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5671 u100 100),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u43 Z2207 43),Z6929,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3470,(R (R Z7360 u28 28) u116 116),Z3470,Z3470⟩⟩,⟨⟨Z695,(R Z5247 u100 100),Z695,Z695⟩,⟨Z1595,Z5860,Z1595,Z1595⟩,⟨(R u57 Z2516 57),(R Z7036 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨(R Z4064 u91 91),(R Z7491 u28 28),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4423 u100 100),(R Z7691 u28 28),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),(R Z5488 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1821,Z6770,Z1821,Z1821⟩,⟨(R u117 Z2862 117),Z7160,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4699,Z7818,(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R Z5596 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R Z6867 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7270 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5016,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1447,(R Z5699 u100 100),Z1447,Z1447⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6954,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3545,Z7405,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z725 7),Z5274,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,Z6146,Z1638,Z1638⟩,⟨Z2596,Z7056,Z2596,Z2596⟩,⟨Z4114,(R Z7525 u28 28),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4466,(R Z7735 u28 28),(R u84 Z179 84)⟩,⟨(R u84 Z1013 84),Z5510,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1897 u53 53),(R Z6791 u116 116),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7190,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z343 7),Z4926,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),Z5627,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2070,Z6890,Z2070,Z2070⟩,⟨(R Z3263 u125 125),Z7295,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z626,Z5045,Z626,Z626⟩,⟨Z1487,Z5763,Z1487,Z1487⟩,⟨(R u43 Z2408 43),Z6983,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3644,Z7441,Z3644,Z3644⟩⟩,⟨⟨(R u12 Z770 12),Z5312,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1692 65),Z6602,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2656,Z7074,Z2656,Z2656⟩,⟨Z4248,(R Z7578 u28 28),Z4248,Z4248⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4319 u91 91),(R Z7591 u28 28),(R u1 Z4 1)⟩,⟨(R u12 Z777 12),(R Z5423 u91 91),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1701 65),(R Z6702 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2661 u116 116),Z7083,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4474 u100 100),(R Z7742 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5516,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u117 Z1905 117),Z6800,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7195,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4935,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1197,Z5633,Z1197,Z1197⟩,⟨(R Z2078 u100 100),Z6895,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3325,Z7300,Z3325,Z3325⟩⟩,⟨⟨Z635,Z5054,Z635,Z635⟩,⟨(R Z1498 u125 125),Z5769,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2429,Z6991,Z2429,Z2429⟩,⟨Z3665,(R Z7446 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4359 u91 91),Z7620,(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R (R Z5443 u91 91) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,Z6737,Z1755,Z1755⟩,⟨(R Z2689 u20 20),(R Z7118 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z286,Z4548,(R Z7767 u28 28),Z286⟩,⟨Z1070,Z5550,Z1070,Z1070⟩,⟨Z1957,Z6823,Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z7224,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4977,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1223,(R Z5657 u100 100),Z1223,Z1223⟩,⟨Z2145,Z6917,Z2145,Z2145⟩,⟨Z3385,Z7337,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5224,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1566,Z5835,Z1566,Z1566⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z7016,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3823,(R Z7472 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4392,Z7653,(R u1 Z41 1)⟩,⟨(R Z887 u20 20),(R Z5467 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u43 Z1776 43),Z6756,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R Z2848 u53 53),Z7140,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z315 7),Z4655,(R Z7789 u116 116),(R u7 Z315 7)⟩,⟨Z1113,Z5579,Z1113,Z1113⟩,⟨(R u7 Z1996 7),Z6853,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7254 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4997 u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5685 u100 100),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R (R u43 Z2214 43) u44 44) u171 171),Z6937,(R (R (R u43 Z2214 43) u44 44) u171 171),(R (R (R u43 Z2214 43) u44 44) u171 171)⟩,⟨Z3491,Z7377,Z3491,Z3491⟩⟩,⟨⟨(R Z704 u110 110),(R Z5253 u100 100),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1604 u91 91),Z5868,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7042,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z4076 u100 100),(R Z7502 u28 28),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4443,Z7705,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z950 84),(R Z5494 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1830,Z6776,Z1830,Z1830⟩,⟨Z2868,Z7166,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z332 71),Z4707,(R Z7825 u116 116),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),Z5606,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,Z6873,Z2041,Z2041⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7277,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u12 Z557 12),Z5030,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5707 u100 100),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2334,Z6964,Z2334,Z2334⟩,⟨Z3606,Z7416,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z742 71),Z5291,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1649,Z6270,Z1649,Z1649⟩,⟨Z2613,Z7061,Z2613,Z2613⟩,⟨(R Z4196 u91 91),(R Z7537 u116 116),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4328 u91 91),(R Z7596 u28 28),(R u1 Z11 1)⟩,⟨Z794,(R Z5428 u91 91),Z794,Z794⟩,⟨Z1713,Z6716,Z1713,Z1713⟩,⟨Z2665,Z7088,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4486 u100 100),(R Z7747 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1028,(R Z5524 u100 100),Z1028,Z1028⟩,⟨Z1924,(R Z6808 u28 28),Z1924,Z1924⟩,⟨(R u57 Z2945 57),(R Z7200 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4956 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1206,Z5638,Z1206,Z1206⟩,⟨(R Z2082 u100 100),Z6900,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3352,Z7308,Z3352,Z3352⟩⟩,⟨⟨Z646,(R Z5209 u91 91),Z646,Z646⟩,⟨(R u126 Z1536 126),Z5774,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2437,(R Z6995 u28 28),Z2437,Z2437⟩,⟨Z3689,(R (R Z7451 u28 28) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4364 u91 91),Z7626,(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R (R Z5448 u91 91) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1759 u100 100),Z6742,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u117 Z2758 117),Z7123,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z291,Z4571,Z7771,Z291⟩,⟨Z1082,Z5563,Z1082,Z1082⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6839 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7235,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4983,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1227 84),(R Z5662 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z6921,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3441,Z7342,Z3441,Z3441⟩⟩,⟨⟨Z681,(R Z5235 u100 100),Z681,Z681⟩,⟨Z1579,Z5846,Z1579,Z1579⟩,⟨(R u108 Z2487 108),Z7021,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3866,(R Z7477 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4411,Z7667,(R u65 Z62 65)⟩,⟨(R u84 Z902 84),(R Z5472 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1803,Z6761,Z1803,Z1803⟩,⟨(R u117 Z2853 117),(R Z7150 u116 116),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u71 Z319 71),Z4669,Z7800,(R u71 Z319 71)⟩,⟨(R Z1124 u118 118),(R Z5587 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2012 71),Z6857,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7259,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5005,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R Z5690 u100 100),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z6941,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨Z3505,(R Z7386 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z713 7),Z5258,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5990 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7048,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z4091,(R Z7510 u116 116),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4451,Z7713,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z999 84),(R Z5500 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1839 u44 44) u164 164),(R Z6783 u28 28),(R (R Z1839 u44 44) u164 164),(R (R Z1839 u44 44) u164 164)⟩,⟨Z2884,(R Z7178 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z336 7),Z4727,(R Z7832 u116 116),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),Z5611,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,(R Z6883 u116 116),Z2052,Z2052⟩,⟨Z3255,Z7282,Z3255,Z3255⟩⟩,⟨⟨Z609,Z5036,Z609,Z609⟩,⟨Z1475,Z5737,Z1475,Z1475⟩,⟨(R (R Z2344 u110 110) u125 125),Z6970,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3611,(R Z7421 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z749 71),Z5296,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1657 u128 128),(R Z6410 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2626,(R Z7066 u116 116),Z2626,Z2626⟩,⟨(R Z4206 u100 100),(R Z7544 u116 116),(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4340 u91 91),(R Z7603 u116 116),(R u1 Z17 1)⟩,⟨Z804,(R Z5433 u91 91),Z804,Z804⟩,⟨Z1726,Z6720,Z1726,Z1726⟩,⟨Z2671,Z7094,Z2671,Z2671⟩⟩,⟨⟨Z263,(R Z4494 u100 100),(R Z7753 u28 28),Z263⟩,⟨(R Z1049 u53 53),(R Z5529 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1937,Z6813,Z1937,Z1937⟩,⟨(R u121 Z2949 121),Z7209,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z387,(R Z4963 u91 91),Z387,Z387⟩,⟨Z1212,Z5644,Z1212,Z1212⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6906,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3372,(R Z7318 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z651,(R Z5214 u91 91),Z651,Z651⟩,⟨(R Z1547 u90 90),Z5782,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2449 u107 107),Z7001,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3696,Z7461,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4371,Z7636,(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R (R Z5453 u91 91) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,Z6748,Z1763,Z1763⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7129 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z295,Z4624,Z7777,Z295⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5567,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1981 7),(R Z6843 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),Z7243,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4988,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5667 u100 100),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2187 u110 110),Z6925,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3447,(R Z7356 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z689,Z5240,Z689,Z689⟩,⟨Z1588,Z5854,Z1588,Z1588⟩,⟨Z2507,(R Z7029 u116 116),Z2507,Z2507⟩,⟨Z4055,Z7482,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4419,Z7677,(R u65 Z66 65)⟩,⟨(R Z915 u90 90),(R Z5485 u91 91),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6766,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2858,(R Z7156 u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z324 71),Z4676,Z7809,(R u71 Z324 71)⟩,⟨(R Z1128 u118 118),(R Z5592 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2019 71),Z6863,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),Z7266,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z5013,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5695 u100 100),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2295,Z6950,Z2295,Z2295⟩,⟨Z3521,Z7391,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),Z5267,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1634,Z6038,Z1634,Z1634⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7053,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4099,Z7516,Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4462,(R Z7725 u116 116),(R u12 Z152 12)⟩,⟨(R u84 Z1007 84),(R Z5507 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1893,Z6787,Z1893,Z1893⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7183,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z340 7),Z4732,(R Z7846 u116 116),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z5616,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,Z6887,Z2058,Z2058⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7292 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z621,Z5041,Z621,Z621⟩,⟨Z1481,Z5751,Z1481,Z1481⟩,⟨(R u43 Z2402 43),Z6979,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3635,Z7437,Z3635,Z3635⟩⟩,⟨⟨(R u12 Z759 12),Z5304,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u1 Z1666 1),(R Z6546 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,Z7071,Z2651,Z2651⟩,⟨Z4224,(R Z7559 u116 116),Z4224,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4348 u91 91),Z7613,(R u65 Z21 65)⟩,⟨Z808,(R Z5438 u91 91),Z808,Z808⟩,⟨Z1738,Z6728,Z1738,Z1738⟩,⟨Z2678,Z7101,Z2678,Z2678⟩⟩,⟨⟨Z269,(R Z4510 u100 100),(R Z7760 u28 28),Z269⟩,⟨(R u117 Z1056 117),Z5540,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6818,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2955 121),Z7216,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4967 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1219 84),Z5652,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2126 121),Z6911,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3378,Z7332,Z3378,Z3378⟩⟩,⟨⟨Z657,(R Z5220 u91 91),Z657,Z657⟩,⟨Z1557,Z5821,Z1557,Z1557⟩,⟨(R Z2453 u107 107),Z7009,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3799,(R Z7466 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4376 u100 100),(R Z7646 u28 28),(R u1 Z37 1)⟩,⟨Z859,(R Z5462 u91 91),Z859,Z859⟩,⟨Z1768,Z6752,Z1768,Z1768⟩,⟨Z2825,(R Z7134 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z304 7),Z4643,Z7782,(R u7 Z304 7)⟩,⟨Z1104,Z5574,Z1104,Z1104⟩,⟨(R u7 Z1990 7),Z6848,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7249 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4992 u100 100),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u57 Z1248 57),(R Z5680 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2209 43),(R Z6930 u116 116),(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3471,Z7364,Z3471,Z3471⟩⟩,⟨⟨(R Z700 u110 110),(R Z5248 u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1600 u91 91),Z5861,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2535 121),Z7037,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4067,Z7494,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4424 u100 100),(R Z7692 u28 28),(R u65 Z70 65)⟩,⟨(R Z942 u20 20),(R Z5489 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1822,Z6771,Z1822,Z1822⟩,⟨(R u117 Z2863 117),(R Z7161 u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z328 71),Z4700,Z7820,(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R Z5597 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,Z6868,Z2030,Z2030⟩,⟨(R u126 Z3206 126),Z7272,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5018,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1459,(R Z5700 u100 100),Z1459,Z1459⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6957 u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3546,Z7406,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z733 71),Z5276,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,(R Z6194 u28 28),Z1640,Z1640⟩,⟨(R (R Z2607 u116 116) u118 118),Z7057,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z4115,(R Z7526 u28 28),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4467,(R Z7736 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5511,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1899,Z6794,Z1899,Z1899⟩,⟨Z2914,Z7191,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z344 7),Z4927,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),Z5629,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2071,(R Z6891 u28 28),Z2071,Z2071⟩,⟨Z3318,Z7296,Z3318,Z3318⟩⟩,⟨⟨Z628,Z5046,Z628,Z628⟩,⟨Z1490,Z5765,Z1490,Z1490⟩,⟨Z2411,Z6985,Z2411,Z2411⟩,⟨Z3645,(R Z7442 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u12 Z771 12),(R Z5418 u91 91),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1694 65),(R Z6622 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,Z7075,Z2657,Z2657⟩,⟨Z4251,Z7582,Z4251,Z4251⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4320 u91 91),(R Z7592 u28 28),(R u1 Z5 1)⟩,⟨Z782,(R Z5424 u91 91),Z782,Z782⟩,⟨(R u65 Z1703 65),Z6713,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2662 u116 116),Z7084,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4476 u100 100),(R Z7743 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z5519,Z1023,Z1023⟩,⟨(R u117 Z1911 117),Z6803,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7196,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4952 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1202,Z5635,Z1202,Z1202⟩,⟨(R Z2079 u100 100),Z6896,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3326,Z7301,Z3326,Z3326⟩⟩,⟨⟨Z638,Z5055,Z638,Z638⟩,⟨(R Z1499 u125 125),Z5771,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2430,(R Z6992 u28 28),Z2430,Z2430⟩,⟨Z3666,(R Z7447 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4360 u91 91),(R Z7621 u116 116),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R (R Z5444 u91 91) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R Z6738 u28 28),Z1756,Z1756⟩,⟨(R Z2691 u20 20),Z7119,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z287,Z4559,(R (R Z7768 u28 28) u116 116),Z287⟩,⟨Z1076,Z5559,Z1076,Z1076⟩,⟨Z1963,Z6826,Z1963,Z1963⟩,⟨(R u121 Z2963 121),(R Z7225 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4978,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1224,(R Z5658 u100 100),Z1224,Z1224⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6918,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3386,Z7338,Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5228,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1574,Z5837,Z1574,Z1574⟩,⟨(R (R (R Z2479 u44 44) u64 64) u176 176),Z7017,(R (R (R Z2479 u44 44) u64 64) u176 176),(R (R (R Z2479 u44 44) u64 64) u176 176)⟩,⟨Z3824,Z7473,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4399,Z7654,(R u1 Z42 1)⟩,⟨(R u84 Z891 84),(R Z5468 u91 91),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1777,Z6757,Z1777,Z1777⟩,⟨Z2850,Z7145,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z316 7),Z4663,(R Z7794 u116 116),(R u7 Z316 7)⟩,⟨Z1114,Z5580,Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z6854 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3045 121),(R (R Z7255 u28 28) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4999 u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),(R Z5686 u100 100),(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154)⟩,⟨(R (R u43 Z2215 43) u171 171),Z6938,(R (R u43 Z2215 43) u171 171),(R (R u43 Z2215 43) u171 171)⟩,⟨Z3498,(R Z7381 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z705,(R Z5255 u100 100),Z705,Z705⟩,⟨(R Z1605 u91 91),Z5872,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u121 Z2547 121),(R Z7043 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4082,Z7503,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4446,Z7707,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z969 u91 91),(R Z5496 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1831,(R Z6777 u116 116),Z1831,Z1831⟩,⟨Z2869,(R Z7170 u116 116),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z333 71),Z4708,Z7826,(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),Z5607,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,Z6875,Z2042,Z2042⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z7278,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R (R u12 Z569 12) u28 28) u44 44) u140 140),Z5033,(R (R (R (R u12 Z569 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z569 12) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5715,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2336,Z6965,Z2336,Z2336⟩,⟨Z3608,Z7417,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z745 71),Z5292,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1654 u128 128),(R Z6286 u116 116),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2619,Z7062,Z2619,Z2619⟩,⟨Z4199,Z7539,Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4331 u91 91),Z7598,(R u1 Z13 1)⟩,⟨Z798,(R Z5429 u91 91),Z798,Z798⟩,⟨Z1718,Z6717,Z1718,Z1718⟩,⟨Z2667,Z7089,Z2667,Z2667⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4490 u100 100),(R Z7749 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R Z5525 u100 100),Z1044,Z1044⟩,⟨Z1925,Z6809,Z1925,Z1925⟩,⟨(R u57 Z2946 57),Z7201,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4958 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1207 u20 20),Z5640,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2083,Z6901,Z2083,Z2083⟩,⟨Z3353,Z7309,Z3353,Z3353⟩⟩,⟨⟨Z647,(R (R Z5210 u91 91) u100 100),Z647,Z647⟩,⟨(R u126 Z1541 126),Z5777,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2441,(R Z6996 u28 28),Z2441,Z2441⟩,⟨Z3690,Z7455,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4366 u91 91),(R Z7630 u116 116),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R (R Z5449 u91 91) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u100 100),Z6743,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u117 Z2761 117),(R Z7126 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z292,Z4583,Z7773,Z292⟩,⟨Z1088,Z5564,Z1088,Z1088⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6840 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7238 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z436,Z4984,Z436,Z436⟩,⟨Z1228,(R Z5664 u100 100),Z1228,Z1228⟩,⟨(R u108 Z2164 108),(R Z6922 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3443,Z7347,Z3443,Z3443⟩⟩,⟨⟨Z683,Z5236,Z683,Z683⟩,⟨Z1581,Z5850,Z1581,Z1581⟩,⟨Z2489,Z7022,Z2489,Z2489⟩,⟨Z3868,Z7478,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4414,Z7673,(R u65 Z63 65)⟩,⟨(R u84 Z903 84),(R Z5481 u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6762 u116 116),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u117 Z2854 117),Z7152,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4671,(R Z7801 u116 116),(R u71 Z320 71)⟩,⟨(R Z1125 u118 118),(R Z5588 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2013 71),Z6858,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3071,Z7262,Z3071,Z3071⟩⟩,⟨⟨Z493,Z5006,Z493,Z493⟩,⟨Z1358,(R Z5691 u100 100),Z1358,Z1358⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z6943,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3506,Z7387,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z714 7),Z5261,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6002,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2560,Z7050,Z2560,Z2560⟩,⟨Z4092,(R Z7512 u28 28),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4452,(R Z7716 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1001 84),(R Z5501 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1871,Z6784,Z1871,Z1871⟩,⟨Z2885,Z7179,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z337 7),Z4729,Z7834,(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z5612,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2053,Z6884,Z2053,Z2053⟩,⟨Z3256,Z7284,Z3256,Z3256⟩⟩,⟨⟨Z615,Z5037,Z615,Z615⟩,⟨Z1476,Z5741,Z1476,Z1476⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6972 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3613,Z7427,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),Z5297,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1658 u128 128),Z6426,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2629,Z7068,Z2629,Z2629⟩,⟨Z4211,Z7547,Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4342 u91 91),Z7604,(R u1 Z18 1)⟩,⟨(R Z805 u76 76),(R Z5435 u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1729,Z6722,Z1729,Z1729⟩,⟨Z2672,Z7096,Z2672,Z2672⟩⟩,⟨⟨Z266,(R Z4495 u100 100),(R Z7754 u28 28),Z266⟩,⟨Z1051,(R Z5530 u100 100),Z1051,Z1051⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6815,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2951 121),Z7210,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4964 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1213 84),Z5645,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2115 121),(R Z6907 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3373,(R Z7322 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z652,(R Z5215 u91 91),Z652,Z652⟩,⟨Z1553,Z5817,Z1553,Z1553⟩,⟨(R Z2450 u107 107),Z7003,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3750,Z7462,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4372,Z7637,(R u65 Z34 65)⟩,⟨(R u65 Z853 65),(R Z5454 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1764 u100 100),Z6749,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7130 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z296,Z4628,Z7779,Z296⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5570,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1984 7),(R Z6845 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7246 u116 116),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4989,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5669 u100 100),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u43 Z2202 43),Z6926,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3449,(R Z7357 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z690,Z5245,Z690,Z690⟩,⟨Z1589,Z5855,Z1589,Z1589⟩,⟨(R u57 Z2509 57),Z7030,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4056,(R Z7486 u116 116),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4420,(R Z7688 u28 28),(R u65 Z67 65)⟩,⟨Z917,(R Z5486 u91 91),Z917,Z917⟩,⟨(R Z1817 u107 107),Z6767,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2859,Z7157,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z325 71),Z4687,(R Z7810 u116 116),(R u71 Z325 71)⟩,⟨Z1129,(R Z5593 u100 100),Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z6864,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),Z7267,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5014,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u84 Z1438 84),(R Z5696 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2310,Z6952,Z2310,Z2310⟩,⟨Z3522,Z7396,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z722 7),Z5269,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1635,Z6122,Z1635,Z1635⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7054,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4100,(R Z7520 u116 116),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4463,(R Z7733 u28 28),(R u12 Z156 12)⟩,⟨(R u84 Z1008 84),(R Z5508 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1894 u53 53),Z6788,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7185,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z341 7),Z4924,(R Z7848 u116 116),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),Z5625,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2059,Z6888,Z2059,Z2059⟩,⟨(R (R Z3260 u125 125) u128 128),Z7293,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z623,Z5042,Z623,Z623⟩,⟨Z1484,Z5752,Z1484,Z1484⟩,⟨Z2404,(R Z6980 u116 116),Z2404,Z2404⟩,⟨Z3641,Z7438,Z3641,Z3641⟩⟩,⟨⟨(R u12 Z765 12),Z5305,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u1 Z1672 1),Z6578,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,(R Z7072 u28 28),Z2652,Z2652⟩,⟨Z4227,(R Z7568 u28 28),Z4227,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4350 u91 91),Z7615,(R u65 Z22 65)⟩,⟨(R Z809 u76 76),(R Z5440 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1743,Z6731,Z1743,Z1743⟩,⟨Z2680,Z7102,Z2680,Z2680⟩⟩,⟨⟨Z270,Z4524,(R (R Z7761 u28 28) u116 116),Z270⟩,⟨(R u117 Z1058 117),Z5541,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6820,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2956 121),(R Z7217 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4969,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1220 84),(R Z5653 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2128 121),Z6912,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3380,(R Z7333 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z663,(R Z5221 u91 91),Z663,Z663⟩,⟨Z1560,Z5822,Z1560,Z1560⟩,⟨Z2454,Z7010,Z2454,Z2454⟩,⟨Z3800,Z7468,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4379,(R Z7647 u28 28),(R u1 Z38 1)⟩,⟨Z864,(R Z5463 u91 91),Z864,Z864⟩,⟨(R u43 Z1770 43),Z6753,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2830,(R (R Z7135 u28 28) u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z309 7),Z4644,Z7784,(R u7 Z309 7)⟩,⟨Z1107,Z5575,Z1107,Z1107⟩,⟨(R u7 Z1992 7),Z6849,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),(R Z7250 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z473,(R Z4994 u100 100),Z473,Z473⟩,⟨(R u57 Z1250 57),(R Z5681 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R u43 Z2210 43) u44 44) u171 171),Z6931,(R (R (R u43 Z2210 43) u44 44) u171 171),(R (R (R u43 Z2210 43) u44 44) u171 171)⟩,⟨Z3472,Z7367,Z3472,Z3472⟩⟩,⟨⟨(R Z701 u110 110),(R Z5250 u100 100),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1601 u91 91),Z5862,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7038,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z4071,Z7495,Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4427,(R (R Z7695 u28 28) u116 116),(R u65 Z71 65)⟩,⟨Z943,(R Z5491 u91 91),Z943,Z943⟩,⟨Z1824,Z6772,Z1824,Z1824⟩,⟨(R u117 Z2864 117),Z7162,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4702,(R Z7821 u116 116),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z5598,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2031,Z6869,Z2031,Z2031⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),Z7273,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u12 Z547 12),Z5019,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1461,(R Z5701 u100 100),Z1461,Z1461⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6959,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3547,Z7408,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z736 71),Z5286,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1643,Z6202,Z1643,Z1643⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7058 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z4116,(R (R Z7529 u28 28) u116 116),Z4116,Z4116⟩⟩⟩,⟨⟨⟨Z194,Z4468,(R Z7738 u28 28),Z194⟩,⟨(R (R u84 Z1019 84) u116 116),Z5513,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u117 Z1900 117),Z6795,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z7192 u28 28),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4930,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z5630,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2072,Z6892,Z2072,Z2072⟩,⟨Z3319,(R Z7297 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z629,Z5048,Z629,Z629⟩,⟨(R Z1495 u125 125),Z5766,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u43 Z2412 43),Z6986,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3649,Z7443,Z3649,Z3649⟩⟩,⟨⟨Z772,(R (R Z5419 u91 91) u100 100),Z772,Z772⟩,⟨(R u65 Z1695 65),(R Z6646 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,Z7076,Z2658,Z2658⟩,⟨(R Z4315 u91 91),(R Z7588 u28 28),(R Z4315 u91 91),(R Z4315 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4322 u91 91) u100 100),(R Z7594 u28 28),(R u1 Z6 1)⟩,⟨Z787,(R Z5425 u91 91),Z787,Z787⟩,⟨(R u65 Z1704 65),Z6714,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2663 u116 116),(R Z7085 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4482 u100 100),(R Z7745 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1024,(R Z5521 u100 100),Z1024,Z1024⟩,⟨(R u117 Z1914 117),(R Z6804 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2940 57),Z7197,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4953 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u20 20),Z5636,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2080,Z6898,Z2080,Z2080⟩,⟨Z3328,Z7302,Z3328,Z3328⟩⟩,⟨⟨Z641,Z5056,Z641,Z641⟩,⟨(R u126 Z1530 126),Z5772,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2431,(R Z6993 u28 28),Z2431,Z2431⟩,⟨Z3668,(R Z7448 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4362 u91 91),Z7622,(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R (R Z5446 u91 91) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,Z6739,Z1757,Z1757⟩,⟨(R Z2692 u20 20),Z7121,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z288,Z4560,Z7769,Z288⟩,⟨Z1077,Z5560,Z1077,Z1077⟩,⟨(R (R Z1971 u110 110) u118 118),Z6832,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7226,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4979 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1225 84),(R Z5660 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6919,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3388,Z7340,Z3388,Z3388⟩⟩,⟨⟨Z679,Z5233,Z679,Z679⟩,⟨Z1577,Z5838,Z1577,Z1577⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z7019,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3825,Z7474,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4403,Z7657,(R u1 Z43 1)⟩,⟨(R u84 Z894 84),(R Z5470 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u43 Z1782 43),Z6758,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R Z2851 u53 53),Z7146,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z317 7),Z4666,(R Z7796 u116 116),(R u7 Z317 7)⟩,⟨Z1116,Z5584,Z1116,Z1116⟩,⟨(R u71 Z2007 71),Z6855,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),(R Z7256 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5000 u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z5687 u100 100),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 Z2280 108),Z6939,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3500,Z7383,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z707 7),(R Z5256 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z5958,Z1606,Z1606⟩,⟨(R u121 Z2548 121),Z7046,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4083,Z7505,Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4447,(R Z7710 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z997 84),(R Z5497 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1834,Z6780,Z1834,Z1834⟩,⟨Z2876,(R Z7172 u116 116),Z2876,Z2876⟩⟩,⟨⟨Z334,Z4723,(R Z7830 u116 116),Z334⟩,⟨(R u7 Z1148 7),Z5609,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,(R Z6876 u116 116),Z2044,Z2044⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7280,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R (R u12 Z572 12) u28 28) u44 44) u140 140),Z5034,(R (R (R (R u12 Z572 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z572 12) u28 28) u44 44) u140 140)⟩,⟨(R (R Z1473 u61 61) u157 157),Z5730,(R (R Z1473 u61 61) u157 157),(R (R Z1473 u61 61) u157 157)⟩,⟨Z2339,Z6968,Z2339,Z2339⟩,⟨Z3609,Z7418,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z746 71),Z5293,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1655 u128 128),Z6326,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2620,Z7063,Z2620,Z2620⟩,⟨Z4203,Z7541,Z4203,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4332 u91 91),Z7599,(R u1 Z14 1)⟩,⟨Z799,(R (R Z5431 u91 91) u100 100),Z799,Z799⟩,⟨Z1723,Z6718,Z1723,Z1723⟩,⟨Z2668,Z7090,Z2668,Z2668⟩⟩,⟨⟨Z247,(R Z4491 u100 100),(R Z7751 u28 28),Z247⟩,⟨(R Z1046 u53 53),(R Z5526 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1928,Z6811,Z1928,Z1928⟩,⟨(R u57 Z2947 57),Z7204,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4959 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1209 84),Z5641,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6902,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3357,(R Z7310 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z649,(R Z5211 u91 91),Z649,Z649⟩,⟨(R u126 Z1542 126),Z5778,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2443,(R Z6998 u28 28),Z2443,Z2443⟩,⟨Z3691,Z7458,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4367 u91 91),Z7631,(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R (R Z5451 u91 91) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1761 u100 100),Z6745,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u117 Z2764 117),Z7127,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z293,Z4584,(R Z7774 u116 116),Z293⟩,⟨(R (R Z1097 u30 30) u150 150),Z5565,(R (R Z1097 u30 30) u150 150),(R (R Z1097 u30 30) u150 150)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6841 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3018,Z7241,Z3018,Z3018⟩⟩,⟨⟨Z440,Z4985,Z440,Z440⟩,⟨Z1232,(R Z5665 u100 100),Z1232,Z1232⟩,⟨(R u108 Z2166 108),Z6923,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3445,Z7348,Z3445,Z3445⟩⟩,⟨⟨Z684,Z5237,Z684,Z684⟩,⟨Z1582,Z5851,Z1582,Z1582⟩,⟨(R u108 Z2498 108),Z7024,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3955,Z7480,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4415,Z7675,(R u65 Z64 65)⟩,⟨(R u84 Z906 84),(R Z5482 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1814 u100 100),Z6763,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u117 Z2855 117),Z7153,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4672,Z7803,(R u71 Z321 71)⟩,⟨(R Z1126 u118 118),(R Z5590 u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2016 71),Z6860,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R Z7263 u116 116),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u12 Z499 12),Z5009,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5692 u100 100),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R Z6944 u116 116),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,⟨Z3517,Z7389,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),Z5265,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6006,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2576,(R Z7051 u116 116),Z2576,Z2576⟩,⟨Z4095,Z7513,Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4458,Z7718,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1002 84),(R Z5502 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1873,Z6785,Z1873,Z1873⟩,⟨Z2888,Z7180,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z338 7),Z4730,(R Z7835 u116 116),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),Z5614,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2054,Z6885,Z2054,Z2054⟩,⟨Z3257,(R Z7285 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z618,Z5039,Z618,Z618⟩,⟨Z1478,Z5744,Z1478,Z1478⟩,⟨(R (R Z2346 u110 110) u125 125),Z6975,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3632,Z7428,Z3632,Z3632⟩⟩,⟨⟨Z754,Z5298,Z754,Z754⟩,⟨Z1659,Z6470,Z1659,Z1659⟩,⟨Z2632,Z7069,Z2632,Z2632⟩,⟨Z4216,Z7549,Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4343 u91 91),Z7606,(R u65 Z19 65)⟩,⟨(R Z806 u76 76),(R Z5436 u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1734,Z6724,Z1734,Z1734⟩,⟨Z2674,(R Z7097 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z267,(R Z4506 u100 100),(R Z7756 u28 28),Z267⟩,⟨(R u117 Z1053 117),(R Z5531 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1946 u46 46) u166 166),(R Z6816 u116 116),(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,⟨(R u121 Z2952 121),(R Z7213 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4965 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1215 84),Z5646,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2117 121),Z6909,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3375,Z7325,Z3375,Z3375⟩⟩,⟨⟨Z653,(R Z5216 u91 91),Z653,Z653⟩,⟨Z1554,Z5818,Z1554,Z1554⟩,⟨Z2451,Z7006,Z2451,Z2451⟩,⟨Z3754,Z7463,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z35,(R Z4374 u100 100),(R Z7641 u116 116),Z35⟩,⟨(R u65 Z854 65),(R Z5457 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z6750,Z1765,Z1765⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7131 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z297,Z4631,(R Z7780 u116 116),Z297⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5571,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1986 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),Z7247,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4990,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5670 u100 100),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u43 Z2206 43),Z6927,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3469,(R Z7359 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z692,Z5246,Z692,Z692⟩,⟨Z1594,Z5856,Z1594,Z1594⟩,⟨(R u57 Z2515 57),(R Z7034 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨(R Z4063 u91 91),(R Z7488 u116 116),(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4422 u100 100),(R Z7690 u28 28),(R u65 Z68 65)⟩,⟨(R Z938 u20 20),(R Z5487 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1819,(R Z6769 u28 28),Z1819,Z1819⟩,⟨Z2860,Z7158,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z326 71),Z4688,(R Z7815 u116 116),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R Z5595 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),Z6866,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u108 Z3107 108),Z7269,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5015,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5697 u100 100),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6953,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3524,Z7404,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),Z5270,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,Z6138,Z1637,Z1637⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7055,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4103,(R Z7522 u28 28),Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4464,(R Z7734 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z1010 84),(R Z5509 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1895 u53 53),Z6790,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7189,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4925 u100 100),(R Z7852 u116 116),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z5626,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2064,Z6889,Z2064,Z2064⟩,⟨(R (R Z3261 u125 125) u128 128),Z7294,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z625,Z5044,Z625,Z625⟩,⟨Z1485,Z5762,Z1485,Z1485⟩,⟨(R u43 Z2407 43),(R Z6982 u28 28),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3642,Z7439,Z3642,Z3642⟩⟩,⟨⟨Z768,Z5310,Z768,Z768⟩,⟨(R u65 Z1689 65),(R Z6594 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,Z7073,Z2655,Z2655⟩,⟨Z4247,Z7572,Z4247,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4351 u91 91),(R Z7616 u116 116),(R u65 Z23 65)⟩,⟨(R Z810 u76 76),(R Z5441 u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1744,Z6732,Z1744,Z1744⟩,⟨Z2683,Z7106,Z2683,Z2683⟩⟩,⟨⟨Z271,Z4535,(R Z7762 u28 28),Z271⟩,⟨(R u117 Z1064 117),Z5543,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1951,Z6821,Z1951,Z1951⟩,⟨(R u121 Z2957 121),Z7220,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4971,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1221 84),(R Z5655 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2131 u107 107),(R Z6915 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3382,Z7334,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5222,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1562,Z5826,Z1562,Z1562⟩,⟨Z2463,Z7011,Z2463,Z2463⟩,⟨Z3818,Z7469,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4383,(R (R Z7650 u28 28) u116 116),(R u1 Z39 1)⟩,⟨(R u26 Z873 26),(R Z5465 u91 91),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1771,(R Z6754 u28 28),Z1771,Z1771⟩,⟨Z2831,(R Z7136 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z310 7),Z4648,(R Z7785 u116 116),(R u7 Z310 7)⟩,⟨Z1108,Z5576,Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z6850,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7251 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z484,(R Z4995 u100 100),Z484,Z484⟩,⟨(R u121 Z1279 121),(R Z5682 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u43 Z2212 43) u44 44) u171 171),Z6934,(R (R (R u43 Z2212 43) u44 44) u171 171),(R (R (R u43 Z2212 43) u44 44) u171 171)⟩,⟨Z3475,Z7372,Z3475,Z3475⟩⟩,⟨⟨(R Z702 u110 110),(R Z5251 u100 100),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1602 u91 91),Z5866,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u121 Z2541 121),Z7040,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4072,Z7496,Z4072,Z4072⟩⟩⟩,⟨⟨⟨Z88,Z4431,Z7699,Z88⟩,⟨(R u84 Z944 84),(R Z5492 u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1825,Z6773,Z1825,Z1825⟩,⟨(R u117 Z2865 117),Z7164,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4703,Z7822,(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),Z5601,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2033,Z6871,Z2033,Z2033⟩,⟨Z3211,Z7275,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z548 12),Z5020,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5705 u100 100),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2321 u61 61) u173 173),Z6960,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3550,(R Z7409 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z739 71),Z5287,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1644,Z6210,Z1644,Z1644⟩,⟨(R Z2611 u118 118),Z7059,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z4119,Z7531,Z4119,Z4119⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4470 u100 100),(R (R Z7739 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5514,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1902,Z6798,Z1902,Z1902⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7193,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4931,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z5631,Z1182,Z1182⟩,⟨Z2076,Z6893,Z2076,Z2076⟩,⟨Z3321,Z7298,Z3321,Z3321⟩⟩,⟨⟨Z631,Z5049,Z631,Z631⟩,⟨(R Z1496 u125 125),Z5767,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u43 Z2413 43),Z6987,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3661,(R Z7444 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z774,(R Z5420 u91 91),Z774,Z774⟩,⟨(R u65 Z1698 65),Z6654,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z7077,Z2659,Z2659⟩,⟨(R Z4316 u91 91),(R Z7589 u28 28),(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37765 ok37765)
