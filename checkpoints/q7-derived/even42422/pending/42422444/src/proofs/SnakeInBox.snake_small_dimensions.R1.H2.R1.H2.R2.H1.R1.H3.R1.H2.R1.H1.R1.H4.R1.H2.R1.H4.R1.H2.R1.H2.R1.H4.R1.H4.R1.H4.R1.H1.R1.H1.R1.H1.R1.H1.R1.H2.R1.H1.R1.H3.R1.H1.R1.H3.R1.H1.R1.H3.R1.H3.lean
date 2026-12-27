import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s28616 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112157300195339) (lf 90117) (lf 90117)) (node (lf 103915728511141) (lf 105560230330420) (lf 103915728511141) (lf 103915728511141)) (node (lf 1531287650685190164) (lf 1103486372243030036) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 210014640652382) (lf 101166882144278) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1140957193) (lf 1026922976333217816) (lf 1140957193) (lf 1140957193)) (node (lf 9224227824150620029098) (lf 1035930175722405946) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 141302345441441) (lf 138001998282822) (lf 141302345441441) (lf 141302345441441)) (node (lf 3277089) (lf 118759068319782) (lf 3277089) (lf 3277089))) (node (node (lf 120409073885339) (lf 900805692213329948) (lf 120409073885339) (lf 120409073885339)) (node (lf 125907840344261) (lf 8265123239698251857992) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076843046387410583718) (lf 1044925280483049480) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473749) (lf 8560199085085080240196) (lf 3473749) (lf 3473749))) (node (node (lf 2885984291) (lf 1008900880973856812) (lf 2885984291) (lf 2885984291)) (node (lf 42336231399437) (lf 136347495776342) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 828747003226963980) (lf 2007219) (lf 2007219)) (lf 3383707))) (node (node (node (lf 1089541) (lf 123152416636939) (lf 1089541) (lf 1089541)) (node (lf 1400999) (lf 1035940071326974004) (lf 1400999) (lf 1400999)) (node (lf 1558295504352788506) (lf 1130496975293464602) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3350935) (lf 936845489851727898) (lf 3350935) (lf 3350935))) (node (node (lf 12013707411) (lf 981894675969933336) (lf 12013707411) (lf 12013707411)) (node (lf 1432179870104240158) (lf 918839882737614912) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 15369789635) (lf 16443441336) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 891809494651682858) (lf 3375413) (lf 3375413))) (node (node (lf 88521223397525) (lf 864776896133988380) (lf 88521223397525) (lf 88521223397525)) (node (lf 126457260597442) (lf 1117004865827684428) (lf 126457260597442) (lf 126457260597442)) (node (lf 991337) (lf 108863999754248) (lf 991337) (lf 991337)) (node (lf 3408225) (lf 8560289163674697580624) (lf 3408225) (lf 3408225))) (node (node (lf 3557138469) (lf 9150449846254446313516) (lf 3557138469) (lf 3557138469)) (node (lf 130305886822541) (lf 1117015860944126048) (lf 130305886822541) (lf 130305886822541)) (node (lf 2040053) (lf 936849886958714892) (lf 2040053) (lf 2040053)) (lf 85765396856843))) (node (node (node (lf 882795696851353733) (lf 1035913683047514136) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12550824083) (lf 1008926169741606964) (lf 12550824083) (lf 12550824083)) (node (lf 14832738461) (lf 134704671227936) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 1044936279357980704) (lf 3211535) (lf 3211535))) (node (node (lf 83417800140907063963435012) (lf 7114227736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115288670369) (lf 105560230510656) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307766132933) (lf 999913474338046032) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440961) (lf 1044957171152650334) (lf 3440961) (lf 3440961))) (node (node (lf 8117414155484147122316) (lf 918820093004709916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12101532530700077023240) (lf 125351037157460) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1630363545428901930) (lf 118760543928328) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3457387)) (node (node (lf 15503515811) (lf 1116987273641639980) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 16443179016) (lf 7449862223) (lf 7449862223)) (node (lf 136905775456473) (lf 828752501322055700) (lf 136905775456473) (lf 136905775456473)) (lf 94563771711499))) (node (node (node (lf 42333143932933) (lf 109955995041816) (lf 42333143932933) (lf 42333143932933)) (node (lf 1107989974287270054) (lf 864793388674187322) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332689952801) (lf 1130525563401519142) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490073) (lf 1071953479344177188) (lf 3490073) (lf 3490073))) (node (node (lf 18143619768341) (lf 1117015860944044056) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235326147) (lf 918844280918343752) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798918) (lf 101165136265224) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490121) (lf 936859785516154954) (lf 3490121) (lf 3490121))) (node (node (lf 35736342732817) (lf 981870487788011548) (lf 35736342732817) (lf 35736342732817)) (node (lf 58829174317131) (lf 126450951569492) (lf 58829174317131) (lf 58829174317131)) (node (lf 24696963176) (lf 5682263784414951669772) (lf 24696963176) (lf 24696963176)) (lf 3375481)) (node (node (lf 102815948431523) (lf 918836583665713204) (lf 102815948431523) (lf 102815948431523)) (node (lf 15034097868) (lf 134702523580428) (lf 15034097868) (lf 15034097868)) (node (lf 2056381) (lf 1071957876316946452) (lf 2056381) (lf 2056381)) (lf 102261695397899)))) (node (node (node (node (lf 155659) (lf 119852807913483) (lf 155659) (lf 155659)) (node (lf 103915460010125) (lf 109956934729780) (lf 103915460010125) (lf 103915460010125)) (node (lf 12618104422856248672278) (lf 1103469879702585366) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018081) (lf 1071957876451164182) (lf 17249018081) (lf 17249018081))) (node (node (lf 5435957257) (lf 900825483422728216) (lf 5435957257) (lf 5435957257)) (node (lf 9224227823600260169882) (lf 981886980462428218) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9445746397716005126304) (lf 138002669371472) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3309863) (lf 891813892429758502) (lf 3309863) (lf 3309863))) (node (node (lf 119859250954395) (lf 981870486713958428) (lf 119859250954395) (lf 119859250954395)) (node (lf 1026932878649893058) (lf 9150611991234194735176) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274597) (lf 936839987327189000) (lf 7047274597) (lf 7047274597)) (node (lf 3408215) (lf 1071975471724216388) (lf 3408215) (lf 3408215))) (node (node (lf 11208532131) (lf 8412553061706957799468) (lf 11208532131) (lf 11208532131)) (node (lf 1495237412451287052) (lf 9150593986731289870426) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023603) (lf 8781343810401557757964) (lf 2023603) (lf 2023603)) (lf 3506559))) (node (node (node (lf 4630585349) (lf 126450951569419) (lf 4630585349) (lf 4630585349)) (node (lf 1958055) (lf 119852807913524) (lf 1958055) (lf 1958055)) (node (lf 122610245001371) (lf 1130512368456482842) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 7674701303260138422298) (lf 3383707) (lf 3383707))) (node (node (lf 14161207443) (lf 1117002666804314136) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 9150503900445091135552) (lf 1581121) (lf 1581121)) (node (lf 1035953273856082082) (lf 1130512370872401982) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3506485) (lf 108864000622662) (lf 3506485) (lf 3506485))) (node (node (lf 86322065875085) (lf 864776897476165660) (lf 86322065875085) (lf 86322065875085)) (node (lf 1646665) (lf 981896876067078220) (lf 1646665) (lf 1646665)) (node (lf 128108608659657) (lf 122058139484168) (lf 128108608659657) (lf 128108608659657)) (lf 3539297)) (node (node (lf 55528894341157) (lf 900814490588217388) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854109071898132620) (lf 137999045009434) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147495) (lf 828744804740546580) (lf 8121147495) (lf 8121147495)) (lf 85767544340491))) (node (node (node (lf 581639) (lf 864785690750451736) (lf 581639) (lf 581639)) (node (lf 1387172460461588500) (lf 1117012562409111604) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510338135) (lf 138000521789476) (lf 6510338135) (lf 6510338135)) (node (lf 3326223) (lf 8560226086891635212320) (lf 3326223) (lf 3326223))) (node (node (lf 85771907383428) (lf 125351037157400) (lf 85771907383428) (lf 85771907383428)) (node (lf 9445602264933595545760) (lf 8486484164185122619456) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9003074085041039229124) (lf 1071978764957499486) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3547567) (lf 891820490707484740) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 1008892084881096732) (lf 4228128799) (lf 4228128799)) (node (lf 128106595147973) (lf 1008926169741606996) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676909) (lf 118760812396552) (lf 15906676909) (lf 15906676909)) (lf 3375473)) (node (node (lf 7046750217) (lf 981879283881033772) (lf 7046750217) (lf 7046750217)) (node (lf 6510223439) (lf 138001997414408) (lf 6510223439) (lf 6510223439)) (node (lf 136904835801273) (lf 8560036929110215540756) (lf 136904835801273) (lf 136904835801273)) (lf 105557411659787))) (node (node (node (lf 81000834017446539126980612) (lf 119852807651352) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1107989973884518550) (lf 7527172404258653405242) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 193520556703776) (lf 1130507971483648042) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244315) (lf 936849888569327652) (lf 3244315) (lf 3244315))) (node (node (lf 1261025489527685140) (lf 1117019159478976536) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 14161633475) (lf 981894675970031688) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 101165404733448) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293515) (lf 1071971072872398928) (lf 3293515) (lf 3293515))) (node (node (lf 87045020344130017658339344) (lf 1008892085552283676) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 99740291179273090748661770) (lf 1026940568519524438) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974965) (lf 6272559594774731063308) (lf 974965) (lf 974965)) (lf 3473785)) (node (node (lf 24741897609229) (lf 1008908577555300404) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 1130534357749841932) (lf 6107603027) (lf 6107603027)) (node (lf 2105533) (lf 8560226080294565445652) (lf 2105533) (lf 2105533)) (lf 105558753935371)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495596043) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707655931444491223180) (lf 1035937872303685684) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16644833497) (lf 1130494776001740822) (lf 16644833497) (lf 16644833497)) (node (lf 3162371) (lf 999917874599149590) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 981890277923356696) (lf 1812111379) (lf 1812111379)) (node (lf 12953559213) (lf 1035930175990972474) (lf 12953559213) (lf 12953559213)) (node (lf 7181475939) (lf 134705745100904) (lf 7181475939) (lf 7181475939)) (node (lf 3522857) (lf 999900283486847014) (lf 3522857) (lf 3522857))) (node (node (lf 18143888236557) (lf 85769020932124) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026932878649892996) (lf 1026932871938080844) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 860263) (lf 118758664650760) (lf 860263) (lf 860263)) (node (lf 3391835) (lf 8560226107782356140102) (lf 3391835) (lf 3391835))) (node (node (lf 12013887651) (lf 7379562415175108132908) (lf 12013887651) (lf 12013887651)) (node (lf 121509793849541) (lf 1035947768177016922) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859795) (lf 828753600296828940) (lf 1859795) (lf 1859795)) (lf 102258473893899))) (node (node (node (lf 4630683653) (lf 85765396856856) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 7114227764) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 1130525562596212762) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260681) (lf 8560226083593100328986) (lf 3260681) (lf 3260681))) (node (node (lf 46730922074131) (lf 1026932871938015256) (lf 46730922074131) (lf 46730922074131)) (node (lf 21475368992) (lf 1026926274868314176) (lf 21475368992) (lf 21475368992)) (node (lf 13134604255219359170628) (lf 1130531062570352702) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3440955) (lf 130854233178222) (lf 3440955) (lf 3440955))) (node (node (lf 121506840682645) (lf 900805693153017884) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729796874311) (lf 9150593979034708475980) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108541542600) (lf 1044939574134423560) (lf 128108541542600) (lf 128108541542600)) (lf 3457381)) (node (node (lf 94569074278532) (lf 1008900880974118956) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465223) (lf 134700106678280) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 6051252713483388846100) (lf 7986798679) (lf 7986798679)) (lf 1026906483658555403))) (node (node (node (lf 4899151881) (lf 981879282806915096) (lf 4899151881) (lf 4899151881)) (node (lf 12819308711) (lf 1117015860944044084) (lf 12819308711) (lf 12819308711)) (node (lf 6376054815) (lf 1103509463061299236) (lf 6376054815) (lf 6376054815)) (node (lf 3326229) (lf 7674593222366639472676) (lf 3326229) (lf 3326229))) (node (node (lf 10470203524) (lf 1008926169741606936) (lf 10470203524) (lf 10470203524)) (node (lf 4765294659) (lf 8486511185782886891584) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041038983332) (lf 101164465094664) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342661) (lf 999906881764573252) (lf 3342661) (lf 3342661))) (node (node (lf 6375596059) (lf 1116978477548601372) (lf 6375596059) (lf 6375596059)) (node (lf 119311039013061) (lf 1117012562409111636) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449960551) (lf 1044949469739221000) (lf 7449960551) (lf 7449960551)) (lf 3482023)) (node (node (lf 162734700527624) (lf 1008900881645305900) (lf 162734700527624) (lf 162734700527624)) (node (lf 5436448785) (lf 16846094344) (lf 5436448785) (lf 5436448785)) (node (lf 9187586568371679461560) (lf 1044931880506163220) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 125351036878859))) (node (node (node (lf 112711552966797) (lf 7113965592) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638576050203) (lf 900822187169611834) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179297) (lf 1130534359763107882) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391773) (lf 972881984123027492) (lf 3391773) (lf 3391773))) (node (node (lf 1269787) (lf 774704903452196892) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 109958277005384) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 738678302235164680) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490125) (lf 1071978769453793374) (lf 3490125) (lf 3490125))) (node (node (lf 123708011454621) (lf 9150620974244193681436) (lf 123708011454621) (lf 123708011454621)) (node (lf 119860459299010) (lf 1035951066443415638) (lf 119860459299010) (lf 119860459299010)) (node (lf 974931) (lf 7231790286609372577804) (lf 974931) (lf 974931)) (lf 3375485)) (node (node (lf 1351104630041640972) (lf 900825483422728244) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6107586627) (lf 1103469879568367636) (lf 6107586627) (lf 6107586627)) (node (lf 1941725) (lf 828750302432985110) (lf 1941725) (lf 1941725)) (lf 1008911876090232843)))) (node (node (node (node (lf 1335443) (lf 1008926169741606923) (lf 1335443) (lf 1335443)) (node (lf 1450155) (lf 112155958018100) (lf 1450155) (lf 1450155)) (node (lf 50033349713947) (lf 134704671146006) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 792723704705744922) (lf 3252619) (lf 3252619))) (node (node (lf 3422773267) (lf 105560230330392) (lf 3422773267) (lf 3422773267)) (node (lf 35738356244511) (lf 900825484228100160) (lf 35738356244511) (lf 35738356244511)) (node (lf 6913024035) (lf 138004682637422) (lf 6913024035) (lf 6913024035)) (node (lf 3375405) (lf 972885282792177702) (lf 3375405) (lf 3375405))) (node (node (lf 1279039888305635348) (lf 8043618171436002656284) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 98530627489893313900199942) (lf 981896874993303628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 860261) (lf 14496956424) (lf 860261) (lf 860261)) (node (lf 3539291) (lf 8191291228506517274698) (lf 3539291) (lf 3539291))) (node (node (lf 3557072931) (lf 8265006130714777223212) (lf 3557072931) (lf 3557072931)) (node (lf 114912724033677) (lf 1026943867457142880) (lf 114912724033677) (lf 114912724033677)) (node (lf 991349) (lf 101166882062348) (lf 991349) (lf 991349)) (lf 7113736203))) (node (node (node (lf 13221601413) (lf 85767544340504) (lf 13221601413) (lf 13221601413)) (node (lf 1532083) (lf 125351037157428) (lf 1532083) (lf 1532083)) (node (lf 14832853197) (lf 1130496975696117792) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 1044931881311469600) (lf 3244301) (lf 3244301))) (node (node (lf 29139004497941) (lf 119852807913496) (lf 29139004497941) (lf 29139004497941)) (node (lf 141300197744801) (lf 981890277923536960) (lf 141300197744801) (lf 141300197744801)) (node (lf 13134604255219358924836) (lf 1130534361642156102) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3309887) (lf 1044943977013116998) (lf 3309887) (lf 3309887))) (node (node (lf 6936696433977169445004) (lf 918820091662532636) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 44535120437257) (lf 9150621000632472748108) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076801067) (lf 118760409694216) (lf 61030076801067) (lf 61030076801067)) (lf 3424615)) (node (node (lf 1026915284114751620) (lf 981879282807259180) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 137999849668616) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264583272) (lf 7674566191972782178324) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 94561490010123))) (node (node (node (lf 352267) (lf 94565113888792) (lf 352267) (lf 352267)) (node (lf 12819259543) (lf 126450951569460) (lf 12819259543) (lf 12819259543)) (node (lf 15034212570) (lf 101166210785318) (lf 15034212570) (lf 15034212570)) (node (lf 3277079) (lf 891809494249029668) (lf 3277079) (lf 3277079))) (node (node (lf 10256524826167014998022) (lf 1117012562409111576) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 6644392003) (lf 1035933474525855808) (lf 6644392003) (lf 6644392003)) (node (lf 57731273252903) (lf 891794094777597960) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 118760544862278) (lf 3260743) (lf 3260743))) (node (node (lf 1318945) (lf 85769021210652) (lf 1318945) (lf 1318945)) (node (lf 972891882211819716) (lf 1117015860944044116) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7449960551) (lf 130856380121096) (lf 7449960551) (lf 7449960551)) (lf 3391859)) (node (node (lf 10994520700901422022666) (lf 1035922479409578028) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 123709085556937) (lf 1103463281961631756) (lf 123709085556937) (lf 123709085556937)) (node (lf 3113076) (lf 909828289731313684) (lf 3113076) (lf 3113076)) (lf 864793387331960843))) (node (node (node (lf 112161730035853) (lf 102260219002904) (lf 112161730035853) (lf 112161730035853)) (node (lf 1414164371814563866) (lf 1026922976333430842) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123709890961569) (lf 138001461411902) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522845) (lf 8781695104366632828964) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897477251082) (lf 774704904928591900) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97926681079912863791333380) (lf 1026930672914841672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 96768029392904) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342673) (lf 972886384317087812) (lf 3342673) (lf 3342673))) (node (node (lf 15033958561) (lf 900814488306352172) (lf 15033958561) (lf 15033958561)) (node (lf 14631395522) (lf 125351439925334) (lf 14631395522) (lf 14631395522)) (node (lf 679987) (lf 972858892767887372) (lf 679987) (lf 679987)) (lf 3473789)) (node (node (lf 130304007577771) (lf 981890277923356724) (lf 130304007577771) (lf 130304007577771)) (node (lf 119860928987282) (lf 1130494775867523092) (lf 119860928987282) (lf 119860928987282)) (node (lf 7986864223) (lf 7674584207470803320854) (lf 7986864223) (lf 7986864223)) (lf 1026930672914726923))))) (node (node (node (node (node (lf 155653) (lf 1117004865827602439) (lf 155653) (lf 155653)) (node (lf 97318390243469) (lf 1116998268757737524) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641470535) (lf 1103489670777962516) (lf 52232641470535) (lf 52232641470535)) (node (lf 210014640652350) (lf 882806692101259286) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 2214731789) (lf 1035930175722176536) (lf 2214731789) (lf 2214731789)) (node (lf 9224227824150620029082) (lf 1116994970223034426) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345375905) (lf 134703731834954) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326241) (lf 1044931881714122790) (lf 3326241) (lf 3326241))) (node (node (lf 120409073868947) (lf 918820090991247388) (lf 120409073868947) (lf 120409073868947)) (node (lf 112713432342661) (lf 8486484168583169130568) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870068535266164902) (lf 1071946878649925640) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490133) (lf 972891881875308612) (lf 3490133) (lf 3490133))) (node (node (lf 2886000675) (lf 94565113954348) (lf 2886000675) (lf 2886000675)) (node (lf 44535388872717) (lf 8412724223781565628506) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 7010456379322219577356) (lf 2056439) (lf 2056439)) (lf 3408255))) (node (node (node (lf 872488965) (lf 1117015860944044043) (lf 872488965) (lf 872488965)) (node (lf 1564843) (lf 112157300195380) (lf 1564843) (lf 1564843)) (node (lf 12765570287405265141786) (lf 138000521707546) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3449251) (lf 882806692369694746) (lf 3449251) (lf 3449251))) (node (node (lf 14161191059) (lf 1026930672914726936) (lf 14161191059) (lf 14161191059)) (node (lf 12953575611) (lf 918839882871832640) (lf 12953575611) (lf 12953575611)) (node (lf 15369789603) (lf 130854232694894) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 118759068352554) (lf 3391797) (lf 3391797))) (node (node (lf 88521223397517) (lf 8043645193033766928412) (lf 88521223397517) (lf 88521223397517)) (node (lf 126457260597442) (lf 8265123241897275113548) (lf 126457260597442) (lf 126457260597442)) (node (lf 860233) (lf 111063023042568) (lf 860233) (lf 860233)) (lf 3440993)) (node (node (lf 6778363941) (lf 7527172396562072010796) (lf 6778363941) (lf 6778363941)) (node (lf 8707854109071898132676) (lf 9150621013826612281444) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007269) (lf 7453340366678639755276) (lf 2007269) (lf 2007269)) (lf 837755296490422283))) (node (node (node (lf 73735) (lf 85769020735512) (lf 73735) (lf 73735)) (node (lf 1387172460461703204) (lf 1026940568519524404) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1826911) (lf 1044923082332766240) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 1071957877122252832) (lf 3244303) (lf 3244303))) (node (node (lf 83418980732527781374738436) (lf 136347495596056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 141300197695665) (lf 1116998268757917760) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307766132901) (lf 1130525566220091472) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473729) (lf 1071984266475061352) (lf 3473729) (lf 3473729))) (node (node (lf 8117414157133615890572) (lf 9150503880653881835548) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12101532530700077006856) (lf 126450683002964) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1630361895557480490) (lf 999907975236206600) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506539)) (node (node (lf 1892519) (lf 8265123224305089069100) (lf 1892519) (lf 1892519)) (node (lf 1712209) (lf 16845832200) (lf 1712209) (lf 1712209)) (node (lf 141303956185305) (lf 8560027921910960783380) (lf 141303956185305) (lf 141303956185305)) (lf 94565113888779))) (node (node (node (lf 42334217805837) (lf 112155286732824) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107989974287270038) (lf 864793388808405050) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 193520556818512) (lf 1130534359494672422) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522841) (lf 855785095276511268) (lf 3522841) (lf 3522841))) (node (node (lf 13745439023113) (lf 1035953265466703896) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624729795) (lf 8043699260418551283784) (lf 13624729795) (lf 13624729795)) (node (lf 128108608643271) (lf 891795194289242120) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162443) (lf 118761215950928) (lf 3162443) (lf 3162443))) (node (node (lf 53330676293661) (lf 9150566931048665137180) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979623499) (lf 1117019159478976596) (lf 58829979623499) (lf 58829979623499)) (node (lf 24696963152) (lf 5903624713299868942348) (lf 24696963152) (lf 24696963152)) (lf 3408249)) (node (node (lf 12550758563) (lf 102260219002932) (lf 12550758563) (lf 12550758563)) (node (lf 15034097864) (lf 1130507969470382092) (lf 15034097864) (lf 15034097864)) (node (lf 2105589) (lf 972881983049285652) (lf 2105589) (lf 2105589)) (lf 1116994970222804999)))) (node (node (node (node (lf 548875) (lf 125351037141003) (lf 548875) (lf 548875)) (node (lf 130303739076749) (lf 981894675969933364) (lf 130303739076749) (lf 130303739076749)) (node (lf 136904298930377) (lf 1130491477466808342) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018049) (lf 972881983183503382) (lf 17249018049) (lf 17249018049))) (node (node (lf 5436088337) (lf 918839882200645656) (lf 5436088337) (lf 5436088337)) (node (lf 12953559227) (lf 9150566947541339553850) (lf 12953559227) (lf 12953559227)) (node (lf 9445746396616225063072) (lf 16443441328) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3408169) (lf 909828290939273254) (lf 3408169) (lf 3408169))) (node (node (lf 119859250946194) (lf 1008892084880834588) (lf 119859250946194) (lf 119859250946194)) (node (lf 918844288368394372) (lf 1035937872572366920) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274597) (lf 118758396182536) (lf 7047274597) (lf 7047274597)) (node (lf 3424599) (lf 8560289157077627813956) (lf 3424599) (lf 3424599))) (node (node (lf 11476967587) (lf 8486340038001930223660) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082885) (lf 8486529214475047567450) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056419) (lf 828750301761896460) (lf 2056419) (lf 2056419)) (lf 3539327))) (node (node (node (lf 1409392645) (lf 136347495776263) (lf 1409392645) (lf 1409392645)) (node (lf 1958079) (lf 123151745450036) (lf 1958079) (lf 1958079)) (node (lf 120410684874907) (lf 909811794976522266) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 7674728324857902694426) (lf 3178761) (lf 3178761))) (node (node (lf 12013756563) (lf 112155823800344) (lf 12013756563) (lf 12013756563)) (node (lf 21475369022) (lf 105558888316992) (lf 21475369022) (lf 21475369022)) (node (lf 1876069) (lf 1130514569895690302) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 114361558761552) (lf 3522869) (lf 3522869))) (node (node (lf 103914386186389) (lf 9150449837458353291292) (lf 103914386186389) (lf 103914386186389)) (node (lf 44535120453701) (lf 9150566957436944203852) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915977) (lf 127555697704968) (lf 136904835915977) (lf 136904835915977)) (lf 3375461)) (node (node (lf 55528357404677) (lf 9150503889449974857772) (lf 55528357404677) (lf 55528357404677)) (node (lf 8707854107422429315212) (lf 138001460928574) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147479) (lf 972859992816402452) (lf 8121147479) (lf 8121147479)) (lf 85767678558219))) (node (node (node (lf 1677795333) (lf 900814488306286616) (lf 1677795333) (lf 1677795333)) (node (lf 12819308723) (lf 1026943867054456884) (lf 12819308723) (lf 12819308723)) (node (lf 6376087639) (lf 134702523777060) (lf 6376087639) (lf 6376087639)) (node (lf 3178773) (lf 999917875270238240) (lf 3178773) (lf 3178773))) (node (node (lf 10470203538) (lf 126450683002904) (lf 10470203538) (lf 10470203538)) (node (lf 9445602264933595480224) (lf 981890278997311552) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9003074085041039229092) (lf 1130534363252768862) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178821) (lf 909834889216999492) (lf 3178821) (lf 3178821))) (node (node (lf 6375612447) (lf 1026906483659014172) (lf 6375612447) (lf 6375612447)) (node (lf 119311039013063) (lf 1026940568519524436) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906480301) (lf 1044946171204288520) (lf 15906480301) (lf 15906480301)) (lf 3408241)) (node (node (lf 7046733833) (lf 9150566939844758159404) (lf 7046733833) (lf 7046733833)) (node (lf 53331750395977) (lf 138002265882632) (lf 53331750395977) (lf 53331750395977)) (node (lf 9445854497302812360920) (lf 972870987932844052) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 5637570571))) (node (node (node (lf 95118293049477) (lf 123151745187864) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711688377) (lf 900822185693216826) (lf 16711688377) (lf 16711688377)) (node (lf 123710025212121) (lf 1130514568553513002) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277083) (lf 999900283352629284) (lf 3277083) (lf 3277083))) (node (node (lf 1261021641035644936) (lf 136347495776280) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 15235375299) (lf 1008916274136907848) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288199) (lf 882790193923571720) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342667) (lf 122060287705182) (lf 3342667) (lf 3342667))) (node (node (lf 87046200935750735069642768) (lf 1026906484061798428) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99740291233317385855918090) (lf 119853881704534) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 958563) (lf 792714907673067532) (lf 958563) (lf 958563)) (lf 3539321)) (node (node (lf 1351104630041640972) (lf 1026922976333217844) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6107619411) (lf 1103464382010146836) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 999917874464931860) (lf 2007277) (lf 2007277)) (lf 105558888153095)))) (node (node (node (node (lf 1204357) (lf 119852807929867) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486540) (lf 109958276907060) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16644776136) (lf 134701986791446) (lf 16644776136) (lf 16644776136)) (node (lf 3187075) (lf 6125039693076896153626) (lf 3187075) (lf 3187075))) (node (node (lf 3422724115) (lf 1008911876090232856) (lf 3422724115) (lf 3422724115)) (node (lf 12953559197) (lf 9150620990736868098106) (lf 12953559197) (lf 12953559197)) (node (lf 6778806339) (lf 138004279984232) (lf 6778806339) (lf 6778806339)) (node (lf 3195179) (lf 1044936279760633894) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 1116978477548339228) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 1035940071327039564) (lf 1630279) (lf 1630279)) (node (lf 7047274569) (lf 1071950177184858120) (lf 7047274569) (lf 7047274569)) (node (lf 3440987) (lf 1071975471858434118) (lf 3440987) (lf 3440987))) (node (node (lf 15235113123) (lf 864785692092792876) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 9150621008329054142554) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 828755799320117260) (lf 1859763) (lf 1859763)) (lf 112155286503435))) (node (node (node (lf 4630814725) (lf 837755296490422296) (lf 4630814725) (lf 4630814725)) (node (lf 3959857203) (lf 136347495596084) (lf 3959857203) (lf 3959857203)) (node (lf 9224362949183415074970) (lf 1130531060154433562) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326217) (lf 828752502127362080) (lf 3326217) (lf 3326217))) (node (node (lf 29139004465171) (lf 1035940071326973976) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115691421857) (lf 1035933474257272896) (lf 106115691421857) (lf 106115691421857)) (node (lf 13134604255219359170596) (lf 1130534361105285182) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3473723) (lf 1044939578966605886) (lf 3473723) (lf 3473723))) (node (node (lf 103914654638221) (lf 8486403079600620503068) (lf 103914654638221) (lf 103914654638221)) (node (lf 44535120453641) (lf 8486529206778466173004) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355080093896) (lf 891820483057057800) (lf 136355080093896) (lf 136355080093896)) (lf 3506533)) (node (node (lf 125355869642914) (lf 1035922479140995116) (lf 125355869642914) (lf 125355869642914)) (node (lf 6376005711) (lf 137998641561608) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 6125039689778361270292) (lf 16712130791) (lf 16712130791)) (lf 85769020735499))) (node (node (node (lf 79791760533807327459983364) (lf 1008900880973791256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819308695) (lf 1035953265466703924) (lf 12819308695) (lf 12819308695)) (node (lf 105784551419033653416149022) (lf 1130534359360454692) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162391) (lf 8781397866791225835556) (lf 3162391) (lf 3162391))) (node (node (lf 1237015) (lf 1026940568519524376) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 1008911876761583680) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 720657306387382280) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 1071964475802632260) (lf 3162439) (lf 3162439))) (node (node (lf 4228112407) (lf 981870486714236956) (lf 4228112407) (lf 4228112407)) (node (lf 128107132035269) (lf 1026943867054456916) (lf 128107132035269) (lf 128107132035269)) (node (lf 909419) (lf 1071971067906097160) (lf 909419) (lf 909419)) (lf 3506545)) (node (node (lf 1400875) (lf 9150593961442522431532) (lf 1400875) (lf 1400875)) (node (lf 6510223433) (lf 138003608223752) (lf 6510223433) (lf 6510223433)) (node (lf 9445854496202495295672) (lf 855785094202769428) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 7113965575))) (node (node (node (lf 94568470126724) (lf 136347495333912) (lf 94568470126724) (lf 94568470126724)) (node (lf 32439015923739) (lf 9150503897146556252218) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025113761) (lf 16443179184) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440925) (lf 7674728330355460833316) (lf 3440925) (lf 3440925))) (node (node (lf 50031738724379) (lf 8043555121041219354652) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042054213) (lf 1117002666804412488) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008828350631) (lf 101165807435784) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178833) (lf 1071984267011932264) (lf 3178833) (lf 3178833))) (node (node (lf 12886220956) (lf 1116978477548781596) (lf 12886220956) (lf 12886220956)) (node (lf 13691871426) (lf 123152416637014) (lf 13691871426) (lf 13691871426)) (node (lf 974899) (lf 7305577262904345001996) (lf 974899) (lf 974899)) (lf 3391869)) (node (node (lf 164929764360204) (lf 918839882200645684) (lf 164929764360204) (lf 164929764360204)) (node (lf 6107586579) (lf 1130491477332590612) (lf 6107586579) (lf 6107586579)) (node (lf 1941693) (lf 972865490508840982) (lf 1941693) (lf 1941693)) (lf 1026926274868150283)))) (node (node (node (node (lf 1597587) (lf 1026940568519524363) (lf 1597587) (lf 1597587)) (node (lf 1450151) (lf 981896874993221684) (lf 1450151) (lf 1450151)) (node (lf 1558297154224275530) (lf 1130525562327777302) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260675) (lf 828753601236353050) (lf 3260675) (lf 3260675))) (node (node (lf 5570256915) (lf 1116998268757737496) (lf 5570256915) (lf 5570256915)) (node (lf 4362592315) (lf 900825484362317888) (lf 4362592315) (lf 4362592315)) (node (lf 7181459523) (lf 134703329247300) (lf 7181459523) (lf 7181459523)) (node (lf 3391789) (lf 972891879862042662) (lf 3391789) (lf 3391789))) (node (node (lf 1279039888305635340) (lf 8486340029205837201436) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 98531217785703672605851654) (lf 1008918473160179788) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032805) (lf 127555160834056) (lf 8121032805) (lf 8121032805)) (node (lf 3277151) (lf 8560226109981379395658) (lf 3277151) (lf 3277151))) (node (node (lf 6778298403) (lf 8412580083304722071596) (lf 6778298403) (lf 6778298403)) (node (lf 121510062301325) (lf 9150612004428334268512) (lf 121510062301325) (lf 121510062301325)) (node (lf 958565) (lf 891809492638416908) (lf 958565) (lf 958565)) (lf 136347495104519))) (node (node (node (lf 11074183301) (lf 85767678558232) (lf 11074183301) (lf 11074183301)) (node (lf 1466531) (lf 126450683002932) (lf 1466531) (lf 1466531)) (node (lf 14832853149) (lf 138000521756704) (lf 14832853149) (lf 14832853149)) (node (lf 3260685) (lf 882806692772347936) (lf 3260685) (lf 3260685))) (node (node (lf 46731190542357) (lf 123151745450008) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115557171377) (lf 1008911876090413120) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108474425541) (lf 1130517869235929162) (lf 128108474425541) (lf 128108474425541)) (node (lf 3350935) (lf 118761215885392) (lf 3350935) (lf 3350935))) (node (node (lf 8117288054694580748428) (lf 8043699236229295472668) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259970569) (lf 1117004865827848268) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076604459) (lf 999906875724562440) (lf 61030076604459) (lf 61030076604459)) (lf 3359083)) (node (node (lf 125355869642884) (lf 1026915279752052780) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731147) (lf 138000118136840) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264583272) (lf 972865490374623252) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 837764092583575563))) (node (node (node (lf 614411) (lf 1116987273641295896) (lf 614411) (lf 614411)) (node (lf 12819161239) (lf 1117019159478976564) (lf 12819161239) (lf 12819161239)) (node (lf 1835231) (lf 134702523793446) (lf 1835231) (lf 1835231)) (node (lf 3326231) (lf 936845490522816548) (lf 3326231) (lf 3326231))) (node (node (lf 84023517438318590189256710) (lf 1026943867054456856) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13356277955) (lf 9150620994035402981440) (lf 13356277955) (lf 13356277955)) (node (lf 61029808365639) (lf 936830091722391560) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293511) (lf 999907981276201030) (lf 3293511) (lf 3293511))) (node (node (lf 53328528793625) (lf 1116978477548617756) (lf 53328528793625) (lf 53328528793625)) (node (lf 1044949476249747652) (lf 1035953265466703956) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1958118) (lf 1044957166320730120) (lf 1958118) (lf 1958118)) (lf 3424627)) (node (node (lf 10994736873683535806474) (lf 9150620983040286703660) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 123159329734856) (lf 1130484879725854732) (lf 123159329734856) (lf 123159329734856)) (node (lf 2105595) (lf 936849887495585812) (lf 2105595) (lf 2105595)) (lf 918836583665713163))) (node (node (node (lf 918828892453707908) (lf 102260353220632) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1414162721943142426) (lf 1035930175722389562) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709890896033) (lf 134703329181764) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178785) (lf 828755801064947750) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897410068490) (lf 9150359765465805717532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681115941660810297348) (lf 1035937872303800392) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394310) (lf 101166075904008) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375445) (lf 8560181070686570725444) (lf 3375445) (lf 3375445))) (node (node (lf 123158188531868) (lf 94563637559340) (lf 123158188531868) (lf 123158188531868)) (node (lf 1679437) (lf 1117018059967332438) (lf 1679437) (lf 1679437)) (node (lf 13651122103079349665842) (lf 8559955859918876213260) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 3506557)) (node (node (lf 95119232770189) (lf 1008911876090232884) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531287650685304900) (lf 138000521658388) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 7986864191) (lf 828753600967917590) (lf 7986864191) (lf 7986864191)) (lf 112155958018059))))) (node (node (node (node (node (lf 548869) (lf 1117004865827602443) (lf 548869) (lf 548869)) (node (lf 130304007577765) (lf 918844280247222324) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641372183) (lf 134704671129620) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640521278) (lf 936849887629803542) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 5435957261) (lf 102261695397912) (lf 5435957261) (lf 5435957261)) (node (lf 9224227824150619963546) (lf 8412697184591615311930) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9445746397716005191888) (lf 138002266718282) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211559) (lf 855785095410728998) (lf 3211559) (lf 3211559))) (node (node (lf 102265051635858) (lf 85767544537116) (lf 102265051635858) (lf 102265051635858)) (node (lf 125907571875973) (lf 981894677043822664) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870067985174806694) (lf 96768163627016) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 8191291225207982391364) (lf 3539285) (lf 3539285))) (node (node (lf 3422904355) (lf 1116987273641361452) (lf 3422904355) (lf 3422904355)) (node (lf 1495239061920104516) (lf 8486511200076538052698) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023651) (lf 7453178237092054122508) (lf 2023651) (lf 2023651)) (lf 3441023))) (node (node (node (lf 1409359877) (lf 125351439925259) (lf 1409359877) (lf 1409359877)) (node (lf 1958059) (lf 1117004865827602484) (lf 1958059) (lf 1958059)) (node (lf 122610245066955) (lf 138001058578458) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 891813891624452122) (lf 3482023) (lf 3482023))) (node (node (lf 10403111059) (lf 1035937872303685656) (lf 10403111059) (lf 10403111059)) (node (lf 1581247) (lf 8412634137495366893632) (lf 1581247) (lf 1581247)) (node (lf 15504007363) (lf 134706147819630) (lf 15504007363) (lf 15504007363)) (node (lf 3424565) (lf 972885283060613162) (lf 3424565) (lf 3424565))) (node (node (lf 103914654638235) (lf 8412580074508629049372) (lf 103914654638235) (lf 103914654638235)) (node (lf 15436677319) (lf 8412697194487219961932) (lf 15436677319) (lf 15436677319)) (node (lf 8121032777) (lf 114361557975048) (lf 8121032777) (lf 8121032777)) (lf 3490145)) (node (node (lf 3557072901) (lf 900814489246040108) (lf 3557072901) (lf 3557072901)) (node (lf 8117504253868195217548) (lf 1117018059967381604) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023543) (lf 8191264172823892541452) (lf 2023543) (lf 2023543)) (lf 864776894657298443))) (node (node (node (lf 188423) (lf 1116978477548142616) (lf 188423) (lf 188423)) (node (lf 1387172460461703188) (lf 1035947767908483124) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690034775) (lf 1130496975964553252) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 7674701306558673305632) (lf 3260687) (lf 3260687))) (node (node (lf 83418980840614172431630340) (lf 119852807929880) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 141300197630113) (lf 8265123235300205346880) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108474179749) (lf 1130534362313244752) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506497) (lf 936853188446388286) (lf 3506497) (lf 3506497))) (node (node (lf 2214846491) (lf 85767679016988) (lf 2214846491) (lf 2214846491)) (node (lf 114912455614661) (lf 7114244180) (lf 114912455614661) (lf 114912455614661)) (node (lf 13355938164155175485482) (lf 1044943972181000200) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3539307)) (node (node (lf 2617548809) (lf 8412697176895033917484) (lf 2617548809) (lf 2617548809)) (node (lf 5436465229) (lf 138001460477960) (lf 5436465229) (lf 5436465229)) (node (lf 141303956185273) (lf 828753600833699860) (lf 141303956185273) (lf 141303956185273)) (lf 1116987273641295883))) (node (node (node (lf 80999653353768227677749252) (lf 5637570584) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1107986675349635222) (lf 8043645209526441345082) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 193520556818464) (lf 134701986955306) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162395) (lf 882806693040783396) (lf 3162395) (lf 3162395))) (node (node (lf 18143619768329) (lf 125351439925272) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161600707) (lf 8486421118188385828936) (lf 14161600707) (lf 14161600707)) (node (lf 128108608643239) (lf 118757322309640) (lf 128108608643239) (lf 128108608643239)) (node (lf 3195211) (lf 999913478834339920) (lf 3195211) (lf 3195211))) (node (node (lf 53328528744465) (lf 8412724189696705167388) (lf 53328528744465) (lf 53328528744465)) (node (lf 58829979607107) (lf 136347495776340) (lf 58829979607107) (lf 58829979607107)) (node (lf 202317522337872) (lf 6051198665889813790732) (lf 202317522337872) (lf 202317522337872)) (lf 3424633)) (node (node (lf 102266125508770) (lf 102260353220660) (lf 102266125508770) (lf 102266125508770)) (node (lf 1728595) (lf 1130514566540247052) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 8560145015501272629268) (lf 2105581) (lf 2105581)) (lf 1116994970222805003)))) (node (node (node (node (lf 548883) (lf 126450682986507) (lf 548883) (lf 548883)) (node (lf 6936768500368374268044) (lf 1008916274136809524) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 136354476007624) (lf 1103472078725873686) (lf 136354476007624) (lf 136354476007624)) (node (lf 17248821441) (lf 972891878788300822) (lf 17248821441) (lf 17248821441))) (node (node (lf 1204243) (lf 105558753935384) (lf 1204243) (lf 1204243)) (node (lf 12685107373) (lf 1026922976736215098) (lf 12685107373) (lf 12685107373)) (node (lf 1859683) (lf 138003608895582) (lf 1859683) (lf 1859683)) (node (lf 3424553) (lf 936849888703545382) (lf 3424553) (lf 3424553))) (node (node (lf 1286173) (lf 1026906483658752028) (lf 1286173) (lf 1286173)) (node (lf 1026930679425286276) (lf 1117002666804592712) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121032807) (lf 1071947978161569800) (lf 8121032807) (lf 8121032807)) (node (lf 3490135) (lf 972891882009526342) (lf 3490135) (lf 3490135))) (node (node (lf 12013838499) (lf 837764095804915756) (lf 12013838499) (lf 12013838499)) (node (lf 130306155323595) (lf 1026940568922259546) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056403) (lf 7231862344203410636812) (lf 2056403) (lf 2056403)) (lf 85763786211339))) (node (node (node (lf 2483134469) (lf 136347495776267) (lf 2483134469) (lf 2483134469)) (node (lf 12953460909) (lf 125351037141044) (lf 12953460909) (lf 12953460909)) (node (lf 9224371956933029675210) (lf 1130514567479771162) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 8560172040397571784730) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 112155958018072) (lf 14161240211) (lf 14161240211)) (node (lf 175926223028256) (lf 981890277923520576) (lf 175926223028256) (lf 175926223028256)) (node (lf 55531981545509) (lf 1130517868430622782) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359035) (lf 14497022128) (lf 3359035) (lf 3359035))) (node (node (lf 103914386186381) (lf 7527172387765978988572) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259987013) (lf 8486511192379956658252) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899593) (lf 130854232637448) (lf 136904835899593) (lf 136904835899593)) (lf 3391845)) (node (node (lf 125905692565667) (lf 94563772039212) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854109071898083468) (lf 138003608412254) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974951) (lf 8559964871516177481748) (lf 974951) (lf 974951)) (lf 981870486713761803))) (node (node (node (lf 1677860873) (lf 94563637493784) (lf 1677860873) (lf 1677860873)) (node (lf 12416606375) (lf 1035951066443415604) (lf 12416606375) (lf 12416606375)) (node (lf 6376087631) (lf 138001058660388) (lf 6376087631) (lf 6376087631)) (node (lf 3195157) (lf 792724804888477732) (lf 3195157) (lf 3195157))) (node (node (lf 10000416900) (lf 7114244120) (lf 10000416900) (lf 10000416900)) (node (lf 9445602263833815416992) (lf 9150566950839874437184) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9003056068993060733092) (lf 666609712007053320) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195205) (lf 936856486981271620) (lf 3195205) (lf 3195205))) (node (node (lf 2080595991) (lf 1035913683047972892) (lf 2080595991) (lf 2080595991)) (node (lf 128107132035271) (lf 1035947767908483156) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307430383788) (lf 118761215098888) (lf 130307430383788) (lf 130307430383788)) (lf 3441009)) (node (node (lf 162734700544036) (lf 8412724198492798189612) (lf 162734700544036) (lf 162734700544036)) (node (lf 5436448841) (lf 138002668584968) (lf 5436448841) (lf 5436448841)) (node (lf 9445854497302812360888) (lf 101166882127892) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 5771788299))) (node (node (node (lf 112710479093893) (lf 125351036878872) (lf 112710479093893) (lf 112710479093893)) (node (lf 16644571321) (lf 900822185827434554) (lf 16644571321) (lf 16644571321)) (node (lf 123710025179345) (lf 1130517867088445482) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326235) (lf 1044936279626416164) (lf 3326235) (lf 3326235))) (node (node (lf 1261025489527685128) (lf 774704901304713244) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1613893) (lf 1026930672914825288) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 936833390257324040) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375437) (lf 130856380727406) (lf 3375437) (lf 3375437))) (node (node (lf 87046201075363972919820304) (lf 9150611967044938924060) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99740291233317385788735498) (lf 1117012562409111638) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958547) (lf 828743704692031500) (lf 958547) (lf 958547)) (lf 3187075)) (node (node (lf 164929764409380) (lf 102261695397940) (lf 164929764409380) (lf 164929764409380)) (node (lf 5839151171) (lf 1130485979774369812) (lf 5839151171) (lf 5839151171)) (node (lf 2007261) (lf 6125012669280108625942) (lf 2007261) (lf 2007261)) (lf 105558888153099)))) (node (node (node (node (lf 1335429) (lf 123151745466379) (lf 1335429) (lf 1335429)) (node (lf 8707709974640019669132) (lf 1117002666804314164) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1794139) (lf 138000521674774) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 828750302701420570) (lf 3195139) (lf 3195139))) (node (node (lf 5570207763) (lf 1026926274868150296) (lf 5570207763) (lf 5570207763)) (node (lf 12684992669) (lf 1116994970223198266) (lf 12684992669) (lf 12684992669)) (node (lf 7181492323) (lf 130853695823982) (lf 7181492323) (lf 7181492323)) (node (lf 3244331) (lf 1071957877524906022) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 7379535384781250838556) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687899719) (lf 112157300260940) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121032805) (lf 12349472776) (lf 8121032805) (lf 8121032805)) (node (lf 3473755) (lf 8560289158177139441734) (lf 3473755) (lf 3473755))) (node (node (lf 8338730055520019054755) (lf 864785692227010604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130305886871693) (lf 1117012562409242714) (lf 130305886871693) (lf 130305886871693)) (node (lf 1728691) (lf 7453250294686092181516) (lf 1728691) (lf 1728691)) (lf 5637341195))) (node (node (node (lf 10000375941) (lf 864776894657298456) (lf 10000375941) (lf 10000375941)) (node (lf 3557187619) (lf 119852807929908) (lf 3557187619) (lf 3557187619)) (node (lf 9224371956382669815962) (lf 1130534358689366042) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178765) (lf 828753601639006240) (lf 3178765) (lf 3178765))) (node (node (lf 46732801122323) (lf 1117004865827602456) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115691389105) (lf 105560230494272) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678058756990325784612) (lf 1130534361507938372) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3506491) (lf 118760410579012) (lf 3506491) (lf 3506491))) (node (node (lf 121506840682637) (lf 9150485866255372320796) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729259986953) (lf 1026932872340865100) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080077512) (lf 909834881834975240) (lf 136355080077512) (lf 136355080077512)) (lf 3539301)) (node (node (lf 1026915284114751620) (lf 94565114216492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449747535) (lf 137999044263944) (lf 7449747535) (lf 7449747535)) (node (lf 2040055) (lf 792721505279803412) (lf 2040055) (lf 2040055)) (lf 1116978477548142599))) (node (node (node (lf 106507) (lf 1026915279751708696) (lf 106507) (lf 106507)) (node (lf 12416508055) (lf 125351439925300) (lf 12416508055) (lf 12416508055)) (node (lf 15034212570) (lf 134701986922534) (lf 15034212570) (lf 15034212570)) (node (lf 3211543) (lf 792727003911766052) (lf 3211543) (lf 3211543))) (node (node (lf 47830433718291) (lf 1035947767908483096) (lf 47830433718291) (lf 47830433718291)) (node (lf 5033746499) (lf 8486529200181396406336) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 96766955520008) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211591) (lf 909835988728627270) (lf 3211591) (lf 3211591))) (node (node (lf 6375596055) (lf 1026906483659030556) (lf 6375596055) (lf 6375596055)) (node (lf 128107668906181) (lf 1035951066443415636) (lf 128107668906181) (lf 128107668906181)) (node (lf 909415) (lf 122060286967816) (lf 909415) (lf 909415)) (lf 3539313)) (node (node (lf 58827831877675) (lf 1026915280154820652) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436416017) (lf 138004279394312) (lf 5436416017) (lf 5436416017)) (node (lf 2056411) (lf 882806691967041556) (lf 2056411) (lf 2056411)) (lf 7113965579))) (node (node (node (lf 112160656171140) (lf 900822184887795736) (lf 112160656171140) (lf 112160656171140)) (node (lf 1414164371814629418) (lf 102260353433658) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 141302345490593) (lf 16845832368) (lf 141302345490593) (lf 141302345490593)) (node (lf 3473693) (lf 972891879727824932) (lf 3473693) (lf 3473693))) (node (node (lf 85231410240267290920763402) (lf 8264916049926136627228) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 981894675970048072) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 118757993480200) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211601) (lf 972891881472655422) (lf 3211601) (lf 3211601))) (node (node (lf 15033704604) (lf 837764092583641132) (lf 15033704604) (lf 15033704604)) (node (lf 14631403723) (lf 1117015860944044118) (lf 14631403723) (lf 14631403723)) (node (lf 811091) (lf 7453151215494289850380) (lf 811091) (lf 811091)) (lf 3416479)) (node (node (lf 97318390292645) (lf 105558753935412) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 1103472078591655956) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 8560009908611962896406) (lf 1810621) (lf 1810621)) (lf 105560230330379)))) (node (node (node (node (lf 1597603) (lf 119853881704459) (lf 1597603) (lf 1597603)) (node (lf 1564849) (lf 1008918473160097844) (lf 1564849) (lf 1564849)) (node (lf 1558297154224275482) (lf 1130491477735243802) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293443) (lf 7674611231267590848538) (lf 3293443) (lf 3293443))) (node (node (lf 10134659219) (lf 918844280247222296) (lf 10134659219) (lf 10134659219)) (node (lf 4362592287) (lf 8486403099391829803072) (lf 4362592287) (lf 4362592287)) (node (lf 7181459491) (lf 134704134553680) (lf 7181459491) (lf 7181459491)) (node (lf 3457325) (lf 8560226090190170095654) (lf 3457325) (lf 3457325))) (node (node (lf 1279038238836817932) (lf 9150422815860589019164) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217821735768159698950) (lf 1035940071327055948) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258185) (lf 130853695766536) (lf 7047258185) (lf 7047258185)) (node (lf 3318163) (lf 999917878491463760) (lf 3318163) (lf 3318163))) (node (node (lf 55528357404707) (lf 8486367059599694495788) (lf 55528357404707) (lf 55528357404707)) (node (lf 130306155323533) (lf 1035951066711900256) (lf 130306155323533) (lf 130306155323533)) (node (lf 958549) (lf 118759068106764) (lf 958549) (lf 958549)) (lf 136347495104523))) (node (node (node (lf 13221666949) (lf 981870486713761816) (lf 13221666949) (lf 13221666949)) (node (lf 1466515) (lf 7114244148) (lf 1466515) (lf 1466515)) (node (lf 15101305037) (lf 134702523744288) (lf 15101305037) (lf 15101305037)) (node (lf 3326221) (lf 891813892027105312) (lf 3326221) (lf 3326221))) (node (node (lf 46732801155093) (lf 125351037141016) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115557171361) (lf 1026926274868330560) (lf 106115557171361) (lf 106115557171361)) (node (lf 130307497681061) (lf 1130525565817438282) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375425) (lf 1044949474571255888) (lf 3375425) (lf 3375425))) (node (node (lf 8117414157133615939732) (lf 8412634117704157593628) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57729796874249) (lf 119852807929940) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630363545429098570) (lf 1044942872669356040) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391851)) (node (node (lf 1368103) (lf 1035922479141011500) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 16443113480) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161204) (lf 8560009907512451268628) (lf 206716307161204) (lf 206716307161204)) (lf 864785690750451723))) (node (node (node (lf 1155085) (lf 102258474123288) (lf 1155085) (lf 1155085)) (node (lf 16577454231) (lf 136347495776308) (lf 16577454231) (lf 16577454231)) (node (lf 1827034) (lf 138001058676774) (lf 1827034) (lf 1827034)) (node (lf 3408153) (lf 118759068303396) (lf 3408153) (lf 3408153))) (node (node (lf 10256777031044682629126) (lf 1035951066443415576) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13624713411) (lf 1116998268758081600) (lf 13624713411) (lf 13624713411)) (node (lf 56631493189671) (lf 118757188075528) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342663) (lf 1044943977549987910) (lf 3342663) (lf 3342663))) (node (node (lf 35736342732825) (lf 8412697168098940895260) (lf 35736342732825) (lf 35736342732825)) (node (lf 1044953874766045382) (lf 125351439925332) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7449944145) (lf 1071984262045827080) (lf 7449944145) (lf 7449944145)) (lf 3506547)) (node (node (lf 10994736881380117200906) (lf 1116987273641803820) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123159329734856) (lf 134701986709516) (lf 123159329734856) (lf 123159329734856)) (node (lf 2056429) (lf 999900282278887444) (lf 2056429) (lf 2056429)) (lf 102260219002891))) (node (node (node (lf 253969) (lf 981886979388424216) (lf 253969) (lf 253969)) (node (lf 105015911211163) (lf 1116994970223018042) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345441489) (lf 138001864065092) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211553) (lf 101166882275366) (lf 3211553) (lf 3211553))) (node (node (lf 102814874558611) (lf 837755296490618908) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907571876035) (lf 109958277021768) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266394278) (lf 936838887815544840) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391829) (lf 7674755369545411149892) (lf 3391829) (lf 3391829))) (node (node (lf 1335331) (lf 94563771777068) (lf 1335331) (lf 1335331)) (node (lf 44535388921925) (lf 126450951569494) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023669) (lf 8781316788803793485836) (lf 2023669) (lf 2023669)) (lf 3539325)) (node (node (lf 130303739125925) (lf 1026926274868150324) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531287650685304852) (lf 134702523645972) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 7986733119) (lf 972870988067061782) (lf 7986733119) (lf 7986733119)) (lf 981896874993221643))))) (node (node (node (node (node (lf 155655) (lf 5772050443) (lf 155655) (lf 155655)) (node (lf 130304007577741) (lf 109956800512052) (lf 130304007577741) (lf 130304007577741)) (node (lf 12618104422856248672326) (lf 1130488178931875862) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 210014103650366) (lf 1044936278686892054) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 2214731785) (lf 1116994970222805016) (lf 2214731785) (lf 2214731785)) (node (lf 9224218816401005428890) (lf 8486484160886587736122) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9445746397716005191840) (lf 134704134488144) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227943) (lf 882806693175001126) (lf 3227943) (lf 3227943))) (node (node (lf 119857237680274) (lf 85767678754844) (lf 119857237680274) (lf 119857237680274)) (node (lf 125907840311429) (lf 8486511190180933402696) (lf 125907840311429) (lf 125907840311429)) (node (lf 1908841) (lf 101166210138120) (lf 1908841) (lf 1908841)) (node (lf 3359063) (lf 8560226106682844512324) (lf 3359063) (lf 3359063))) (node (node (lf 6644129827) (lf 7379535393577343860780) (lf 6644129827) (lf 6644129827)) (node (lf 1495239061920104460) (lf 1008926170412744794) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023635) (lf 8191048000041778364428) (lf 2023635) (lf 2023635)) (lf 3473791))) (node (node (node (lf 2483101701) (lf 1117018059967332363) (lf 2483101701) (lf 2483101701)) (node (lf 1564839) (lf 5772050484) (lf 1564839) (lf 1564839)) (node (lf 122610245066907) (lf 1130507970409906202) (lf 122610245066907) (lf 122610245066907)) (node (lf 3514795) (lf 936849887898239002) (lf 3514795) (lf 3514795))) (node (node (lf 12013723795) (lf 109958276907032) (lf 12013723795) (lf 12013723795)) (node (lf 1564859) (lf 918839884214009920) (lf 1564859) (lf 1564859)) (node (lf 15504007331) (lf 1130511271360757822) (lf 15504007331) (lf 15504007331)) (node (lf 3473717) (lf 107764488994884) (lf 3473717) (lf 3473717))) (node (node (lf 121506840682651) (lf 8486367050803601473564) (lf 121506840682651) (lf 121506840682651)) (node (lf 15436669122) (lf 8486484170782192386124) (lf 15436669122) (lf 15436669122)) (node (lf 136904835916005) (lf 14497021960) (lf 136904835916005) (lf 136904835916005)) (lf 3514795)) (node (node (lf 6778429477) (lf 8486403088396713525292) (lf 6778429477) (lf 6778429477)) (node (lf 8707800064226900869260) (lf 1117019159479009382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 991351) (lf 8781559983183671934988) (lf 991351) (lf 991351)) (lf 918820090991050763))) (node (node (node (lf 319495) (lf 94561490010136) (lf 319495) (lf 319495)) (node (lf 11363716796102272647188) (lf 119853881704500) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510338139) (lf 134701986906148) (lf 6510338139) (lf 6510338139)) (node (lf 3293455) (lf 972891879459389472) (lf 3293455) (lf 3293455))) (node (node (lf 85771907383428) (lf 123151745466392) (lf 85771907383428) (lf 85771907383428)) (node (lf 9445602264933595545776) (lf 8412697187890150195264) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307497435301) (lf 138004682965102) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522881) (lf 118760007991358) (lf 3522881) (lf 3522881))) (node (node (lf 2214846487) (lf 981870486714220572) (lf 2214846487) (lf 2214846487)) (node (lf 119310502125765) (lf 136347495612500) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676941) (lf 936859778536783880) (lf 15906676941) (lf 15906676941)) (lf 3285391)) (node (node (lf 7046750245) (lf 8486484153190006341676) (lf 7046750245) (lf 7046750245)) (node (lf 5436465225) (lf 138001863180296) (lf 5436465225) (lf 5436465225)) (node (lf 141303956054201) (lf 7674593213570546450452) (lf 141303956054201) (lf 141303956054201)) (lf 102258474123275))) (node (node (node (lf 81000833945388945089052676) (lf 5771788312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1107989974287171734) (lf 9150449853951027707962) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1585320401457250336) (lf 138000521838634) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195163) (lf 891813892295540772) (lf 3195163) (lf 3195163))) (node (node (lf 18143619751945) (lf 1117018059967332376) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235342531) (lf 918844282260521032) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777095) (lf 1044917583901540360) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244363) (lf 1044949475108126800) (lf 3244363) (lf 3244363))) (node (node (lf 53330676293657) (lf 8486511165991677591580) (lf 53330676293657) (lf 53330676293657)) (node (lf 99739700883462732043010058) (lf 1008926169741606998) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 24696914000) (lf 6124985642184786214924) (lf 24696914000) (lf 24696914000)) (lf 3449251)) (node (node (lf 1417261) (lf 981886979388424244) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 1130525561656688652) (lf 5839167571) (lf 5839167571)) (node (lf 2105565) (lf 972891878654083092) (lf 2105565) (lf 2105565)) (lf 918839882200645643)))) (node (node (node (node (lf 548899) (lf 7114227723) (lf 548899) (lf 548899)) (node (lf 8707709976289488486564) (lf 1026930672914726964) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15034163400) (lf 1130493676490096662) (lf 15034163400) (lf 15034163400)) (node (lf 141303889002688) (lf 8560226081394077073430) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1543675923) (lf 105558888153112) (lf 1543675923) (lf 1543675923)) (node (lf 12685107357) (lf 9150611983537613340730) (lf 12685107357) (lf 12685107357)) (node (lf 6913040483) (lf 127555160940648) (lf 6913040483) (lf 6913040483)) (node (lf 3457321) (lf 118759605190694) (lf 3457321) (lf 3457321))) (node (node (lf 18143888236565) (lf 1035913683047710748) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026932878448541828) (lf 1008918473160163404) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274569) (lf 96768432095240) (lf 7047274569) (lf 7047274569)) (node (lf 3359067) (lf 8191291226307494019142) (lf 3359067) (lf 3359067))) (node (node (lf 15235063971) (lf 9150422824656682041388) (lf 15235063971) (lf 15235063971)) (node (lf 114912724082829) (lf 9150612001129799385178) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056371) (lf 792724803277864972) (lf 2056371) (lf 2056371)) (lf 94560952975371))) (node (node (node (lf 4630618117) (lf 774704900767711256) (lf 4630618117) (lf 4630618117)) (node (lf 12886352044) (lf 126450682986548) (lf 12886352044) (lf 12886352044)) (node (lf 9224371956933029675162) (lf 138003206062106) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227913) (lf 8191291202118238208026) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 981896874993221656) (lf 1220629) (lf 1220629)) (node (lf 175926223028256) (lf 1008911876090396736) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731139018789) (lf 1130525565012131902) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 127555698294888) (lf 3391803) (lf 3391803))) (node (node (lf 88521223348365) (lf 900805693018800156) (lf 88521223348365) (lf 88521223348365)) (node (lf 40136939708425) (lf 1008918473831350348) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080093924) (lf 118760006991880) (lf 136355080093924) (lf 136355080093924)) (lf 3424613)) (node (node (lf 125905692565637) (lf 981879282807242796) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465227) (lf 138004682154094) (lf 5436465227) (lf 5436465227)) (node (lf 974935) (lf 828747003763834900) (lf 974935) (lf 974935)) (lf 1008892084880637963))) (node (node (node (lf 4899086345) (lf 94563771711512) (lf 4899086345) (lf 4899086345)) (node (lf 12416606359) (lf 123152416636980) (lf 12416606359) (lf 12416606359)) (node (lf 6376054863) (lf 1103486373316771876) (lf 6376054863) (lf 6376054863)) (node (lf 3227925) (lf 828753601907441700) (lf 3227925) (lf 3227925))) (node (node (lf 85771907383428) (lf 136347495612440) (lf 85771907383428) (lf 85771907383428)) (node (lf 1597507) (lf 8412724209487914467392) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 96766418583560) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227973) (lf 118760410644548) (lf 3227973) (lf 3227973))) (node (node (lf 4228112411) (lf 85769021194268) (lf 4228112411) (lf 4228112411)) (node (lf 128107668906183) (lf 119853881704532) (lf 128107668906183) (lf 128107668906183)) (node (lf 1957999) (lf 999913472794427400) (lf 1957999) (lf 1957999)) (lf 3457393)) (node (node (lf 162734700544008) (lf 8486511174787770613804) (lf 162734700544008) (lf 162734700544008)) (node (lf 6510223437) (lf 16443441160) (lf 6510223437) (lf 6510223437)) (node (lf 9445854497302812229816) (lf 936845489449074708) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 119852807651339))) (node (node (node (lf 112711552835717) (lf 126450682724376) (lf 112711552835717) (lf 112711552835717)) (node (lf 1531963) (lf 8486403096093294919738) (lf 1531963) (lf 1531963)) (node (lf 141302345490649) (lf 1130525563669954602) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375389) (lf 1071957877390688292) (lf 3375389) (lf 3375389))) (node (node (lf 1261025489527668744) (lf 7084324429206577840156) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 46734412161093) (lf 1035937872303784008) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 1044919782924828680) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457357) (lf 1044957171689521246) (lf 3457357) (lf 3457357))) (node (node (lf 87046201075363972919787536) (lf 1035913683316555804) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 120410282221763) (lf 1026943867054456918) (lf 120410282221763) (lf 120410282221763)) (node (lf 974947) (lf 7010429357724455305228) (lf 974947) (lf 974947)) (lf 3219847)) (node (node (lf 164929764409356) (lf 1116994970222805044) (lf 164929764409356) (lf 164929764409356)) (node (lf 5839151123) (lf 1130488178797658132) (lf 5839151123) (lf 5839151123)) (node (lf 2007229) (lf 6125039690877872898070) (lf 2007229) (lf 2007229)) (lf 981890277923356683)))) (node (node (node (node (lf 1597573) (lf 7114244107) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488437388) (lf 112155823800372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232909840411) (lf 134702523662358) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 7674566195271317061658) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 1035933474257109016) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 7527172407557188288576) (lf 1564735) (lf 1564735)) (node (lf 6913024067) (lf 134706147754094) (lf 6913024067) (lf 6913024067)) (node (lf 3309867) (lf 7674728331454972461094) (lf 3309867) (lf 3309867))) (node (node (lf 10477894764999764770828) (lf 837755298235498524) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 56630687883331) (lf 1117004865827668044) (lf 56630687883331) (lf 56630687883331)) (node (lf 7047258185) (lf 114361021104136) (lf 7047258185) (lf 7047258185)) (node (lf 3490139) (lf 8781695123058330501190) (lf 3490139) (lf 3490139))) (node (node (lf 1351717) (lf 8043645201829859950636) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 8486529217773582450784) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224480056518695862450) (lf 972870987395973132) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 119852807421963))) (node (node (node (lf 11074117765) (lf 900805692213133336) (lf 11074117765) (lf 11074117765)) (node (lf 3557187603) (lf 123151745466420) (lf 3557187603) (lf 3557187603)) (node (lf 15101305051) (lf 1103472079396962336) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 8781415878990712094752) (lf 3195149) (lf 3195149))) (node (node (lf 15944596496389) (lf 5772050456) (lf 15944596496389) (lf 15944596496389)) (node (lf 106115691323553) (lf 1116998268757901376) (lf 106115691323553) (lf 106115691323553)) (node (lf 13134604253569890156580) (lf 1130525565549002822) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3522875) (lf 118760544796742) (lf 3522875) (lf 3522875))) (node (node (lf 103914386137229) (lf 918820091528314908) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729796874309) (lf 9150611993433217990732) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076801099) (lf 936856480001851400) (lf 61030076801099) (lf 61030076801099)) (lf 3359079)) (node (node (lf 125355399856260) (lf 1116987273641623596) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 134701180551176) (lf 5302214727) (lf 5302214727)) (node (lf 2023655) (lf 828750302298767380) (lf 2023655) (lf 2023655)) (lf 1116978477548142603))) (node (node (node (lf 221195) (lf 1035922479140667416) (lf 221195) (lf 221195)) (node (lf 16577405079) (lf 1117018059967332404) (lf 16577405079) (lf 16577405079)) (node (lf 15034212570) (lf 138000521805862) (lf 15034212570) (lf 15034212570)) (node (lf 3227927) (lf 101166882258980) (lf 3227927) (lf 3227927))) (node (node (lf 47830836387863) (lf 119853881704472) (lf 47830836387863) (lf 47830836387863)) (node (lf 5570650179) (lf 1026926275271098432) (lf 5570650179) (lf 5570650179)) (node (lf 61029942616103) (lf 101165002031112) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227975) (lf 936857586492899398) (lf 3227975) (lf 3227975))) (node (node (lf 6375858207) (lf 1035913683047989276) (lf 6375858207) (lf 6375858207)) (node (lf 128107668971721) (lf 123152416637012) (lf 128107668971721) (lf 128107668971721)) (node (lf 909391) (lf 127557845188616) (lf 909391) (lf 909391)) (lf 3359091)) (node (node (lf 58827831861283) (lf 9150611975841031946284) (lf 58827831861283) (lf 58827831861283)) (node (lf 101553310987325458780586000) (lf 138004682096648) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056379) (lf 891813891221798932) (lf 2056379) (lf 2056379)) (lf 136347495333899))) (node (node (node (lf 112161729912964) (lf 918836583665713176) (lf 112161729912964) (lf 112161729912964)) (node (lf 1414164371814629402) (lf 1008908577555513402) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709890961617) (lf 134702926528574) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490077) (lf 8560226089090658467876) (lf 3490077) (lf 3490077))) (node (node (lf 85232590831888008332066826) (lf 8412490002516081475612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926090784102505085681668) (lf 1008916274136924232) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 1044923081459761160) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244369) (lf 7674737355146901635140) (lf 3244369) (lf 3244369))) (node (node (lf 123158188531868) (lf 864785690750517292) (lf 123158188531868) (lf 123158188531868)) (node (lf 119860459299010) (lf 1035953265466703958) (lf 119860459299010) (lf 119860459299010)) (node (lf 811059) (lf 7674512144379207122956) (lf 811059) (lf 811059)) (lf 3441021)) (node (node (lf 97318390292621) (lf 105558888153140) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 1130493676355878932) (lf 14698569875) (lf 14698569875)) (node (lf 9445858999802391134396) (lf 828752501456273430) (lf 9445858999802391134396) (lf 9445858999802391134396)) (lf 109956800512011)))) (node (node (node (node (lf 106663500726404) (lf 1117012562409111563) (lf 106663500726404) (lf 106663500726404)) (node (lf 1958065) (lf 1026932871938015284) (lf 1958065) (lf 1958065)) (node (lf 1558297154224209946) (lf 1130494776270176282) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3318163) (lf 101166882177050) (lf 3318163) (lf 3318163))) (node (node (lf 10403094675) (lf 109956800512024) (lf 10403094675) (lf 10403094675)) (node (lf 4228341791) (lf 900825485704495168) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 138002669437008) (lf 15504023779) (lf 15504023779)) (node (lf 3522861) (lf 8781695105466144456742) (lf 3522861) (lf 3522861))) (node (node (lf 1279039888305586188) (lf 864776895999770652) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13423403202) (lf 112157300277324) (lf 13423403202) (lf 13423403202)) (node (lf 8121032777) (lf 107764488110088) (lf 8121032777) (lf 8121032777)) (node (lf 3375457) (lf 1044953874765250640) (lf 3375457) (lf 3375457))) (node (node (lf 55528894275619) (lf 864785693569187884) (lf 55528894275619) (lf 55528894275619)) (node (lf 121509793800333) (lf 9150621011627589025888) (lf 121509793800333) (lf 121509793800333)) (node (lf 958517) (lf 1044931879969292300) (lf 958517) (lf 958517)) (lf 774704900767711243))) (node (node (node (lf 13221798021) (lf 1026906483658555416) (lf 13221798021) (lf 13221798021)) (node (lf 12550824099) (lf 136347495612468) (lf 12550824099) (lf 12550824099)) (node (lf 15101304989) (lf 936836691275677728) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 936849888300892192) (lf 3162383) (lf 3162383))) (node (node (lf 46732801187861) (lf 126450682986520) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115557105825) (lf 1035933474257289280) (lf 106115557105825) (lf 106115557105825)) (node (lf 125909316706469) (lf 1130534361910591562) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408193) (lf 130856380661870) (lf 3408193) (lf 3408193))) (node (node (lf 8117414157133615939724) (lf 8486421093999130017820) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12101532526851584983048) (lf 123151745466452) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1630363545429098538) (lf 936857579513495560) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3441003)) (node (node (lf 1324114368157466630) (lf 94565114232876) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 7449731143) (lf 16845766664) (lf 7449731143) (lf 7449731143)) (node (lf 141303956300009) (lf 792723704303091732) (lf 141303956300009) (lf 141303956300009)) (lf 94563637493771))) (node (node (node (lf 42333143965709) (lf 105557411659800) (lf 42333143965709) (lf 42333143965709)) (node (lf 855785096216887446) (lf 7379562422871689527354) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1843297) (lf 1130507971215212582) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 1044931881579905060) (lf 3424537) (lf 3424537))) (node (node (lf 1237138) (lf 123152416636952) (lf 1237138) (lf 1237138)) (node (lf 14161584323) (lf 918844280784126024) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 1044916484389896200) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424585) (lf 1071965575314260038) (lf 3424585) (lf 3424585))) (node (node (lf 53328528777241) (lf 8486484144393913319452) (lf 53328528777241) (lf 53328528777241)) (node (lf 1663051) (lf 1117018059967332436) (lf 1663051) (lf 1663051)) (node (lf 202317522337872) (lf 5534689831825006821388) (lf 202317522337872) (lf 202317522337872)) (lf 3252619)) (node (node (lf 12550774955) (lf 900822184887795764) (lf 12550774955) (lf 12550774955)) (node (lf 14027423944) (lf 138000521592844) (lf 14027423944) (lf 14027423944)) (node (lf 2056413) (lf 1044936278552674324) (lf 2056413) (lf 2056413)) (lf 981886979388424203))) (node (node (node (lf 9961593097067841011718) (lf 1008908577555300376) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 102816351084699) (lf 1008908577555529786) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622460577) (lf 134703463399494) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244321) (lf 936845490657034278) (lf 3244321) (lf 3244321))) (node (node (lf 120407060603027) (lf 864776894657495068) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907840311491) (lf 1117002666804428872) (lf 125907840311491) (lf 125907840311491)) (node (lf 8781695141208057757862) (lf 118758261948424) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424597) (lf 972888583340376132) (lf 3424597) (lf 3424597))) (node (node (lf 2617548835) (lf 981879282806980652) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921869) (lf 1117019159478976598) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007267) (lf 6272586616372495335436) (lf 2007267) (lf 2007267)) (lf 3359103)) (node (node (lf 130303739125901) (lf 1035933474257109044) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308434414017740820) (lf 138001058529300) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7449862207) (lf 8781415873493153955862) (lf 7449862207) (lf 7449862207)) (lf 1008918473160097803))))))
set_option maxRecDepth 524288 in
private def p28616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0c4c68199046609dc13d829f03b61a540268858919b065c12981bb0bae1e640ac8fc917522fb40d08bf3131a2774466826b133d2fce2f085dd17df085c10c821497db175c52e89ed204209ac50082b105361afc36387750d921abc3c582770ae618125d4c58f0b06098c10e8c74919b0a6c46646958d2a1a4c3af876f0c2e190403f844d07e20fcc00848cd84661ab413b47998f3223341548253037617542c785830bae04247cb810d011a2ea45f78bf317da30ea605c7750d5d14962928c07a056409a3b9c7750ee617625f9c043010e051c0b480d91fae19fa5f7c799119a094c0dd8c1504a606ec2c7858317db0ad410d8268919b1e642f085db059a163c2c1825303760874131479984a62ea43cc88990556175c44286bf0d8e1dd436486af0f1609dc2b988cd0c092ea60dd85d50bae2fbc07380e517522fb25f7c1bb0baa175c60580e317e62ea604f810a84a7308c5da8c251f0a30941298ba90b1e160c2eb8bef180e098c13582c1183a039444288eb10e208cc12286ab0d921dac8034bef84a62fbc617c09d01bd3096617821d206a30942c7858304c2307c0e48c330b9209b2612c255184940d610e821b202d18f637c86bb0c791e662eb8798a0670b6c18f502f807603327f8c2031fe1094e612825317691a8e80e86c084a740bc35185d713da2804438829b01c6094c613502f984a2ed481786a304da40c40718c07185e09542e48c1f039230ca818c5d7110a226414d8ff8a05f1a8c2eb8c25176a071460f825104aa309c60380e30f33221414d88988d472ed4612826b015e2ea42eb902f110a1e6443888eb0d461dd43b190078a42409a351c23300862ea435186af048609dc13d81990342071414f81db183e1a5412a875f180e195c803502f81ce30741608c22a05b40b44388a3101762442816d02d017202f44a7502d918202fc42145bb8b7640ae2ec87630eea1dca814c6a70d1f1d4434750278b4e16ea812c78320471dd438850218baa291c2258a3ca03f0d341ef425384a6301a466c5d511ae112c466501d8ece1d92323c64700fd406e38687270f111bf63ba86fca033167c1198244a02f163c2c182689f0b0ad461246ad85563e1435650158b5e112430250138466090a808ccab077632ca807c5d703ca403600c8f9698930b047e48bdf03d23122326c64d0ede18b2805cc210a7630b27a6cf4d176940260c481b09ff3167c1198ff8a00f036404b808f17dd40160ed807f1f7e1a4a801c18309be06fa800c75f0d0d3ffe33f862f8ebe18ba7fec04501b13fee2ea840508ba31827fcc2431efa09da7fbc7810d593fd623f81788c6f1dbc31b4f398af6176479c87569fe718a43024f918b3218a47c84ff1806e01ca7f7c6851fdb1dbc3494feb82e20b327f4c63f0eda18d27f3c5d70aa62a42310c6dd00fe188432446198c323f96321807e9fc701fc18d86431fc31d7c36b46898baa1a227efcfc918753f762ea83bb077e3f6e6428f6319013f667b18cb69fa73f4c03f4fd78ebe195a7eac6570ebe190a7e9c6450cb203627d4c12f1f51194e3b686529f5701fc7d5862a8cd71d1c3354fd184a231d27e7c55513b13f360d38b6e9f97053406c4fc982463eea7e2c21d1f893f1e3b786669f8b17842ee822304253f0e2ea845c8da71db43694613876201240a8807f0c7e190c30986190de61b5c1eb844506313f063338fbf8ede190233dc67b02d53ef67d5867a9f77175c2ea81089f73194c3b6862a9f6f19f47dac76f0c993ece10e8c988d130e3c1ba461f8c3e1a227d8c7830e7b1dd439e4faf8d1201fc30f86468377175c2ea8fac836706cc00a81ba9f5b02940854fab8eda18fa7d4c03500e53e9e2ea83bd07723e9665c8f63197d3e8e3c3874f8ac21896312874e9f4316e4311c7650c461d342b04f9f802e3e7600e81b09f3716b47ccc6030c531dfc31487718ee217627cbc5d70baa042a7becf7d0d593e560af84649f2703cc08c4f918b4e18127c7c7750d453e362ce83e707f93e2e2d88315080d3e262da85a10c1609ac2e746278e4a189c36282ac9f0f059c2324f858c521af27c1c4650b3a0f9c39186ff07f906d60c5803703693e062318f7f8dfa1dd43904f7d8f021a827abc2450d4b17647ab86a48b7b16642de4f7b8ce61bfe3b386fe8cc3189c3304f7980a233927bbc6fb0e1f1e04387475b8af61c4c3b3875a8e0f1e043834f758ce63dce3b386a48953006400d84a89e87162c2bf8f429ee30a4c2fb4f6f8c02157c3bf87810e913db62ce83e707f53dae009801b06153da60c6818b1ebd3d9e14182231ebd3d9617183709ec70b8c1bc4f61818e00640db42878bae0a341434f5f8bae0a1a7aec2910bed19663a3865889d7138c27585969eb7166c25c8f598bb21cbc7abc7670eed063e0c6818f0b2d3d562d985d09ea702740644f51887a0eb22e9c40b0ba53d3e2d085d2890711cc1f1447b890611ec2fb4f4d9796105c5e94f4b85b60c827a4c47308b13d1e2ec82ab0ee61dd435f4f4588820a542fb4f4385263d0622085f69e7f0d8c79ec41b1e7717643878f398f021dc279bc3630a813cd62cc85bb09661d8c396c7750e593cce0f68f318bb21a743a887789e5f10f42fb444d889a108c1dd86009e5b0d8c2104f2b8f021dfa794c5990b5616f2793c0ad020d3c962228f2387d6106a2dcc5990b71) (ReplayFast.packedGroup 6 0x88c633853b0392324c1a68b0500a2235a1b6cfd118ae32642f085d50b16160c2ee85d70626137c2828b91150e0db40e9853b03aa32144e3868904250dae14b854f1521026e04d836a8bfb17547ed436b8bfa003c07c85f91fa23ecc64080570086315c1b5807f02a2199e7e18c8c86d719043b786e506d60db61118c6686d717547b18c85030a015c29d836d06d60b4c0e483cd18fa324c1a48b048c930b3c2ad45fd801e06142ea858b0b060c4c07c85f91fa23ecc2828bdf18ad17e600780f90baa1174139cc792012326207cc22b0baa03e426e80570086003c03f86410ede199c0e98185131a03ec046809704e5137600782d9844a319a139c0df1829003e10d800e81f3117407c41dd88922daa0ecc03d019103e60a78151195d026e1d88fc305b1003e10e81850baa003c07c821f2022026c2fc40f9801e175407c845d195d03e60078bab030a015c02185d50bae054410f8cb300fe19043b786e5013632a47b18cab043209cc634409b9966317c2ea858b0b060c4c5f3400f8baa003c22e85d5043e3e9c66583bf0776401c81a400f9f86087c61c814f00ae010c10f807f030a17542eb809b06263d8c0078c3b04e21924544400f829e015c021807f0c821dbc37286930cce06140ee8fa504e2060c007836701f207641bd8063021a079c03c8be8813706142ea858b0b06141481a8bdf0c821dbc333814f030a015c2ea85d719962ebc0ee827101f62a1c2fe809b0132137479c4c638daa31863b786e485b317541d983af05b130ee2ff821918dd30e663085ff18c52f9e2828bdf89be154c5c84bad843231a2548c22b1965233603f8fd501b51b5e2ea83788d0f175461d8f49191118662ea86131e92086461c4613843231b21b2c21918e1061e2ea837905ba11641ba8271043e32243448f4907b217842ef80f1027e175c63e8bdf18760cbc0c342d786720f5a167c1c91f7906167e1818483bb31c41108c63038a23320c2c613059e061416b836503ba32ba1b2c61900ae053c1b24619810202245f34365991a17547b18ccb196e0efc021807f0c861d7c343821b199632dc021900318c10b5e16782d718dd061630982cf199632f40c28c8d043a32bc10c8c6f0a7609c410d80891986332c1b285550b16160c2eb8a91009e13f41a68a7086cb3184665858b0b06175c65b850509be2a420c2c2cf197a061465782cf03bb087464641858c260b3c66583bb00ae010c0a7807f0c821dbc34981dd0442061463741dd8c260b3c66583bb00ae053c021807f0c821dbc3498c6106ca31bc29d8271030607721b2c2cf05af086464642cf8c260b3c16b836504360b3a16bc21b20810b3e65f8613196a0b3c0408089175a087482142cf8c2632fc65a8cb30baa0de416e82cf1ec63e9c0a88057008601fc321875f0dae0b5c10e8c810c32137c62b42d78c2632cc021903118be0b5c6534cb58baa0de416e82cf1ec63e9c0a88057008632d403f8081011217fc7e04cb58bfe190c3af86d71f4e010c65c8cb5065e112c18c4cb39f6632ca821d03d0d123222820c5ff193140fe0118068997f184c20b8cbf206e32aa65fc4170bfe32fa309c613043e323281cc3af00860b5481c503b808640e6199831a8c27184c10f841702a2015c2ea90391ec60dd4344838b06f20b3c81e855b09a6320430cc043077a186481d503d81022f7a81dc0430dae0c6c1978c7ca073087c6424613843e105c2ea8c851ec60dd41bc837b059e32243098c80a06f0874642461380ae022419986129fb311fc1f14be797ce1a246614fc197d21a246624bad995e32b45f184171fb119262ff8fc08bf7192403f418584e214ec20b841903ba2eb42fd8184a06b32e42ff8cb69f4b17547d250318baa32a46578f63082e32aa813c0e301b5408602180e501b5402e8058c3486db14ec1b6500d8c5e1bda1b2cfd118f1061e0888914830b061c0c28f38801f09c4006800f01f60d940ee50098bfe3232803cf63197918fe31f807e9fb31a246554fbd9926139c64045f99ec632a216ccfd919790b5e26f8fbc84e714ec544836d04e617e416b82d91e711d663ba87590af53fa61a583e29f930b6c1854c538076031a466cc71119a314a7e0c53b19793efe02180290676014a7dec32f06353e9e1e08fa69f0b01fc7de816e98933f5c3344c45843a0982619c01100fe3efc30a46978e3a1a5a466c18b1199309605d80b913c51b3e3af86ce8dbb1aec36e4c1d813a0332607cfe900fd2fde01b81fb031606c25f6c64100fd2ea6138807f1f8203d2326c0250086021c08780530c9a03024c6cc6704e231e2351c6a3056123362eb81f503c91e6615a82688eff00ec80447658086020403280530ec318bc31c469587d6111420e468f80b207620ccc25303321a543cc41cd839a1a3c3b44695837617842c785830bba3f247e286948e23166481346af9f2e027c0a141998d5e06646268253037606643578c0f0f3217542eb810902422fdc0718253201e31144388859189240c2357c2530d5e40340d846af8baa175c009810a8d2b09a4110821b042506660cc8798853f0a6c1554199839623342cc90270eca1d9c360819704a606ec0ac8ba91f922fcc807819903420ac45008c490582319a0ccc253032e3f245f985d50bae072c4668599204e1d843c0877f0ec61dd438886af0b4e009c02189831392)) (q (ReplayFast.packedGroup 6 0x424056842c89eb00d406642b7856e05e2278c5ff0ac5115620a845484af13c427a8596849f093c12b82e785ce0b942cb4ba980b22ea25f4c47f07b50b16170830a857f0b1415f85f68423081c1084be786920c825f1c4c50a692eae01d8bab0ba50aee15d85f697bf008c19c838300a62f5e3b080668cf7194c33d4bd585a20c625e9c03f06152f4606f8bcd80360c7a5e5c2e106192f263278638978f00640664bc58706019a5e1c01d036d2ed62628bb484171c5c20d4209841608242fb4bbf8c7e19ea5ddcf6903612ee6168831a84230e7403b420d842217cc1064bb585b60d241864bb39eb20da25d7c3010a8e3d0c2644bad8e1a15ea5d5c019019d2a263298a8896d71a5c0ed4a918bb21e0636382ac85c30b8416f85968efb00dc10583a100ed1dee31486008ef31ddc3bac72508c51dbe37887768edb17dc261820b03651d9e0728a8884cf00d460e425f84be1624133418780aa061a026c3b700990b5e04482d68c9b0244326476580aa1d923afc03b1ec11d462eb8f6681b3051c06c4747828e40823a0c3b120751ce602a903e8ba700ec0d844b78b42174a029c04300a512d62cd84b486d3166c25b40f580ae03d2034c05500d1076e02c81da81ef015c07b40fb80ae03ea18dc0490635019602a8064863b016c1b4431980920c620dfc0490639011e02381be81bb011406e40db808a036a1b3c05b06cd019e02a80668e5f0f3c1c242478b3e091a122c59f048909262cf82488803167420043ff8b3a0ffa1fec59d07f9090e2cf824287f716741fd44b98b3612e2258c59b096112ce2cd84b28e4f1d9c39c470b8ece1c2a36fc7670dbd1a363b3868c8cbf1d9c32f46e38ece1cba34dc7750d3519c63ba86708c2f1d7c30b464f8ebe193a31fc76d0c7d18463b686108d931db437146c78d921b1a35bc6c90d6d1aae36486aa8d3f1b2434f46918d921a4233cc6c90cf1198e36486628e4b1c9c39247178e4e1c5a386c7270e191c0e39387028de31c9c37846e18e4e1b8233bc7270ced1cee3a887408ddf1d4437747318ea21cc230ec7810c391cde3c0873a8df31e0439b46bb8d761be2368c6bb0da11c6e3a3871a8d031d1c34046158ede1852366c76f0d9917663be85d88eef1dec2ec475d8ef217623abc7770bb115ee3ae857a8c3b1d5c2bd40118c3a004230dc61b0021185e30b80108c2b185400846118c220042544c097008a3f2a324c1450c91271e2cf9012931b16847aa44cb8b46132a141c5d70505172e2d085ca885f175421744318baa10c2219c5d5086510b62ea842c8993168c26444d18b461342266c5a30999133e2d184ce8b9b16842e645d18b4217422e7c5a10b9d0a262eb8288850b175c14242818bae0a0221ac5d5086921f6171831e8e3b003c5eb46eb801e2f4a372c00f17a11ae60078bcc8d3b003c5e54693801e2f22344c00f178d1a1e0078bb88ccf003c5d94665801e2f5232bc5470bed192602b8091021e03d22fac6a702771d4434e4139827617d409c46458a96083a321c47f02f51906097803501a1186623881748c2711c422d45fd8e3a1ae22fcc6bb0dd5137610e80f888331db433240f981f20b6206cc08f01c2036207cc21b01f106160078bc281f3061407c436d831206da1b5c4191e7101fe322807e81f303e416cc00f177d09ce0078bb484a7003c5e2419987d63cfa07cc21901f1061e607806881f3013c10f80f92016094a07cc00f0baa175c5e28bcb17ae09c429d8a891f863d32027cbbb001f003c2ea85d7059e061a007c00f033203e40278223045609ca0c3c18701f30874027c0f918f203e402785d50bae061c167c10b0377006c1bc404f809e06ec11080f9001e0664139cc8518ce14ec64c41bb81f206140c3404f845203e462b80f9009e06ec2ea85d70216006c07c8c81059e0c9a0ddc00f0c92307a027c22904e6013c07c82d9044a06ec642404f801e175422e804e85b3021c7ef903c83770b541db805b0baa175c085809f011a06ec021807f0c82190c3b7875f0c2a195c63382d918222fe47fd902685b317542eb810b013e02340218183002200945fd427381f2061e0078c2281f3003c0cc85d50bae087c07c8c271966042c00d81870a760de46554187975a03e610d85d508ba160c10f858f01f206ec13441858376405a07cc00f186a17fc618409b8da618aa027c15302ae306c0dd8c30809b010c02d86212071003e2ea8185001e0224026809b207a3224344903704563ecc7e8836d18ae32041118c670a76013c0e480f91609026e10e804d801e0224043809b04e6086c16c8185001e0204044809b030e01345f18cb318be1a24655853b06d60b6404d8cb3030a003c0408089030e2f8c3448cab0a76175402781c9160a0d34658436b98be32cc2ea858b0b06141465484df17210d963aa86c90d8e0ac2026c04d05b3003c044809b010e0b64139c68704e50b665d6800f010e022430c809b18760d920c3c5d50b16160c2eb8c89195a33143098271151214ec2ac8cbb150e3d8c10d850481f30d34649409b843e0b6463c804d84e2003c0c285d50bae013443e400f801e03e42fc836b01f2003c2fc800f18f2137407c809b0bfa0ee4333409b81f2026c00783b7077a32140c38c8c89bb03e400784dd0bf33f7464c40f98136003c0c285d5191217e407c8c991fa2315c1b68c810bfa) (ReplayFast.packedGroup 6 0x148c2908b08a2db42e42b0516b894e007a3b3c2d306fa0d9a190c4e7064119ee0a680e50cf61d9a8b4c42908b123de8b488ed034e23da8b4c1a10346243207dcc4901f5459e01c8072a2cb05d47ae8172a2c7048c03a516187ca0fea8afc3e907f5416682c8468a2bb10a4083515b87c6455e23b9156a2b306c4267515788fa17da8aac7250d89454e2c3859504d145461c583dea29f055420280daa29b04cc2fb514b822a020c033464f8c9e19a25e4c02b01062f228a4d05f0abd0b0e24f84c885770b0c15d51478aaa13828a2c28f020d450e3558248a283105c6d7513fa0be1c4289ec1a9049244ee84c84b8a273040489bc239050544d62db8504a267127c26545039f1e092227fc5030b0a13fa709c1471c2544c670180e51c7544be1978ecc979304545e4512d8b4e1802895c54b00e20eb2894c2d506cd449e3b191259f1e090a891c1a7138d2f260338bc90185448688d8d20a1ff0a3c87f511f8052014c17c86cd0c5944761f38f8aa2370ccc19c8ec8a16b16d413590b4a23315242fb5117817a100288ac6bf056130461688c10a227071468c5111a06a443e84c8242a21b0384670510ba21603940738da8a21736dc6f8c0e31be144260bc829302e940de81b871ea20f1dd430251058aaa18023bac7750f11440e15591018d8e1e2a820c295208143fe21d8101027943f614582caa1f710ec2fb50f9817a43bc87bd083203143d60e28e56a1e7152426850f1893e1402877c0bd1f1943b631886d906660c640028052a1d708e4874c28d0505439e1c990e585ba0dc27a0c28f1e81438e20b80faa1c3053404b80dca1bf0bac2cb50dd88523d9286dc03d061d43660a980dca1af1bfc36050d58eba1cec29e50d38e761c52821c28b2085434686890d3107e02f44a550d3817202fc45e50d190da243405d8a2c9ebb18347ae50cf892212c2843c5710ae6421a866c43f0911431e22390c70aea15c4865c53d21933ec430050c7888e412c3b750c58e96159a857c49f215d1dbe223841a8e5f1dbc39750c38aa2125429e50c1852a152c0388212a17f0bf4182801ea17b065c84ac59f212942ee6838e87065e3a2285cc6e30e9942ce2cf90b2a16f16cc85ac60b0b9942ce3ab8f7304851c1e37d8707081142c605d8f8ca15f14a426450ad834612e2855c3cd0abd42a682c8464a14f3cac301457b8af61c0c1fd50a5819a0502851c7030af542861b18f24a13f11041d4509d9b6e36bc0888d6ca1373e3c80c4cb7815e32da84cc7310d4d425e0578140a01340242ec50958d4a271a849c7631f1e271a848c5991909423e24884b2996f16643bb87570e0632da846c5190965422e1b1841aa1130fa41fe508787fa421612290838d561c12840c3eb1e5941fe3ae907d8c4a157a83dc73b0d6541e63a7875ca0ef1d7439884b0a0eb32ac29f50738eba18942b1507184663d5a837c44708391ce601180530ec21ce2836c6250eb932f665e8756a0d73f7c1fd45bb8b3216ea7dccfb91ff93e6e2ac8f9a832306440c98596a0d3408c3908464a0cf01dc14a807497cf0b6c5f3506580b60ee431f50638b5a180a752cea504323ad2830c3e908390da62488368979700fc5e5505f8c4a1da2607cc0f06314096812841ca0bb008c1bf8066a0b7105c1b340f5829a025c07a50598e4a1dda82bc0ab0215233602288cc8d1f00fc00f4181830207a43475055894a414e2db859680f7133c2a3854900f541461df84d50635413e29f904d852e074c140504b8e2e1e2438a873b0aa614f4824c56f0c01411e1038076a08b3dcc3605043854608e41405041888201c40a1503f8a42146452b503d8aaa40ee2888560a0730df423150379e56180263cc29718f140d624784b28df31be4395501d87ce4072818c449204f405423290218e4a1e2280ed01507fa1bfc3c240d18c1617da065c0d10026032a80bc5530c05404e2da85ca90531cec7d2480d80b601644148fa50e762034808c59d0eb9402e1718320a01319e408e43118b3e1d72184c309002e0c42803c75d0c4a159a801c7450d3e07b27fdc03907260b741854fdf8e061dda7eec6ef07113f6e22384649fab1bf439684b10aea0fea211c44b08453f461f386fd07f509e614d82789f9704040a04fc18ee21cdc2a04f519ea23e927dec75d0e76150a7d3c5910996132401f82df06151ac63588f7320313e962a985409ecf05c41644f61852e0a0a793c43b1e4d3d5633b87769ea31cdc3764f4d8dfa11247a1c72108c53c9e080842e9997128c00f4cc58aba1802661c447083d32fe02b805b18da0fa43898cbd8dfe0ff265dc5a70b7932de80e83fd0ae216f265ac16708d132ce25184a1003d32c602a805903dd32be14685f6995b02fc08e4cab8e761d72654c77104663fdc13d4ca7846609ea64cc05b00aa3202649c05b00b231ba646c59b0eb9322680e873e990b40ac2de4c81879e0e1a63ec05700aa058c08d4c7198e21c4a63cc159059131c680e85bc98df12442a14c6d87d21082634c6ef0ce9319e00981b098bf10e42194c5785b60d1c18f4c3b807201d261cc37506f20b747a84c31807606da613c6370da9308e01580450106308c06c86530c69308e08a80649837168c0db4c15887e050a608c029065e0c6c607c09b00a52fee052810497f3152c1d54427884e3c9a034c085005e0e0c0344109820a))) (q (q (ReplayFast.packedGroup 6 0x4a66141828101fa088493f4c7186be4a643058b6518e22e5294cc35f0c1e0776161859f0ee23cac387912523aa2e440ee9104a24b2d3c8928b60a52f167c1af820b84162e1a397c72f12814a5622489589f2b11247ca529393a22e6479ac1a90a2a169c79a420b84162dca948c15f21514496223910484170fac3bb844b041532162d58c849e6b1c4479a87630aee4492947c15f02314a362cf8f54a42b111c90a528b87d62dfa5bac44b088e2dd2944c05101dd4a1e1108280a50b0a5c14251278ae6449a941c239054e0a027b0c0f11ec13ec62ac90c31f62418a940c5a10bae08e42da8596a4ff037c134527d8b3e1dca93dcf25168d49e611c8288a4ef0fac5a35275a1863ec493252738b3a1dca8f2cf59219d27262ce89c923ca2742938c59d165e4794594526f8b3a2e348f28b9892c316744b491e512c149b605e83fca4d716748958b94a4d3169c2dd4c718b3a31c48f8526785ea41aa7a0c5d71e8149962ac85ad0c01498e1f4906a96df112c5b7526181e20a1292fc5ff1e8d31be0e98c6ea44f02fc9138368a45b1d5c7b9922ca4bb08e482182a30b6a09ac1108260a4b71124300525988922d1292bc6c70d3e1aac158925703e5332e26884cb060e332a92bc1150491474e392870d0e0616bc1f3844923a54956147843924a704048c3842f0b2a088c14152518b261d42927c5b704c9493620785caa0d7167483552418b3a49043bb524b94a2405451f4837817a20da924c59d0eae1bfc923cf8d170149167c689bea48747cc12352418e0643ba842d08521dd48fe8268602a47b058c0ae886aa477156452652398b4e32128a3c2f50b3a1ddc3ab91470de21b8c1c481e922dd461e21d828f230d437e17490dea46f450c2ec52358eba1cec861523385160342916c1a904914296916919b233a0a3c08090a4a4630a2c11c82a3050548be1f283fca45b006c1b9522b80c61ddc3788388a44f1ccc39a86ab0e06489c12345bda10e16f2914c0bf0d4b1ddc35282450e06489e2bc83fea44b0fdc081842ea4473e345bc4c858b3e32127c1c4491f0541562eb823920a9488622490a8a43f0b8c1b947818f021e2a90ec4911eb212ca86ac49121a9486e05f8cbe995f175c657521982c6057446d52178b5e112c7f951a7a34e2492421c163108548562248b68a4270a4406852118b32166c52b5155a2aa0ac2907d0231e8548360788ca6a417006c00b80cc991332247d2520987a6148c2af52078b4218242fb520584da312a901c0af01e20502900c2eb06f147fe2cf9070a3331c0c39950d3a33215ac2b6854321a610828ccc7711f7a1c3c8cc51fd9e7631b28fdc2eb05ba13220c9c1930316132a8f0ca2923c228c2638c5a718e247528fcc301215d47de05281068b7b16f48fac7631f1e1bf48cf51f38af20ff2841d08307f9449e8938710a3e347945ca51ef8a4e127c8ee51ed88962dca8f5c48f0a1241da8f4d1a307f90b0e29382c2a3cf0f4c82c51e59e7647528f1c74b0abd44162d69104a3c340d451551df892242328eec5b309f52b662aa8ad8a3b715545b051d99ee6092259ec44708922cf28ebcf25168947561f4876ea3a70fec203832b08c547461f48c6d1eee0fea8e7c0bf017a20d28e5d1cb1741473682282b0a397111c5ca471f8e1e1c7a8e4c017036d471e2be85f681a316840684f7d994e3df44e351c5862a13822a2c4950ab21512813c4490536058c81351c3817e3e328e0c2f31ed946fe28284fd0a560c7a8dec3d9081612128ddcf2b235946e686b8f8ca36f3e942a991b58e761e1c30151b3860e06bc2674dd39ba637842ff8ddca36302fc1f38958a35f16642ce8a32a35b155483151ab8a323d6a8d4c515180d42462d39090a34f057c44a51a58802468e8418248a343166c8a3483182ce20c2067c09f019d467e1fe914b8af209128a3c4911f7940262ce80bf201144ae2d38c84a22316ac64250ed8a1244425d4c14f175119ee043867aa1c716b48a350c7811243b2026c089009937c60738df0a06b154c8634c3582a2438a5e2c0851789108e1f5842297bf02145ef464d81ce19323b2c0230ec91d9e1d78766985b00ac8a54c29888244aa610c0a501bd307e284903481b3011406c44b78c1212da412c0570baa016c6168f63185201646108221183e089461a858b0b0620920ffc39503fe467603b919b802e0dca8ccc5750841461e080842f0b2a3d7a64cc05700b2329a412c4df0a0a20323e1c7c323011fe608e80bf101d1f0e3fc91870b3e016c02a87c3104a1d74377838905ea203a3e1c7f90b3e46543e14c69993231a463e50cd80b6205c792881c904b15244124cab82e243323fcc05b00b23e942cf8caa8fef102c3fc82f50fed465e2cf919580aa01648c751938eba1bbc1c351878b3e016c02c91870a8e20048c8ccab1f49463e79881eea30f461c2cf8825231b32ac8c4c05b00b23e928c3d18d2312152c8c38800a31b016402a81a903e21a7c8c5c59f0bb146263e191879926124439f86e32119461611c8260a11b069c84651818faa154c8c087b900b6015402c81ef0d32460e39b8fa4a30315243e887d5192614648bfc73d22fb1d2c2b0517b8a16068c81a51798e5a1a2a8bbc019002606da644cc890b7945d62c98500a2e7165413251718306011a8b7c2f506d106662258198961715542a98b0a9613) (ReplayFast.packedGroup 6 0x154c3b88f2b225949ee8888a36a4eb293c50e82858eee1dc438b8f2b0e6e0a12938c0bd211140e60c9923920722cac5c48b950b3e49be3ae862524d70f3c2a98562a4b3277411c8283052e18148f8c573128140e692c859f0eee1dc439b8f2b0e2e0a3c81c91f124c341bc0789251847249428f8c285166140e693187770e4a2e8459d91f1088e40e292cc59f0eee1c5c5ac8b65162e0d8c93d52578ab22c9a92ac1970999494e24f84cca4a30a3c3a84f9b86fe158a2accf9b0ab2125482751eda3da10728ebc16705613d0e1f482ef079649448af83630dfa475c7a1525185de0f2c1fd838520c31bbc3804f3b9e764182924d06f01e21d42923ca1714524786518836323c1491603b8140a4870f94835522d87d23cb2915c015003a0c2a829c5a3093e414a837c3e920dd452625184a1229148a614792510a8e132426582ff1ed24522907c4410a8e005c03683072149047e8b4811e8327064c22d9254a2b30f9c8354c71a29200641fc8c70936b08fc14041938a8e483c8ac8301060e0bfc918904301fa08844da85b7229214cc0c9520f8c1e25aa8acc54722b2483a911c0df04bd483e4b5860f0882151c852806d2086078c8a45159803a005c2509158a3f30f3c1e98a04a3af111c52351ab86c646aa8eac695088a483a8d8c4950aa214fa8d5c4630e3e107a8d4c445147d464e22484471469106e1b1841aa29708fc1415149851e08fc00f80fd0ea108fe11f8241003d44de25181949eaf167c7ab512782f204f2852c37907553ede0618fb702d5425e3b8870f1e593ec616e837299130d8c3b74c718b46175c11f84a30b2d301e2248b738b5e2d3e2a98600968b452c20e4b2f892a15648279062963f074c93045d18a4e174258ac44915712ba607882829393440c30149b5854608e493f49418342090a142c55306c63cdc0ee853d03a60a5c2ba828501e23cb2311d2510991169e311871088cf0c7c280411fa536047c2d38941051e167c1af876f1ec60d7c2da8467169a2cf493a4941823e169c147859f06be1dbc5a88553136a127c4e48ae90a522b5c4a0801d002e0b740d884cc95af151c8fc49c987a6147c8a48710936b2d342868c0692d7168c2a38f408b4f0d7c1ba85a71ec616d44b58b5508cf127c293846692d70d7c7d88961852e10aa2d3cb59051e168c2eb8547088217dc30785a72086074c644494f8a0e15823b7c7710e1e1d7439d844719861dbc07885750ae2150c7f988f983a64a1220dc3eb0896412c20d4467a3de08a4280442b8b6a08e414792988417151c16141dd8aa614f42b78602823f082c08f846703ba167c47c80bf0eae1bfc92241dd823e082c233859f03ba10ac0d487570dfe3dcc92e894f017e490a4a7c9730e5f1454934442b8b3e25ac05f87570dfe488a0eec11f0416119c397894f035225842cf87570dfe10ac49480bf03b910ae0d4859f0eba04ec0f681d30856167c11c929d051110ae2cf875724721b8c21592492502123484649618b3e0d7c4b0899f817e48da4a7c96b15ae02fc0b18f8316f11cbe2cf89d112d22e6405f922c88cf167c4da894f16ba06a4233925d23522d92233c59f0bb2495c55a42478b3e1d5c3ae8f730276091c23381f089e307b409d86c30555119e02e90968723449c2dd420b823e082c1c884f112820ba4793811f06be119c93782f524e113c6220828f24a613c2292c5950ea113c61af811f04160e442cf87710e1e475493584f124ba2b2a278c59f0ee21c3c8ea896f02ce235a233c11f06be27241af926f035246aa1c8c59f136a2d740d4846708760e44852446786be475c5a74391888226d41478101230e10bc5a281d30b2a0a0c14b90150f061a6c0f6420b823e2e649498ba10416250417482eb2501082e4e881a90b3e0d7c1058441051e04041c8842f16e62e742ca85af0aaa307c141872b052e429a1c8c5b3088204048c3836f085e08841128591237d047e4cf811f05da167c1af839108ce2c541af859f24521cba233c9d112d248ac5974391933e047c176854707220c0458f84670b3e1d5c37f82ed20d646c420044678b3e175c4a78af107a61ddc3b987250e9614945b2929f0b3e058c54884f108cd2c7e2cf8b57245225a24cfc11f05ba250492a82dd06f125be2cf89598ee644524a0c377087642920eecf8d1581047e638859f06be4a5c0ee8b152472167c1af87770de2047c4a0925d248d25063bb872512820f3c4ac844908c5047e2cf87730e961ddc37886770eae1bfc90f835f12de02fc7c6811f133d26fe14b9136933f267c8c98aa6823f058c08f89bf00c62c7a923c9dd1676464e1e78063070d25be4b98941079e158c2a7855523de25ba58ac9b5162a253c1e780632325077663881dd252e10e42a3923924b2167c2eb87570dfe4a5414580d112e602fc9235295a52e31c40ee8439247249642cf87730e961ddc33b87711e561d5c37f854724920b0c94a8f8d12b22b040b1811f00ba0eb45be83c3254315542b15295817e25bc94a9104a49325cc05f9248a4b3151c2cf8b6505861dc45b08f2b24b2441294fd23315694a5e638859f16ae25a405f87570dfe0ff41f38b7283bb0dd42a3929706be48e42cf929f03ba47c294fc1dd16c94a7614b8f46a3af1dc438791d698e331c494dc43b24aa4292638d23906ea4a5c14785a30bae151c2208c710bed)) (q (ReplayFast.packedGroup 6 0x2aea1b4c4910f061e1c396869b0e7a18941b481f30a7a4a6c2b14c1f8dc6307a46bd25d11ad4a7e078813ca093412429f5261835207b21b5c7710e1e1dcc3c185af202a1a541b5829701e208c4141514786c6451a928c3cf20b12c7e223859d0ee62c7c3c19048a3e702f43ab8f570dfe47ca58fc4470ee61dc43c1870f0e6e181c837853f052e2c7a81bc5190ac12de61af859b0bb21a7c0f9805d03da1d7439883690a760bb4930907291af235c892925101e24a7c08f921525422de451c85530b3e40da950c5af0d2a1c5c3c487770c02167c2a98a54a53f047c90a8b8d16d2290c2a985af0b3e1dea81bc629206d4a6e02e82ed06be498281bc9610c0d2dce2d78553162b40dc23248d78b3649440789125162a1dc438787730d7e4a6c46b841d0ae225847f948d78ee61e0c35f91d7118a2dcc46b529ba3ae4a5258acb150b361dcc3b887830e1e4a7c94d841d158215c45a7529f95722dcc565529b8d2a1c5c3c489612029091e0d48246a52f166c3b95295888e11244624b15888e2c528dac553236a49fe248853ea4f7124493ac5530a7d4496892845b1e4d49be0ac8364a21f443c847436586ca159a8bcd17903a149ae2b3926596520aaa85cd0b90acd49861e183a4a2bf02f44474bc7802a2f1a1c2c363070931be1b182f522be474438080f10e7631bc7af524785ea456291dc44508c948762cd921c9eb316747ac916ea4530f341c24fdd9fba1c528f0c13d09ea04fa8d2c0bd234940e6264803f03611c1e1f38706823f156408f4cb7879e32d2594c6250d850a160708464823f047c65b8a4f050a478465b9039050a14b408f8a23079e047c518859d20e615545948a58996f047c65b8a41050a478465b811f1452286c2ce926e996f0a148f08cb68c4715843a586230e9132de65b811f051e28ac2ce9274996f0a1465b91e18602483c2a390390a5a49ea8e9c16712b132de08f91d3248d0a161429038992b154c2d34b4d8e1e03c491646238e7a3cac5974285a4ba0a142938507023e188c5278a2b247626fe2ce90788c4708bc2ad86231462281c2a983d3192a401a311c59d24510a1608f8285241e2d345278a2b130229042ce86230ee21dcc2ec80f10e1e1d2c34f8c6d06be26fa5a6c285241e0a3c5a682ff023e47845188a0714520f4c2a98447047e32dc2b151e1850a2d34176811f0b3a498c5238a0b07a64a52142c285023e2874142811f142e0a1408f8a1b23a716743b8870f24c13d360b390a8850b047c14782849e873d347b642859e86293c5158a410b3a0a127a1d1d323c23d0c9328a12a3a728a4505859d0eee474c51a526586c616743b7525f8e261bfc8af525787a62b7a921c449220945263928752a24b04047cec28f0a493e4601c8140960b0f3c803411f823e15660809250823f497c594811e83270bbc835411f960a047c2cf81930ab1274685f84c88ab31dc439b87770e2e1dcc3c1874b051e08e44e880f10ab249ac92b45598ede111c837836324ca2c4a0c9cb0524be047c2ac8192969b483c2a3927a8ab30a3c2a382390ea203c4907859f1f221dc439b85592292132494082ed248515662ac8b4c9f23111c3bb8717229210741f2928098e33e741854b05a4be047c5828b29832616cc24f828f0b46175c11c92811652274407e8c711f2217942e6842b07f20944173850098e3127c94085b31f4e17949264b91844209441404b29893e151c90784c905fe31c2582c59f051e2c144e887730eee03c43a587830e2e44948378b2917220f3c9504b058a8e483c582830124f745242644b05851e08e43a880f10ee61ddc3a587830e2e2c14892525f8326149c2968507023e167c914c7730e96159c2b083d316154826176906a960b41bc5c88b050aaa4822266c3050999421605e9084a3db1dcc5c3c74b1637154c2b0411f851e047c4e8c2390ea1188e2a3828f0c460c1c914411f8326497408080f10b3e047c3bb871713a22e1c58d8b67248223427c8c2c305fa0fe258dc3e91e5a10742258b1a970f2d245878f2d07d62cfa4e8c59f0eee1c5c5ab8b8707d247b208fc193023e27442a98f90a3530bb493149bf8aa611048a489be93a31104080920f01e2167c5c389d115a60fa48a487730bb21ddc3a5869f0e2e108420e835f24be26fe2a385630ac20f0c28383a9099601740cb81f2823f167c5ab811f0aa641b44df504f8ab63ac27c8c101241e45244b58f910202151c07e928109920bfc1fc4f918a4e170c1178ebf8ab63afa4dfc4410a8e26fa65bc74b0e921cf479586010c0e15bc82749bf8ac615841e183a30602148c5754193832640e44df91af196e289452883cf253532de7c8828f207204044df91af087646a4221927b196e42a293dd27f14613e464df91af24f532de0ac8cb7027926fe2cf8f91252e26fa94dc7730e42040421d828f20b2118c0ac8443027e46742185297832640e48d4828f0202110c11c8283052e4a5c94cc3cf0ef14a5e59d85530ee61e0c30352958aa641ca4dfcf910b3e1dcc3c190391742040414791a90886154c4df8606a5270bbc7b65285816a30ca7c8d039032646a4221810108760a3c7c8829705061654118843323363d5c0579244a353040421d929b086140e681c91af235229248888a34a35340e49428a330326289452891af07d229748d48f3ea50b40e48d7912aa4ff) (ReplayFast.packedGroup 6 0x44c70a53138a424c4a98ac1a10346295a82fd05f0acd4c4e28c851117454c46013805281b7025c06d530f831e30c2986c09701ed4c2e149813ea61310a48725307882a4392982c14701ca05a2083c415020d09ce7dd8272868b0d1481953038046014a980c06310b54bfe10c9042a5fb016402b8d7e805b04440168066a5f71524264492792ce21040b38926a5f3182424552f7893e149c26542e385c60c9a881d1032359223e447816702c620ea447c88f02be248297ac3c1076a118a0dcc03f03714bce0e081b0a5e316d42e652ef8b2210cc1758372a5db198c38252eb807e36aa974c38f07c133163908783198a118a973c6090816172a972c1df023d453609a914ca5c7152c11746e98d2e1ba230dc2d30066186a970c0250122043c0438fc781ee3f1c02952df876e0b5418c52dd8122051407b515d814a4572159c2b9056617da96dd10105594b6604783ef08114b5e147828284ef08cc13b4fff87ce101a0b4c08702d23ffc029505fa0be16e296ac0e301c233da969c5930b0a0992968c2330c394b062028002a42314842d351bd887a46f2863c3b1218d44960389124963f10ec58f4cab8c1a32aa8d9c54b23652db621d8b6c9fa715249604fb38b3e484265cc5d519723ecc7b180f8981f166c85443a7808a3f4a1d2c3a70be20e923a3c3390052014a001c0e5218e0ccc32c8747001a000c60751cda39a4062967cf6b23894b3605f90189f2700f41854f759f263dd480c52cb845a085a964c29b13bd3f1e7e3862ca58f0a4c0b88c14a58b0fa41ff52c38b6e1402960c4a3035a132a95fc0a302814af60a1813f2577027c81752b9803e03f48a552b788921de2886c1d503d9442e8858cf3221a335a95ac233256506960d289c69cc717fc7314ea38bd2050a6cecea31b3a07a472e52b3853609da81cc45b08612db607f8b6c8d5f17dc357813e9be700fc2644bc5805e2f120c6c593031a40e2633c01918cd36ae16e801e99cb33946dd8cdd01ca36aa67ac08f01b5339667a8ce501ce37ca67ac0e101c633d2925d24b13094ac629d81daa55f1b5c07c52ad85d20dc28d7c0df04c93bb62cf91ae855b0a6c1564de38876378a763cec71dd617fc7764de387ee03fc1b984329a5f34bc6f152ab8b0e119a953c5b72492165a94ac02500a53df60d08f7ca4ef06844e35267956e0a6c53e526184ca49660548596a49727bc0ea8a5ca49308ec11e801ea48f180430385ad15260a6c56d43cb879611a259ecb3d248d382e038909e9953167c6544d2f9a5e382a923cb3f08962d22697c0e31a5d478e94a88d10896231a87ace7d21ea34528e2c03d019945ae2da916aa37710fc90351b58142028c2cb4f83817a3e0a8b5c23d04c144ee73e81c91a2944962208bf8a127424c3885111a3761a82801c5c91d9931be14d91ac96f30f348034b6d87ee10ba281c5030e952b8e1e983cf15c52cae89d8242963f04042194abb892214f2397c11f0c1a05c414790430546086416542478e5e091a4b0c5ab0b75091e11c82468ab315448e245378e5a478a153c1a32549091e1238b1f051e0a9c9558b2b12c2166c29b8c6f16f114de29b8b20854f166c1478b47054e14dc5a842a796ca2d1c2d7828f02020a0c7af829703a646d2123c2a7048d0da62d7836b0c01091e2cd828f048e2e0429b92ab1729091e08f843f051e1564955836912c2154c55d85af048d2aee55d89c086d3047c21f828f13962db42d78553149206a41b48603052e0a040e9900324fd2aee953906b095e2aea2acc11f087e2d1c4db85af25562d4422581a30ab140968808602a037318437a4f598b6618242058b9b8a56172a123c44b085618040788783048e3d7a215c5af08960fac8128600854f0a9c2154b7996ca499c59d4b2b96da491c5954b1f851e047c21f85d70a9a481a574cb5116da490446c496187d249da29bc44b0a6d047e848811e91af1664888476fa09a0aaa252c4a522d515662a983690c0114de1f58777242e1c5c14b8ae908390dae80d8408848f074c39e927e823f08e412388d7023e2e6c5af859d174a0a3c3b987830ab22e3c3b78b1f0a6e0dac5bd4559851e04041418297202a2dea123c23911ae091c4e98a5103522e842ac859b051e4aac5c489610bb21dc4220869f0e1e2de2644c1012461091e46b859b051e449412389dd139612443b7836b1381091e11c88d70b3615643b8870f0bb21aac3b98783224a0a3c1238a5d172a111c83780f124b1091e2cd88d70ab21dc43879125051e322412392491655091e14788d70ab244942cd87710ee61e0c38785d90d3e091c078906f149249840e98281052e40545b6424791ae44941234c898b3632247ac81a91491091e2cd828f1ebe074c3b9878305060a5c80a844116da111c7f98573048e492a5bcd2ad01e22de463652ad9ebe074c93052ab851e04043a852a98d361afa8a3c5531663146455d455991ae2d942488b590b360a3c2ac8b510ede0dac5a3463d8c7a0f5a55dc59b20f125865d08b8913a6451c59848d7a4ba235c08f8abb159e292c2cf89611e8d429e8538748a14701440e8471ba1460ffa229c07f0e36114a943c239250e4612953c59b16f24352952c51922da423a55dd25d15754a8e2d783eb089640943024abb91ae4494215829715754a8607084089577166c55d929b8b363d1a55dcac5242e)))) (q (q (q (ReplayFast.packedGroup 6 0x4b860a3816aa583039c97052a1817202f448f4b2b84662caa932c301263545ee01e920b061945b6173831ea2a3006400e922b19960c328a2ca0f21ef281417a8a069083210487b80bb017e21ba87bc8bf017228ba82dc3b920b5438609f8035027942a601d80370281426601a8074a0d30b9c1914b15888e2c52828c44720d2107225ac1a7096a0922310d051077e188274fc5190aaa45b48bd4e79879e157a175c2eb06ed394e2ce8757197a42a438592a09a1b167c7a34d039a063a7c73c81c51ab9340e6818d0d0396394a83eca4312fe45ec522500b85ea12c2266c49f0a5213327f6c15d017247327d7c15d15213d9e14a813c896b426425a4f3b879a41f2751d2650ac1382e110932a9afb45141404b29965215826bdc0bb197935e66bc8947017228a26bcc0bb017a24226bbce051bb6038c6924d758472415a6b9c5870b2a098a6b8c60d05263d9a6b7d09d067235026b6cc2104c535ae2a583de9ad30d8c825841e9acf02fc87b84009acb07ac2fa82429ac715242674d6187ce0bd41fd4d5f8a96047a666c59d1e75318e2a58e0a97b7164c2c2826097b30ecc0ab863e96d7032c885468585260b2a27cc5e71d4513ce01c8daa871b021c960434d88e245a218ec1890d1d0aee23683e2840b35ac9c182051aee35ac15d83b509e50aee15d93811ad2016466682051aee4ddc6b58d6100863eba15dd37b1ad508166b593851af6081410d8d67057608646b48183069a13e46be8d61045e079c8b886851fda4ac487042bba70a35ec102834d09f235f410c8d6926fa407c1bd8d6105760e341cb8d751ae20eec29d82d3063a35b437342059ac24e146bd8d73201613e46be820526e20f7c9be8b6b06f60efc66682191ad20aec1c683971aea35c429d832f063a318c18d4b6b85aa0b446ba8bd91ae108169c193851af6402c6b98ccd16d635d45ec8d71065e35cc9c28d7b20162dac6ba8bd91ae20b4427c8d7d077e3584666804306363f8410e82051ade358c10c808726fd2f661a99150840b4e148058d7b199a2f6c5ec81c5045e3594102820108f64dca5b5cd73201613e46be83bf1ac2333416a8b6b010e358c6af831b0daa3fb4117821903ce35a40c192b09abf0ca41f1847f1af12dae02d84f91afa35cc1df8ccd00860874117821903ce357c6b486470a76060c5b5537b843a357a805cd731aee0ec466693770086086c6b382191ad2087c10e8d7d1abe4dea6b6d00122e10aee5ed8bd9057635b26b0c21b1ace134c9c28d7b043e35f426f8d7317ce35c46b0853120164e1c6bb901f26fa151c1d55387999a0ce45854d619ac24e1666681c92707086c6b35381843235aa5dcc3b106562ee29bfcd6902924d9a190c2db06414df61ef843d07c541960a59064a6f7137c02c8faf9f5e45c2279c21f1af902ae05580ad09e535866b08d7a89f3087c6b544f389e613e42cb537984420a226b0c34f1af1357e6b781531abe053c6b0461f8c3e45c29bbc08919994dd61958bd4a6e70f8c9b8c3571af14dbe1a58324a6db0d2c43e536b86ae3f629b4c3af05a60c7292cc0a724b14d9e02c8fe4a6cb11b422d468f85c21a3a6b0cc211ac14d8e2148f62a1c321f46ba4c498d6209da07ad0e1189203d2190c3490641427684e8d3906663c0a84ec32b065e35326c0cd81213925ee55b892b017e280a020c3ad0082110406548eda6c625ec47880bd11d925ee05c80bb12f54d8e426882f017e211a9b0c441074544c68988d1ea0a30b44828436d8b460db21d3c08f074d48162088ca08e73020439c513b8b424812187c0390b460b741874e838b4209b45fe4d9f8b4209b45e0431985ba0c32006c00d0631363e6c78e6d1d2607146954d8f9b1e07240e38cfa9b1f393c0e58d06908321044a680bd121d333e6cf8ccf0392363a726d13b1d5d340e0e381c91a0534167418d051c9a33e2682ce830396071c682515582ce455423241b9861a00740dc535f802a00741864c1d807a30729aec29b1e8d4d6e1e78468a6b302fc7ab535782ba1ddc33b8118a6ab3e342ce8fdea1ab166c86a53538a963d129a8c507216939360e481cb1c994d3e1f5841ca69b058c4ac4d0f9a1e333c0f48cf8a2eb16248ba534b822205aa665c547199526d62a384c882070a3408181e11369040e00f81032295409613f8596846f0a6c81282ac816708dc0598244a683168c9a05349811230429a3c21b09f94d169399114a687292c0d18980978700fc5e1830c939b069c0d089cca683080c0d9533f8aee090a99ec5a30b4214d299dc1a312f5026e04d92dea67305c424353378da61b2a187c393061d4cd61cc8c3aa667123c83b474781121d1a998c8730352239a997c951017a244a996c867107602fc45b532b8b6e09a213dc23303aa09ea849c1a721254ca60d1908ea64f099493080dea007400c781532583c20a1a991c54909954c861e68566a17342e425c45598a1e1562741cd1b1d06071472f4ce38086338a11ac2350489338e022804919c54c7e2f885f3027d4c7600e8015051e26d2618c18918610dae2d7836b0c093ede1f385af202a11241b54989811e051c7db49759312069c4ba531987d6422a70ac59d0b3e21926c0d3191c2a360298dc54709a14c6608a8d808bf7052404585faa62f4c5c39d853d03ba15ac31453178f0e1d742b486029b03362c0878d809c2b) (ReplayFast.packedGroup 6 0xa6449a829112562544489828d123a08cc3da87b7092e25cc24d849d0a460a7c35f86c31f1e302c31281a5203215842b380b5076a14e41ea8c33194e053c13a4497852a256c4a8829112560f9c489828d123a08cc2cf861d0d7a0a7a14cc2950532250c489895b092e16c44b88ad72179125e14a895b12a20f9c489828d123a08cc2cf849712da424c79c4497852a256c4a883e712260a3448e82330b3e3ce414a829912862b5c4b8849512e50a6614a895b12a20f9c489828d123a08cc2cf87b50f6e0a4449590ad12e216c42ec875d1e721b1c3558625092e12641588511034a158468685671eae022c1da8299250942b614a895112b6244c2cf87770e064a4c49a90ad217b404c4b650ad851a0a5448e89130be642f4800509d834e1464595509ba2da1412849c295092225ca809c51926fd40162cd91e4a00314a48994fc3893e358a7c5c2ed032e358a106c22104360832794c21d1e5135ce84d86be93a33f4c4e847099ae6089c3844bb5807e2ed2612cd79117202fc43448df984a237c42e4b45823219cc3378f730e1e2d12243c173090d3de67bc932f017602e45194f799186211405f88729e8b0a6c3b88ff31fee15cc9594f2984460832701ce071bee12bc7014ef982c60ab26fac0b9035615e47ab4dbd9b7a4b546fa4e538b3a167c4fa4e498b264e0a6bdc233034e443a6b7c593047a2742569c29b220525a61798d6691bf237c48b80bd1065237e05f80b910f111462288ad312d2057446f4b0187a60f3459147d5828a1f5257ac145258129762d7925a8a37146c849402d810600b2488c5911221091e255824694b30edc8944a5586fa4da2302c57f0c091226306848883f70ec49ba41b583f606d2527c081260528f608792dc946318248de4a2380aa4bf2509d12d248d15ee2ce857a94030a3c95c49ed847a49824c1c291259524a62d991be92230fd4955487195ea112458048438b32167c52447d581064d2a06dc14d01b51f4e02281530c8d1c262c391728dbf42746b78ef88c2f448476b46058b0a164c2c590688b4b10f42a383d906020e8a228c45102be059c4944451908622621f6c3c306be4d821e3c449220d0d9608f80ed8a963d02023ca3d0b5e011c527844901d90d0e255852e8683155483f41cf888e441a0e0c555214d065629590b682ff39242e48e3e81db28c443883e7008e394c52740b7893e43c411484fa816307040ca4047a12229740238a131eb2296422880b108861a8a023c451068628041a0891110e2057402882b10d821a340e881cf02fe1c2c32f80b108861f4c3ea8365078e0f5451e80ed01de035c06a80b71fca185c80083ed1f16011a1a1d09114ba21c41a080b104d63e24238834316d511468488a5d08a2424452e85070a464b9c5094341a122297436f8a591eb2284c2918871146228f402885a50682159a2d2c5a50e1249cc51845a5a122297436f8a591eb2284c1e68a23147a16bc51883e70c1216840588443080e1024189832b0b4a1804302854f052e47bc52a86eb14020a6c4f68f410a96091a375c26b1ae116968488a5d10e228f451883e70dbe29647ac8a130a4616943c1878b0e5a1bf436383ff015e03848208983056242b4500938f14a91b7e2d2843f212229740588443220a1e1438586df07864be42058a31147a447450946df8162110c2d685550a223dba2d2d09114ba16d40b88871016211c423987d3147a0d0c36f8a1300a23de468c8d4d01ae08bc10c821b078e0f540f38d110b4a342a36fd09114ba182405884710b96141c2218f5914b21a8e2aa8fa3220916960c19004892716bc14d829f220218121a1c0b101be029c7e180a9212229745188a3d0b420d0c2b785a50b62165c52c8f59093e284c52a851705e64e448e04343946228f41f3859d01a602c422184090ee61c22157c0af253d02c60588609272502c615780b124d22972157c0b1092506ae2ce8d7a816306ac2058a13147a28c443880b1055e148c02883418e961bf49498a230e9a1b7c1a1834105da0bcc18a8a5504162962157c1ab0816284c29180b10acd06ae0d58a01055e3e2452e42af855e49a2249c52114b9122621f933888a316cc2888a58835706ac157c5070a42404c52e41ab835602c41b241ab90e205640ae8487087e2442058c0b1146106762a58cae816321c41e1859d0162121421f891101763f7c7c68a3c816321c49ca8a23147a16741f380b11af62442058c3e70b5e0f0c21e848902b21f4c3ea817114021a8c52e85a10816284c1e383d50dd6260c794854714aa0bcc28b824713da0a6c15786bf0d7a1cb437e8f2b097212c41ff86050356067424980b108a230ca794c3c3087a12240b88a010b4205642ce8f4113da291e14d8a908dd7152c7a285d50dd6112c52346a38d463ca29cac3cd1426102c9c9d09114b944662d19118a72346642584d6f9ade3c329c7c52721694e362888932a1db06a4876538b8aa615545d353898872151c1b782ff07553cc60318f3103e54e1e2cd859d15d914de2a98537219d429e853855ea00b01648025385807a0c329c1c263044e09929c0ce351bf603946834cbd8b3a32f29bfc1a726ed4df62b386250d4d4dde2cf875d0bb21cc43559376a6f706a43968f8f26ef4cfc25951f38b3e47ca310c0490c414dce5ed84fca193154c864537185364052001c3b10005)) (q (ReplayFast.packedGroup 6 0x14445cf53b98a322d7a655c03719554cce17a933280c727040318b20834b11040d251498a2e41aa2b2d1490ac93dee7bd90b0a76f154483a4c1f983e1d5a5d9c59b17654ed61b190d2a727157429e500585ea4012889d113050523d60b388f49e774e4c1d148f582ba23d2313c1670c4d1c0679d8700a767154c4754dad9e8e226a673cdad19ce337a44ec89f113a228a1a9c35309151be60b9848a89c3123c27086f909654e6e5b2939b14f9476e2a991daa1f7175487d4f4387a63d0a912c43724494ec65cf844916fd173e30485cea5bb175496e53afa606225a9d6cba108922e020e0c5ad03814eae22d842ea753014445753a79616156c68153a580c607ca6dec1c51d35352e20b8d4a9b5b36f407380e51b594b5600d830c99cf4b5467351139842097a26cd1131a0d135e24f90530bba132226ac4d509ae136476f44d59d12135474a51139d120ccc7464e819d02444c72e41b9898a06e27c2c0831f094e8e7278d9103d239ea9d0c02500460812897cd111ab214ec6a4511b96f6112c5c750a78aa6429a30bc617223644bc692539f880a3b7a9cec527216d4e6e0ea89b6a237446c1958d1ea28b112435141ab8b3a068c3ab9145035541ae2ce875d0e620bcc258857520d54e662ea843b22314e5e07f801ea72b15d41ff539385c60d6222ec42908b94d2608f8a769333057c4cc52a1869e0d5468a8ea926923a9a91ec4c51851486688082191f15473e6f1810123c147068688db6a34f473c950888c959f30a46d58c6292ef069c0d18976906f470441b8900906348f44184925924a48648d38acea57f086c95f52d18b3e4b428ccc4412331000e04380029997083c6654fcb88763f2a6f1c01b1bc5083e250820e9aeb015c6ba41318262032a8a8c5191f451a8e28c86a2802b00548a8461b80b6186a2acc5b10ab12496492883f02ce2592418c8311215429600b806f007a42929c8c2f305e222aa90ac171087e4b1c04f930a9957080c03b448999560d442444b6fa42a2dba845c3e921154dd6171835aa0c341841c4537381fa28041118286894b129427e5369852a4462107c2ff136906c6110820e831f319c7cf81b107f2063a9b0c0a904c543c624f90f105b6119a314c62914b93dc621f860d1ee14d2e49c842ca68708e459753398a923d7299bc2430af20fea997c0a3238902de89985f10bca494c05b848a9967007465949d18a92274298bc58504d132ce00d80171f3e1524659420f8436083a05bcc57016d42fe4f4829b13f532ce28390bf19661322981c92702ba058c46e418d8b260634265523586c648d297ec0bf19794b7621b85f6a597004c03b4b6f96de2e0a960d0e100ee4c2a705c239054648c482191f71c153f4626e82d89adb3f443c1430386ee0c0c03790a486d738140728d2484c308e48c28d6d26f1034e22583eb04c2099414b80d306d54afe2db821d043e4dca95cc9c7208b411414f52ad984209a294fc297223933162248f8d0dfa33122ccc4490b324a7a955c29703a6384a94fc77319890c666318c29007e0c624c4c0e113112bde21e848a90e321c4223844b15ed4a160388441027d1a1630681710d0907962a9874e832306440f2527fa3ee09a283bc59b20ed49a6395873724fd49860ae8958a4b700e48234a0f8342068c5075259843a0b22923c10b028146c6085930aa2ff07542a8917f236147ae7778e5e9f170a547c551279842449a84dc5910b2a426a41bd1c1106d47961f381aaa347468c87751c1817e02ec43051bf82ba0ac244ec2f5113946f60b19250a3330674123519387ea0dca576caed15f2228c9208a0ea30f152c909517383524dda785cf0b211d4516371857509653e2e2a5807104293c2e7c587349e030a441664e2d9e163c0420b8e2c963f165458f4fcb851e3f2a805d00b23323582594cb290561189e3138468a2730784220807122720b7c1748bf8a2730a3c500801f04fa4afa793d1871e4e078449c512da4b2037a2acc4950ab13fae30682931fd5431e32c90c6a253102c7c451218892455288ec28f2271443e2da92e6a0cf04f48338138a20f1cb47c7933f2119440614a80710a96085a85ec2950a9246ea03ec07d00a542b60a5816aa127123c28484b09f2300f47c850298b3647aa777ce570b923972703c3011369128e251818909950e367778edd077a3b747208ee71c0e0e3469549cd939a4d0a611cc231c7d3f8e8a28a2d05de287a30ed1930c3a29027c5c69f22192c2628c8b089e33018c10243bb876a0f041dd8f1886170c341858547226536161c1802f06560b445dc933705f10a2621482889aeb015402d8d84884b109495642899aea0a240854f398aa64c5a709c28d050137be29d8a548cab195436682f89bdb0b446bec049077e3f8a613c5d50b2e24e61fb8938928710fc7b3493987ea007a46bc94311ae24e20eccc5303b2133a4cfc037036d076e0c181da926b24d40a2814d1bdd24d67098dec8f03167c4cf42899afa0a2235ec1fb184e01a230ec44b146d14e61be853c893b0a2c140449b845e3aaa24bd02903a10f563c091ac85333e5c00d86d684eb16242c984fc834b01c42a590a4816b0a544ad895107ce0a6449a80b50ade16c44b8827512da127c0d2427592a2145c17984b10e661c0c7bc83fe834b0a54489895b12a20f9c146891d20d63e2c84a40b5852a) (ReplayFast.packedGroup 6 0x7e60fc8d0d15b54e561b18f38a5e70a542cf92918ee22a442ec8ff702b24a42901c159056123a64748a5a98170a6c6864277853601c414f86bf1f1e302c80c920304ed1a962ce86a4a5231aac1574b7f88962dfa842c15f1efd2e8e3819394973f167c3ab41f994b607e454988e984662d8c474908516fd2ce60d0909495f306840f641f996fe23a40fc897123ca2d8a34ac59f20ea15dc7ab41f9854648c48218af90afa1a543068b7f01e22e9c2eb8c891ee21a145c981f9089635a45d18b388d2b23a45bf8b9f2762296c2cf8ba7246203c460392910f0625c48118c890d2a2e4a57cd0430546088457c44f1853613c25d1c96b048e2e8a96dc087177d3826778939f1c1149b62d184cf0bba165a3bac4490eea2972908c42906e145f62cd93e8a27f27fc437816714993e0e47d898495f32be49e94c518366275c6284b4582be111c5a249d793ae4c540d3898493af4c544eb45d18b66174257fc2311c252bf62d9940095f7059c7c14ae19f1e1bf45704a09a5b64dc2498c93114112be61458a9a95c309142bc926c92632bf44988afb0aa2167c2889078953708e4536cb91255924c64988af9202628224d2d37b22f924c649885070a4e2bfc89f94250a9e253c498c5b7093e24c44d285490992070c87842c58b6e168c2eb8239058924c60f38a090b3e50942a781a124222bfc9c78a9b257229b411c92f315c23cc4498828f284f3d1c8268f32a5e716dc24f820f136a0c1c23392f306155096a13942515362bf450485532846158457f874b271e1cb48ef8af8a84f509454d85070a422bfc13590b6a84b2bf4504942315fe509c283851915f2127ca128a6d257250840cb93231349509657e855328462bfca13851915f247bc1898cb90b661684a1254278b6616842a98a090ac21d2c3aa872d0d8e477c14f8af914da47bc2eb9425847245b2a11c521192950860d085f5a21a17d493b541f86664c0aa0ec31d25ed4b2696489f0a83706bc0d6801ea83316d41365303a742014a694c0e50e8d348e024805b076e3f92674c38306870cac31c86cf1fc20b445dc82f909a60d0a4e6c5191249266e4e6816712ef25dc4fe81a11335249e493930302be2b4232ac5272645101e01f803917dd0da66918d29082e33a218bc59f0aa63ce43b987710f063fdc30384172569064e1f3819281b30f9c2d6844914ba35b41b487830f0a1e2437e870b0e4a3e3420384650062036418b8654850b11241f38a5d06d21e0c3c486fd0e4a0a147c653218a464c82a0bc60d1e5f168c79752378b3e48da80dd41520361d9aa0ac3af06fa0b5a006c6530da610141de800d229d4ef610493bc9bfb223c4634dcb9b9634440718dfca82735ac11752d580264b52a08c5551651503e10e8e129e5f151c79745cf8b6a173aa06c043009234821dfc3c1077e3b6aa05d0331db1502667d84af1a3d501e21d93aaa6634cc442d53278b0e4c9aa02ce89077a3a42a01c5551081500629385cc8163078405846af852a152c03884410d5d4ffe2a48beea7fb08841138280a7f73f4c00f81af19954dd629690b49f03111c7c090889fb7175421c91869eff3dfc7ed4f6f8aaa16b42218f6e9eff3dfc8445361a6c2165a810cf952042490a855c5b50c1217322d2cad70b4901e603c885a8b4b0f642d2830126e93cf628790aa9e332b5c5174079916a032c7bc80791e3221121e5c15907951de624a907487db0fa493187791e7a0bb41f650cb8886432a750c61d220907a60f48ea0a7f314449fbc55520f14fd622493f0a7e716742cf8a068c0b18147a584c8a7e3118c8109104a7df27f40b3886ca7db11042a386ae8caf110432b53eb85fe0c1c92453e98b3a167c51653e79b560ea29f2c973017e2d9291dcb63017e25c238fc6950e3e48ea47dc9b7017e23ea828c3e920a14f8e0d381a312f14cee0d3933aa11f154c84751af9f1a3dfc7ca4c79889216bc9108c791fe525fe0d381a312fd098e8d7822701be098a969c4e525a54f860d181a7108d3e8e7d19062a7bf30bc89344a9a25a12a406f53dd8bca17cc1665223a2d6488a9edcc2127554c9e2c88595264d4f661798a16a667166c99953d78b5e112c3bd4d6d9ada29729eac553008d4c760f0931ca43b487402353d3854646129e8cf8f18160aba9e7c505069e13f29e6c09f23894f2e1aa83571851471e2c191c6a59702748f051c9803a4722157d019055e09da960d2c12596042a9e4c59b0ead4e46037830ca34702fc5a048a3916222f417788a2913b4e4444e44a7817a468a058c4a701614dce00c93728b3316bc2cc4303802e0c0a310c32d0c414c0e1549302878f16bc1e348df821a237a612c10d184935be11d8d6ea36346c41038f70a44f0bd491351cf8876473a9e3d2cd16214f162aa8a20a157155485553c3852643ea9ccc29527314f061368eaea69736ac9a552ad84724ab414153bf984a20f2965d2cb23614b060b8843f05264b020ecd1b503b1444e11c828b0546410c1109112816308ec058509b8b6e0884112909b032146c60b8843f242a46c21a9c35506a5280618282fd140147d691682af2111421e05f908723ea16e2954c52924a549fe1e691f914193fbe93f90e8974b183496e4b8f886e10ba59bcb7b171e2e9498c8b3683b73fbc0ed526991b20d8c45a41eba55207aa847d269211d4ef68549244a777))) (q (q (ReplayFast.packedGroup 6 0x26c52740a79d1e029c74685df1c6a11fc0ba85df1c6a029c746847f024e0f8a09ac3451d11049e0538e8d06a23a1c1a58e8905a20d5c74983290bbe38d423f81351b22341c04080551cfa08740da8e851c36087c09081271d2a371431080e302ae37ec12b8e90836b3a2409a8d911a0e020402a821d1d0a087c0a78e9509aa35f209ac0a71d1a07fc1ce85df1c6a06d409a8c5b18ba3a3c7fa82bf1cf907fe0ff80a71d1a0f6c74780a71d1a0d5c1038cab1b1d081e0538e8d1d1e0d5c72641ff8bbe38d405381331d1906d60538e8d0bbe38d40ba813388fe3a3a053c133014e177c71a817508f23a3a099c0a70bbe38d40b980a70512177c71a8d0702663ea40398dc50026038c44f413398ba316c2ef8e350512029c099860d0412459410390f48267177c71a8175014f029c74483b100920a241e185df1c6a316c62e810d025e048c09a8dc51c36024468384d901c637ec74781ff02f206d412b8e910266488c2084133826a095c09983c3056e0ae406f8b6d10e20d6c3b690f484af037c05493db08ad06d6683808918b6317412b82b3057e3a145d48e7b1c9a43d426281b483ff0a242ef8e351d1e04cc09a8c5b18ba12042fb81ff1d0e095e01c877d0742411c87a41ff8512177c71a81231c36341c74784711d22120422f81ff1d16105c80d41ff98ba177c71a8289026a316c09985f71a0e02240978dc50246386c048810d014e3a241d88049072a07fc9de8e7b21ea2ea410e8e84814f0a242ef8e35014e19046e240a79a0e038c6fd80df00360c9c68380e31bf63a3c0538bd1069e3a4c62d8c5d264e095c38e4289851239f410e825e85130a247438c5b18ba13fc74788e90826037c00d80130b8227b425d830c91d339f4749821f0e3b157474a44ff8e3a177c71a8e7d05123a1c74783551d26148410f84d509fe07e425b82b724451c7614486f59d0e0b5e81983471d1d0a266c88e7d043a3a1438e8d070086021402a82d7021a2f1431a86c90432087c31f8bd91cf63a540a9814f1d2237bc6fd8e1b1d16029414442d78bbe38d410e8e850e3a341c0218383010a015416b86f50de6318410c821f0c7e2f6473d8e9502a6053c7488def1bf6386c8ae8e8a85af0b5c22f817489d713ac191489f81be37ea41bc65d01dd1c761da821f1d29177e68381590bbd029e05380de8c7b0e0c31e8bc484b305240a38e8504b237ea1d7c3af1d151a1e70d93091d15195e6178dfa8c8b010c68345bf8b7e2fb2307c4c5178517860a593651d21177e9c080e7185e37122dfc145028e386c2c6cc211bf5162645d81631071161e28489a48b073e7c63383f8862f149c18b45058b46195a26fc1a30a323c2a26ec60b0a5a2eba251c55b1de511ee0a081d3241911463c1815927a10eae2e48eb6873f089427e406d80da0c1c1d54379836608bc72f43178a8e16d42d085d505862b5c24f830727d6165c61384a3122109fe2d985ca84a720dc44f892f0172281a0bbc17701fe15248998841205a154428881a5043608a476141a59a06087c682417781fe032c2a4913302ee0a440d893a70a46370c66f81c51b9105de07f80cb2646164c98d8549226601ec2d18317051a4ff479781a502ee09fc129821f08a2154468143178a9244cc98d80ff01960bb418b8dc319be07146e8821b1b910c5e2918511271a2bbc5378d67142109fe065817b1082094c139c927275d094e6d88db3038a334a10ac29b062d084e24a93b6834b17dc1cf821680f701ec10785d506f23f4203dc07b034a07d416c41a580f617842c7858b0b0616342a4926d05fe069410b86d709b906960fb82d880f7162c8d985e10baa03fc2a481a5042a01ec32290e709b906962f085df0baa162c2c180ff0a9213140d2821317f2087c7b1871d0d26086c139804f043a1a1c282825309be09c47f341a581fe3fc416c40ff8b460a5403880ff27da03fc8208295250a027c03881a51f16506c9c49283021506960d285db01fe410414a9285013e01c42d1847b28360bfc9c4912521be09fc82b447b843244020d2c5db01fe410414a9285013e168c2c38585236606946658d630b7e0c0417f92a70a65069607f9041052a4a1404f807128364e2408581df0b1203fc8208295250a027c0388f8b2182506c9c4940f021503fe0388441052a15242d180ff034a007400d801727122b3c23d85d712e1069607f8071052a15242d181a508f63f1495741a580e2152484f80ff052a15242d18c3921f611d45b6941b17dd03fe07f88e9088201c414a85a3034a183c1b2935327321b5c907801b12e3033492341a591d2260c1078971034a0de24c1c52d07c648f490c4971a83648620d2c45b16d903fe0388441052a03fc4b881af035a1314892822d2182077c4ed8141034a006c06641a5852a11040388971035e06b407f84c5224a260c11690c103be276c0a08171003e069405193aa93b70b3c9c49396930725c414a904125764a124b8c29500e24ffa07fc0710a92260c038820f27f648540d78fd311d20de449c80ff280d23a6631912506020f8a0fcca5b03f248ec4b88b630b3a276c4748a930ee64d645d3938b0f0608c42b986952556180a56dc29701e243aa4edc9db03f225c45b18a5b03421e020fcca5b11d22a4c0fc8297051e08e414180f115b62e4c2cf87710e1e4a2c5bf841c95b70a5c474911d1525) (ReplayFast.packedGroup 6 0x44c6838e870062029c104837b0571011602a8e8f000637140538c211bf6023c1a68e9102aa01140648e89280a101404d88cc81934db474740459d1e30846fd834d1d2205540018dc5011e011402a800d1d0e029c7468007010a043406483b31d1221f4194834f1f5607fa064c32b076200ae8a784050cb61b745ea400d9d1e000c6e280a7005636441868e8901923a340038085022a044c71a8e1b1a0e1364981862b184237ec006834d1d210326747835105c500ae1c98fb0802b11cc1f040079cfa0d241038d070692032401f80031b8a00540488e1b000e023474680850056029c1048a4f06f60dfc3178e8b05ba36ac908818b1d2239ec1d9821d1d0a055c9b340c98192341c1a480a7040e1d9200ac0151d1d032602e80c8802b0d2474680031b8a00ac0538d07002a3a2c1bf82070411005668383491d1a02140018dc500560174053830d1d121364a0f82090eca18ac316837b03ce194c20c8fb50186033c71a83cf002a3a448a78dfb01be30840548175171e439200ac003014e021402e830d1d12507c31986bb07620b74238801522d2053a067ce8d000637141a482ed05ae033c748845f22d2498c51e8e1a86933a3474380a717be341a190c133081d053e20a814f1c350c361a3887c85c70e2c1448be91c690b5e0018dc5022a1184067414f8006371408980910c5610640a780f68573000c6e28e1b0226341c0538e8717be3a3474782b388fe0f820a7c14f1d0a087473e41758006037c88481750026491421d81268513341c0018dc5010e0a2431886810566043408a8d91056f466c03a42b387c2029c22f846d02d6052c7484289810e000c6e28025014e014c19483de84af30b46c84211880a1632099c2d71d1e3a1c22f8e8d014e341c0118e8b022321f4171834f005b4afc72640238e8e4034a0a401586e2439c1bd8d91010a0f5a001c0cb0006117c053810d0046364409781291c6a386c0a280151d0e00b4746808b02d600be33f862f0e8e341a016c0151d0e008c6c8812f1c6a04a470d8145026e000c086845f014e316c62e8d070052021c0b5867f0c5e014c1948e8f07be0e748ab40158046364409b80350006005462d8c5d1cfa3a3c1089156802b008c6c8812f1c6a04a470d8145021a000c22f80a71d1a022c0b5867f0d0618bc35d80151a0e1364988802d1c9e32ac73e40159a0e008c6c8812f1c6a04a470d81450006117c053810d1d1a022c0b586830d7619fc3178137087e317400a93111c9e1df4903802d195639341a48be2805b0dec1c983af07ad005616d80231b2204bc71a81291c360514001845f014e0434746808b02d61a0401a832902660cf47498e8f08de3e4c5da802d002a007a011c003021a117c0178e871a0e044471a80231d1a033c103c32920661362067c081014e293c06786311d221a0485640238046386c095802f1d0e000c62d8c5d1d1e0d448ab8397061213042638d8e8047044471a8d07004602040178e870006043422f80a70faa19fc33e862f0c6e293c033832906f64b3a099c43f0916315c26c4111821a000c0908e1b0cae04cc06d8e8d1a0e020405386350c5641745278e8b065221f426c40db814e2a22017c02f01370204683402f80063a3c6178dfb005e0bb4086845f014e341c5ef8e8d08fe38d4970867f0cfa18bc31b8a4f1f7e019c85d8e9306f6407a001c0a7036a0ca400181111d0e026c06d810d040e0dec1c78d91005e341c104ca4f01022f5a103c3e10005036e04d800301b60e3c84c40db9a0e06d46c8800301b606d419480a700060f841bd873903ce2eaa06dc3291b22029c1f0837b0e7203269d182191cf9026e00181b501360274747835701b6032401d8d8e81b704447438d0700523a2c0da8329014e043406d8d91149e02041c08bd681b73a3c7458003036a0d2c74483b706ae3a4c68381111d0e029c0978e35010e1444608409b800606d404d83571d1d026e6fd8e8b1d1e000c0da8329014e0d2c6838e89040e026c96f8d910db239346c7865901b63fc2103c003036a0d2c744840508b63a420ffcd07014e293c7268d8f1fe23642088c003036a0d4474740db8252036a001c0031d1d033e04580a70046293c31686310c6e1a04033905d0faa0dec34340a38116029c37b862f149e4c446c88e4f1fe239f2002ce930626341c0538fe10c5e014c0028e4d0e82087c26a40039d1a081c68380cb014e000c7438e35021a2f7c6c881291c36015c0a281fe800738d40518003183a37ea001c1b5068e3a241d8940d1a0e022c19480a7028e000c2028e91019e18c4029800100fd033e22b8415028e0434335930d279a386a051c1b5068e3a241d8940d1a0e00f471a808b0192033c04680a3013a386c49a8dfb00ae000c2028e9108ae105403f866b01ee04446c88c3b0726317a103ce8d036a0ca405382071d0e00f41a38d071d12082430c80c91ea63a440468dfb080a431c8a742099d1a341c04480a7021a04bc0908d911c36008c527862b0c5a106431b806720ba0dec74591c5183a02346fd814d260e03da103cd070196029c086812f17be36420ffc08b014e341c02187470c5618c4340816b079218fa0dac40f1d1d00b605180a105b6316c62e84ea802b18ec043804300ae0dec7278015005a0c846c88e9507323fec1dd807e824f029c22b91e31d21036e06d8e1a8137)) (q (ReplayFast.packedGroup 6 0x3a2c0538f49002a10541cc8a591b221b9c3178a4e802f000c6e28dfb011e00347458e89076e001471a80a71d0e42ec0158e910c263a3a00ac0051c6a11c41f04007800637146fd808f001a3a2c74483b7000a38d4053837b000e3a3400b8e87217600ac00a8e9080631b6436e86590c6601f467a40179bf6001c746837b000a38d4747835117d1001e1bd800d1d16001471a837f06fa3644743803922c6386c00380891a0d001e1e180031b8a029c68384d9004a014c06d862a800b191400280071d1a022c0068e8b0772052c02d8fe50062005c37a4031800e136431780071d1a022c0018dc5014e4a546834017801a3a2c00280071d1a118405380c0800f00140a5800d1d16000c6e280a700923a1c0188e8f000e0ca41a58d071d12021c029862f1a45001e0248e87000a003474580031b8a001c6c88083070230b431a864520c9001e02480071d1242ec0394007800e005c7474073800637140248e87006200140a5800d1d16029c0648d230c5e014c683401798b6317418f8017003601d41ef839b22b617a40968105195e01ca03ac39d1ad601da003c007001a3a2c0248e8705a600140018dc51c36105c51e866d0bf2416c1778110800f000c6e280491d0e00c4002800d1d16029c0038e1b0122043c20b807f0185001e06483e3000e37ec747847708be000c6e280491d0e00c40068e8b000a0ee40a5844300b6029c683804325b63f94086862f23ee014c21690bb07ea0c7a003ce8f07c611dc23e845f000637140248e870062003474580050772052c02d80a718b6023c4c48007119a04346c884051d120c7c00d8017020a01d40ce807280ff193c51e4049800a01246fd807f00063714047800d1d160ee40a5805b014e0324466407f880a04d2024c093065201240068e8b000a0ee40a5805b014e316c6838043010e01fc70d80951d263a3c1a280a31d12105416a91f71f5a4b6c691845f088a3f840df84d30a66170c1b283da81470d14744800d1d16024c683808700860ca402480050772052c02d80a725b62fb422f8c6114b20dec1ed4095866a04d203fcd07010e000c6e28043001a3a2c00283b90296016c20b8a3d0cd601fa049cd07001a3a2c00280031b8a029c0218025010e014c832862a8093000c6e2810d022a4cd46c8402f8da21942003c381179100167478e91005e001c26c8e91000a0aea003ce91000a000c6e280a70146341c012808700a618b431b800708da0f741bd839904ad001e05380031b8a341c012808700a618ac32980071bf6023c0a38ffc800f3a4405180071b2200e40028931005e3a240068e8b076e0b5405380031b8a341c012808700a618ac369831b0b62012402d8c5b18b23174067814504b2052470d8e85014a08ac12e8e9505c2136c00f817d0c22024c04a8bad25b1033e0068e8b076e012402d863e800f000c6e28115000d03260438d068147028c00280c907c5028e0068e8b005e3a241db82d5000a3a1c06480a30092016c746808b0b7d028e630800d1d16011474683dd06f611541b3404598c20112002c00501460014064ce87001a3a2c053845f08da3a34060c0231a0d0016194800d1d1600bc74482d5076e01240018dc5014e0d441aa8e8d1a0e3a4c045802500a6001431586d3063613541158e8502924d9c1128e7a81470034745802f1d120edc024805b014e3a1c05183571a0e3a4c0438fbf0c56178431f40a39d0e003474580a71d1a341c3a3862b0d92011622a8766805f003474580a718ae3a1c169802f1d1a022c1be804506520d3c6838e930137146488f4045864200be2368fe8801b000c6e28e8f008a38d40178d91022a001c9b6802f1b22011471a80031b8a0454003800d1d0e00c474780a705120dec68390bb041100be0228e3501823a440a5809b071e3a34060802f021a026c1c78e8d008a38d40608e9108c20ecc045837b01920f5c0518d068183030474480451c6a000c6e2887d26c60ca470d8d0715ea10547b1402f808a38d404580a71d2200bc230816a8183011471a809b071e3a341bd80031b8a003474380a718b2033c70d805701220514087832b07620b44024808b006218fc7f28c330c961b2c7f080c105f22ee40cf8c1e819f117404d838f1d1a0034743832b0762011471a808b06f6000c6e280a71d2200bc0a5846102d60f5c08786f71c363f8410881fa8137033c04d8e8d008a38d40018dc5019203dc7448f6521ba105470d811195ea341a07bcd0701363a341d8800d1d0e0b4402480c9019e110c0228e350116000c6e2803106be029c62c8747182218ac369841903f616c4088845f22d2386c02b8091028a043c32680f70c92184479183eb046612643ad4111814e026c74683b10092033c0228e35000637140888e1b08520dd2088c057028a043c96d40cf808a38d404d8e8d0116029c748814b08c200bc0b5810d056d00be0068e87014e00ba064c00d1d0e0ca4195887d1d11026e0228e3505123a3a022ce8f008a364404d838f0565026e7478e8d01360444744409b814e00347438d070e8e18bc04480431d1e026c6fd8c211c36015c06481510c263a42064c3b11fc9026e1d88e8f011a029c0068e871a0e1d1c31586530c5e0224021914f1d2211c48b48e1b00ae05347f2408d80063714046808f113d01160068045065221f485d4045800600346e280451c36) (ReplayFast.packedGroup 6 0x26049ea82a714960acc5288527055208bc64790788567148415942b985fa42ba159c2b30b750a261448a1c856f435483f837d20ed0ace2d58a368513401401c427f8922125452583171499099e01c890b146e479443541d78ac21d2c939803880c302548f2803880bf0d8c0798f75189240640a486a70d421aa439d870f1fee19dc796841f194e04742ba83f107e6075c030805f0a7a0f04619425d8b3e1dda12cc1a90be9095e2139024841f083c9fd421384324a0a108c1a1092e2502104c9e9007221fc9208a7e840f0f9c8f4420180a2337a0ffcddb0b92379a0facd150b92346a0f1c51d00a206fe0d381d1220e1a2a031c06312b50216042863c836b216c4c280bd136d05f65738a69134650845024175824605ca0b5d1a711fd05462a98774812b05f40a8886d02ea21cc432809510c60bd40da8f5910de16b42aa909322a23a7c3958603108e1cdc894816b10bd05f64308865012a218c0a8886d05ea0f3428b8fd5218905460f1815102fa06fc04a886310c20f3470a834083c705f4296910f036905460be852310c214440da8f5910dd025643385af012a21cc0a885b91c2a40aa04ac1b503c6218404a886d2292219204ac1b503c62184433809510de155418a81f5064a07fc2e4855b1e2507fe4308867064a21bc18a85550ab63b7a0fac86703c6218404a886f062a143c2aa85470c0a156c78b41e3887a3d641ec8a31081621bc22186a310da151c1808f3a837f025443741b590ce3854435819f8ee61e0c6038046812b2184433809510c638544328fdf2525025624f852710c2219c4da886505da02547a1886a812b219c18b886908963d6443088670b5e219404a886325261bec0238f2b169d025624f8527136a0bb418b80948337149c13f41998bb2401c36383c30562056497c418f887a06720bec87302eb14844b0886682d70a6c023885d02ab0a349a141518a3e143428a886110de2b5c436414f893e44cc088818e828b02fc352413584a6210418a932c826702fc41d412d9f1a445c1778930825349a4475412798e204466f984ca821f08e47f740f792c224c206dc1d509e10356100807b2231033e25084ce8193398c73540c7916a4c0442240c383c64a0a024d3e100910306080855324f62aec0e9835f163e3d7a053c5af07ce1c6a052c44916e5028e38390ee813716bc22483e70b3a48849aa92b70eee1dec7f9814901161c341da83a7081102662d19338806b00d404f8129018d02569318868812702fc4b2409188820a54038847b1f1501fe21e9206807328ac2cf8083155e3d1c01c8a7701060a6c55740458e9e0c4201cc04516aa020c557803900fb0a5c8814039808a2d5401c89b1051a08e42cf807d0501011601c89b1051a08e42eb808320262d4c2a4804520a60b0c97b82df032e01fca0d81f5015a0a1a041d01316a6167c02290b5271e4dd42838b5515d6020c587808d879a0d02041c039136201148098b53271e2d542aa925d14ee3f6c07f8b49129203cc2158b3e80ff2abc022807f0b66168401c89b10106141c28c852316a62bac2a481ad035e35bc24f8ad71456309c59f8b0f0b3e2d240cc8b56810701fc51580450b66168401c89b12572404c53b8b530472149c0d681af093e309c22b8b3d1d8101fe03f8b55008a15543058aaf0a2200e44d891030b6a0a5c14d8a770472384c110855b230a1714761407f96aa01fc557808304424a0c5698a76810728ac5578b55008a16d495c910314ee0a5c956407f96aa011492e826b14ee0b1c14b8a2b2222271a03ecb5700eb074c1094039807201168488b5880732d5c0228aaf24ba00e453b404596ae00e40f39349129222ec0ae82b10d7e1dcc2cf8a2a80735084515402b8536154c2d789c88047008c0158045034e01ca015c22f00ea01f4194802b007201142d5905f1f420ed42dc87631f6608bc13693e11d5e14bc1aa834f09a634547538ea9281a009c25682d106361b540d381a303361ee430a80d507de38043ac8c210132387a03ec039045e14d49e0407584da3ab2039c1a312f9012642a81a110d9011601c822f008a14bc9e04045805600e4388876b0d8e008c4bb82b1045e134c1368eaf1d5a14d41aa834f06ae3a9c7548eab1a2a36141d88d992542039c0728dcd04ce3802011c1b3004500e6290802a806314644b6402b8366275c011c22f04da395a00bd377243900566fb8cfb01ca38ca006cd0504523b0c68e81cb1cc1001e2f985e524b24f72002c21f268d000e74780050652341c001800d1d16029c1a5834f068e3a347498e8701120df4169809a800b001c74680051c6a3f647474007801a3a2c0038e871a0e029c3a380230c5618b422f86c9008a1d9c2238e90800f06d400381330005001e1a280039d1e00540028e35000e003474580031b8a029c06f8c210152186470d8e91086a105c9df4015800a38d4003800d1d16000c6e280a7021a341c0128e8f01be023461080a91c360054238847f1d223a3426c8151082e02247e34015a80e049a003cdfb1d12003474580031b8a029c6838025000e005401892de802b341c74480051c6a136419a8e8f26d63a4a003c0171a0e001c6fd8e89000a38d42028e911d1e0054194848309b100560028e3508e2000c6e28025001a3a2c74480a7002a3a3404480530c561b2422a8a58802b3a240028e35001a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31b48e8871505da1cec256804719261f442a282c3101912b602d805718da1c6435b87150dde1c4c37f8cbf0c16168402a9271017e32643c8878d06ca32043c94497892e204a24cc6b11931125e3cb87cf101243e492e87de88fb015c02d8c6d1e4a201a1f5c47b1046206440a83eb00ae016c21080610e321adc64c925d041111ee23d925d0c16168423e87dd0f8e015c02a90090f864f0c3d1447d8c161684240847d00c1120602b8059195111f68c087cd278603643d0447b80b601643eb882d08f61f9464c88290d6511ee2378c890f6d11ce02d805500b23d44640446f8fae204402b80552011118692e87a288bb092484a8887017a29f2222c0952032069221ac3e3185110a600f823f2649109e71d8e41095e38ca20fc061012a20c40af88fe8833071473944098bb23d5c3558233049206844c743f3a1a2068c47643f197fa2ffc2fb43ef99d201a21f0c189133d0f76288851911c50f6659581a48793032c8178c6722ee01ec9a943c1898614c2039c3b700e628e21dbc1a7076d0eee8bb902e8773140c2b043b7834226ea1dac47901310ece09080ca875f0ebc417884902c6214a1d7c8f5133223ba1d3c58911190e6617991a4872f17645d986ab267d0e5605e86a481b3112406c929908be116c06c837b079e117c22483e11981036606c859b089216bc3bd85530717404c02340d981b20e2c5ae83e725fa011a1c5c4490b5e154c8be877a81b30e2c1ca80d915ae156c224845f072e29743c1877308b633221cbcad70aa6409c9ba8ad881b30e2c1ca8ad7065212ac1cc81f90aaa036456b839903f2490c3c487251f2a230a1cac38b073211241ca83d3069a054423187211f1e0e5c2a38047259a271c0cb92f716c10e5e7c78047259a2d921cac39505360e6422485af072e1e0c3008c07153e2c349c78b0a872f49f4006815f014b02940234395a02a1e243928f95078e0f4c006438b872a409c1c54395874e0e541cb83af08920ed40af8c0f07662cca1dac8b3076714ac85a43af875e4dc455292970e423e5444543af8f061e2c94b86c71df22a921cac395140a0e6e8098aec872b11241e984630e423e3c94b93c7143d0e2e1d3810d072a0e2c54b83d302a22a9a1c5c38b0b66149c22f860b24990e561d38395073649cc3908f950f250e561d790150f121c941ca43af85364dd455043a78732201458b839ba4e61c847ca809a873316644b04397865215548a292430f121c9406c83959f2a22aa1c5c38b072a2b9492187831f1e28149668ade872b0e2c22483d3069a118c3908f8f14424b34589438b927e0d3449643818aa62e721bfc5b317350dc620586090a5a172ca0c8f4e834b221470a81a523d9082e8098094834b21e443d81a50412082c17691588417141c0df820b221e0032105c87b0a32220443c81bf0a1e064c441820b10ed06960d28884837f2214a118886834b02542cf85530c5221ea055c1a5087a1684304819d001a145c1b893530a2e06fc055909d22460ce49be40ab8a2e02aa1b8c00f037d0b8e1358184834b4f840068517034a12e4179884c834b1b8c5cf40ab90f220cc17980bf034e092425a8ba30d510036453855301560dc4006884b0a0e42d444480950b3e0684a108f471e6621d43ab829703a608e47b9828104920a3c129400d86e2003404a90b50a0e49f45c3400d801a0dfc576400d801a141c1b88527114a1544055c5610e9649f404a400d911202ac4528511092a15442b0874b1f1e1cf429f81d3012a3a8c14b800d032e271c1218aff10e900360d2821b001902ae44480ab0a9e0e0444480950b3e0dc417181970a92127c0888fd30156153c95c8875250224c449c93d7114102ae1b885b30b42154c1c584fd23ba0c4c65c837f15da15247e982e3058604440cb809505b6007c95c80ab10ea08e41c9c28d0ea10dfe2a9837e8717154c24f838195da0dfe952837d834e02521b8c8a901ef148407b4367887e4da21a6c3d327e90d2604a804921290c860b38a0880db1104036431b81764212186c5851c910c0665991c885c7127c32a42e18bae48ca16fc14d26190b7602a8f8485af16bc66242d5849a2e420dcc03f03710aee05c928e8567149c92942a7851e175c8cc850515d90a26147828084ff02fc3c086a5032e0bb498d42678b3e1d5c3528f7305da495412441d58b3e1d5c03ac1a123b101860238061149614642a9874f00c23234525406180c201d49c782b314a101d60308a4d0aa2144403a8a5104d6156c65191ec80eb293428885a90b7501860308a4b008e075413f406183aa011c1338075149a018424f942314a2149c15389d11bc60a22153c075149a011ca118a510a4e16cc24f81d5143a283493f83db0a46001475e4289808e075450e8a4106c628dc30e904b263109fe28c828883af15a44e441d583aa01d452685230a32283456b8a4a83ab011c2a9806113f632542b08ea314a21d2c3a48297217e1cf4795828d04720a040e99275209209fc30e40758a2227ec03080390b3a075463791ad04120a5c11c804700ea384a0eac7870c4a2c6c02340618566294403089fb26a24f540eb4061a7aa26040238061149a14448bf8b290412047c4184061808e26049ea82a714960aec2918a0d15ae287401c859d20e60f143ab86ff202204ec51b806104ce3db4042811f03de075410442bb808e) (ReplayFast.packedGroup 6 0x2441084370f86481a004c28d01f201ac256805b00b23e942a987450e861cec39e86790de21d2c17580010f5e182421b9119206e1ec2000c00b0012000402b805b00aa01641c49011070e0c448d0811d02360f340ae82fb005e0312175c28d01f201ac256805700aa1e9c3ff8437240e1e4c0ae9181053302e408b41bb853211cc0dd87a685331ecc63488008377016c02c8c7d0cea19e439d81ba84fb01bc146804f0fea1f9c027806b01f212b402d805500b23e942a984730e861fc43788609086e0e1c1c491190fda0f0c1e687f70fe616bc2428491219501be027805b00b201bc3fa8fa50e760c443e4406f81f210e403584ad051a152c903806f0b220fd4175805b00b23e9439b8f3923421dc414b859d020646cc405406f851a01bc2b7856901f210e403584ad0a96481c02d80591f7a09f2037c06f088603e421c806b095a0a342a5920700d6016c02c82eb21923e92037c0f9087201ac256828d0a96481c216829900de0bae3d9882102c631f4167c6770d8a0ac214cc43900d612b414680f90a96481c02c85690ade09f42a9907484fb01ac3d988211eaa31f2037c36f0872016c02c8fa5236e154c39e8737052e1d2c081854b00de09f41d6830722fa1dc213ec3c30ac503e6416805b00b246442cf87d680d703e409d806b2022204207cc06b01f232c43e240f980d603e408680b5044b077c94140f980d603e43f241f78b3a1dc207cc06b09021f5a035c04f01f201aa0f5c5b51535050605e803880d70504035811e8283050402b805903d609e40f8c29b0d5907ae03582090f76015402c81a50f8e059c0d081eb0561050603587bd0fb2015c02c81408377150c2b585d882833df43e4406b80d6050402a805b00b236540dd82231b4506ee02d814100aa01ac0dd8da703ee07c20ddc06b0282015402d8059044a36520a0c141037601ac13e82cf144509f60a081bb044a088c16781f700d6015c02a8d871b1217fc6c141f78376115a0a0c06b037607dc14a82990882357c02b805500b209f46bf8141214a44e4900928084fb07dc2d0836500d6015402c82eb04fa364c2e38d9685d74c7407e806b037607dc14c80ff0882357c9728f8b25d606dc18184348533016c02a805903be36520fbc1bb03ee0bac1bb82e9250107de035805500b635d402c8d9504fa368c0dd805500b601646ca822508b2369c0f8c5ff1b4906ee03581bb03e23f2c0808d7524160dca0f8cd5f08b610ec14a81011f962db4217902f0b2a085c10e90e8837706ec07f917d231a015c02c87e11952011a0ddc06b00ae015402c847d08f607c46bf82231b0606ec24c41f188fa07c423d412d8fb232643e4406b80d601c4096881908c2112c40a412d80b60a643fe9035100101ae096843b06ea125c035807100ae0164212847d03ee127470e82231c51127602b8059079e1f6c13c86b70f164dc43fd41f780e207dc1e7849985361f6a0fbc05700b238740fb8e20892f4ba481c447d80ae01643ec8ca90f91109621d8de325de10a41fa928086eb10ec096806b00e20dd423e8f2725de1094940447d8fe211ee02b805b00b211ea1bac7f100ae016c615843308620fdc1fa844308523d14104412d80ae016c02c8375020204b43f8847b904208247d2907b04f104b60808071037604b2230c0570ffe20846b4881886eb015c1ba88211032154c215881486eb01c4096829980b6015464084730dda1c3c86641f1825a04040ddc05700b6015402c8c810dda3fdc23987e104f21fd2096c05700b601643f388011f4a40d43a287fd0d6e040413c87da81f306ec07c829508f903e602d80550baa209407c812d17c903e62ea807103e2088c1ba80f883e3209402d805903e106ee02d80590376209480781f1853231aa0ddc1bb0f720fac3e541bb88fa0a3c0f8828f037507c60f887b907d716748ca41f180b6015402c81f1017a12643dd81ef0d321cdc7d287e083e3015402c878f0f223264359813b03dd06ee02b80590f7e3df43ee404f87d607c4027829300b611f42ea88250d3a04b60dd8f96809f0fac0f8804f08c212b40969181012a1e843dc9213017610dc65f87ce825b12b40278f890816183423d8291093a04b424b447b80ae01543cf878f08f61f02256cfbb104904b62d087c325ba04b43c6921b0f2d04b602b8055017a32fc09687ad0e0a19e4656449d887a461a24bc05700aa1e9c3c987fb08f73dec656446183e21f2c23d8794809f013c3e5879508c211ee3d480b9093212e2230c1e7092d013e0f385a108f611848c087a1009e3dc2230c47b03ce118424b878c88c311ec0f380bd0932118424bc293009e11f63e191ba809f0164412900f009d11ee23d86731ee61bfc23e80bf233d11f604a90b10f9911ee02b8055195a0474237c0bb012907c60f8846f0f6d07c641687d708f607c44138c930e8a1adc64c82a30fc907c60f883eb0c1a015c02d80592732434c40f41f18f8a20b43eb805500b2068423e869903e111f602d8059230511ee3eb83eb087e016423d87e50bae11f404c88270a32069c847882c88fb11ec3f283eb0d0a015402c87c5034235941188219093911ee64c86b30e76016402d8fa510590fae23d83eb08fa1e741f5847b08fa207c3eb8811017a32fa23ec497095a1f2c23e87190d6e326425cd25d0fb912d62078f88895b1f0c02b805b00b2)) (q (ReplayFast.packedGroup 6 0x43dc17893d884ff167c29183d3200d09f60d093a484f70eac75c42799a8217246a2425997124d3456641f797163d645c141f583ea34620f7c28f237506fe05e8ae08377424402c412da0264342094c0bd05ad0476758855d1d55046e4fa8117a0262ac208ac115155a045c01c88b9167a455208ad3750229045e2da92e70a5a04560628a28818f059c01c40c5a0262d2a053c55312e501e61e7815080b34ecc02c88e1012a167c31488ce80bf49f43a5856280b3045c05380790002031c46c8117116a029c422811511d6016444d80950f36230c7bc811b11ce152402f81bf018a3dcc37f8245258a08c417682a32462410c267822123ee4c5a08dc8c3014e045c45a884511d602540d39226818f10dc2ea809511d6016444d860d0b3e1d5c37180c7052244648ef88e6818f031c078811a818f029c08b80c7108a025480488c2823723ac2a98437022e02542cf88cf0b5e1dec2218b8f232610c2053c11700b2226c306843f02e2029c08d93991bc6216c04a805911360a4c47588c323c2015c07881010d6e09ec0d2411b814e045c45a811511d6016444d809511b204a4461811b023a07e49548fc3001a216c17783cd03420f7c739411d82e210fc14990c30e7e1d0c37f871723e9046e46c88c3022e04a402c889b02e210fc14988b511d60bb408d84890886497c845411b85da00347b5922923c22d3437640a7823602bc4738059113605c421f8117116a23ac46182f5023a017498580f1014e23649628f772459029e02c889b02e210fc08e805d2616239c08b88b511860bd408d80af11d6124404a859f0202069411980a7119d047608d81172416436c47388b511860bd40578115012a04746f184f5034e363208ec8b511b204a483092c4823723ac4738491022e22d408d88c305ea069446180950466233c1f385af0af5046e02c889b052610fc0b8813d01e24b1c02e8117116a23ac87f88d90252230c17a8fdd2459045e08a8059113623ac04a81170236216c09688e7048e0472096c0591136045408b82930c1a168c282854721f6162c46c84cf2352230a08dc22d2201045e21e811500b2226c30680951ef2046c0df85d70516505c473812d033a032c08b412d823606fc2eb805911360a2ca0b8095108a4cc43c088c282373de48ff8094822f069c5fa411580b2226c0968117015e04547bc8071258d04560cb809502361cd4355805b022e3de408d872b0e1e22d408b80af025a016444d88eb087e05c47b390ff01e2045208dc11b11ce23ac0cb88b522de230a096c11b0365047612c81a48237046c7b980c48237065c04a805b012a047408b85a3032e016444d85d70516505c08d84c3048608c4151904322262e4410c868517ee031c667411b8bae016408d889a823b045c2d1819700b2226c04a8549138e06fc2eb811b9ee23de208bc197012a4764062411591b2420446740c5973e025202dc9c70349016602c820b11cd016604a859f00b601643ab8f73018a111404a805b00b223ac0628f570ae608c42bb859f0eba1cec3b9878324ea4aac80b40c581fe3de202cc05b0a9223ac02c80950b3e22d409487570ee217643b98f730e6e1b1c3a590c303f20aac9908297115240048578197035a117491b8a011ef1016e475809510b6016ca1081a480b7216c04a82a90b3e016c2ec8dad246e3ccc363869f0d560a5c0e982b103e6090c08a884504620a22060d3590af24bf2048c0af0121016604a859f018a239c02c884511d6230c7bc87810d4a1d7425781e480b303144738059037e233c2d788eb051e030439d8787253e405a062c0c500b206fc04a80f98b3e4a7488e40c580b206fc062828d012a0aa42cf877111d63cac39b85d90d8e08e459781f90b6e09b41558297250d031642280950b3e216c06288b503423cc2062c0c50e96025442288c304fe141c9d98560818b49cc461406b88a208da02ccc0b0129015e2ce85d880ab1444311404f8e063582017d18f20223f043128f9a801317cc1d0931f279a050a000d091000200240278001005e19cc37f87c90fd2470c3f64001800201643dc8059005e000402b80550f1e057405c82cf022d0166017805500b207bc09d86c3056205748cb809480b7068404a402f800201ac3cf83eb0f510026035804f00ae01543d2802f0f91000606280010236002401c881900ae016c02a8c6d0e3219e465680608003002402b805b00b204743a18717025a0004869800900b601648d0881a8003002408d80f90c1204743a18717025a1bc43a286b70cf21cec03584ad009e015c02c81bb0fde09e400087df0ffa0a3479741bb823a1d0c38b873700ae016c210856d0ee10476004805b00b204747d2812d80ae016c40e8423102d0476387918903ee203a08dc06b00b6016408d87150e763e943d9411b801201ac3d6805700b6108c3d540c580d6046c3d9806b001203143d6411b8012015c02d811b18fa19bc33c870f1986462c3e7411b8012013c02b805b00aa1f243f78cc30e3219e401740c580b640d2037c59b0bb100be65687e8801710dc90340098012002c02d80591f4a1d1435b806b00ae01bc13c802f0f4501be027812c805f016c02c8fa50e8a1adc33c805700aa09e43e381a502ba0a62005c04f001201ac02b805500b21ecc3f087f504f21ad433b87f9008d002607c806b095a0a34037827d0376) (ReplayFast.packedGroup 6 0x5f621f817c829f0a9c54e8aef0016049c02780f7001a053c499843f02fa29bc87c8930829f002c2cf8fae8017281c00589f101ee049c498800d009e16848f2890101b70b8c7b8400b940e049c006800b087e24048f28930801724c4503800d0016240485890d7237d002e07b8127126216bc15482a7142216cc02785a102fa277c96484931392110c225854f141617540058b6d052a25e406d92f70a4e127c1618111031a0c7425240db941e036c0234127829e2bb4093901300c1049e0a78aed024e4fcc02780f70736281c5058447056e27c492e90b513be11cc66680f307da240215bc44715da4a5c3908f870911053e09382a7029e28445778b03001a49c4381825c829f03dc0a7840f0ba1053e00680f70a4e013c161938f024e16d42d0840f0336176c878887108ae053c12a8e111aaa126407282ea824f114424b80f7056e09ac027837905864bdc293849f062e049a1bcc0f715da06cc9f1822f1dde2bb49f1851906f1114624b80f7056e09ac9f9804f0b42114414a90fb0b8a1264576847d01ee0adc24b84510b42013c14a90fb0b8a0e6c24cc0f7009e0b0c24f80ff02223f248f782292585114624b80f7009e094c228901315da4bdc0cb923688a3125c07b82b704d64fcc030890113e211448de8aed062e281224bc0f7056e003413582a7160e28445778a9d0903059c0df9114856f03dc15b804f09020b0c97b8afd007e179c18b922b1ed6116c9a54481854e2c1c5088aef090202f4244c00112611206153810314210ade24082b715da404c228c06113e2058c22842b789022bb407b925d2026018415b89de89032bb49f9804f01ee1684809890108fa182c9e1447d93e24d744ef911d052e4a6a239c30905120f6c239900288a30ac494b86be884746fc0df86be856f036449841ef8bae07bc08f42a7a7e64fe20bec5d7084501ae2aa85ad00d5013e228804f02fa27c415b85e501ee16842a382a7008e2bb448085530a322ca423dc15d012911460be8a0508a215240238aed270e154c28c80c888a30adc11c817d0be6179407b80470a9a154c02a84511421036e06d89de856f05f402789f113be011c015893082fb404c576804f02fa2a7c2f985e50bba17c488c899101ee154ca108a5f047201542288a9c82fb17c42f980f70bba404c57685e52232151c2cf875d0bb21dcc39d86c70f064d7415882ab02b20a5c23d93f9056e2b940be845188a22bf223dc0f70b6a17cc2f285dd0be244644d4898704724a1c5978451134d0ade2cf85f30be21d5c7b9875d027606844a08af904fa07cc91b823103a60174057828102862452035c29b00d631ba064c491056d013e064854915da03dc2a590b50a0e4974498800d08f6124423e91df1af61ccc535804f14d111f6502900b140d11ee0238a7121f22bc2064c0f7216a141c13585e501922bf4585855b194641e2064c0f704d63e242f985e515da06cc9f1847b058e0b24309821f019239ba23dc21d1cad11ce8fc806081ef03dc50a8af31262490402c44618e7e1e1491f927a88bb410c0e98af884ef0a5413b44598ee61afa229c2230442454a21ac095120602ec50b4083810643e4104440789423f4c2a4941b003e101c2684421a10640620ecc1d903f248e451d41d9886a0764210819714760e4455f909515020a34686829703d510d60ec8421032e28ec1c88abf212a2a041468d0d052e16d49434421968628ec0ec842116ee152421a84d105da0e5446544359476167c21a8b1d08422ddc283852d16f224c221aca3b08422ddc0ec80ff12ae03045a14421a02628ea0edc1db22e1076651d81d916ee26f48b981d90a322dda0ecc9bd03b226f41c88abf119610845b88b430b3a474a210c8cb147606842da84211262109629692e68843014429181d10d221d542b0855316f907660ec81f887230e4451d88cb168602f47ab439194760804119925d1501080684881f883b3076451d41518472054414691db0ee6167c5178055008d054681182390bae15242d185b7093e02c4829909124fa28cc50b852702223e9c6138a271eb2045402390a10071046e2298117884a2acc08d89f502a22b5c08b415195421094559811b1eb200e41e78150834717142e38d56823727d408d81171532148c0d184251566149c332820082372a6444680510a46068c2128ab30072046c1c883d30a4e03fc1ed8d5082a32ad40a88aaa8347116421a8ab1132610945598519034627d41bc937b0a561a2c2108a9888b310d45588993156e3cd44fa4435886a114e8488ab6886b264c4fa8435084a2acc293822f08a210945598eaf005a148c54c4451893e08e42eb85270b4616dc22884fd045644b49954451893e4a0411c85d70b4616dc1289379172202b42f9941d058510d659c8a60840322344fa85b525ce42f454c80cb234e0802212ce5327f1108e1479206860f0c1c1504421a14622321c8c039123e394c0af91e682073d5c2bc8cbc816306b4058407b887a01ec04c401d8472040c00e8c26860f17f418341d98a4206841c8409b8b460762000c00101350fae0008bbe875b00046f643ab80021f4a1c4c00117b10e1e000845286ef00042fd4375800218fa183c0010c8d00460008010805b070c0164303a2160162016c52900590bee2a989dc85d705ec72542cf8b36498214cc1c32585017e1e7805e8513))) (q (q (ReplayFast.packedGroup 6 0x2574491895f0b3616b42aa810f12320a6c7cc410f81b603dc00c8089004a002c7ac895f06e225742848609006224ec999894681ef0064044802500163d6420580f713f229140ae85ad0aaa0f5411b829713ce0a342da85cf05aa043a07bc01901120094005816906e202e42cf806902ba473407b8a8482d30224012800b0b6a4b9c283937e81ef05745488adb26ad036e00c8acd12c605744218958804b036c0129091149100960128c2501b600640b48acd16a2057407b4169804a006465d87630ed61b1c93991bf0235009606d890912c600942de894681b705bc06d895f02d20ca44a98325062a3b64287805104f1036e0b7816901b60224304819b03c625720b7c0cb01b602e40b4805119b905a602880db004a032c66b85230b92337a07bc1bf0cba4a2206dca35003227e4484815d00a228a406d92ed2161036e61280ee81130224484883d23e6251a044d0910032022403089f9269a167451440898032167c12c859f00d24d34060803880d300640608116806300140c740198062210c8958018809b069c88340318062032c02690b504d63e24207852d08ae013c0128ddd20262dba027d01311a50136018925d1212279c03080d9146900c6894800b24ba09ac0188095034a22e4462883d12d2064c59c88d3115e01ec4284031819601446bc8cd6804b02e405e89468033292400c8a8b0466258c9ac8b50803300941518b951492258c11c8e1303a6154c00c8694804b272c42187571ee629249fc927703f2382c5454019817e2d42002c04d000a168c00c8031004a16846438c6518aa036c648853500d2013c63d406989a600140348c7f1772187c36d4069800a0222026c019004a00142d185a1009a06cc0c58bf703ce306c010803f190e2ef462a8bdd18f6036c0348383067232441a1800b18fe02261a78c8a809b00640028bbd188e071462a4031800a168c2d08030803300142d185a1003200c629793131921006600c84d3004a00146488c87177a13bc274808918fe325c199803117ba31cc128825518ee304c0a983ad009a03dc63d4031800a32446438031188e168c2f785a10bd6017410b814fa122275a027c355191500c600285a30b42013c1b683e1036631ec0108bdd03ce0fba00cc005177a0094643833d0016141c2ae8c9709ee0d74018801881ef0c3c64140318b42168c81f800501ee09b4208852104a21a149dc8df5006103de2d082a6809f00fc1b64025804a013c2d185a116120d2c07b82290696013c28385a30afe15f42d084fb262503de02785070b4615fc2be85a104a5013e07b802506ae013a07bc0050b46168429a8c9081c7154c5b240db800a07245de404f800a3242012c005191500666398005800a4cf400285070bda17bc2f185a10bd6006401280cb02e60b041f88f79192a40b2012c019000a009408685a104da367c0bc821f194a013c5f09341227602160e2821b0005013e2d0826d1942117c194834f06ae0d5423883bf193a021464d40258b420b040a7401980320014027810d0a0e0ca42be85810b42036c13682a9056a038c61b8bb7189e052407b818d02d206f40128269056e2fd207bc1cd186d038e00280190b42168c84889d701c603dc00280190b4205bc28381a7146628fc512900b0922011a0b7c5a30bde16845bd8b5f14ae43bc87c86fb151e1c3c8e7911b166d03de9e5904118822f3c15b80e51831038e2d081ba81b7168c2d080f700b2025462581a7190a2322027c5ed0bde4d0495e40198032032c2d08bb1004f42447bc40198196001428383290b46168400c81bd009e025401390d1034e0632013c0950b4201640de85ed0b4617bc2f185eb17e20fc47418255055206345f581a7004e4c1484388bc809f032c2f685ef0bc617ac0278bf107e2039412a8bea809f038c073804f1879006606580050a0e0ca42f685ef0bc616842f5801900b2036c22f835305d62fc41f88c03010e00a4029826d0c620aa415a868102de052460042eb8bda15fc2be85e319761da431285a70ace153ca0183c3279e122a06dc5a100b2025406585a30afa17bc2088ca1180a434413682b50a364ab40d24019819600642be85810b42442c3cc826c8033032c2d185a101be03dc00c8013183609b411690911ef2036a15bc5ed0bde308496540f7987a17b42f785e30bd62f0407b80e7185e0fc20a7c1712409001684880050b42086c116826d029d07360e680e7185e2fd2153c52100b1094e28093128063168c2d08030824f154c54a40058b4615fc2be85a1024e001498941cd8b46039c0728beb0776303207bc0f7182d063602c81cd1975053e2be85811889049e2d185a118a103de5e080e51879036e4eb8bf4809f0954604400d817646ba005c0f7024e013c2d0814f01b6002c0c6800d12620a9c12990190d521c0c15b8aef216224ca15bc14f01ee4e3c57690130015063607b814f24ba0adc129800d1262002c1538a6f122a29ac8588705031a450a15bc12701ee053c02785a101b5053e006893105d60adc0a7800b062e06342534317824e013c07b892f02fa29aa175c14f05d6002c0c692b885d7002c0a7800d031a271c3548703126243bc54c42b78016053c0c682b7049202e400642b79ee62e7c005418d809e03dc0cb81a725ee2bb20a7c0f7024e0a9c0278a9d029e0a6c537800d02fa24cc0ae896f0015) (ReplayFast.packedGroup 6 0x127c293915f04cd00764fb8371003a24821b8c54715820db407f81ef132a508453141578ee61e0c2a99235218614441a09063220a0d8473c83d102ae0e1a00ec11b017e0072048c9c72032065c048436da1222b0a00ed013157a1a948ff82ed14c60c443c081d51eae49cc39d8197132a08c43c18fc3051a07645978ac0800b001400e4365800a0f2212bc00504ad0d7600286ae86a700149b0434d800a2f2a1a1c00509510c76002909a862f00145d2430f800a41a2179c0051ee10646002819085d7001489642e7800a4662171c00506c90676002819c81db0014076424f800a093a166c00522d90b06002868e857f001498742b7800a4d4a15ac00522990a9e00289ec854300148da427f800a415212cc0051e81094e0028cae842f00148ab41e3800a3d720e6c00505cd070600282be82d300142fb4117800a165a08ac8df122e02f447e40f78f061c8452e8f95014d035e1269174811b344c71b80e51bfd00a6014803319e1020e21c8006809f4c8400540198c2e002a003c01901ee013c04182e30526182c0038505018a035c005808d16460d3458c408d822a167c07b80d7010642d4283804f011a002a08ac01901ee013c04182e30526182c003850501ae42d4283826b0016286c1e681c11e7a0a5c3a986eb05921c941e5806081af006407b808305c642d4283860b0526001c2828527164e29142cf8b05170a031615286ea800f006407b804f01060b8c85a850724ba002c0038a43150a167c11980c502b205c44698b8300a249441088b25138a11048c340c5803203dc041826b0147182c14982c9043a0b32003c005003203dc027808305c642d4283826b0c164974149800b000e022405182cd236211cc83580c4814703dc041859b04d6013c005801902e20f6c5808d250146035c08a82f12139045602793a90015035e07b8083216a141c0308b051435028e07b808324ba013c00580510349022622082e3230d001e0d9897f000e020c07b801924ba4b0407b808304d6013c00583db160239a2003c04f12fe03dc041826b189a0064149800b08820344003817108ae33ec735805123c5020e051808301122b2407b804f00162244028851315720c54192827881470224027800b112201440418ac913f203dc08b8ab9017a0c5466b920b06463482041c00501ee022408b8083158e013c0058523093e149c4fc85b51122014405e866519be46d481791c50565020e027808913f2002c07b8891034e0e6408b404f81ee013c9ba80f701122ae408b8083158a028c1428890814702242a98aca810703dc087804f81ee013c2058f8901122ae40e680f708163e2404489f91eb22b2424785af0032069c28585550d463a7c84684e1132e1cac3718403052a4b440b4404f839a020c02780948107020c809861c8107022407b8083157209ac0ca86a30721020e04480f701062b144fc81170b5e0a1487780a3017a43e437e80d7203a1c8423292f5054205942fe83aa810703dc92e826b032a04540f18285010601820f1c1e321f2155452241e38aaa2a1a0e6c08901ee2b1c5b488d31696290c87c925d150902260e68089042e078c521825301ee09fc5228527093e0acc26b92fb0b0507361768089042e078c52180f70b6a28a42a982590016109404a81cd00c1096610b80890aa6078c5218259148a127c07b8a290a4615843a587550dfa1b1c14f89e722c24a0212cc089042e078c52180f70b6a14442a885610e9a1d243938f2b04b2156451a427f8a2215442b087550d8e022400c829f13ce0a3c02a425981ee002c2128ea084a7022411c89e7145208a62ce935c842f022402341f78816173a0f1cb3101124f520e6c285146906f628c804d21890636287800a8317172433240db83c6002a044d013055203dc2da808901b6062c212800b037a2144117818c837b006407b80db031616d421290bd030a002c0de85c90a4619920dec01901ee16d4304843f0b3e172c283819883172da446992411695036e044818b039a036c468803924822d9a06dc1bd0016006407f8ae30b3e036a0dec1f7037a22e20fbc0f7003203fc2cf8167022a2bec9288b18839b270c42889af15f626e20c5cb830b3e1dc47958b8d180e2da2044c18b011200640d092b9150a064e147818f847205ba044c089031e002c0c9849f01ee045413380bd11a206f600088c48327167c2ec86c727f22e148eb88d4831f148c2cf929d0112079c1548019045e3acc14d811f032502260f380f70a0e14b4293800b031e022414d819384fe08220c7d26b1d460f4c2aa8b848317079c154818b045e03dc2da84250016182400c818f118a22e40d08193257222bc4b581a4831f03dc2da842500160636291805103e9062e07b81e7055208bc0c5800b081606cc0d08e5c8317079c07b81b30342148c8f5416f8342167ca134169958e2b2c53285530472118207bd09115d2292206dc523200d022608f801880d30f340054019803220f445c8c2526aa2312012c2f300150066848801901b605a4012806913f100960b784ab004a05a40ae80f70016022406d8f590b6a4b9c4bf850705621afc3968f8f09664cfc83e416f804a05a40ae80db0016022422f910f0a0e14b4a0881f682d303dc06d88f3004a002c0448f5912be24242aa858712ba043e296910e81ef0094005808901b63d6400c837101ee)) (q (ReplayFast.packedGroup 6 0x10342db808d0369103614982cb043206ec13481b50b264f3c046c4a9055e023405e84ac880710440d083ac87f305c421f8293027a3e240dd8c2119c90fde6ad8d4b19dd0fd677284171c4d0fc634983310d7107a6687833503d10e5e2cd8396829f0e440d3807b029d0fbe283910f26250f861998ee6816f16dc05b42afa7aa0aba1ebc09108f62562194c1d324f10be619482f885ef0ca417b433f86520f5a029c32900a5002e19f800a86570cac00543318662002a197c32f00150cce199800a86730ce4005433d867a002a19ac33500150146028800a866f0cdc005432d865a002a19dc33b00150f4e1e9800a862b0c5400543cd8a46002a1dfc41507f1042e20a810a800f10bc00343958862001a1bbc433000d0dbe1b7800682030404003435387ea001a188c3f7000d0c1e21d800684ef10dc00341af888209da036c54700d906ae0099372822314640d540b1847a0d4a04cc4ab113901ee9ea807b1f661d7481f874e80f7152403d847301320c1c24f800527aa0bfc05884110622001c49c81af02221334247850700161c0494943118836123a183c20101320a34002855500ab08e402a4099860e17542168eed06ee10dc04c831086ef01ec2398eed00c20f3c95b848e860f1044776807b08e6001c21690110eee1cec38b830686234d7421c4307800a4f549ca83bf04e23cda03dd3d505e201ec0038eed27ae123a03dc07b08723bb43b9874b091e16bc7cc877b0536110c2169225129e083a17fc49f0b6e0f32178c41100c200149398783180e123a157c4c1000a10b4776841109be00bc1c884730a8e3ccc83c8779032e141c899820084f349d4826901683d339640f48d9a83c3145c00541b184f2348207cc2f1001502d6254904e800b100c00280470966040a002c2ff000a02d4003804701f2103205ac403016a1674002840d03c206c408f935d060d06c60d8804683c310542508005081a011c66680f103c20a5c14d90eb060d07860028d0d081906c6002840d016a0fc422880f382c625ba05ac0470806167405a83110bb21aac8f88005081a100c2ce80b506221dcc3c181b105360c1c11c87710e1e1d2c35f845f07de0ac407984b303a903ce14e829707d2043496b80f1199a31b422685ff01e506c6002840d0996100a05ac0b5060e08e414684030b3a011c0f0870f07c2112c90b8f61269d03ce2b18377011617e41f58a55072902d6201859d000a103414d80f308a202d421f87710bb2291c7fb86ab02b20abc02340f388060014206829b01e606c402344cb8b3a3d1a1ccd0910731038e84880e2872342441c84127a122049a263d09126290c0e8488302814f42440534409a1221022031d09100c506d684881b4898742447c144c1a122492a25cd09111f512ce84893e4895f42449dd44ada1224e6a05ad091016912a6848938a894f42444bd44a5a122499a250d091239512768488b74893342443da4497a1222d1a249d0911505123e8488a3e891742445334489a1222c5a23ed091135511ce8488a2488cb42445904461a1222aa222bd09110051146848897288734244501442da12227ba208d091146510368488adc880742445b243f1a1222e821f7d09110550f868488b80875b42444db439ba122274a18bd09113410c4684889dc860f424454a42bba12229ca151d091131d095e8488a7c83f342443f14165a12224aa0add0911239046684889c081ef42444c24091a122244a03ad09112b501668488950800b42445b2909100b22a5400289730b3a1d5c7b983ac800b011c848800500ea08b45d091cb00b22a542cf87570bb23dcc35b809125322cea02cd091008e0014003904324620a8c078805901ee25cc0ad8ba10c1a04640ac821921f904668488047246203c402c80f712e602e4946811882b702e45a240f7a122016491880f104de01d41168ba12122001400382a910562e041cd871f085605940ad8557060d0016023909107c20bfc644909100ea0a442a4831705fe175407b849f008e410c91882a30b6e001412b809b27ca06bc26693ad081a37aa07bd09100ea0a442a48317174203dc59d83cf03f24e2c288855f0c4a0c4402340f7a12201d402380ff12e61524848807505220c5c5d082ff246203c402c9091021a0aec33880f717010fb63ab87711ee63fdc04842ffa1222d9454a8059008e0a2e05e91fe80eb424402389dd00ea2ce454a4075a12201d45d0828b0bae2774023859f03420bfca0b8b3b1e621cbc4b943e1a0260e421c5d091048e25ac1c84075a12248c4078845f023e25cc4ee8059008e02e415d80750ce50bfe848838b07210bee84882fa819f151c17f80ce87b72db400343cd8bae08e408b43cb86ce00e21e4d1a312a90efe2a983631e5a15d429e43ada59a011a1d4c28f21522eea1d1c54b07524e441d143ab885a001a177c2ef00150e6e9518b80873329f48ff8a32845b08b4152868487232dec02c8a5724822d7a1c3d0ff000d07862cf8770836302fc62441ad8a920a3411c81ad03c206c489b41e38a9610f40f1437989ca13b408b43719da23b2c20b8e2286db08bc740435999d6105c69a42c58dbe0d64005403f861200fc96a843d0a964f9a133c095081602ac86841578a92127c29382c302220b1200ec9f7003a404c55e401d86da0074551811b13ee167c56087eb20221cec312815703b2) (ReplayFast.packedGroup 6 0xa6c94840b7816e0e442a98eed057a032205bc12700da03dc05a80b70822095c1d684a525e502de2a98eed024e01b407b807b016a02dc23982bb08fa07c410a92b5053603c40a485071d4505262a4838b059247ec1bb40b78aa602d43b88f2b1fee1cdc0b480b7053607747cc93950c0e0d7c2b9844303c64aca05bd0110c4a1bbc02b86ab0d8e154c07b810d085a07e415180b7032e090c1248577017a0ac4155853d0ac605241b083cf07a20faa0b4c1e52021049e03680f70236122c21c828b037502de2a48553052a141c99184d12266123420382ed14260d8c1d1406d80da046c2ce80b7003a16bc17040b780da10e459c848a80db01b42cf8127048e0fd414780b70009049e036859f00f6176436382b102b21a7c686829b03ce02d425282bb024e05a417682ef081206849fc80af03e6080402e8397215d05a60d0825d0e06167c2ec86ab266d049e1c884c702d101b60f3806d00f6153400285f3024e0fd477680b78472154c2ec87730eba41e483986c703da1e0c39d850707860ac40cb8b2f02b202dc100412783ce0aba036c06d085a08a4208407b9dda049c0da83ed00f506d60028127057206d418b802b023106d60029421055d049e15c825705f6049c0da83bf00450cfe2d78601089e0e24379833e877f2b5c1e689be836b0ae4093859d036a41e217dc0ff07220ae4809842c85730ae403642e1800a154c03682b9051e118400e901108363e6439d810111f20b82048c0611dda02440b182fa8747110c1ed40f3a3e603cc0008074815b02b41df41f183e211821c2c05119b90d8e1b1939307090e5e2f98142871715242c8831113a23e9a1a2c30910fa0d1416d83a286073b6c71284171da90b065e992f70611077e0ef8335066234920efc3e11a5506b60d68d1f06663b220d6c32b0672348207cc0f91ba905560ef90428137026c1c893c90dc60014248908d00f5026e03d82250b3e00143b987710e961e0c39b81ad014e0554100894f013506b61c58781028a065c1768fc321e612a428380448137127c2eb8549044a16dc04d82ff071606b4146823922664bec16082ed015a02a48758f5f052e0e7c128830302b2167c0a28a9102c90e2e112859f00b2046c3b986bf237e06ea182c1d30d290bce221839484db0f4c030423f9c623c8420b8f1a8227368471381131bb5063e6a384171a9d04fe7668d25065e3b5a07ec65f01d1030e0ad80bf04ad02d61838eed0ee21c3c06180fd027e03f477680c30be201b4183825702360a6c05a413fa116001207eceed0bb21b1c2f8806d08820aec14f8460816b3fcc2b880b4818710fc24e8306816b3cfc0024077847e091c112822f04da00b405a406d851e08e40368f5f03a60a0c14b9231027e167407b8f470eba04ec1c5406d81e2063c0368225060a091a036c0fd01e204fc2ce8077048e0a3c17991fd06be01b4061801e87172be421c42f381e2063e11285d7023e0bcc0028077027e0fa42ce80f7051e425c230818f08e50dbe11c81ed8d8e1a7c0f642fb80c2488424741ed8ede07b2123c225048e0e4215cc5e5044a0e2a07bc22501ee11f415c80770bca0e2a15cc239044a08fc01182b906de089407b847d047e0c5c56b83cd052e0aac361862505f615821b7c28f050603f411285d7047e008c15c9053044a03dc23e823f00460efc182cf9f019d0ae6112828f047e0c5c100855522060a5c11c828301e210ac08c40f78472089411f831701ee0014140c28f1a1a0a5c141828101e204040e993b4847f089439741cf8b5e073c7b091d482d30bd41cb413f80ee04fc100855520761d2479591050896125a09fc13f079a3bb40719078827f175c1fa82f3023608941d6828f00460ae48578305047e05bc208407782020a3c18380770a4a0dda03bc3f50bae0a3c1838169044a3e740038475027e43841fc8f5f047e0dbc03b43f9851e46741b7822322950fd6112811e876b116c0034225851e08921b9c0511a990ba61fa8ee085970c1c080828f05960f6c003859105d20dca170c54106be040418382e106ed0dce2a4842928363e4426742e1851e040429242cb82020c1c1ca42c986e60dda15ec51907210a962ce906c83c703c41ca41c19a5a3b4c1978ede8133026445140d181a2377a07cccd7065e375a068c0d11baa3d2c6eb833519ad034619683251bad023604680d12252009a068c08d054a0b2407c88ed004e3e2423c81e301a20b840e082bd0595078e04682a5059203e44768027079a3e2423f85f303c6505c81685530ac21d2c34d83b50342025421a805100d207d410f8d52876b009c88683f883c7023420640f9811a009c7c481e3076a434481683cd01f214dc0348435213a0fe692e811481f30094144809901f202e449b42c9811a009c92e82c8822b04540d242c9811a0fe401383cd0c1a09ac20982c9052223b420a8afd21a20fcc0d98cfb00a245cc04a4415a8060c9410f8d2d1dbe014409a4413811a0a5c013826b079a10349ce884128063e8a206c3cd22fa47b481643f9811a009c306826b1e0223b4165cd1500a2025459c81a4854b023416582a48317009c8688f89030a07840c542cba252023401342a5804e3e240c283cd031506d62888200811b0a946b8826b011904f625e81b2811b08b40b8860d05260b2c057843f027a087c10d821907f230840dd92ff0826)))) (q (q (q (ReplayFast.packedGroup 6 0x2e002800b02b205c40a1814f022242d414980090b3e182c92880c5001a31e484a814901d50316002816916224dd40624169a02600220a7c143034a002c0ac80090b3e49440a78005052600242cf860b18f222b20a7c005216a002c0ac82930012167c305800d20b231e484a83d3029314b41db40c580a203120a1c00b02e2082400290b50a0e002c0b88009028605242aa88dd273a404c46d4149808a00220a1c009051600e2088d1f3001103ae004859f051603ac01c40c5818a002c0b881590012349405b8039079e495a075c3d320b103160028f89018a0d5c85a40c5800a002c0b884b481474974002408981323b32005c0a30009002607580050016031450b8089001202548948061050a06549e240c5800a011c0448009225201e40304089800a289c0058a190012022417a9375147102260028009225201840058a19079e3e2485a800506aa0d5c801408385123f8a00bc05102910026002826b000a00240658f89081e023404a801180a2335a004c005012a3e24207800b052605c421f80eb1fd6061490383df00220064967800880230c7c5e8920b2215002e0028f8900160044062840e8023001489480610022002c26e917d033d0046002800b0c1644a417184dd001a011c51c89e509be25f2006c0890009002e002800b00224dd400280952252018451c8a2d001a2432008c005002e002c9c7917d147228b41e693550022401a00bc017144e28bc18a808300c2023404a80cb064a014466c40838892053a00bc017012a014404191e5121d020e0028f89081e02340658315064a336200bc59d27f20762005c00500160254065912900c2005c075814301762ffc08891e512fa461c18d8082828700140ca912900c2241c8a2890e81d709ac0024017800a002c482826b000a289c04a912900c206548108a2e801702540f0800509563e24207843d01d6002c012801681d700140658143230d005e99d8016801700147c4840f011a011c867872b0e663cac33086e10e06100451380510b5e154c075800b080a18020b2ccd70666375a0b0c03d0615056e002817f06d617246a880e51c1d055602883cd1aa1053e1e993f0828305040304149879a337a0a1c18b0ccd041e43e831f01e6006c08341299cee33f419d8e72824f0cec1968d3e81c7038c19e8337066234ca071c0e31a7a0cac6a241219e220cbc6a841198cca1a2419b86b881ef0fc433240f381e603dc08c81210676063c67641219dfa105c7154119867a0cdc1ac40f781ee0cf419b8d3a81ef353c19d8f0481e70fdc7168339047d038e19c83331df501b6036837080f7077c03d8edc8013050c004925a818f031c8ff82088193040496b40c7851e08e42ce875d0ee23d5c39d8f2b0aee15cc13c8b9881870a3414783ae816f02f40df8836816b144405980b703b202d489089fe816f001428383cd0a3216cc01685cd0bd202dc4fe93ef147240c41908297250e27aa05bc519016a00742408b40816b4484094811a816701848f98038814f0a848e2409ba6ba0692031c44b00c50246a09821680f70cf476b40778236031c1d34075824205ea036c369065e0c0a031c447118d00be00281b3005d0166034900680af167c1e99006805f3e241b64027864e0b12011c4551dc90046046826c800b001424784110022008c046935480470bc4002c027000a008c061802e800b00440aa80050b3e3f7c02b4005800a167c008875d02761172002c1e70009009e011802723fd015e01183ad09863e3408c40238022015c011822d00da42540a780ff00c60162036c0570046089412b8063817a06ea02cc03901c6017c244405780460894017c1030731008e008800507ea01dc07b808d079a068412483b90d56015c0714005804600142cf8011011a1dcc3a5855320260e4402c93f920f2158c10083cd15ae00ba02cc59f002202343b9878328420e6c6038118805f08241e782ba80473bb4204401180b2004403681650872129c2ce85d90d56075496683170136122a008c06d005e016401180110b3a01b41eb40118b3a00142ec86b70ee61e0c03185530b3a176435580bf04921d7439d867900ea0a6c0fc9359028a02cc11a86950aee00cc29e82d30c3600443358697030215cc6568c350ef501d62ce8f990ae64d62031c00502b6029c46b829b256a085479c860701e2020c1af82f2804700142a980590b3a01b43b987830e9600bc2b08507079a008c031807511ae297456b85a5095d018e02c859d0ee61d2c3c180230ac615841e685070d7e00bc031845708ca297415582b102c20cfa011c09b0045018e03685a524ca065c3c0809080b300bc002806d023601642448553228e0e447769079269a141c1e685a5007100be002802f0aa6018c04d83ad00da016477684031e61018e08d8257094a075c9ae402f80f600bc036815b092647940dd402f816a16747a380b5000a154c2ce87570dfe3dcc14e806d0b3a0f5c04d837b00da00bc07880b707ce018c8048074816f01b4808873b0b3a1dcc35f80f30b3a41cc1e883c5056202dc05f80bd09320faa05bc3ff048a15dc29c402f852e01b404d802f09720c1493c402f852e1674194802e816b01ec036848b02ca026c18b80570d3e09f421c407b80da16743ab8f7326ba0594966843880db0014776812700da03dc03d80b5016e11cc15d847d052a) (ReplayFast.packedGroup 6 0xfbc1a04037800a16d401b4065800a00840328094806f001421f8095004200dc032c051079a014e6a885c91a9900de00280090c12102c1bf8425090a27fc1f78f6e8047002c4824021800a01ec04480211cd2008c295852d012a069c07540239dce008473481cb1a490086002800900ca02240108f59005a028c610917703ce38148178ddb1d56080c0bc8c231b4100860328c21000a02240118ee70a5a381400285b5239245dc0cb806501e2022464f807b012a098c2ca823924920afc0d28021006e34946ed8ff91b42020404781531f72014a011c00500ca022464f807b0a0e12dc2da92f1014630841ee80230bca0c34703838b1ade045a04ec5b500090196002808900f6025406a80d90146079c146809d0a5a03ac0d38e691ed206dc0108037007634946d08113010201943b0805281d701ec4718eab0aaa087c774409d813a0364075839301a903ae773807b0112164c05189d107b9036606a8239000a16cc044852b0b9a179c7ac8e27004601ec05180d504de43a414383b50b220e7c12d8e05012e053407d8ffc813b0014044809d0b663d6429585cd0046179c18883b4813b001406a8241003616d405193830ab602747748ddb0356500a06ac0d51d56001410e821b22d5035604480eb0046002404480eb00f6028c0d281051c7e03546fe80d905363aac10e8ec481b3002441a80d911250416004808902f203ae0fb800481ab0a5418391e08113022477140d187420ad2044c40f00f60222011c07b00c6008a067d1c501d645ea03dcc9f1a4a033c06a8d771dc6034443e813f238a45ec03d80eb800a170425d82a081a3034471f80d51aee3b8c09880eb08e20ecc174839481d7033c2078ee281ab308406f80a91dc600142da8c9f047a045c0688e3f019e103c855847108f2001c174887d027e12ec96a40d181a23492067cd25019e38fc068c0e706d630bc6ed40cf80120014771840b02f1024e2e780048113001405180931bb602242e740a38012126a049c0050196482c3048c9f06ce0adc86d8ecd0132102c7ac802681130014004840b0c12327c755822f0126022415b81728127002400280af081e182411781e7011210f4820854b04ce105406a92f68113001430486b901260d9c18480888127001404a841515fa04b2046c1b3079a397a043c009000a08bc75385c91d69019e61f9058802340cc43e831f05ca041c1d5400b8016019c008803880cf00140058067202622f4087859f079a41e42a988c080b30f3402c40678012002c08d815d009700242cf89590235002e0048005023602548df800b0d861b1450b86250e4a013c0258f59207a28ba025c009023632dc01c400b8012046c00582cf1459002e00583cd0a223c62005c0050012046c8df86bf02ba002c025810f0a5a05ec6218772809700240028547023646fc360868d00a207440cb92f7019e28bc19183150361010e0028051002e335c2e48cdc8017002c5a080050012046c51380110072182445b80b91fda46fc0ea8a750d7e26b40188150802300242cf934d0235002e51388b7034e02e491b4009800a09ac0028f8900120234207937501d50026002804b0016032c021800900ce0f9c049801122520ff487c86fb0e0a3cac331808701d24974104815f2486246a043c0050016032c0518dd701260044894804b080a021a051c0051f12002c065809300220d3c85a4093800a012c03383e707fa1c14355925d0889019e002804b0016032c0218f89014622fc049912900ce0c5466b8dd7018b2f9c9b78dd50672376a051c0050016032c0089129012700e4025800b01961124043c45b1bb9012e00280430012012c04981d901460a4492e8a7520321a8479580868147012c02181d9012600244d681a10aaa14441dc40938096002c00488b701722512025c00b0012012c05e813280970014021809303b2002c0658009009614448098ddf0a5a2322025c0050086024c0ec800b0196012c29685111bbd012e0028009012644a400580cb0b3e3e2405181e7216a141c1ab834f06aa376c66b8dd71baa012c0fd86bd05a21b5410286cd018a37040d38fcd160a0be2062c00b01963fc46e640a38016032c00481b3076e3702049c00500123e24207808d0205021e002800b0196182c2aa91ad1bc20a5c10f82c6808700149ce81950016028c02180c501a205a4043809307a639a4002939d0012167c30581b3052231e2049c08d0012024c01c40eb801604b400440d1800a03140ca80a300864e7400580d101d645dc5e18c531baa0ce466b40eb8016032c6e040d1800a42dc9ce800b1cd21d7c0ff40c5800a028c9ce8009034e0314068810300110346004859f20e229e2062c0050012069c051939d0016023404380c5017e00e406c8a78818b00140058009034e4e740468087032a167c4b283d3256d021e1e480088087010c0028fd91f11019e005808d01960342021c00500163e2415483e308be02342368477019636dc6ee8cd70296010c0628dd701f20ef499a820500ce2fec5b582dc80cf001400580cb011a3e2466b9335274208146db808708da37740a5845f055236bc6c0867b02da36a433e863700ce0dec7b580de818b377443e831f1bb2006c172810522820eaa036c06d0729002e002925d001500362d685af03b1002e00282930012167c3058143029e04440058c7914e9)) (q (ReplayFast.packedGroup 6 0x54c06c83e300420224a0580968243048422d8eea8243110c2ad8ead043a3b1a04bcecf0672349a044c3331a4d010675a804103e1019e2ce859f0045010619781e4806f002c4a6401f849a0de2007c00f006e103c00f403d824204a200fc0670042003c35c81d7012e007c0a6819b22f60b1427182a109de0eec2838373007a02640448d1702fe010204bc00f00ce025c09880670042003c0eb801f012e053435c80a6812f00dc007840e806f008400781d700ce1ae40a482010142032c90580370646048409492cf22f64cbc797836501fe25ac09b80d503223af406a818d03d207644c589d90056025a090c127024104a669b8f07066a3bda01bc021001e08040508067029200dc90592cf06ca058201bc067178e032c09481df006e174a094c021001e0804050806701960eec09481551a6e072c783415582aa026461480488403003c033820100421ae40eb8203026304c4162420382920534053d17b0976029a100c149033645ec162920b063d03362cf805880830eec06684f5007a010404c4131a4160c8a044cdbd04010196013811a807b34dc20c8e96804f00941778130803f00840a5803b00ce003c35c920b1a9a3c7c19a833b1e1a3c0c01e932f270a49248298324801f0224033800f0d72007c01083bb0196482c67e80650296345c06a82b721b6008406c80a1004d08060108e77014239d2061c1f90091022600780888013002406140b5801202d2048c009012101de004807682d700240b5400585820012087c10f0009055e0ab800483ff4bc400241f98012266a0fbc425000905f60be800483df07bc00241f5801209ca0d1c1a3000907c60fa800483d707ac00241ed8012190a0f2c27b0009066e0cd800483c7002420f4175801205d2055c0ab0009077e159800483bb00241d741998332001203fc07f0009075e004941883a3002489f41cfa15600120e4cafd0009071e00493de837f002489341bb80121be20dbc009234d06d6004892483633bbc00241aba17a00120cfc009090d06560048ff4831f00244bb418b8012223a0c4d2f900090606973800482ff0024971417ba2d600120bcd1bb000905ce7ac800482e34a04002416d925200120b4c2c30009057e903800482b7002456c4153931a00120a7c40b000905362e580048297171400241498c1200120a1c5b3000904fe0048ad08237002408d4133801227ca098c009154904b60048172825700240bd41138012222a088c0091129041e0048834820b002444940fd8012226207dc00913fd03d600489fc81d7002444b40e980122b5206ec52700090366295800481ab002411740a38a5a0012050c5c90009027e0048848812f00244ce403b8b8e001200fc089000a14b400f806519f9007e04f8d16801f019c01d800f003e025c04fc021001230bc817941901420874134409780ca39440e48e76803f003c73f803b03923af2007c03b00ce086c75e800f0396396c618877f0602152400f90af064e0d6a01dc0050042172401d809704363aea04bc0050042172474d403b80ce0714002852d004217241dd8e74803f30c425f82fd000a062401d801f0b6a0a82033c00503fe019a040c0091399019e6e78cdb1bd2086c0e48dc6806f001430486b906cd00d6005894a803b002c41c40078012008401b8035000e007408d802308be3bd414d89e304720a3c1418101088e115478e401d8012001404a811b02ce008c22f85c7196a1ca436382ad13c608e414782e30506285c0788101008e111c8d54007812a00d40038037012e0f1c033815908d21c8439490230d8e002400e82ad0101025e0048037006a117c04b840f0146007422484630e421c8c37e870b013d028e04b829b01450206004809508be2794047890702f60202051c095196a1ca436387230e161c8481186fd013e279404791bf120d027e00280210b9216bc2248f6d1ffe0bb4189835a812f002404a845f012e0a6c0b38cb51c8e1c840bd902308b6023c78e844913c9025e004845f003a112422d8f1c811f08e496b80f120de0402040c15f017636e201ac297006e0f1c00480950c4e0072003c095001200dc003829708be0f1c06580af003a289c65a8f810e420c1c01a86fd245e0ed2003c009012a032c0578037000e111c7c0846302361ca40b386c7055a278c11c828f039e289a003c095019604340578037006a001c03380810012112423187210e521bf43638f8d23ae046a040c0750536059c65a8e170e4603d407e407580120072033c009078e39140b3801c800f00d40658307021a02bc01b815908d21c8439186fd0cbe03a4003814d012e0b7c0338669078e3f5c06e4007806e117c0ac84690e421bf422d8e2f000e11241f283fd144d019e004803708be025c16f86691fae43642248f8d08b6046c66091d2806b032c1838021006e117c0958035013e01d495e80671a9a39d472380e51c1a09546de406780ce001401085c9010233f403280898436345a040c0e501be056c0e58df880eb002403a407b801205e2032c0651d3a072c6844065838e07146a8403780c2019400280370b6a1824205837f084a0fbc03d843f24de4be203dc0050046102c304837f0b6a10941f782a50acd014e0028053004100de0048005012a16d408d8e53006e032c47f80bb000a01ec1e681ff1bd101ee00280090c12102c1bf842513fe) (ReplayFast.packedGroup 6 0x3a02020c00101ba1b940a5806d008206cc06a80d900e604b415a839d00dd01ce06891668083000406c80dd061201b40d980d50a0e01cc80f804080e7036406e830900df000c2778e8080db00040a5806f00da04b2037c6e5056e04b2036c07b01b20374184807703ce01bc0e1806d09c601ca03bc0d909ce01ce1ef800280db44d490f806c80df0a5404e821904460884134858f02f207f4740406d81b201442698dcb225e076c685406b84720b32033c049036100f609580cb002607744768db48067008c80980348033002c00c803302ba0ac435f86c70dfa3e340378423147100ce06a809523fe069414682128033002c00c803d012a00cc9398781028a1d2c1be809902e640f44714033829210f40ce81a5208a111200cc0cb001606cc6df804902ba0ac435f86fd1f1a01ca009c0010196075c0f380130032008401980d500d6019c01ec03d001501ae0fb805119a9019e0d988f71b7d00f60ae93448067004c06581e701aa04ac6da81d503c5008604a801303a90066009811b003202540d0820700e9006608d8013019600640d082490d521c0c8778074803300040f381d700320084019805119ba028466f403382e6043c07d8e9f01e9008628381810799006609581e301aa36d2009c12100ce00648168013012a0684a1081a504720084859875d0ee605bc2bc87310d7e17cc1588077005a43440409328805b48240b44021a05a019c0b983cd23d9004e00c902d03ce019c009802102e643441f98051079a45e499440218002075c06a81f7003701441e681f08033210403393f88027474c0a0400380020b1405080e3007900060098001039e02240a780030a62037c9698019011200040a781cf000614c40e191350456097a00cc0890002053c0e780030a62061404e84ef09c6139c0b691c921ea08740194003800202240a7814903920c940008149039206140018089029e00641b39403082a413a00cc001039e00642628149039202240a780d50ab63ac400d80511a29006e06a80951cae06842a98fce803300040a481c9030a073c044814f003206ac06a8d1502aa021a00cc0890002000c057814f00323f6400d910b280604d40e0821f1d51006e06f8013800602bc00081cf0112053c0a480130036061401681c9064601f418681ad097601ac6108021280611b47ec8477027201b41c7906680fb02741538227016101ae00d80890002053c0a4802d03920c8c0e784bb0ab60702016d177005a43d410e817a805b02240a781cf038614c2001c001011200b4035920b029e0c7c0448001005a000c03580cb029e061414a917b0032024404b406b8112053c0e781271b82335c0428dcc805b000c00081cf0112053c0a481c9030a0d9c0658cd7018a03e40b284c50042156c23693351e52374a001c00300010056173913d035202f41ec4003839e02240a780d518ea3734067920b1a2a3a9c197831f1d51000600a8001025604a401680d90196000c09b80b51a56039c7204003812a0054809800280670bac12f4015802a0614019809d04be2f6c175403383860002014c9750536063a00ac001025203640ff85e90bce071c11581c304ea493a001c0cb0256066a000c0010956024c03d800322ee40bc885820a8007024c186807b00fa02740948089000202cc1ab834f030a00840018e3b19e638cc71e802906fa0b446f88b6b2216043415084f51b160e0c5e286391fc21b3c0fd935505ed000e000809d012601ec0c2830d002a33846fb806b06fa442c15084f5041a07140014015811204a4000807d012601ec05983570042022c1a78ce3028e005404a81a71cce399467d83b11a520dd43154015828e022404e80b306ae0084045834f19c6061418680e5221644c400a8d21054200cc03583b109ea079c6688383030d02ce70184270182039405940c1895602540d383dd1cd902cea048d2a8127027400084ab030a0d0a03ec12901120004176835503fe179c2f4807d183a06fc814812b108205fa03ec709025202241aa81ff068e0d44000807b08b60e3403e8231047608f411c91c522160254049850910823d5a049c5e90bce478408584f909e60eaa03ec09d270501ae25581f927c1000603e806b001a0004049819108923d32049c11b050a154c0ad40018322112400091db0ef501f6030806b01820274044840f0072028c0ff85e50bce156c04984a31ade01f426884c9032e02cc10d811d06964254104826104b6116c70440b38b22027413280d318420ed203ec0610b3e0bb47ef8f6c80d7030403580b3118d01ae00681d900ea0274044840f014607fc2f385e9018e02540e5818b00d6069403e92868397155404e83d5046e0a5c13081a4818f022420780a3001a076403a809d02ce031c8f9855507aa08dc14b826114e9031e0ff85e5001a076403a80890aaa2c5411b89e50ab6390c0958613059607ba060c0c111922d048f98a388183116c0e5844900c200e446d81410182031c4b241cb839615542ad8ef0839707645298b9701d2238c57d8b5a81e703cc1ca41ad8a6212ec0d6419b836a47020c8c55b0b3a476c651417f83ea36da0b0d2d7019203c438f4155865e3aa20a9c319036504de0958ddf010236da098c0251eb504a62078088824f4724307831f01f104860db816b08de046a04bcd151d520cbc75340938aaa0e02044c0930242))) (q (q (ReplayFast.packedGroup 6 0x5340c08001000602f405c80af002e00c40078033010e01ba00bc09d0302052422f859f20260f3402c8b11126e19941e5400f81fe410490c847f02a5001e0008003017a046c0a081670095000e000800700c2000c01181e30176029448340038006001c0308297002e003c08d802d02ce006a007c003000e01840078016803708e40b04017852e01d4513829b02ce2794020823925ad001e04e8181079a199404e818102920004003811b017601440b5800b056e06ac1848026800f19940a4809d029a0604001829700020a6c00d847f000e01a4029801713c20adc00540538292003408a80310869006e001829b013a060414b8001015e339c610801b001a43ac08a401b9286002a00bc28f00cd000e000800300c2005c08d80751f6e0384818401782ce40c47a3859d144d003600988ec800702740c08051079a346c10e8d308003005c04c8003051a175c000809d0472014c00d8181001a4ab418783cd008e4f542ad82971e2e429c1998d5c8037000400b801b01f628bc0e893448037000402393d50132000c1468054802f000404c8003002e006c0b9806102ce0014035851900e62b5c51682d7147101ce00280010132000c00b817300c2006c0b3806b0a320a3403e80730196084c6da407d942e28b49ad81510e4101ce0b3823900e64d6c1e787210c4e1bf414b9089019101ce50f8f7f07160bfa035c09900060a341098e38802f01441e6807d00e6005c0418d3c802f0f34028854b002e01ac12c80ca80fb00142a48157093e132417f820f01524cbc673400380020274001818100c2006c0b3802d0b3a028422c807c805b278c1908a268037000404e811b0302018403a800fa7aa0a12001c0010132000c1e6800f01120524028809700e6009a007c06107a60f8c0074003800601441e6801b00f633da00dc09d0292053404c80430036032c905821d052a4abc18f809722f6024401640038002059c030814902b2026402180852416025c18483df063e000a04cc00b000202740c0809902364d5403a40a1a3720ac204cc06102ce4d148908a26802315240a4809d029a06042eb803104720a341298157042e11ac13b830f08960042013c11b0cca34f415b8026812f0f3400b8665012706ac06540018002040c08d400182060002045c15d016d021e0cb81768003021c01c809d03020004005c0d5003500060008087007202740c0800b0a92036c53c8b4100562d72005c087007202740c08051079a002c21f82950cca057a005c0cb19bd00060438039013a060411c8001001605f4044c0cb002d002e0a480310302152406d8035079a014400b800b07763402005c1a716220a045ae40018472027406a800b051e014c000829705561afc7c78249032e3412005c0130015021e2cf91d2810b0f340288d1b002e03541ae80ca802302140088f0f067a350a042cf211ab60ccc78a4077829200c2039d17b19bd01c618a8074800329b4000406b83460002033c1eb0001014e16a8000805f052c000401f81420002002c00100a6001405080d901ba007c1848eb50002001406c801f01ba0c2403b805301423c2401782c509de3a6426980d51d4a079c90f8eff0a76076a029c001000a028406c802f01ba007c18482c509de01dc02983391a32342c6ac80d50432079c688921f030635246f786e92561014e00280dd01b2007c017850700a6014404c401f8002001405086e500020014050801f00ce10f40a5802f0375019e00f812a8017002c478401f8002001406c80dd00d64b540a582b7037202840a180a700ce037c00f406781aa019a035c001000a028406c802f058a052c15b80dd10fa054c1d2812f0246000400280d9014200bc16280d501ba050c03582e5049e073413f801f04960c7402481a51c3239541388e7080d7001406c831e805f001406c802f07bd00ee01181bd006900be0008005007601ac06e80a1038600ba035c001000a03740a582b724323f448e486d68077000400280d907c610f4241814b0142067a014d013107d00160148195000900b61ad8002800b01ec0028029028606042388479005a00ec1a2806b10fa03cc03883ab06a60c7a038cbcd021501ae0148143030211e4016800500760d1408c806a807700a40168c57007500fe0398d04807700a40a18181005a21f423c8471000a04640798175074a00ec08481250a9a05e201dc18100d500b6000814300520604002803b000604b401680d501ee035c1a681c31a0900b69af8309056e01c401f8bf280230cc419a8d4e800b01ec0008011093e00a40a18159030211fc002828f05aa0bfc96182e508cd0016000803b028610fc0c08005005a167c4ac811b00ea021402880bd01de197437e90ee810b069404f942101f9001624f93690a924bec07f80f705b60012016c047005a046c4f1802b144d02061e68664805b16743bb85d90e061b1c03e83e71eda00b41778547026600ac4f0407d856201d202dc05b0129004624f8029028604ac0f6818108e211e4008829880df002c011811b2572245a036c0ff07764862020c0f120a20402014c143029a052403d401f81b201b400f801311da0e1200fc01f0082037403681b301aa036404e859500de34bc134807308a63674028802919f101ce000828f05a901be000806d01ba06cc06a82511d01007e00086e500da03740d980d5003e) (ReplayFast.packedGroup 5 0xeec15b818f19fd0056028808a802300042838555008a000a007c02f000100368098003801e000c00680070012294a006c001003e141c04a805127aa07c410f8d588007000400680a3000500368be93f880070034000801f09a614c475f800d0002007c288800300c2035410f8cc7035626fc0114003801a00440c68003012a0f4c2b28cb4802714c400040118002001c8be850727ed003e00085070b364f5483c400d8aa2011a004c0d90001001e05180008007000c00085070146037407d8555008e12542b0874d0e4e01c4871400381ea046c0008003004a036407d82a52079000e07a80010006036481480fa800703d4000802f003e141c298800500061d2c027856702660f0c1e98af700c1000e00085070e5a1bf4258857507f6046a000c0010006001c004800f0022025408780d5079a0b64009884d07ce00340cb885925fa00ac417803f0349003604a92b91cbe06946338f9f205e3744006843f02fa0ea409e8101015a05c2009c09d012a004c0d0843f2572397c0d28f9f075208e40be8101015a04f408b4011812a213c00981a12572064c0d2400f8002000c004800f002222dc0818094802322dc04a80bf1076043c04081aa801f000c00480070002003c08783cd0cca06ac816802b00220692007c0030012001c000810f079a19940d580cb1ba200440d2821d05363792004c0090002035401e80071c2a047c04d40098002001c70a81e70ee61afc9ae82b105560694004829700cd001e00780010006005414685d70a92025407e8007020a01d42a9811b07ce35b43ba92fd00f20bb41e181071852044a003c15f00fe01d40038276802b046c04a81a5013a00540c08075079a0f9c33281ab036e108200ac015022603fc0db91fe802b041402f855301f9003e000809f1c2a02543ae87710bb204ec38786ab03424fe40ea8af91282004c0f9805b01d602bc0e985790462017414780051ebe0e1c60a80f100c61072003c41b0225000e0008095002e00740078003002a01b4003401d802a000c0008e15012a0d240d2828f003a17644ac80c306dd00768098854802b003c0018001012a00740a4811b02220b9c0d28233004e027c87680eb02e600940f08014804f052422081e7052a152c05591c7030100760a4800f0006000404a8027035e0072013c001013a060406a80490119007601881a4801f000404a800f002f04441be851926ed003e000809d0006385404a8d0d0eba1dc49ae9013052e189438781a5116222f4027808f0302236a003c07b2081000e000801d012a000c05f8e152026044400c81b512b1000e00080290129000604e80070302002c04e80070292)) (q (ReplayFast.packedGroup 4 0xc848188a7b052e006a005c011000a001e00688e2800b001c000c00f000a000406e80030022002c0758013002a22cc03b80ff034a210400c4015819a000a009c011000603ac000801f0a0e167c42b8021087e0662005c00500060144007800101ba141c008800b006e004c06a89b3042206841198cf914f60f040be4013800a000406e8011006e000c2cf80ff00b22c4a005c00b000602f400780050002007c37280930085003e002800101ba000c2cf8011001e04fc01c88dd017a00540ea805912ce273c07f8b2c801f0004283805700050016002800d0026000400180bd0a0e167c8f688e4800b00340008507000a000c00b859f00b2075400e859f23da2cd400781af151900762cf91ed13a900666b9829e8027000c2cf80010a0e00348f68b5c801f003c0764005801a0014001803521a2004c49e82ef0d49004e00280350006005c2cf801500b222c2002c01d000a434441f80cb008500160018017003a00d40098015017e001401181630032236a011c003006a02fc000801f019636ea00ec013001e0074000801f0006001457b83c30076069c0008507004a42e200ec0010a0e000c0d3813100720f4c0de4017801a044400880e90002007c06c8051002e01941848d38802f004407480d9003e003c028811b000602f437280430196) (q (ReplayFast.packedGroup 1 0x340034003800200140a7811b006e2d6c21f8003037a01341e186bf24060622006d1f30005002e008800b03b200349208002801b046c01b803902ce) (ReplayFast.packedGroup 0 0x100120014008800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28616 : (runProg 6 (evenMask 217) (s28616,get4 s28616 0) p28616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h44 h46 h54 h56 h63 h64 h68 h76 h84 h87 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28616 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4539 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1113,(R (R Z5348 u90 90) u117 117),Z1113,Z1113⟩,⟨(R (R Z2162 u44 44) u46 46),Z6134,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7238 u24 24) u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4820 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1495,(R Z5554 u107 107),Z1495,Z1495⟩,⟨Z2499,(R Z6508 u24 24),Z2499,Z2499⟩,⟨Z3472,(R (R Z7584 u24 24) u44 44),Z3472,Z3472⟩⟩,⟨⟨Z635,(R Z4940 u90 90),Z635,Z635⟩,⟨Z1750,Z5680,Z1750,Z1750⟩,⟨Z2663,(R Z6804 u68 68),Z2663,Z2663⟩,⟨Z3712,Z7806,Z3712,Z3712⟩⟩,⟨⟨(R u1 Z817 1),(R Z5201 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1931,(R (R Z5812 u107 107) u117 117),Z1931,Z1931⟩,⟨(R u121 Z2953 121),(R Z6922 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z3881⟩⟩,⟨⟨⟨Z35,(R Z4659 u117 117),Z35,Z35⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5368 u90 90),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6248,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3328,(R Z7348 u24 24),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z421 65),(R Z4841 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1574 u23 23) u27 27),(R Z5598 u106 106),(R (R Z1574 u23 23) u27 27),(R (R Z1574 u23 23) u27 27)⟩,⟨(R u121 Z2541 121),(R (R Z6554 u28 28) u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,(R Z7636 u24 24),Z3563,Z3563⟩⟩,⟨⟨Z679,(R Z4982 u107 107),Z679,Z679⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5723 u107 107),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R (R Z6841 u28 28) u68 68),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3759,Z7846,Z3759,Z3759⟩⟩,⟨⟨(R u20 Z875 20),Z5245,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1969,(R Z5848 u117 117),Z1969,Z1969⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6996 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4746 u76 76),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u121 Z1280 121),(R Z5390 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2394 126),(R Z6334 u44 44),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3384,(R Z7451 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z461,(R (R (R Z4864 u76 76) u106 106) u117 117),Z461,Z461⟩,⟨Z1649,(R (R Z5621 u107 107) u117 117),Z1649,Z1649⟩,⟨Z2598,Z6677,Z2598,Z2598⟩,⟨Z3616,(R Z7730 u24 24),Z3616,Z3616⟩⟩,⟨⟨Z703,(R Z5008 u117 117),Z703,Z703⟩,⟨(R Z1843 u44 44),(R (R Z5755 u106 106) u107 107),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6865 u44 44) u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3806⟩,⟨⟨(R u91 Z958 91),(R Z5283 u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1997 7),(R (R Z5990 u28 28) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3105,(R Z7085 u28 28),Z3105,Z3105⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨Z265,(R (R Z4787 u76 76) u90 90),Z265,Z265⟩,⟨(R u91 Z1389 91),(R Z5511 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2463,Z6440,Z2463,Z2463⟩,⟨Z3437,(R Z7521 u24 24),Z3437,Z3437⟩⟩,⟨⟨Z547,(R Z4887 u76 76),Z547,Z547⟩,⟨(R u65 Z1695 65),(R Z5654 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2634,(R (R Z6754 u28 28) u68 68),Z2634,Z2634⟩,⟨Z3658,(R Z7754 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z772,(R Z5032 u117 117),Z772,Z772⟩,⟨Z1874,(R (R Z5779 u106 106) u117 117),Z1874,Z1874⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),Z6885,(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩,Z3858⟩,⟨⟨Z1054,(R Z5329 u90 90),Z1054,Z1054⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6062 u28 28),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u126 Z3199 126),(R Z7136 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4559 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1119,(R (R Z5354 u90 90) u107 107),Z1119,Z1119⟩,⟨(R Z2212 u44 44),Z6174,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3302 126),(R Z7256 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4826 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1499,(R Z5562 u117 117),Z1499,Z1499⟩,⟨Z2504,(R Z6516 u24 24),Z2504,Z2504⟩,⟨Z3505,(R Z7590 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4944 u90 90),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1759 u106 106),Z5696,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 Z2667 56),(R Z6813 u68 68),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3718,(R Z7814 u44 44),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z840 65),Z5229,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5821,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z6931,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4695 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5374 u90 90) u106 106),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2336,Z6268,Z2336,Z2336⟩,⟨Z3341,Z7365,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z428 65),(R Z4847 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1606,Z5606,Z1606,Z1606⟩,⟨(R Z2556 u117 117),Z6576,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3569,(R (R Z7690 u24 24) u28 28),Z3569,Z3569⟩⟩,⟨⟨Z683,(R Z4987 u117 117),Z683,Z683⟩,⟨Z1818,(R Z5728 u117 117),Z1818,Z1818⟩,⟨Z2695,(R (R Z6845 u28 28) u68 68),Z2695,Z2695⟩,Z3764⟩,⟨⟨Z882,(R Z5254 u117 117),Z882,Z882⟩,⟨Z1974,Z5890,Z1974,Z1974⟩,⟨(R u57 Z3020 57),(R Z7043 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4771 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5395 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u63 Z2407 63),(R Z6360 u24 24),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3390,Z7481,Z3390,Z3390⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4870 u76 76) u107 107),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1655,Z5627,Z1655,Z1655⟩,⟨Z2607,Z6705,Z2607,Z2607⟩,⟨Z3620,(R Z7741 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z713 7),(R Z5014 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1847,(R Z5761 u106 106),Z1847,Z1847⟩,⟨(R u126 Z2816 126),(R (R Z6870 u44 44) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3826⟩,⟨⟨(R u20 Z980 20),(R Z5288 u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u56 Z2038 56),(R Z6004 u68 68),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3117,Z7105,Z3117,Z3117⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨Z270,(R (R Z4791 u76 76) u90 90),Z270,Z270⟩,⟨(R u91 Z1393 91),Z5521,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6460,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3445,(R Z7526 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4896 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1703 65),(R Z5664 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R (R Z6769 u28 28) u68 68),Z2646,Z2646⟩,⟨Z3668,(R Z7762 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z779,(R Z5038 u117 117),Z779,Z779⟩,⟨Z1894,(R Z5790 u107 107),Z1894,Z1894⟩,⟨(R u57 Z2933 57),Z6889,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3862⟩,⟨⟨Z1082,(R Z5333 u90 90),Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z6100,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3203 126),Z7165,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4431 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4583 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1125,(R Z5358 u90 90),Z1125,Z1125⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6184,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3317,(R Z7287 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R Z4830 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1541 126),(R Z5577 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2512 57),(R Z6526 u24 24),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3515,(R Z7594 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z654,(R (R Z4948 u90 90) u117 117),Z654,Z654⟩,⟨(R Z1764 u106 106),(R Z5711 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R (R Z6825 u44 44) u68 68),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3735,Z7825,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z854 65),Z5235,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1955,(R Z5828 u117 117),Z1955,Z1955⟩,⟨(R u121 Z2961 121),(R Z6961 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z3995 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4735 u76 76) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1235,Z1235⟩,⟨Z2345,Z6284,Z2345,Z2345⟩,⟨Z3355,Z7390,Z3355,Z3355⟩⟩,⟨⟨Z444,(R Z4853 u76 76),Z444,Z444⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5611 u106 106),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2581 u54 54),Z6596,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3593,(R (R Z7696 u24 24) u28 28),Z3593,Z3593⟩⟩,⟨⟨Z691,(R Z4993 u107 107),Z691,Z691⟩,⟨Z1824,Z5736,Z1824,Z1824⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6854 u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3780⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5270 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R Z5958 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),Z7068,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4099⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4776 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u91 Z1372 91),(R Z5401 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u63 Z2420 63),Z6394,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3420,Z7496,Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4876 u76 76),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u1 Z1663 1),Z5633,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2612,(R (R Z6721 u28 28) u68 68),Z2612,Z2612⟩,⟨Z3641,(R Z7745 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z720 7),(R Z5019 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1855,(R Z5766 u106 106),Z1855,Z1855⟩,⟨(R u56 Z2826 56),(R Z6876 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3830⟩,⟨⟨(R (R (R u20 Z996 20) u24 24) u28 28),(R Z5294 u117 117),(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨(R u56 Z2046 56),(R (R Z6016 u44 44) u68 68),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3121,(R Z7126 u24 24),Z3121,Z3121⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨Z293,(R (R (R Z4795 u76 76) u90 90) u117 117),Z293,Z293⟩,⟨Z1461,(R Z5528 u117 117),Z1461,Z1461⟩,⟨Z2487,Z6492,Z2487,Z2487⟩,⟨Z3452,(R Z7535 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z599,(R Z4927 u106 106),Z599,Z599⟩,⟨Z1724,(R (R Z5668 u106 106) u117 117),Z1724,Z1724⟩,⟨Z2651,(R Z6779 u68 68),Z2651,Z2651⟩,⟨Z3677,(R Z7767 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z800,Z5049,Z800,Z800⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5797 u107 107),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2940 57),Z6893,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3873⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5340 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2100 57),Z6110,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3207 126),(R Z7192 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4623,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5364 u90 90) u107 107),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2313,(R Z6218 u44 44),Z2313,Z2313⟩,⟨Z3322,(R Z7309 u24 24),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4834 u76 76) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1556,(R Z5588 u106 106),Z1556,Z1556⟩,⟨(R u57 Z2522 57),(R Z6532 u24 24),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3527,(R Z7608 u44 44),Z3527,Z3527⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4971,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1787,(R Z5717 u107 107),Z1787,Z1787⟩,⟨(R u56 (R u20 Z2679 20) 56),(R (R (R Z6835 u24 24) u44 44) u68 68),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3741,Z7834,Z3741,Z3741⟩⟩,⟨⟨(R u20 Z866 20),Z5240,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1963,(R Z5839 u117 117),Z1963,Z1963⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6982 u24 24) u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4035 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4741 u76 76) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5384 u90 90) u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u126 Z2382 126),Z6304,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3375,(R Z7442 u24 24),Z3375,Z3375⟩⟩,⟨⟨Z452,(R (R Z4860 u76 76) u106 106),Z452,Z452⟩,⟨Z1642,(R Z5617 u107 107),Z1642,Z1642⟩,⟨(R Z2586 u54 54),Z6652,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3611,(R Z7716 u24 24),Z3611,Z3611⟩⟩,⟨⟨Z699,(R Z5003 u107 107),Z699,Z699⟩,⟨Z1831,Z5745,Z1831,Z1831⟩,⟨Z2732,(R (R Z6859 u44 44) u68 68),Z2732,Z2732⟩,Z3787⟩,⟨⟨(R Z915 u90 90),(R Z5277 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1992 7),(R Z5980 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7077,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4780 u76 76) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z1379 91),(R (R Z5408 u90 90) u117 117),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6409 u28 28),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3427,(R Z7515 u24 24),Z3427,Z3427⟩⟩,⟨⟨(R Z514 u27 27),(R Z4881 u76 76),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u1 Z1678 1),(R Z5643 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2623,(R Z6741 u68 68),Z2623,Z2623⟩,⟨Z3647,(R (R Z7750 u28 28) u44 44),Z3647,Z3647⟩⟩,⟨⟨Z758,(R (R Z5025 u107 107) u117 117),Z758,Z758⟩,⟨(R Z1866 u68 68),(R Z5772 u106 106),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u63 Z2836 63),(R (R Z6880 u44 44) u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3835⟩,⟨⟨(R Z1044 u23 23),(R Z5303 u117 117),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2067,Z6030,Z2067,Z2067⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7131 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,Z4371⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4816 u76 76) u106 106),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5545 u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2493,(R Z6500 u24 24),Z2493,Z2493⟩,⟨Z3458,Z7566,Z3458,Z3458⟩⟩,⟨⟨Z623,(R Z4933 u117 117),Z623,Z623⟩,⟨Z1735,(R Z5674 u107 107),Z1735,Z1735⟩,⟨Z2659,(R (R Z6795 u24 24) u68 68),Z2659,Z2659⟩,⟨Z3696,(R Z7799 u44 44),Z3696,Z3696⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z5196 u90 90),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z5803 u107 107) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z2947 57),(R Z6897 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3877⟩,⟨⟨Z1106,(R Z5344 u90 90),Z1106,Z1106⟩,⟨(R (R Z2131 u106 106) u107 107),Z6120,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u63 Z3228 63),Z7210,(R u63 Z3228 63),(R u63 Z3228 63)⟩,Z4491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4545,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,(R Z5350 u90 90),Z1114,Z1114⟩,⟨Z2200,Z6138,Z2200,Z2200⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7249 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4821 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1496,(R Z5557 u107 107),Z1496,Z1496⟩,⟨Z2500,(R Z6510 u24 24),Z2500,Z2500⟩,⟨Z3475,(R Z7586 u24 24),Z3475,Z3475⟩⟩,⟨⟨Z644,(R Z4941 u90 90),Z644,Z644⟩,⟨Z1751,Z5682,Z1751,Z1751⟩,⟨Z2664,(R Z6805 u68 68),Z2664,Z2664⟩,⟨Z3713,(R Z7808 u44 44),Z3713,Z3713⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5204 u90 90) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1937,Z5817,Z1937,Z1937⟩,⟨(R u121 Z2954 121),Z6923,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4667,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5369 u90 90) u117 117),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R Z2321 u61 61),(R Z6252 u24 24),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3333,(R Z7354 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z422 65),(R Z4843 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1580 91),(R Z5599 u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2542 121),(R Z6565 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,(R (R Z7639 u24 24) u44 44),Z3564,Z3564⟩⟩,⟨⟨Z680,Z4983,Z680,Z680⟩,⟨(R (R Z1815 u67 67) u107 107),Z5725,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R (R Z6842 u28 28) u68 68),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3760⟩,⟨⟨(R u20 Z877 20),Z5247,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1971,Z5855,Z1971,Z1971⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7003,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4067⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4747 u76 76) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5391 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2401,Z6341,Z2401,Z2401⟩,⟨Z3385,(R Z7452 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z462,(R (R Z4866 u76 76) u106 106),Z462,Z462⟩,⟨Z1650,(R Z5623 u107 107),Z1650,Z1650⟩,⟨Z2599,Z6680,Z2599,Z2599⟩,⟨Z3617,(R Z7732 u24 24),Z3617,Z3617⟩⟩,⟨⟨Z704,Z5010,Z704,Z704⟩,⟨(R Z1844 u44 44),(R (R Z5756 u106 106) u107 107),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6866 u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3808⟩,⟨⟨(R u91 (R u87 Z961 87) 91),Z5285,(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨Z2030,(R (R Z5992 u28 28) u68 68),Z2030,Z2030⟩,⟨Z3114,Z7093,Z3114,Z3114⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨Z267,(R (R Z4788 u76 76) u90 90),Z267,Z267⟩,⟨(R u91 Z1390 91),(R Z5512 u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6448,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3439,(R Z7522 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z548,(R Z4889 u76 76),Z548,Z548⟩,⟨(R u65 Z1698 65),Z5655,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2642,(R Z6757 u68 68),Z2642,Z2642⟩,⟨Z3661,(R (R Z7759 u28 28) u44 44),Z3661,Z3661⟩⟩,⟨⟨Z774,Z5034,Z774,Z774⟩,⟨Z1879,(R Z5781 u106 106),Z1879,Z1879⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),Z6886,(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,Z3859⟩,⟨⟨(R u87 Z1060 87),(R (R Z5330 u90 90) u106 106),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6068,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u126 Z3200 126),(R Z7141 u44 44),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4567 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1121,(R Z5355 u90 90),Z1121,Z1121⟩,⟨Z2285,Z6176,Z2285,Z2285⟩,⟨(R u126 Z3303 126),(R Z7261 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4827 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1530 126),Z5564,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2506,(R (R Z6518 u24 24) u44 44),Z2506,Z2506⟩,⟨Z3509,(R Z7591 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4945 u90 90),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1760 u106 106),(R Z5698 u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u20 Z2670 20),(R (R Z6814 u44 44) u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3719,Z7815,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z843 65),Z5230,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1951,Z5823,Z1951,Z1951⟩,⟨(R u121 Z2958 121),(R Z6936 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4713 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5375 u90 90) u106 106),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2339,Z6269,Z2339,Z2339⟩,⟨Z3351,Z7372,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4849 u76 76) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z5608 u106 106) u107 107),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6580,Z2560,Z2560⟩,⟨Z3570,(R (R Z7692 u24 24) u28 28),Z3570,Z3570⟩⟩,⟨⟨Z684,Z4989,Z684,Z684⟩,⟨Z1819,Z5730,Z1819,Z1819⟩,⟨Z2700,(R (R Z6846 u28 28) u68 68),Z2700,Z2700⟩,Z3775⟩,⟨⟨Z883,Z5266,Z883,Z883⟩,⟨Z1975,Z5918,Z1975,Z1975⟩,⟨(R u57 Z3021 57),(R Z7049 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4772 u76 76),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u91 Z1368 91),(R Z5397 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u63 Z2413 63),(R Z6362 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3412,(R Z7483 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4871 u76 76) u107 107),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1656,(R Z5628 u117 117),Z1656,Z1656⟩,⟨Z2608,Z6708,Z2608,Z2608⟩,⟨Z3632,(R Z7742 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z714 7),(R Z5015 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1849,(R Z5762 u106 106),Z1849,Z1849⟩,⟨(R u126 Z2818 126),(R Z6872 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3827⟩,⟨⟨(R u20 Z986 20),Z5290,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2041,(R Z6008 u68 68),Z2041,Z2041⟩,⟨Z3118,(R Z7114 u44 44),Z3118,Z3118⟩,(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨Z290,(R (R Z4792 u76 76) u90 90),Z290,Z290⟩,⟨(R u91 Z1427 91),(R Z5522 u106 106),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2481,Z6472,Z2481,Z2481⟩,⟨Z3446,(R Z7528 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4899 u76 76) u117 117),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1704 65),(R Z5665 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2647,(R Z6771 u68 68),Z2647,Z2647⟩,⟨Z3670,(R (R Z7763 u28 28) u44 44),Z3670,Z3670⟩⟩,⟨⟨Z780,(R Z5043 u117 117),Z780,Z780⟩,⟨Z1895,(R (R Z5792 u107 107) u117 117),Z1895,Z1895⟩,⟨(R u57 Z2935 57),(R Z6890 u24 24),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3864⟩,⟨⟨(R (R Z1097 u24 24) u30 30),(R Z5334 u90 90),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u57 Z2095 57),Z6102,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),(R Z7167 u44 44),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4433 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4591 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1126,(R (R Z5359 u90 90) u117 117),Z1126,Z1126⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6190 u24 24),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3318,Z7294,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z395 1),(R Z4831 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u126 Z1542 126),Z5579,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2515 57),(R Z6528 u24 24),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3519,(R Z7595 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z657,(R Z4950 u90 90),Z657,Z657⟩,⟨Z1765,(R Z5712 u106 106),Z1765,Z1765⟩,⟨(R u20 Z2676 20),(R Z6828 u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3737,(R Z7829 u44 44),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z856 65),(R Z5237 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,Z5830,Z1957,Z1957⟩,⟨(R u121 Z2962 121),(R Z6972 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4007 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4737 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1242 57),(R (R Z5380 u90 90) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2346,Z6288,Z2346,Z2346⟩,⟨Z3359,(R Z7401 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z446,(R Z4854 u76 76),Z446,Z446⟩,⟨Z1635,(R Z5612 u106 106),Z1635,Z1635⟩,⟨(R Z2582 u54 54),Z6600,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3594,(R Z7703 u24 24),Z3594,Z3594⟩⟩,⟨⟨Z692,Z4997,Z692,Z692⟩,⟨Z1825,Z5738,Z1825,Z1825⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6856 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3782⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5272 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R Z5960 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),Z7069,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨Z163,(R Z4777 u76 76),Z163,Z163⟩,⟨(R u91 Z1373 91),(R Z5403 u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2423,Z6400,Z2423,Z2423⟩,⟨Z3422,Z7500,Z3422,Z3422⟩⟩,⟨⟨Z493,(R Z4877 u76 76),Z493,Z493⟩,⟨(R u1 Z1666 1),(R Z5634 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R Z6733 u68 68),Z2613,Z2613⟩,⟨Z3642,(R Z7747 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z722 7),(R Z5021 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1856,(R Z5768 u106 106),Z1856,Z1856⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6877 u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z3831⟩,⟨⟨Z1023,Z5296,Z1023,Z1023⟩,⟨(R u56 Z2047 56),(R Z6020 u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3123,(R Z7128 u28 28),Z3123,Z3123⟩,(R (R Z4297 u90 90) u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4797 u76 76) u90 90),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1464,Z5540,Z1464,Z1464⟩,⟨Z2489,(R (R Z6494 u24 24) u28 28),Z2489,Z2489⟩,⟨Z3454,Z7541,Z3454,Z3454⟩⟩,⟨⟨Z609,Z4929,Z609,Z609⟩,⟨Z1726,(R Z5670 u106 106),Z1726,Z1726⟩,⟨Z2655,(R (R Z6783 u28 28) u68 68),Z2655,Z2655⟩,⟨Z3689,(R Z7768 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z5052 u117 117),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R Z5798 u107 107) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z2941 57),Z6894,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3874⟩,⟨⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5341 u90 90),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u57 Z2102 57),Z6112,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3208 126),(R Z7198 u44 44),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4627,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5365 u90 90),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6224,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3323,(R Z7322 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z405 1),(R Z4836 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u63 Z1557 63),(R Z5589 u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2524 57),(R Z6538 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3528,(R Z7623 u44 44),Z3528,Z3528⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4974,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1788,(R Z5718 u107 107),Z1788,Z1788⟩,⟨(R u20 Z2681 20),(R (R Z6837 u24 24) u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3754,Z7835,Z3754,Z3754⟩⟩,⟨⟨(R u20 Z868 20),Z5241,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1965,Z5841,Z1965,Z1965⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6985 u24 24),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4041 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4742 u76 76) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5385 u90 90) u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u126 Z2384 126),(R Z6308 u24 24),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3376,(R Z7445 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z453,(R (R Z4861 u76 76) u106 106),Z453,Z453⟩,⟨Z1643,(R Z5618 u107 107),Z1643,Z1643⟩,⟨Z2589,Z6656,Z2589,Z2589⟩,⟨Z3613,(R (R Z7723 u24 24) u44 44),Z3613,Z3613⟩⟩,⟨⟨Z700,Z5004,Z700,Z700⟩,⟨Z1834,(R Z5748 u117 117),Z1834,Z1834⟩,⟨Z2735,(R Z6860 u68 68),Z2735,Z2735⟩,Z3801⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5279 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R Z5984 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7078 u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4199⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4782 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z1384 91),(R Z5410 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R Z6410 u28 28),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3430,(R Z7517 u24 24),Z3430,Z3430⟩⟩,⟨⟨Z515,(R Z4883 u76 76),Z515,Z515⟩,⟨(R u65 Z1689 65),Z5645,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2625,(R Z6743 u68 68),Z2625,Z2625⟩,⟨Z3649,(R Z7751 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z765,(R Z5027 u107 107),Z765,Z765⟩,⟨(R Z1867 u68 68),(R Z5774 u106 106),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z6881 u68 68),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,Z3837⟩,⟨⟨(R Z1046 u23 23),Z5305,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6032,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u126 Z3195 126),(R Z7132 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4379⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4817 u76 76) u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5546 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2495,(R Z6502 u24 24),Z2495,Z2495⟩,⟨Z3469,(R Z7568 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z625,Z4935,Z625,Z625⟩,⟨Z1736,(R Z5675 u107 107),Z1736,Z1736⟩,⟨Z2660,(R (R Z6796 u28 28) u68 68),Z2660,Z2660⟩,⟨Z3707,Z7801,Z3707,Z3707⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z5198 u90 90) u106 106),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1924,(R Z5805 u107 107),Z1924,Z1924⟩,⟨(R (R u57 Z2948 57) u61 61),Z6899,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z3878⟩,⟨⟨Z1108,(R Z5345 u90 90),Z1108,Z1108⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6128 u24 24),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u63 Z3229 63),(R Z7217 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩,(R Z4519 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4547,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1115,(R Z5352 u90 90),Z1115,Z1115⟩,⟨Z2207,(R Z6154 u44 44),Z2207,Z2207⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7252 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4822 u76 76) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1497,Z5560,Z1497,Z1497⟩,⟨Z2501,(R Z6512 u24 24),Z2501,Z2501⟩,⟨Z3500,(R Z7588 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z4942 u90 90) u106 106),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1754,(R Z5683 u117 117),Z1754,Z1754⟩,⟨Z2665,(R (R Z6807 u24 24) u68 68),Z2665,Z2665⟩,⟨Z3715,Z7809,Z3715,Z3715⟩⟩,⟨⟨(R u1 Z828 1),(R Z5206 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5818,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z6926,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4679 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5371 u90 90),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2332,(R Z6256 u28 28),Z2332,Z2332⟩,⟨Z3335,(R Z7355 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z424 65),(R Z4844 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 (R u87 Z1584 87) 91),Z5602,(R u91 (R u87 Z1584 87) 91),(R u91 (R u87 Z1584 87) 91)⟩,⟨(R u121 Z2547 121),(R Z6566 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3566,(R Z7663 u44 44),Z3566,Z3566⟩⟩,⟨⟨Z681,Z4985,Z681,Z681⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z5726,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u20 Z2686 20),(R (R Z6843 u28 28) u68 68),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3762⟩,⟨⟨(R u20 Z878 20),(R Z5249 u107 107),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1972,(R Z5858 u117 117),Z1972,Z1972⟩,⟨Z3018,Z7024,Z3018,Z3018⟩,Z4071⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4749 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5392 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2402,Z6356,Z2402,Z2402⟩,⟨Z3386,Z7456,Z3386,Z3386⟩⟩,⟨⟨Z464,(R (R Z4868 u76 76) u107 107),Z464,Z464⟩,⟨Z1652,Z5625,Z1652,Z1652⟩,⟨Z2602,Z6688,Z2602,Z2602⟩,⟨Z3618,(R Z7736 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5012 u106 106) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1845,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1845,Z1845⟩,⟨(R Z2745 u61 61),(R Z6867 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3809⟩,⟨⟨(R u20 Z973 20),Z5286,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u56 Z2033 56),(R Z5996 u68 68),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3115,(R Z7097 u28 28),Z3115,Z3115⟩,Z4247⟩⟩,⟨⟨⟨Z268,(R (R (R Z4789 u76 76) u90 90) u106 106),Z268,Z268⟩,⟨(R u91 Z1391 91),Z5513,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6450 u24 24),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3441,(R Z7523 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z551,(R (R Z4890 u76 76) u117 117),Z551,Z551⟩,⟨(R u65 Z1700 65),Z5658,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2643,(R (R Z6760 u44 44) u68 68),Z2643,Z2643⟩,⟨Z3663,(R Z7760 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z776,Z5036,Z776,Z776⟩,⟨Z1888,(R (R Z5784 u106 106) u117 117),Z1888,Z1888⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),Z6887,(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩,Z3860⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R Z5331 u90 90) u107 107),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨(R u126 Z3201 126),Z7143,(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4571 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1123,(R Z5356 u90 90),Z1123,Z1123⟩,⟨(R (R Z2289 u106 106) u107 107),Z6178,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3306 126),(R Z7283 u44 44),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z387,(R (R Z4828 u76 76) u106 106),Z387,Z387⟩,⟨(R u126 Z1535 126),(R Z5573 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2507,(R Z6524 u24 24),Z2507,Z2507⟩,⟨Z3510,(R Z7592 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z652,(R Z4946 u90 90),Z652,Z652⟩,⟨(R Z1762 u106 106),(R Z5703 u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u56 Z2671 56),(R Z6817 u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3722,(R Z7823 u44 44),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z845 65),(R Z5231 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1953,(R Z5824 u117 117),Z1953,Z1953⟩,⟨(R u121 Z2959 121),Z6951,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4715 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1210 87),(R (R Z5376 u90 90) u106 106),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2342,Z6272,Z2342,Z2342⟩,⟨Z3352,Z7375,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4850 u76 76) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5609 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2570,Z6584,Z2570,Z2570⟩,⟨Z3589,(R (R (R Z7693 u24 24) u28 28) u44 44),Z3589,Z3589⟩⟩,⟨⟨Z686,Z4991,Z686,Z686⟩,⟨Z1821,Z5733,Z1821,Z1821⟩,⟨Z2706,(R (R Z6847 u28 28) u68 68),Z2706,Z2706⟩,Z3776⟩,⟨⟨Z897,(R (R Z5268 u106 106) u107 107),Z897,Z897⟩,⟨Z1976,Z5942,Z1976,Z1976⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7051,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4091⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4774 u76 76) u106 106),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u91 Z1369 91),(R Z5398 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u63 Z2415 63),(R Z6364 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3413,(R Z7490 u24 24),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z4872 u76 76) u107 107) u117 117),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1658,Z5630,Z1658,Z1658⟩,⟨Z2610,(R Z6713 u68 68),Z2610,Z2610⟩,⟨Z3633,(R Z7743 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z716 7),(R Z5016 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1850,(R Z5763 u106 106),Z1850,Z1850⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6874 u44 44) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3828⟩,⟨⟨(R (R (R u20 Z992 20) u24 24) u28 28),Z5292,(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨(R u56 Z2042 56),(R Z6012 u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3119,(R (R Z7118 u24 24) u28 28),Z3119,Z3119⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨Z291,(R (R Z4793 u76 76) u90 90),Z291,Z291⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5523 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2485,Z6476,Z2485,Z2485⟩,⟨Z3449,(R Z7529 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4921 u90 90),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1712,(R Z5666 u106 106),Z1712,Z1712⟩,⟨Z2648,(R Z6774 u68 68),Z2648,Z2648⟩,⟨Z3671,(R (R Z7765 u28 28) u44 44),Z3671,Z3671⟩⟩,⟨⟨Z782,Z5045,Z782,Z782⟩,⟨Z1897,(R Z5794 u107 107),Z1897,Z1897⟩,⟨(R u57 Z2936 57),(R Z6891 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3866⟩,⟨⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R Z5336 u90 90) u117 117),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u57 Z2097 57),Z6104,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3205 126),Z7175,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4435 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4595 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,(R Z5361 u90 90),Z1127,Z1127⟩,⟨Z2295,(R Z6192 u24 24),Z2295,Z2295⟩,⟨Z3319,(R Z7297 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z396 1),(R Z4832 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 Z1546 126),(R Z5582 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2518 57),(R Z6529 u24 24),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3521,(R Z7596 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z663,Z4967,Z663,Z663⟩,⟨Z1773,(R (R Z5713 u106 106) u117 117),Z1773,Z1773⟩,⟨(R u56 Z2677 56),(R (R (R Z6829 u24 24) u28 28) u68 68),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3738,Z7830,Z3738,Z3738⟩⟩,⟨⟨Z859,(R Z5238 u107 107),Z859,Z859⟩,⟨Z1960,(R Z5833 u117 117),Z1960,Z1960⟩,⟨(R u121 Z2963 121),Z6976,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4011 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4738 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1244 57),(R (R Z5382 u90 90) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2347,Z6292,Z2347,Z2347⟩,⟨Z3372,(R Z7413 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z450,(R Z4857 u76 76),Z450,Z450⟩,⟨Z1637,(R (R Z5613 u106 106) u117 117),Z1637,Z1637⟩,⟨Z2584,Z6628,Z2584,Z2584⟩,⟨Z3595,(R (R Z7708 u24 24) u44 44),Z3595,Z3595⟩⟩,⟨⟨Z693,Z5000,Z693,Z693⟩,⟨Z1828,(R Z5739 u117 117),Z1828,Z1828⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6857 u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3783⟩,⟨⟨(R Z913 u84 84),(R (R Z5273 u106 106) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1987 7),(R Z5968 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7071 u24 24),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,Z4113⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4778 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z1375 91),(R (R Z5404 u90 90) u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),(R Z6406 u24 24),(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,⟨Z3424,(R Z7501 u24 24),Z3424,Z3424⟩⟩,⟨⟨Z497,(R Z4878 u76 76),Z497,Z497⟩,⟨(R u1 Z1672 1),Z5638,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,(R (R Z6737 u24 24) u68 68),Z2619,Z2619⟩,⟨Z3644,(R Z7748 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z723 7),(R Z5023 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1858,(R Z5769 u106 106),Z1858,Z1858⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z6878 u44 44) u68 68),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z3832⟩,⟨⟨Z1032,(R Z5299 u117 117),Z1032,Z1032⟩,⟨(R u56 Z2049 56),(R Z6024 u68 68),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7129 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z4814 u76 76),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5542 u106 106) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2490,(R (R Z6496 u24 24) u28 28),Z2490,Z2490⟩,⟨Z3455,(R Z7557 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z620,Z4930,Z620,Z620⟩,⟨Z1729,(R Z5672 u107 107),Z1729,Z1729⟩,⟨Z2656,(R (R Z6789 u44 44) u68 68),Z2656,Z2656⟩,⟨Z3690,(R Z7787 u44 44),Z3690,Z3690⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z5194 u90 90),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5800 u107 107),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z2945 57),Z6895,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3875⟩,⟨⟨Z1103,(R (R Z5342 u90 90) u106 106),Z1103,Z1103⟩,⟨(R u121 Z2126 121),Z6114,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),Z7200,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4635 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5366 u90 90),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6236,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3325,Z7338,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z415 65),(R Z4838 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u63 Z1563 63),Z5593,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2525 57),(R Z6550 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3531,Z7625,Z3531,Z3531⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4977,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1791,(R Z5720 u107 107),Z1791,Z1791⟩,⟨(R u20 Z2682 20),(R (R Z6838 u24 24) u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3756,(R Z7843 u44 44),Z3756,Z3756⟩⟩,⟨⟨Z871,Z5242,Z871,Z871⟩,⟨Z1966,(R Z5843 u117 117),Z1966,Z1966⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6988 u24 24) u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4743 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u126 Z2388 126),(R Z6310 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3380,(R Z7446 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z456,(R (R Z4862 u76 76) u106 106),Z456,Z456⟩,⟨Z1644,(R Z5619 u107 107),Z1644,Z1644⟩,⟨Z2593,Z6664,Z2593,Z2593⟩,⟨Z3614,(R Z7725 u24 24),Z3614,Z3614⟩⟩,⟨⟨Z701,Z5006,Z701,Z701⟩,⟨Z1837,(R (R Z5753 u106 106) u107 107),Z1837,Z1837⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6861 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3803⟩,⟨⟨Z917,(R Z5280 u107 107),Z917,Z917⟩,⟨(R u7 Z1995 7),(R (R Z5986 u24 24) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7080,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,Z4203⟩⟩,⟨⟨⟨Z247,(R (R Z4785 u76 76) u90 90),Z247,Z247⟩,⟨(R u91 Z1386 91),(R (R Z5413 u90 90) u117 117),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R Z6412 u28 28),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3433,(R (R Z7518 u24 24) u44 44),Z3433,Z3433⟩⟩,⟨⟨(R Z519 u27 27),(R Z4884 u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u65 Z1692 65),(R Z5648 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2629,(R (R Z6744 u44 44) u68 68),Z2629,Z2629⟩,⟨Z3651,(R Z7752 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z770,Z5030,Z770,Z770⟩,⟨(R Z1869 u68 68),(R (R Z5775 u106 106) u117 117),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u56 Z2884 56),(R Z6883 u68 68),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3840⟩,⟨⟨(R Z1049 u23 23),(R Z5308 u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6058 u24 24),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u126 Z3197 126),(R Z7134 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4383 u106 106)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4818 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1487,(R Z5549 u106 106),Z1487,Z1487⟩,⟨Z2497,(R Z6504 u24 24),Z2497,Z2497⟩,⟨Z3470,(R (R Z7578 u24 24) u28 28),Z3470,Z3470⟩⟩,⟨⟨Z631,(R Z4938 u90 90),Z631,Z631⟩,⟨Z1741,(R (R Z5676 u107 107) u117 117),Z1741,Z1741⟩,⟨Z2661,(R Z6801 u68 68),Z2661,Z2661⟩,⟨Z3708,Z7803,Z3708,Z3708⟩⟩,⟨⟨Z811,(R (R Z5199 u90 90) u107 107),Z811,Z811⟩,⟨Z1925,(R (R Z5807 u107 107) u117 117),Z1925,Z1925⟩,⟨(R u121 Z2949 121),Z6900,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3879⟩,⟨⟨Z1109,(R Z5346 u90 90),Z1109,Z1109⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6130 u28 28),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u63 Z3230 63),(R Z7234 u44 44),(R u63 Z3230 63),(R u63 Z3230 63)⟩,Z4523⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4555 u106 106) u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1118,(R (R Z5353 u90 90) u106 106),Z1118,Z1118⟩,⟨(R Z2210 u44 44),Z6172,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7255 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4824 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1498,Z5561,Z1498,Z1498⟩,⟨Z2503,(R Z6514 u24 24),Z2503,Z2503⟩,⟨Z3501,(R Z7589 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z4943 u90 90) u107 107),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1757,Z5688,Z1757,Z1757⟩,⟨Z2666,(R (R Z6808 u28 28) u68 68),Z2666,Z2666⟩,⟨Z3716,Z7810,Z3716,Z3716⟩⟩,⟨⟨(R u1 Z830 1),Z5223,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5819 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z6929,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4687,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2334,Z6260,Z2334,Z2334⟩,⟨Z3337,(R Z7357 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4845 u76 76) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 (R u87 Z1590 87) 91),(R Z5604 u117 117),(R u91 (R u87 Z1590 87) 91),(R u91 (R u87 Z1590 87) 91)⟩,⟨(R u121 Z2548 121),Z6572,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3568,(R (R Z7689 u24 24) u28 28),Z3568,Z3568⟩⟩,⟨⟨Z682,Z4986,Z682,Z682⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z5727,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨Z2694,(R (R (R Z6844 u28 28) u44 44) u68 68),Z2694,Z2694⟩,Z3763⟩,⟨⟨(R u20 Z879 20),Z5253,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1973,(R Z5864 u117 117),Z1973,Z1973⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7026,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4079⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4768 u76 76) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1312 u28 28),(R (R Z5393 u90 90) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u63 Z2404 63),(R Z6358 u24 24),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3388,(R Z7479 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4869 u76 76) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1654,Z5626,Z1654,Z1654⟩,⟨Z2605,(R Z6700 u44 44),Z2605,Z2605⟩,⟨Z3619,(R (R Z7737 u28 28) u44 44),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z710 7),(R Z5013 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1846,(R (R Z5759 u106 106) u107 107),Z1846,Z1846⟩,⟨(R u126 Z2815 126),(R Z6869 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3823⟩,⟨⟨(R u20 Z974 20),Z5287,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u56 Z2036 56),(R Z6000 u68 68),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3116,Z7102,Z3116,Z3116⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨Z269,(R (R (R Z4790 u76 76) u90 90) u107 107),Z269,Z269⟩,⟨(R u91 Z1392 91),Z5519,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6452 u24 24),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3443,(R Z7524 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z557,(R Z4892 u76 76),Z557,Z557⟩,⟨(R u65 Z1701 65),(R Z5659 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2645,(R Z6762 u68 68),Z2645,Z2645⟩,⟨Z3665,(R Z7761 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z777,Z5037,Z777,Z777⟩,⟨Z1893,(R Z5789 u107 107),Z1893,Z1893⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),Z6888,(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩,Z3861⟩,⟨⟨Z1076,(R Z5332 u90 90),Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z6092,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3202 126),(R Z7163 u44 44),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4575 u106 106) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1124,(R Z5357 u90 90),Z1124,Z1124⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6180,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7285,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4829 u76 76) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1536 126),Z5575,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2509 57),(R Z6525 u24 24),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3512,(R (R Z7593 u28 28) u44 44),Z3512,Z3512⟩⟩,⟨⟨Z653,(R Z4947 u90 90),Z653,Z653⟩,⟨(R Z1763 u106 106),(R Z5710 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2672 56),(R (R Z6818 u24 24) u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3733,Z7824,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z847 65),Z5233,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1954,Z5826,Z1954,Z1954⟩,⟨(R u121 Z2960 121),(R Z6960 u24 24),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4734 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R Z5377 u90 90) u106 106),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2344,(R Z6280 u44 44),Z2344,Z2344⟩,⟨Z3353,Z7389,Z3353,Z3353⟩⟩,⟨⟨Z440,(R Z4851 u76 76),Z440,Z440⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z5610 u106 106),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨Z2576,Z6592,Z2576,Z2576⟩,⟨Z3591,(R (R Z7695 u24 24) u28 28),Z3591,Z3591⟩⟩,⟨⟨Z689,(R Z4992 u106 106),Z689,Z689⟩,⟨Z1822,(R Z5734 u117 117),Z1822,Z1822⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6852 u44 44) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3778⟩,⟨⟨Z909,(R Z5269 u106 106),Z909,Z909⟩,⟨(R u7 Z1981 7),Z5950,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7058 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4095⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4775 u76 76) u107 107),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u91 Z1370 91),(R (R Z5399 u90 90) u117 117),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u63 Z2418 63),Z6366,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3415,(R Z7491 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4874 u76 76) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1659,Z5632,Z1659,Z1659⟩,⟨Z2611,(R (R Z6720 u24 24) u68 68),Z2611,Z2611⟩,⟨Z3635,(R (R Z7744 u28 28) u44 44),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5017 u106 106) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1852,(R (R Z5764 u106 106) u117 117),Z1852,Z1852⟩,⟨Z2825,(R Z6875 u68 68),Z2825,Z2825⟩,Z3829⟩,⟨⟨(R (R (R u20 Z995 20) u24 24) u28 28),Z5293,(R (R (R u20 Z995 20) u24 24) u28 28),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨(R u56 Z2044 56),(R (R Z6014 u44 44) u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3120,(R Z7123 u24 24),Z3120,Z3120⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨Z292,(R (R Z4794 u76 76) u90 90),Z292,Z292⟩,⟨Z1447,Z5527,Z1447,Z1447⟩,⟨Z2486,Z6484,Z2486,Z2486⟩,⟨Z3451,(R Z7530 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4924,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1723,(R Z5667 u106 106),Z1723,Z1723⟩,⟨Z2649,(R Z6777 u68 68),Z2649,Z2649⟩,⟨Z3675,(R Z7766 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z783,(R Z5047 u117 117),Z783,Z783⟩,⟨Z1902,(R Z5796 u107 107),Z1902,Z1902⟩,⟨(R u57 Z2939 57),Z6892,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3868⟩,⟨⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5338 u90 90),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u57 Z2099 57),Z6108,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3206 126),Z7189,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4607 u107 107) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1128,(R (R Z5363 u90 90) u106 106),Z1128,Z1128⟩,⟨Z2310,(R Z6194 u28 28),Z2310,Z2310⟩,⟨Z3321,Z7302,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),(R Z4833 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,Z5587,Z1553,Z1553⟩,⟨(R u57 Z2521 57),(R Z6530 u24 24),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3524,Z7607,Z3524,Z3524⟩⟩,⟨⟨(R Z673 u30 30),(R Z4969 u106 106),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1779,(R Z5715 u106 106),Z1779,Z1779⟩,⟨(R u56 Z2678 56),(R (R Z6834 u24 24) u68 68),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3739,Z7832,Z3739,Z3739⟩⟩,⟨⟨Z864,Z5239,Z864,Z864⟩,⟨Z1962,Z5838,Z1962,Z1962⟩,⟨(R u121 Z2964 121),(R Z6978 u44 44),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4739 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1245 57),(R (R Z5383 u90 90) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2377 126),Z6294,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3373,Z7433,Z3373,Z3373⟩⟩,⟨⟨Z451,(R (R (R Z4859 u76 76) u106 106) u107 107),Z451,Z451⟩,⟨Z1640,(R Z5615 u106 106),Z1640,Z1640⟩,⟨(R Z2585 u54 54),Z6644,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3596,(R (R Z7714 u24 24) u44 44),Z3596,Z3596⟩⟩,⟨⟨Z695,(R Z5002 u106 106),Z695,Z695⟩,⟨Z1830,Z5741,Z1830,Z1830⟩,⟨Z2731,(R Z6858 u68 68),Z2731,Z2731⟩,Z3784⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5275 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z5974 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7072 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,Z4115⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4779 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z1377 91),(R Z5406 u90 90),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z6408 u24 24),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3425,(R (R Z7512 u24 24) u28 28),Z3425,Z3425⟩⟩,⟨⟨Z500,(R (R Z4879 u76 76) u117 117),Z500,Z500⟩,⟨(R u1 Z1677 1),(R Z5639 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2620,(R (R Z6738 u28 28) u68 68),Z2620,Z2620⟩,⟨Z3645,(R Z7749 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z725 7),(R Z5024 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1861,(R (R Z5770 u106 106) u117 117),Z1861,Z1861⟩,⟨(R u63 (R u56 Z2833 56) 63),(R (R Z6879 u44 44) u68 68),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,Z3833⟩,⟨⟨Z1041,Z5301,Z1041,Z1041⟩,⟨Z2052,(R Z6028 u68 68),Z2052,Z2052⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7130 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z4815 u76 76),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5544 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2491,(R Z6498 u24 24),Z2491,Z2491⟩,⟨Z3456,Z7559,Z3456,Z3456⟩⟩,⟨⟨Z621,Z4931,Z621,Z621⟩,⟨Z1734,(R Z5673 u107 107),Z1734,Z1734⟩,⟨Z2658,(R Z6791 u68 68),Z2658,Z2658⟩,⟨Z3691,Z7798,Z3691,Z3691⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5195 u90 90),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5802 u107 107),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z2946 57),Z6896,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3876⟩,⟨⟨Z1105,(R (R Z5343 u90 90) u107 107),Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z6116,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3210 126),(R Z7205 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩,(R Z4475 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4643,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5367 u90 90),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6244,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3326,(R (R Z7343 u24 24) u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4839 u76 76) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u63 Z1569 63),(R Z5594 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2535 121),(R Z6552 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3534,Z7632,Z3534,Z3534⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4981 u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R Z5721 u107 107) u117 117),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u56 Z2683 56),(R (R Z6840 u28 28) u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3758,(R Z7844 u44 44),Z3758,Z3758⟩⟩,⟨⟨Z873,(R Z5243 u117 117),Z873,Z873⟩,⟨Z1968,Z5845,Z1968,Z1968⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6990 u24 24),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4745 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1279 121),(R (R Z5388 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2390 126),Z6329,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3382,(R Z7448 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z459,(R (R Z4863 u76 76) u106 106),Z459,Z459⟩,⟨Z1646,(R Z5620 u107 107),Z1646,Z1646⟩,⟨Z2596,Z6672,Z2596,Z2596⟩,⟨Z3615,(R (R Z7729 u24 24) u44 44),Z3615,Z3615⟩⟩,⟨⟨Z702,Z5007,Z702,Z702⟩,⟨(R Z1842 u44 44),(R (R Z5754 u106 106) u107 107),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6864 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3805⟩,⟨⟨(R (R Z943 u23 23) u27 27),(R (R Z5281 u107 107) u117 117),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u7 Z1996 7),(R (R Z5988 u24 24) u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3102,(R Z7084 u24 24),Z3102,Z3102⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨Z262,(R (R Z4786 u76 76) u90 90),Z262,Z262⟩,⟨(R u91 Z1388 91),Z5509,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2454,Z6416,Z2454,Z2454⟩,⟨Z3434,(R Z7520 u24 24),Z3434,Z3434⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R Z4885 u76 76) u117 117),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u65 Z1694 65),(R Z5653 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z6746 u68 68),Z2632,Z2632⟩,⟨Z3654,(R Z7753 u28 28),Z3654,Z3654⟩⟩,⟨⟨Z771,Z5031,Z771,Z771⟩,⟨Z1871,(R Z5777 u106 106),Z1871,Z1871⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6884,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,Z3854⟩,⟨⟨(R u87 Z1051 87),(R Z5328 u90 90),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6060 u24 24),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u126 Z3198 126),(R Z7135 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4391⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R Z4819 u76 76),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1490,(R Z5552 u107 107),Z1490,Z1490⟩,⟨Z2498,(R Z6506 u24 24),Z2498,Z2498⟩,⟨Z3471,(R Z7583 u24 24),Z3471,Z3471⟩⟩,⟨⟨Z632,(R Z4939 u90 90),Z632,Z632⟩,⟨Z1744,(R Z5678 u107 107),Z1744,Z1744⟩,⟨Z2662,(R (R Z6802 u44 44) u68 68),Z2662,Z2662⟩,⟨Z3710,(R Z7804 u44 44),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z814 1),(R Z5200 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1928,(R Z5809 u107 107),Z1928,Z1928⟩,⟨(R u121 Z2951 121),Z6920,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z3880⟩,⟨⟨Z1112,(R Z5347 u90 90),Z1112,Z1112⟩,⟨(R Z2161 u46 46),(R Z6132 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u63 Z3231 63),Z7237,(R u63 Z3231 63),(R u63 Z3231 63)⟩,Z4527⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28616 ok28616)
