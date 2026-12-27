import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s27954 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080989262411497483) (lf 90117) (lf 90117)) (node (lf 15369281699) (lf 1080983764853276756) (lf 15369281699) (lf 15369281699)) (node (lf 120410282221763) (lf 8781541966586139164680) (lf 120410282221763) (lf 120410282221763)) (lf 3195139)) (node (node (lf 352267) (lf 8043591158634331406380) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 1130525561656688652) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 882806691967041556) (lf 48933972254741) (lf 48933972254741)) (lf 3522871)) (node (node (lf 10134659219) (lf 8486403092794760036404) (lf 10134659219) (lf 10134659219)) (node (lf 170428463464486) (lf 1130500274633703462) (lf 170428463464486) (lf 170428463464486)) (node (lf 15101272225) (lf 855785095008075808) (lf 15101272225) (lf 15101272225)) (lf 3457387)) (node (node (lf 87971467575444) (lf 8043699256020504772672) (lf 87971467575444) (lf 87971467575444)) (node (lf 15235375299) (lf 828739306377019400) (lf 15235375299) (lf 15235375299)) (lf 62129856929895) (lf 1035926879670681652))) (node (node (node (lf 1138823) (lf 7084360458003596869660) (lf 1138823) (lf 1138823)) (node (lf 11208532105) (lf 1035947768177016922) (lf 11208532105) (lf 11208532105)) (node (lf 112713566560397) (lf 7453151215494289850380) (lf 112713566560397) (lf 112713566560397)) (lf 3178765)) (node (node (lf 112710479093893) (lf 8043681230626878980140) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 137999850586150) (lf 12819226791) (lf 12819226791)) (node (lf 6510288969) (lf 855775198732337190) (lf 6510288969) (lf 6510288969)) (lf 3227975)) (node (node (lf 810733704834072708) (lf 8265123228703135580212) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126004372998078634) (lf 1130525563669954602) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13134604253569890156580) (lf 7969849215037097885734) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3449251)) (node (node (lf 12819095707) (lf 8412724209487914467392) (lf 12819095707) (lf 12819095707)) (node (lf 1026932878448541828) (lf 891795198718820360) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1080995317645164718) (lf 102263910383674))) (node (node (node (lf 1409392645) (lf 7379562406379015110684) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 138002266234954) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1958095) (lf 891813890684928012) (lf 1958095) (lf 1958095)) (lf 3178785)) (node (node (lf 1695889) (lf 8855419034664868462636) (lf 1695889) (lf 1695889)) (node (lf 132504104607919) (lf 138001058578458) (lf 132504104607919) (lf 132504104607919)) (node (lf 1558295504352788506) (lf 122058139943006) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490133)) (node (node (lf 1269787) (lf 7527136375461634375738) (lf 1269787) (lf 1269787)) (node (lf 105565935583390) (lf 16845832296) (lf 105565935583390) (lf 105565935583390)) (node (lf 13208364209916567371814) (lf 7305766430581369323562) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3539327)) (node (node (lf 87046201075363972919820304) (lf 1026930672914825288) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 40136939708425) (lf 7305649318299359805448) (lf 40136939708425) (lf 40136939708425)) (lf 679987) (lf 1026932871938015243))) (node (node (node (lf 73735) (lf 1026906483659014172) (lf 73735) (lf 73735)) (node (lf 1351106279510458380) (lf 1130522262853320712) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15101141137) (lf 999881590581215252) (lf 15101141137) (lf 15101141137)) (lf 3522861)) (node (node (lf 3288473609) (lf 837768493851426868) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 1130511269347491872) (lf 12148170899) (lf 12148170899)) (node (lf 778319) (lf 1071965573032558662) (lf 778319) (lf 778319)) (lf 3490145)) (node (node (lf 6862900449933387776138) (lf 8412697184591615311930) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115624206496) (lf 1130525565549002822) (lf 106115624206496) (lf 106115624206496)) (node (lf 1621357445551784008) (lf 972881980096708670) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 981879286095626284)) (node (node (lf 2886000675) (lf 112157300260940) (lf 2886000675) (lf 2886000675)) (node (lf 14564270277) (lf 882806691161735176) (lf 14564270277) (lf 14564270277)) (lf 16577667257) (lf 1035947770391609434)))) (node (node (node (node (lf 286727) (lf 1080990361923141643) (lf 286727) (lf 286727)) (node (lf 15369347237) (lf 1080987063388209236) (lf 15369347237) (lf 15369347237)) (node (lf 981897982156300426) (lf 999873891047030792) (lf 981897982156300426) (lf 981897982156300426)) (lf 3260675)) (node (node (lf 1400971) (lf 810742498040643628) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 1130488178797658132) (lf 4228243499) (lf 4228243499)) (node (lf 12544308434414017740820) (lf 855768601662570522) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3473723)) (node (node (lf 12013723795) (lf 8043699249423435006004) (lf 12013723795) (lf 12013723795)) (node (lf 12953526453) (lf 1130514568285077542) (lf 12953526453) (lf 12953526453)) (node (lf 7181475939) (lf 7010555471708161441828) (lf 7181475939) (lf 7181475939)) (lf 3375473)) (node (node (lf 1302559) (lf 918839884214009920) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 675621317092999176) (lf 55530505183301) (lf 55530505183301)) (lf 7584211047) (lf 1080962875944468532))) (node (node (node (lf 1204363) (lf 8043591149838238384156) (lf 1204363) (lf 1204363)) (node (lf 12416589989) (lf 1026943867457142880) (lf 12416589989) (lf 12416589989)) (node (lf 15906480269) (lf 8781316788803793485836) (lf 15906480269) (lf 15906480269)) (lf 3162383)) (node (node (lf 7527046280383705464964) (lf 8486421102795223040044) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 138001461198910) (lf 1450033) (lf 1450033)) (node (lf 6510288981) (lf 101166479491114) (lf 6510288981) (lf 6510288981)) (lf 3195211)) (node (node (lf 98966516703364) (lf 8855419039062914973748) (lf 98966516703364) (lf 98966516703364)) (node (lf 9224227823600260169882) (lf 1130507971886301232) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 125909249589412) (lf 7453376409769309945894) (lf 125909249589412) (lf 125909249589412)) (lf 3391869)) (node (node (lf 14966841503) (lf 8486529200181396406336) (lf 14966841503) (lf 14966841503)) (node (lf 6912811079) (lf 82472499740680) (lf 6912811079) (lf 6912811079)) (lf 202317723713640) (lf 105562445086784))) (node (node (node (lf 4630814725) (lf 8412580074508629049372) (lf 4630814725) (lf 4630814725)) (node (lf 96218878664867) (lf 137998776729608) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972615) (lf 693636815919464468) (lf 14966972615) (lf 14966972615)) (lf 3227941)) (node (node (lf 1302663) (lf 8486529189186280128556) (lf 1302663) (lf 1302663)) (node (lf 132503030833297) (lf 1130514567479771162) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126021967331868826) (lf 891817189890900030) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3424599)) (node (node (lf 85231410240267290920763402) (lf 8412580091001303466042) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 1130514569895690302) (lf 1581121) (lf 1581121)) (node (lf 1071983720075411622) (lf 7969849220534656024624) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 900805696441352220)) (node (node (lf 123705863938193) (lf 8265123239698251857992) (lf 123705863938193) (lf 123705863938193)) (node (lf 57730333745221) (lf 7231871349203642138632) (lf 57730333745221) (lf 57730333745221)) (lf 2023635) (lf 112157300195339))) (node (node (node (lf 1237127) (lf 8412724189696705167388) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 1130484879725854732) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008919579920498832) (lf 6125012668180596998164) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3260721)) (node (node (lf 11879456909) (lf 864790090139303988) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 137999447556128) (lf 1482805) (lf 1482805)) (node (lf 123160269373646) (lf 118757322981464) (lf 123160269373646) (lf 123160269373646)) (lf 3424613)) (node (node (lf 1286173) (lf 1008908578226700346) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 999910175803162698) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098570) (lf 972885278631592004) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 837768496066019380)) (node (node (lf 11208532131) (lf 981896876067078220) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 101164197412872) (lf 1663051) (lf 1663051)) (lf 1769656) (lf 1080983766665396314)))) (node (node (node (node (lf 548883) (lf 7379472334386467536924) (lf 548883) (lf 548883)) (node (lf 125906229436549) (lf 1080990361923141716) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336231399437) (lf 6051198665889813790732) (lf 42336231399437) (lf 42336231399437)) (lf 3449251)) (node (node (lf 42333143932933) (lf 8043618180232095678508) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449600047) (lf 1130500273425743892) (lf 7449600047) (lf 7449600047)) (node (lf 1540282755513466950) (lf 855771900197453856) (lf 1540282755513466950) (lf 1540282755513466950)) (lf 3408193)) (node (node (lf 3556941843) (lf 918833287144243252) (lf 3556941843) (lf 3556941843)) (node (lf 1531963) (lf 1130500274902138922) (lf 1531963) (lf 1531963)) (node (lf 7181459491) (lf 7305676356389798494246) (lf 7181459491) (lf 7181459491)) (lf 3482023)) (node (node (lf 4228112411) (lf 1035933474257272896) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 693636815114158088) (lf 125907840311491) (lf 125907840311491)) (lf 61030076833871) (lf 102263910203450))) (node (node (node (lf 1597587) (lf 810733701947621404) (lf 1597587) (lf 1597587)) (node (lf 101166882275492) (lf 1080987063388291168) (lf 101166882275492) (lf 101166882275492)) (node (lf 6375989323) (lf 972859992280072204) (lf 6375989323) (lf 6375989323)) (lf 3326223)) (node (node (lf 385041) (lf 1026915279752036396) (lf 385041) (lf 385041)) (node (lf 11215908654132681342992) (lf 138003608682590) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15034163400) (lf 101166882144304) (lf 15034163400) (lf 15034163400)) (lf 3342667)) (node (node (lf 10604437638) (lf 8855446060660679245876) (lf 10604437638) (lf 10604437638)) (node (lf 532543) (lf 1130522265537675312) (lf 532543) (lf 532543)) (node (lf 57731273482279) (lf 8781623047872106397734) (lf 57731273482279) (lf 57731273482279)) (lf 3506557)) (node (node (lf 4362346527) (lf 8855473088855513284672) (lf 4362346527) (lf 4362346527)) (node (lf 927851487757353094) (lf 6493974564656153624584) (lf 927851487757353094) (lf 927851487757353094)) (lf 16175194349) (lf 1035933476740448320))) (node (node (node (lf 13221568645) (lf 8043681221830785957916) (lf 13221568645) (lf 13221568645)) (node (lf 837764100167843978) (lf 1130494775062216712) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16174932169) (lf 765694409957523476) (lf 16174932169) (lf 16174932169)) (lf 3309863)) (node (node (lf 1695903) (lf 8855473077860397006892) (lf 1695903) (lf 1695903)) (node (lf 8855301943827497320592) (lf 1130534358689366042) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1826911) (lf 1071961174986047550) (lf 1826911) (lf 1826911)) (lf 3391835)) (node (node (lf 87421711769747) (lf 900822185693216826) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187619047604256) (lf 1130512371275055172) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 62129454243941) (lf 108864000032838) (lf 62129454243941) (lf 62129454243941)) (lf 1035913685531148316)) (node (node (lf 1008894837821505680) (lf 1008916274808094792) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12101460469257547055112) (lf 8781397851398063046664) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1859795) (lf 126452897726548))) (node (node (node (lf 4899086345) (lf 1026906484061798428) (lf 4899086345) (lf 4899086345)) (node (lf 130304007577741) (lf 1130493675819008012) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069563076752) (lf 6125039689778361270292) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 3424565)) (node (node (lf 1187977) (lf 8486367063997741006900) (lf 1187977) (lf 1187977)) (node (lf 1387172460461588500) (lf 1130500274499485732) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610177917086) (lf 6272613645666841002010) (lf 122610177917086) (lf 122610177917086)) (lf 3408231)) (node (node (lf 18143888187405) (lf 8855473085556978401338) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 999917872384557144) (lf 13356277955) (lf 13356277955)) (node (lf 16175177957) (lf 8781623065464292442182) (lf 16175177957) (lf 16175177957)) (lf 918833285130780683)) (node (node (lf 15235113123) (lf 8855446073854818779212) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 7305793433487435923464) (lf 58829979623499) (lf 58829979623499)) (lf 2056429) (lf 1026943869671735392)))) (node (node (node (node (lf 1138821) (lf 8412490002516081475612) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 1008926170412744794) (lf 15503581351) (lf 15503581351)) (node (lf 182524098150412) (lf 828743704692031500) (lf 182524098150412) (lf 182524098150412)) (lf 3383707)) (node (node (lf 81000834017446539126980612) (lf 8043645201829859950636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 1130534358286712852) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 87970997403680) (lf 1777753) (lf 1777753)) (lf 3522881)) (node (node (lf 5704687637) (lf 1026919677798547508) (lf 5704687637) (lf 5704687637)) (node (lf 1414164371814629418) (lf 1130511270018580522) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1876069) (lf 891813892429758502) (lf 1876069) (lf 1876069)) (lf 3424627)) (node (node (lf 10805829783) (lf 8412697187890150195264) (lf 10805829783) (lf 10805829783)) (node (lf 1026932878649893058) (lf 792716006916489224) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 132507192058031) (lf 1035930178205564986))) (node (node (node (lf 872488965) (lf 7527109337371195686940) (lf 872488965) (lf 872488965)) (node (lf 101166882259080) (lf 1080990361923174502) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449862223) (lf 7010501415318493364236) (lf 7449862223) (lf 7449862223)) (lf 3522841)) (node (node (lf 1187979) (lf 8265123224305089069100) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 1130493676758532122) (lf 11879702701) (lf 11879702701)) (node (lf 50033349713947) (lf 104465953898558) (lf 50033349713947) (lf 50033349713947)) (lf 3375445)) (node (node (lf 5972959241) (lf 1035926877456089140) (lf 5972959241) (lf 5972959241)) (node (lf 106115691405487) (lf 138001461477438) (lf 106115691405487) (lf 106115691405487)) (node (lf 61029808365607) (lf 855785095679164458) (lf 61029808365607) (lf 61029808365607)) (lf 3408255)) (node (node (lf 4362346513) (lf 918844282260521032) (lf 4362346513) (lf 4362346513)) (node (lf 1035941177349128326) (lf 7453205256490795139080) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 958563) (lf 109960223162440))) (node (node (node (lf 11074183301) (lf 8412634117704157593628) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 1130507969201946632) (lf 26941055131661) (lf 26941055131661)) (node (lf 16175079629) (lf 882788000269369364) (lf 16175079629) (lf 16175079629)) (lf 3244331)) (node (node (lf 1140957193) (lf 837768492375031860) (lf 1140957193) (lf 1140957193)) (node (lf 483379) (lf 1130500274231050272) (lf 483379) (lf 483379)) (node (lf 6510338127) (lf 909835986446925894) (lf 6510338127) (lf 6510338127)) (lf 3318163)) (node (node (lf 120407060603027) (lf 918836585679126586) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691389089) (lf 138001863475268) (lf 106115691389089) (lf 106115691389089)) (node (lf 1621357445551800420) (lf 8191246185913173721150) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 837764098019508268)) (node (node (lf 1335331) (lf 1080973869248757832) (lf 1335331) (lf 1335331)) (node (lf 119310502125765) (lf 7305703361494888349704) (lf 119310502125765) (lf 119310502125765)) (lf 958565) (lf 1008926172627337306))) (node (node (node (lf 900799099506311300) (lf 7084360466799689891884) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693907596) (lf 1130507969470382092) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 745555) (lf 7305631310497920057364) (lf 745555) (lf 745555)) (lf 3359031)) (node (node (lf 1204243) (lf 900818887158333492) (lf 1204243) (lf 1204243)) (node (lf 101167217918100) (lf 1130514568150859812) (lf 101167217918100) (lf 101167217918100)) (node (lf 193520556769312) (lf 7010528444612839030810) (lf 193520556769312) (lf 193520556769312)) (lf 3342697)) (node (node (lf 88521223397517) (lf 8043681241621995257920) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 138004682096744) (lf 13624729795) (lf 13624729795)) (node (lf 15906676909) (lf 1071967769371410506) (lf 15906676909) (lf 15906676909)) (lf 981883684142137396)) (node (node (lf 55528894341157) (lf 1008926169741606996) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 7453376393276635529224) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 25636487230) (lf 123154631311456))))) (node (node (node (node (node (lf 155653) (lf 1080989264223535204) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 1026943867054456916) (lf 125906229436579) (lf 125906229436579)) (node (lf 120410416439491) (lf 7969903241739952013320) (lf 120410416439491) (lf 120410416439491)) (lf 3219847)) (node (node (lf 614411) (lf 8264952087519248678956) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 137998105378828) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486623812) (lf 891813891221798932) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3359035)) (node (node (lf 10403094675) (lf 900818888634728500) (lf 10403094675) (lf 10403094675)) (node (lf 20804255794) (lf 1130507971215212582) (lf 20804255794) (lf 20804255794)) (node (lf 123709958062240) (lf 999900283084193824) (lf 123709958062240) (lf 123709958062240)) (lf 3506539)) (node (node (lf 87971467575436) (lf 8265060184905422045248) (lf 87971467575436) (lf 87971467575436)) (node (lf 8338874188302428700867) (lf 7010393326728413020168) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7584211051) (lf 98963160465419))) (node (node (node (lf 1204359) (lf 7379508363183486566428) (lf 1204359) (lf 1204359)) (node (lf 12416589991) (lf 8855473103149164445786) (lf 12416589991) (lf 12416589991)) (node (lf 130305886871693) (lf 7969660049559096819724) (lf 130305886871693) (lf 130305886871693)) (lf 3195149)) (node (node (lf 112711552966797) (lf 8486403088396713525292) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 138000119021610) (lf 16040452263) (lf 16040452263)) (node (lf 794713) (lf 891803995751366694) (lf 794713) (lf 794713)) (lf 3293511)) (node (node (lf 85771907383428) (lf 8412697181293080428596) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126004372998078618) (lf 138000118644778) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 130307497435301) (lf 8191210143922015158310) (lf 130307497435301) (lf 130307497435301)) (lf 3187075)) (node (node (lf 14966579355) (lf 8486511185782886891584) (lf 14966579355) (lf 14966579355)) (node (lf 1026932878649892996) (lf 909809597228335112) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 131407076245678) (lf 1080966174479351866))) (node (node (node (lf 2483134469) (lf 864776895999770652) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 138003608412254) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 999900281742016524) (lf 13893198023) (lf 13893198023)) (lf 3277089)) (node (node (lf 1302667) (lf 8412724198492798189612) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 1130507970409906202) (lf 12953460909) (lf 12953460909)) (node (lf 12765570287405265141786) (lf 12349259880) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3539285)) (node (node (lf 50029725442067) (lf 864793388674187322) (lf 50029725442067) (lf 50029725442067)) (node (lf 864796144299262110) (lf 138004682702958) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407143297191) (lf 7453340383171314171946) (lf 131407143297191) (lf 131407143297191)) (lf 774704907143184412)) (node (node (lf 106113677910173) (lf 1035937872303784008) (lf 106113677910173) (lf 106113677910173)) (node (lf 57730333745223) (lf 6272640657369000624136) (lf 57730333745223) (lf 57730333745223)) (lf 1666395640378834994) (lf 1026932874555457612))) (node (node (node (lf 319495) (lf 1035913683047972892) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 1130525561388253192) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16174882961) (lf 82473305047060) (lf 16174882961) (lf 16174882961)) (lf 3178801)) (node (node (lf 3288604689) (lf 8855274923874838855732) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 1130512368859136032) (lf 12550824099) (lf 12550824099)) (node (lf 778271) (lf 972888580253483082) (lf 778271) (lf 778271)) (lf 3514795)) (node (node (lf 8043618172539944263818) (lf 8486484160886587736122) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115221553312) (lf 138001997692998) (lf 106115221553312) (lf 106115221553312)) (node (lf 61030076801099) (lf 999903577860980798) (lf 61030076801099) (lf 61030076801099)) (lf 1035922481624170540)) (node (node (lf 3422871587) (lf 1080976068271833164) (lf 3422871587) (lf 3422871587)) (node (lf 13490495625) (lf 891813890416492552) (lf 13490495625) (lf 13490495625)) (lf 2015448) (lf 119855827992666)))) (node (node (node (node (lf 286731) (lf 1080990363735162982) (lf 286731) (lf 286731)) (node (lf 12148056197) (lf 125351439925332) (lf 12148056197) (lf 12148056197)) (node (lf 981896882577490058) (lf 675621317361434636) (lf 981896882577490058) (lf 981896882577490058)) (lf 3285391)) (node (node (lf 1663115) (lf 8855247897879028072492) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 1130491477332590612) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486509076) (lf 999883789738688538) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3522875)) (node (node (lf 14161207443) (lf 8265060178308352278580) (lf 14161207443) (lf 14161207443)) (node (lf 12953526453) (lf 1130525563401519142) (lf 12953526453) (lf 12953526453)) (node (lf 6778806307) (lf 882806693040783396) (lf 6778806307) (lf 6778806307)) (lf 3408241)) (node (node (lf 2214846491) (lf 981890277923520576) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 6493920521460625080328) (lf 55531042054213) (lf 55531042054213)) (lf 7584211023) (lf 864793387331960839))) (node (node (node (lf 1335435) (lf 8264952078723155656732) (lf 1335435) (lf 1335435)) (node (lf 11879620745) (lf 8855464099248444571744) (lf 11879620745) (lf 11879620745)) (node (lf 1062962225558880396) (lf 720658413146865676) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3211535)) (node (node (lf 7527046286980976582794) (lf 918828889097732140) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446957) (lf 138001863852100) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973385289) (lf 909820593284137002) (lf 5973385289) (lf 5973385289)) (lf 3244363)) (node (node (lf 86871553228934) (lf 8412724202890844700724) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 1130511270421233712) (lf 1564735) (lf 1564735)) (node (lf 1062975421309026468) (lf 8191246172719034187814) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3416479)) (node (node (lf 8191210140627843104918) (lf 1026926275271098432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6912860231) (lf 1071939183813967880) (lf 6912860231) (lf 6912860231)) (lf 1657386792662138928) (lf 981890277923356679))) (node (node (node (lf 9463472261) (lf 8486367050803601473564) (lf 9463472261) (lf 9463472261)) (node (lf 102816082665643) (lf 1130488177992351752) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714439) (lf 720658413683736596) (lf 16040714439) (lf 16040714439)) (lf 3162407)) (node (node (lf 1433735) (lf 1026915280154820652) (lf 1433735) (lf 1433735)) (node (lf 12953460881) (lf 1130522264061280282) (lf 12953460881) (lf 12953460881)) (node (lf 1126021967331803290) (lf 972881983183716414) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3490135)) (node (node (lf 85232590831888008332066826) (lf 8486367067296275890234) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 1130525565012131902) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108012517094375590) (lf 891817192172601406) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 85771235786780)) (node (node (lf 123708011454621) (lf 8486484168583169130568) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166948361) (lf 7305658325498614562824) (lf 48933166948361) (lf 48933166948361)) (lf 2023603) (lf 1080976068271767563))) (node (node (node (lf 1368199) (lf 8486511165991677591580) (lf 1368199) (lf 1368199)) (node (lf 130303739125901) (lf 137998776762380) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080977173958426768) (lf 6272586620770541846548) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 3309873)) (node (node (lf 1187981) (lf 8043645206227906461748) (lf 1187981) (lf 1187981)) (node (lf 1387172460461703204) (lf 1130534359092019232) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123160269373598) (lf 1071975468637208664) (lf 123160269373598) (lf 123160269373598)) (lf 3457381)) (node (node (lf 18143888236565) (lf 1026922976736215098) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 1130525565817438282) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098538) (lf 909835983359918150) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 864790093561856052)) (node (node (lf 11476967587) (lf 8855419052257054507084) (lf 11476967587) (lf 11476967587)) (node (lf 50033081294923) (lf 7969849198544423469064) (lf 50033081294923) (lf 50033081294923)) (lf 2056411) (lf 1026943867054456839)))) (node (node (node (node (lf 548899) (lf 7527046286976412385308) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 131948912394324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 182524098199620) (lf 6124985642184786214924) (lf 182524098199620) (lf 182524098199620)) (lf 3482023)) (node (node (lf 42334217805837) (lf 837764095804915756) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 1130507970007253012) (lf 11879702699) (lf 11879702699)) (node (lf 188022797303890) (lf 891800697216483360) (lf 188022797303890) (lf 188022797303890)) (lf 3440961)) (node (node (lf 3557007381) (lf 8855355988668131672116) (lf 3557007381) (lf 3557007381)) (node (lf 34638576115739) (lf 138001058709546) (lf 34638576115739) (lf 34638576115739)) (node (lf 15504023779) (lf 8191120071929467584550) (lf 15504023779) (lf 15504023779)) (lf 3539313)) (node (node (lf 6375596059) (lf 105560230494272) (lf 6375596059) (lf 6375596059)) (node (lf 125907840344261) (lf 720658412878430216) (lf 125907840344261) (lf 125907840344261)) (lf 7449960527) (lf 981886982408585274))) (node (node (node (lf 1597603) (lf 8855247889082935050268) (lf 1597603) (lf 1597603)) (node (lf 96768164659336) (lf 1035953265735155812) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449731147) (lf 6272586616372495335436) (lf 7449731147) (lf 7449731147)) (lf 3408153)) (node (node (lf 647175) (lf 1035922479140995116) (lf 647175) (lf 647175)) (node (lf 11216124826914795126800) (lf 16845553768) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1794139) (lf 891809493309505584) (lf 1794139) (lf 1794139)) (lf 3375437)) (node (node (lf 2214764553) (lf 8486529193584326639668) (lf 2214764553) (lf 2214764553)) (node (lf 516155) (lf 1130525564072607792) (lf 516155) (lf 516155)) (node (lf 61029942616135) (lf 999890383721447462) (lf 61029942616135) (lf 61029942616135)) (lf 3539325)) (node (node (lf 4362346525) (lf 1080969471202246720) (lf 4362346525) (lf 4362346525)) (node (lf 8486430125394151096454) (lf 7010483398720960593928) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175194289) (lf 105562445267008))) (node (node (node (lf 10000375941) (lf 8265042150715703230492) (lf 10000375941) (lf 10000375941)) (node (lf 837765199679471754) (lf 1130496974085505032) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16175079631) (lf 792716007721795604) (lf 16175079631) (lf 16175079631)) (lf 3326247)) (node (node (lf 1695919) (lf 1080958476085968940) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 1130493677161185312) (lf 1466419) (lf 1466419)) (node (lf 6510338139) (lf 891820488425783364) (lf 6510338139) (lf 6510338139)) (lf 3440987)) (node (node (lf 102815008792731) (lf 8265042167208377647162) (lf 102815008792731) (lf 102815008792731)) (node (lf 1441187619047604256) (lf 1130514570298343492) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 57731273498697) (lf 1071965575314260038) (lf 57731273498697) (lf 57731273498697)) (lf 85771235967004)) (node (node (lf 1008911880453079196) (lf 8855464086054305038408) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12101532535098123534344) (lf 828755799051681800) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 1859763) (lf 126450682986507))) (node (node (node (lf 9740205138888510980100) (lf 1035913683316555804) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 1130494775330652172) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 6272613642368306118676) (lf 1728595) (lf 1728595)) (lf 3473717)) (node (node (lf 11879587985) (lf 864790091615698996) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 138001058660388) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843297) (lf 7010510430214329516058) (lf 1843297) (lf 1843297)) (lf 3457383)) (node (node (lf 1279039888305635340) (lf 1080966172667363386) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624713411) (lf 1130534362850115672) (lf 13624713411) (lf 13624713411)) (node (lf 16175177933) (lf 999907975907491910) (lf 16175177933) (lf 16175177933)) (lf 98965106884660)) (node (node (lf 8338730055520019054755) (lf 8486529206778466173004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 7969876220142187741192) (lf 58829979639883) (lf 58829979639883)) (lf 2048236) (lf 1035951068658057312)))) (node (node (node (node (lf 1204357) (lf 8486276978811053899804) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 8855446081551400173658) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980293) (lf 7010429357724455305228) (lf 13758980293) (lf 13758980293)) (lf 3178761)) (node (node (lf 95118293082253) (lf 8412580083304722071596) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 137999045279770) (lf 11745452199) (lf 11745452199)) (node (lf 6510288981) (lf 792723704437407780) (lf 6510288981) (lf 6510288981)) (lf 3547567)) (node (node (lf 46732801187861) (lf 1035926877187506228) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629402) (lf 1130512369530224682) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 57731139018789) (lf 972878685722574886) (lf 57731139018789) (lf 57731139018789)) (lf 3506547)) (node (node (lf 12819112095) (lf 8486484164185122619456) (lf 12819112095) (lf 12819112095)) (node (lf 918844288368394372) (lf 101165137199112) (lf 918844288368394372) (lf 918844288368394372)) (lf 131957436235982) (lf 102261695397895))) (node (node (node (lf 1409359877) (lf 8043618171436002656284) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 16845553781) (lf 1400875) (lf 1400875)) (node (lf 1695947) (lf 7010528436916257636364) (lf 1695947) (lf 1695947)) (lf 3195163)) (node (node (lf 1187975) (lf 8412697176895033917484) (lf 1187975) (lf 1187975)) (node (lf 132503030849709) (lf 1130494776270176282) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558297154224275530) (lf 107764488781892) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391829)) (node (node (lf 153937533730836) (lf 8855473082258443518004) (lf 153937533730836) (lf 153937533730836)) (node (lf 106115691405471) (lf 138001998348358) (lf 106115691405471) (lf 106115691405471)) (node (lf 56631493189671) (lf 882806693443436586) (lf 56631493189671) (lf 56631493189671)) (lf 3441023)) (node (node (lf 6509830161) (lf 8855355999663247949896) (lf 6509830161) (lf 6509830161)) (node (lf 1646665) (lf 7969714090555602108424) (lf 1646665) (lf 1646665)) (lf 958547) (lf 1026930675263766600))) (node (node (node (lf 13221666949) (lf 918820093004709916) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 1130511267736879112) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101173905) (lf 891795199524126740) (lf 15101173905) (lf 15101173905)) (lf 3260715)) (node (node (lf 2214731789) (lf 8043618184630142189620) (lf 2214731789) (lf 2214731789)) (node (lf 417827) (lf 138001058627616) (lf 417827) (lf 417827)) (node (lf 6510338079) (lf 972886381230227526) (lf 6510338079) (lf 6510338079)) (lf 3375457)) (node (node (lf 120409073885339) (lf 981886979388637242) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691323553) (lf 1130534361507938372) (lf 106115691323553) (lf 106115691323553)) (node (lf 13282160193960349040712) (lf 891817186803892286) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 864785695783780396)) (node (node (lf 2617548835) (lf 981896874993287244) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 7453277314084833198088) (lf 14564270279) (lf 14564270279)) (lf 958549) (lf 1026940571136852058))) (node (node (node (lf 1138699) (lf 7379508371979579588652) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 1130511268005314572) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569923) (lf 8781370836397368541204) (lf 14698569923) (lf 14698569923)) (lf 3408183)) (node (node (lf 1812111379) (lf 8043681235024925491252) (lf 1812111379) (lf 1812111379)) (node (lf 99517749035156) (lf 1130525563267301412) (lf 99517749035156) (lf 99517749035156)) (node (lf 15101321433) (lf 999900282681540634) (lf 15101321433) (lf 15101321433)) (lf 3359083)) (node (node (lf 86322065875085) (lf 900825485704495168) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 5460866824533992112136) (lf 14161600707) (lf 14161600707)) (node (lf 15906480301) (lf 999917871512141912) (lf 15906480301) (lf 15906480301)) (lf 1008905281637974068)) (node (node (lf 10773132750418740527108) (lf 1026940568519524436) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291233317385855918090) (lf 7969885227341442498568) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 25636356158) (lf 1035953265466703883))))) (node (node (node (node (node (lf 286725) (lf 126450951569419) (lf 286725) (lf 286725)) (node (lf 12148121765) (lf 1035951066443415636) (lf 12148121765) (lf 12148121765)) (node (lf 8043708269824413548682) (lf 8191327221019652587528) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3227907)) (node (node (lf 1155211) (lf 8412526040109193527340) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 1130534357749841932) (lf 7449485359) (lf 7449485359)) (node (lf 12544308436063486623764) (lf 101165002719252) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3391803)) (node (node (lf 14161191059) (lf 8855337974269622157364) (lf 14161191059) (lf 14161191059)) (node (lf 20804157478) (lf 1130511269750145062) (lf 20804157478) (lf 20804157478)) (node (lf 1859683) (lf 891800694129475616) (lf 1859683) (lf 1859683)) (lf 3285391)) (node (node (lf 86321998758028) (lf 8412634137495366893632) (lf 86321998758028) (lf 86321998758028)) (node (lf 1613893) (lf 7305541231908302716936) (lf 1613893) (lf 1613893)) (lf 62129856929871) (lf 98965375500340))) (node (node (node (lf 1335431) (lf 7527082315773431414812) (lf 1335431) (lf 1335431)) (node (lf 11879637129) (lf 1080983764853407834) (lf 11879637129) (lf 11879637129)) (node (lf 15906480325) (lf 8191020978444014092300) (lf 15906480325) (lf 15906480325)) (lf 3244301)) (node (node (lf 6346382602072256233604) (lf 900814490588217388) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 138000521674800) (lf 16040583343) (lf 16040583343)) (node (lf 729161) (lf 1071947980846514214) (lf 729161) (lf 729161)) (lf 3457353)) (node (node (lf 98966516703378) (lf 8486484157588052852788) (lf 98966516703378) (lf 98966516703378)) (node (lf 1126004372998013082) (lf 1130534359763107882) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 129757741859012) (lf 855775195645329446) (lf 129757741859012) (lf 129757741859012)) (lf 3219847)) (node (node (lf 12819095703) (lf 1008911876761583680) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 972859992011636744) (lf 1630279) (lf 1630279)) (lf 1974385) (lf 900825487650652224))) (node (node (node (lf 4630618117) (lf 8043645193033766928412) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 138004682154094) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 101164465848332) (lf 14966972619) (lf 14966972619)) (lf 3178789)) (node (node (lf 1433739) (lf 1008900881645305900) (lf 1433739) (lf 1433739)) (node (lf 16174686381) (lf 1130511268944838682) (lf 16174686381) (lf 16174686381)) (node (lf 122610245001371) (lf 130854232965230) (lf 122610245001371) (lf 122610245001371)) (lf 3359063)) (node (node (lf 50031738724379) (lf 8043645209526441345082) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935485086) (lf 1130511271360757822) (lf 105565935485086) (lf 105565935485086)) (node (lf 1108016365720846534) (lf 8781541985277836836906) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 810733704162213916)) (node (node (lf 123705863954589) (lf 109958277005384) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166964745) (lf 828753600028393480) (lf 48933166964745) (lf 48933166964745)) (lf 2056439) (lf 1035940071326973963))) (node (node (node (lf 581639) (lf 85769021194268) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 137997836943368) (lf 97318390292645) (lf 97318390292645)) (node (lf 16175079569) (lf 1071939184619274260) (lf 16175079569) (lf 16175079569)) (lf 3211569)) (node (node (lf 9731940489) (lf 7379562419573154644020) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 1130514567882424352) (lf 12550824083) (lf 12550824083)) (node (lf 123710025195727) (lf 999910178017755210) (lf 123710025195727) (lf 123710025195727)) (lf 3375461)) (node (node (lf 8043618171440365453450) (lf 981886980462428218) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 1130534361642156102) (lf 1597507) (lf 1597507)) (node (lf 61030076604459) (lf 8781650082664010203198) (lf 61030076604459) (lf 61030076604459)) (lf 94565113888779)) (node (node (lf 3422904355) (lf 8265123241897275113548) (lf 3422904355) (lf 3422904355)) (node (lf 119310502109321) (lf 909828288926007304) (lf 119310502109321) (lf 119310502109321)) (lf 2015416) (lf 119856096428122)))) (node (node (node (node (lf 548875) (lf 131950724382826) (lf 548875) (lf 548875)) (node (lf 15369412773) (lf 1080989262411497556) (lf 15369412773) (lf 15369412773)) (node (lf 981897982089117834) (lf 5682263784414951669772) (lf 981897982089117834) (lf 981897982089117834)) (lf 3318163)) (node (node (lf 1155085) (lf 7084387488397454164012) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 1130493676355878932) (lf 4228243495) (lf 4228243495)) (node (lf 6376071239) (lf 792721505414152224) (lf 6376071239) (lf 6376071239)) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 8412634130898297126964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515701) (lf 137999850209318) (lf 1515701) (lf 1515701)) (node (lf 7181492323) (lf 891813892295540772) (lf 7181492323) (lf 7181492323)) (lf 3441009)) (node (node (lf 4228128799) (lf 1008911876090396736) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 828743704423596040) (lf 55531042086981) (lf 55531042086981)) (lf 7584210991) (lf 864793387331960843))) (node (node (node (lf 1597579) (lf 8412526031313100505116) (lf 1597579) (lf 1597579)) (node (lf 12416491657) (lf 1035951066711900256) (lf 12416491657) (lf 12416491657)) (node (lf 1695823) (lf 792716007184924684) (lf 1695823) (lf 1695823)) (lf 3244303)) (node (node (lf 7527046286980775231620) (lf 981879282807242796) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62125695672337) (lf 138001998069830) (lf 62125695672337) (lf 62125695672337)) (node (lf 6510288969) (lf 972870988067438634) (lf 6510288969) (lf 6510288969)) (lf 3260747)) (node (node (lf 86871553228934) (lf 8486511179185817124916) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362592315) (lf 1130512369932877872) (lf 4362592315) (lf 4362592315)) (node (lf 129757741613220) (lf 909818391173873702) (lf 129757741613220) (lf 129757741613220)) (lf 3441021)) (node (node (lf 1318945) (lf 8855464081656258527296) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 828747002958528520) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 202317723713584) (lf 1008911878707740736))) (node (node (node (lf 10000343173) (lf 864776897476165660) (lf 10000343173) (lf 10000343173)) (node (lf 783720904639398026) (lf 1130491476527284232) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 738672812193251348) (lf 16040845519) (lf 16040845519)) (lf 3211559)) (node (node (lf 1695879) (lf 8855464070661142249516) (lf 1695879) (lf 1695879)) (node (lf 16174817457) (lf 1130525562596212762) (lf 16174817457) (lf 16174817457)) (node (lf 1126020317460381850) (lf 999903580947988542) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3539287)) (node (node (lf 85232590957989897477251082) (lf 864793390150582330) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926223028272) (lf 138001460822078) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108016365720617126) (lf 999903583229689918) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1008892087766876188)) (node (node (lf 123708011454609) (lf 981894677043822664) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259970569) (lf 7453232278088559411208) (lf 57729259970569) (lf 57729259970569)) (lf 2056419) (lf 1080976070084001868))) (node (node (node (lf 1630343) (lf 1008892085552283676) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 1130488178260787212) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069697327248) (lf 7305604288900155785236) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3375413)) (node (node (lf 10805715081) (lf 8265006135112823734324) (lf 10805715081) (lf 10805715081)) (node (lf 1387172460461703188) (lf 1130494776941264932) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1008928926708908190) (lf 1071978767172091998) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506533)) (node (node (lf 18143888236557) (lf 8855464078357723643962) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570650179) (lf 138002266128458) (lf 5570650179) (lf 5570650179)) (node (lf 1630363545428901930) (lf 8781560015069509140550) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 864790093830291508)) (node (node (lf 12013838499) (lf 8412724216084984234060) (lf 12013838499) (lf 12013838499)) (node (lf 58829174317131) (lf 8191210127429340741640) (lf 58829174317131) (lf 58829174317131)) (lf 2056379) (lf 1026943869403299936)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774704903452196892) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 8412724223781565628506) (lf 1368103) (lf 1368103)) (node (lf 182524098199564) (lf 6272559594774731063308) (lf 182524098199564) (lf 182524098199564)) (lf 3514795)) (node (node (lf 80999653353768227677749252) (lf 7379562415175108132908) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 1130512368053829652) (lf 11879702695) (lf 11879702695)) (node (lf 188022394601542) (lf 972865490509299744) (lf 188022394601542) (lf 188022394601542)) (lf 3473729)) (node (node (lf 5704491029) (lf 981883680853753908) (lf 5704491029) (lf 5704491029)) (node (lf 34638576050203) (lf 855777395541000234) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 8781415882289246978086) (lf 15369789635) (lf 15369789635)) (lf 3359091)) (node (node (lf 6375858207) (lf 1080969471202066496) (lf 6375858207) (lf 6375858207)) (node (lf 125907571875973) (lf 747680010642702344) (lf 125907571875973) (lf 125907571875973)) (lf 7449960495) (lf 981886982677020730))) (node (node (node (lf 7158066364012550996100) (lf 7084387479601361141788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101166211170440) (lf 8855473108646722584676) (lf 101166211170440) (lf 101166211170440)) (node (lf 6375989319) (lf 6272613637970259607564) (lf 6375989319) (lf 6375989319)) (lf 3424537)) (node (node (lf 647215) (lf 94565114216492) (lf 647215) (lf 647215)) (node (lf 91882494649641645491191824) (lf 138004682424430) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232909905947) (lf 972874286602321968) (lf 52232909905947) (lf 52232909905947)) (lf 3457357)) (node (node (lf 5972959253) (lf 1026919678201331764) (lf 5972959253) (lf 5972959253)) (node (lf 516143) (lf 138000521297968) (lf 516143) (lf 516143)) (node (lf 61029942616103) (lf 8781650069469870669862) (lf 61029942616103) (lf 61029942616103)) (lf 3359103)) (node (node (lf 6509830173) (lf 918844280784126024) (lf 6509830173) (lf 6509830173)) (node (lf 1035937878814244998) (lf 7231844327605877866504) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16175177905) (lf 1080969471201902599))) (node (node (node (lf 11074117765) (lf 8855337961075482624028) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 1130500272620437512) (lf 1417261) (lf 1417261)) (node (lf 15101173961) (lf 101165137297428) (lf 15101173961) (lf 15101173961)) (lf 3162411)) (node (node (lf 7600842271574581133446) (lf 7084387492795500675124) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 434227) (lf 1130494776672829472) (lf 434227) (lf 434227)) (node (lf 6510338139) (lf 999906879482871876) (lf 6510338139) (lf 6510338139)) (lf 3473755)) (node (node (lf 120407194837147) (lf 8855337977568157040698) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926222913568) (lf 1130522266879852612) (lf 175926222913568) (lf 175926222913568)) (node (lf 62129454243913) (lf 130854232637544) (lf 62129454243913) (lf 62129454243913)) (lf 810742500255236140)) (node (node (lf 1008911880453079184) (lf 1035937872572366920) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12101532535098123517960) (lf 7010528434717234380808) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1728691) (lf 9329000532))) (node (node (node (lf 13490004101) (lf 8855473069064303984668) (lf 13490004101) (lf 13490004101)) (node (lf 792728653582860428) (lf 1130496974353940492) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 696403) (lf 828750302298767380) (lf 696403) (lf 696403)) (lf 3506485)) (node (node (lf 1319057) (lf 8855301945472603127860) (lf 1319057) (lf 1319057)) (node (lf 101716973625493) (lf 1130507971080994852) (lf 101716973625493) (lf 101716973625493)) (node (lf 193520556818520) (lf 7305658335394219212826) (lf 193520556818520) (lf 193520556818520)) (lf 3228009)) (node (node (lf 1279038238836817932) (lf 7527172407557188288576) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161584323) (lf 138003608305758) (lf 14161584323) (lf 14161584323)) (node (lf 16175177901) (lf 8781650087062056714310) (lf 16175177901) (lf 16175177901)) (lf 98961684070411)) (node (node (lf 1351717) (lf 1026932872340865100) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 8191237149027105013768) (lf 58829979607107) (lf 58829979607107)) (lf 7449862207) (lf 1035951068926492768)))) (node (node (node (node (lf 1335429) (lf 774704904928591900) (lf 1335429) (lf 1335429)) (node (lf 11879637157) (lf 1026940568922259546) (lf 11879637157) (lf 11879637157)) (node (lf 15906480331) (lf 7231790286609372577804) (lf 15906480331) (lf 15906480331)) (lf 3227913)) (node (node (lf 112710479126669) (lf 864785693569187884) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 137999447932960) (lf 12819226795) (lf 12819226795)) (node (lf 5973385289) (lf 101166076837924) (lf 5973385289) (lf 5973385289)) (lf 3162439)) (node (node (lf 99516339626131) (lf 98963160727604) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015911276699) (lf 1130514568553513002) (lf 105015911276699) (lf 105015911276699)) (node (lf 13134604255219359170628) (lf 1071957877524906022) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3539315)) (node (node (lf 14966595743) (lf 981890278997311552) (lf 14966595743) (lf 14966595743)) (node (lf 8412634141899923931268) (lf 855766401699790856) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 131957436235950) (lf 102263641948218))) (node (node (node (lf 2483101701) (lf 8264979100320919928860) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 138000521404464) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695943) (lf 7010555458514021908492) (lf 1695943) (lf 1695943)) (lf 3277083)) (node (node (lf 1302673) (lf 8486484153190006341676) (lf 1302673) (lf 1302673)) (node (lf 12953460911) (lf 1130496975293464602) (lf 12953460911) (lf 12953460911)) (node (lf 1558297154224275482) (lf 108864000409670) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3424597)) (node (node (lf 153937533632520) (lf 1080962874132480052) (lf 153937533632520) (lf 153937533632520)) (node (lf 864796144299262110) (lf 138002266783818) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029808136231) (lf 891813892698193962) (lf 61029808136231) (lf 61029808136231)) (lf 3473791)) (node (node (lf 6510092321) (lf 981894675970031688) (lf 6510092321) (lf 6510092321)) (node (lf 48933166964805) (lf 720650714149552136) (lf 48933166964805) (lf 48933166964805)) (lf 811091) (lf 1035937874518523976))) (node (node (node (lf 13221798021) (lf 981870486714220572) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 1130512367248523272) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174915729) (lf 909809598033641492) (lf 16174915729) (lf 16174915729)) (lf 3309867)) (node (node (lf 3288473613) (lf 8264979113515059462196) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 855771897982861344) (lf 12550840499) (lf 12550840499)) (node (lf 778331) (lf 999907978994499654) (lf 778331) (lf 778331)) (lf 3408225)) (node (node (lf 102815008776339) (lf 1008908577555513402) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115624272048) (lf 1130514570432561222) (lf 106115624272048) (lf 106115624272048)) (node (lf 1621353597059760200) (lf 8781541996272953114686) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 94567328809004)) (node (node (lf 2885984291) (lf 1008918473160163404) (lf 2885984291) (lf 2885984291)) (node (lf 13490512009) (lf 7969786148149640167432) (lf 13490512009) (lf 13490512009)) (lf 958517) (lf 1035947770123173978))) (node (node (node (lf 106507) (lf 7527082324569524437036) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1130512367516958732) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 828753600833699860) (lf 14698569875) (lf 14698569875)) (lf 3424567)) (node (node (lf 3422773267) (lf 8265042163909842763828) (lf 3422773267) (lf 3422773267)) (node (lf 101167217803412) (lf 1130534359360454692) (lf 101167217803412) (lf 101167217803412)) (node (lf 123710025179297) (lf 7305766421785276301338) (lf 123710025179297) (lf 123710025179297)) (lf 3391851)) (node (node (lf 88521223348365) (lf 8855337980866691924032) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 675616919046422536) (lf 15235342531) (lf 15235342531)) (node (lf 1080994217999302828) (lf 1071975465952804952) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1008905281906409524)) (node (node (lf 10773348923200854310916) (lf 1035947767908483156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385788735498) (lf 8191246156226359771144) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 210014103650366) (lf 125351439925259))))) (node (node (node (node (node (lf 548869) (lf 126453166194790) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 123152416637012) (lf 11611185285) (lf 11611185285)) (node (lf 927853687049044106) (lf 972852293282758664) (lf 927853687049044106) (lf 927853687049044106)) (lf 3252619)) (node (node (lf 1269899) (lf 8486313016404165951532) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 137998776827924) (lf 3154468903) (lf 3154468903)) (node (lf 102762974708232082422267924) (lf 891794097059708948) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3440955)) (node (node (lf 10403111059) (lf 918833285667848244) (lf 10403111059) (lf 10403111059)) (node (lf 20804255782) (lf 1130512369261789222) (lf 20804255782) (lf 20804255782)) (node (lf 6913040483) (lf 7010528450110397169700) (lf 6913040483) (lf 6913040483)) (lf 3342703)) (node (node (lf 87971467526284) (lf 8486421113790339317824) (lf 87971467526284) (lf 87971467526284)) (node (lf 46734412161093) (lf 7453115184498247565320) (lf 46734412161093) (lf 46734412161093)) (lf 62129856929839) (lf 1080962874132037643))) (node (node (node (lf 1597575) (lf 810733700471226396) (lf 1597575) (lf 1597575)) (node (lf 12416508041) (lf 8486529217773582450784) (lf 12416508041) (lf 12416508041)) (node (lf 13758931085) (lf 666609717644263436) (lf 13758931085) (lf 13758931085)) (lf 3293453)) (node (node (lf 7526974222789667537028) (lf 8855337969871575646252) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959783715651750) (lf 16845832342) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287332425) (lf 792727002972291114) (lf 53332287332425) (lf 53332287332425)) (lf 3539273)) (node (node (lf 98966046916740) (lf 981883681927544884) (lf 98966046916740) (lf 98966046916740)) (node (lf 1126002723126591642) (lf 138001058758704) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 129757741858980) (lf 8781505954281794551846) (lf 129757741858980) (lf 129757741858980)) (lf 3375485)) (node (node (lf 14966579351) (lf 8855446067257749012544) (lf 14966579351) (lf 14966579351)) (node (lf 5302198343) (lf 999881589775908872) (lf 5302198343) (lf 5302198343)) (lf 62129856913457) (lf 105562176651328))) (node (node (node (lf 2483200005) (lf 8265006121918684200988) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 1130480481410842632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 8191210129628363997196) (lf 16040714443) (lf 16040714443)) (lf 3195173)) (node (node (lf 1695883) (lf 8855446056262632734764) (lf 1695883) (lf 1695883)) (node (lf 132504104607917) (lf 1130512368456482842) (lf 132504104607917) (lf 132504104607917)) (node (lf 1126021967331868874) (lf 882809990636142654) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3408215)) (node (node (lf 50031738740763) (lf 8265006138411358617658) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015844126878) (lf 1130512370872401982) (lf 105015844126878) (lf 105015844126878)) (node (lf 1108016365720846502) (lf 891813893100847152) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 864776899690758172)) (node (node (lf 106113677893777) (lf 1080973869248577608) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729259986953) (lf 7010510420318724866056) (lf 57729259986953) (lf 57729259986953)) (lf 2023651) (lf 1035940073810214988))) (node (node (node (lf 1122439) (lf 1080949679992766492) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 1130534357481406472) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069697327304) (lf 5903651739295679725588) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 3244337)) (node (node (lf 10805715085) (lf 7527136372163099492404) (lf 10805715085) (lf 10805715085)) (node (lf 837768498751226002) (lf 1130525562998865952) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123710025195679) (lf 111060741587018) (lf 123710025195679) (lf 123710025195679)) (lf 3391845)) (node (node (lf 8043618172539877081226) (lf 8855419042361449857082) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4765294659) (lf 1130522267282505802) (lf 4765294659) (lf 4765294659)) (node (lf 58830516477995) (lf 1071961172301643838) (lf 58830516477995) (lf 58830516477995)) (lf 1080958477897957420)) (node (node (lf 6644129827) (lf 8486484170782192386124) (lf 6644129827) (lf 6644129827)) (node (lf 14564270217) (lf 999900281473581064) (lf 14564270217) (lf 14564270217)) (lf 16510550200) (lf 1080983764853276683)))) (node (node (node (node (lf 286739) (lf 6641602571436743295004) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 126450951569492) (lf 15369281669) (lf 15369281669)) (node (lf 1679437) (lf 5903624713299868942348) (lf 1679437) (lf 1679437)) (lf 3416479)) (node (node (lf 24740957921293) (lf 7379535393577343860780) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449468967) (lf 1130494775867523092) (lf 7449468967) (lf 7449468967)) (node (lf 6376022087) (lf 101165808402464) (lf 6376022087) (lf 6376022087)) (lf 3375425)) (node (node (lf 1220629) (lf 8486421107193269551156) (lf 1220629) (lf 1220629)) (node (lf 1581241) (lf 1130534359494672422) (lf 1581241) (lf 1581241)) (node (lf 7181459523) (lf 101166076461092) (lf 7181459523) (lf 7181459523)) (lf 3457393)) (node (node (lf 6375612447) (lf 1026926274868314176) (lf 6375612447) (lf 6375612447)) (node (lf 125907571876035) (lf 7010429355525432049672) (lf 125907571876035) (lf 125907571876035)) (lf 7449960551) (lf 864793392365174842))) (node (node (node (lf 1335443) (lf 8486313007608072929308) (lf 1335443) (lf 1335443)) (node (lf 12416589961) (lf 8855473106447699329120) (lf 12416589961) (lf 12416589961)) (node (lf 5302214727) (lf 101165137231884) (lf 5302214727) (lf 5302214727)) (lf 3293455)) (node (node (lf 139271) (lf 1008900880974118956) (lf 139271) (lf 139271)) (node (lf 62126769446929) (lf 138002266505290) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101272265) (lf 999892585831710762) (lf 15101272265) (lf 15101272265)) (lf 3293515)) (node (node (lf 10134634630) (lf 1008905279691817012) (lf 10134634630) (lf 10134634630)) (node (lf 4362592315) (lf 1130514568956166192) (lf 4362592315) (lf 4362592315)) (node (lf 1892455) (lf 8781559997477323096102) (lf 1892455) (lf 1892455)) (lf 3473789)) (node (node (lf 2214846493) (lf 1035933474525855808) (lf 2214846493) (lf 2214846493)) (node (lf 127007486189767) (lf 6272613635771236352008) (lf 127007486189767) (lf 127007486189767)) (lf 202317723664432) (lf 1035933476472012864))) (node (node (node (lf 11074084997) (lf 900805693018800156) (lf 11074084997) (lf 11074084997)) (node (lf 837765199746654346) (lf 1130493675550572552) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 15101190349) (lf 747680011448008724) (lf 15101190349) (lf 15101190349)) (lf 3227943)) (node (node (lf 1433759) (lf 1035922479409578028) (lf 1433759) (lf 1433759)) (node (lf 132504104607889) (lf 137999044902938) (lf 132504104607889) (lf 132504104607889)) (node (lf 9224371956382669815962) (lf 104463671820350) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3359067)) (node (node (lf 85232590957989897410068490) (lf 8855301948771138011194) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028256) (lf 1130534361105285182) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870067985174806694) (lf 104465953521726) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1026906486276390940)) (node (node (lf 864779649745649808) (lf 8855419050058031251528) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57730333745161) (lf 747672311913824264) (lf 57730333745161) (lf 57730333745161)) (lf 2056371) (lf 123154362794068))) (node (node (node (lf 1122313) (lf 8855446047466539712540) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 1130491476795719692) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069697294480) (lf 8781343814799604269076) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 3391797)) (node (node (lf 11879456905) (lf 8412580087702768582708) (lf 11879456905) (lf 11879456905)) (node (lf 11363716796102272647188) (lf 1130496975964553252) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123160269275294) (lf 130851950936168) (lf 123160269275294) (lf 123160269275294)) (lf 3539301)) (node (node (lf 15944730714125) (lf 1035930175990972474) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644392003) (lf 1130534361910591562) (lf 6644392003) (lf 6644392003)) (node (lf 1630361895557480490) (lf 8191327255104513048646) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 900818890580885556)) (node (node (lf 11476983971) (lf 1008918473831350348) (lf 11476983971) (lf 11476983971)) (node (lf 50032947060803) (lf 8781505937789120135176) (lf 50032947060803) (lf 50032947060803)) (lf 3113076) (lf 1026943867054456843)))) (node (node (node (node (lf 1106053) (lf 8264916049926136627228) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 8486511200076538052698) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495237412451287052) (lf 6493920523659648335884) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3547567)) (node (node (lf 81000833945388945089052676) (lf 864785692092792876) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 1130525562193559572) (lf 12819243183) (lf 12819243183)) (node (lf 188022797254726) (lf 999887088273571872) (lf 188022797254726) (lf 188022797254726)) (lf 3506497)) (node (node (lf 3556941829) (lf 1008905279020630068) (lf 3556941829) (lf 3556941829)) (node (lf 32439015923739) (lf 1130507971483648042) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789603) (lf 855785095410728998) (lf 15369789603) (lf 15369789603)) (lf 3391859)) (node (node (lf 10805829787) (lf 8265123235300205346880) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311429) (lf 765694409152217096) (lf 125907840311429) (lf 125907840311429)) (lf 110620845065368920025317422) (lf 1035930177937129530))) (node (node (node (lf 1089541) (lf 7379535384781250838556) (lf 1089541) (lf 1089541)) (node (lf 101166882275464) (lf 1080989262411546724) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449731143) (lf 7453205258689818394636) (lf 7449731143) (lf 7449731143)) (lf 3490073)) (node (node (lf 81605370723245044590002182) (lf 1080958476085788716) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124835161333678096) (lf 1130491477735243802) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232909840411) (lf 999895884366594096) (lf 52232909840411) (lf 52232909840411)) (lf 3490125)) (node (node (lf 5972860937) (lf 8855464075059188760628) (lf 5972860937) (lf 5972860937)) (node (lf 516127) (lf 1130534360165761072) (lf 516127) (lf 516127)) (node (lf 57731273252903) (lf 7010555475006696325162) (lf 57731273252903) (lf 57731273252903)) (lf 3383707)) (node (node (lf 53330676293661) (lf 8043699260418551283784) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177416278150) (lf 7305631303900850290696) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 132507124990128) (lf 1080969472745799744))) (node (node (node (lf 13221601413) (lf 8265060165114212745244) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 138001058430984) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174915785) (lf 855766402505097236) (lf 16174915785) (lf 16174915785)) (lf 3195179)) (node (node (lf 1187857) (lf 7379535397975390371892) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 1130496975696117792) (lf 3959857203) (lf 3959857203)) (node (lf 794719) (lf 107762206703684) (lf 794719) (lf 794719)) (lf 3490139)) (node (node (lf 102814874558611) (lf 8043699252721969889338) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389105) (lf 1130525565414785092) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129454227529) (lf 7969885257028256448574) (lf 62129454227529) (lf 62129454227529)) (lf 837764092583575559)) (node (node (lf 1008911880453062800) (lf 8855473093253559795784) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13490512069) (lf 7305676339897124077576) (lf 13490512069) (lf 13490512069)) (lf 1126035161941164210) (lf 131948912214023))) (node (node (node (lf 13490069641) (lf 1080949679992946716) (lf 13490069641) (lf 13490069641)) (node (lf 1062946280693907620) (lf 1130500272888872972) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107603027) (lf 7010483405318030360596) (lf 6107603027) (lf 6107603027)) (lf 3522869)) (node (node (lf 1450129) (lf 7527172400960118521908) (lf 1450129) (lf 1450129)) (node (lf 101167217918116) (lf 1130512369127571492) (lf 101167217918116) (lf 101167217918116)) (node (lf 1585320401457315872) (lf 8191102050933888303130) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3309929)) (node (node (lf 88521223397525) (lf 900825484228100160) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 1130534363252768862) (lf 15235326147) (lf 15235326147)) (node (lf 15906676941) (lf 1071965570348154950) (lf 15906676941) (lf 15906676941)) (lf 98965375320116)) (node (node (lf 29140078338083) (lf 8855473095452583051340) (lf 29140078338083) (lf 29140078338083)) (node (lf 99739700883462732043010058) (lf 882780300735184904) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 25636487262) (lf 123154362876000)))) (node (node (node (node (lf 1597573) (lf 8855211860285916020764) (lf 1597573) (lf 1597573)) (node (lf 12416508069) (lf 8855464095949909688410) (lf 12416508069) (lf 12416508069)) (node (lf 13758980237) (lf 7305577262904345001996) (lf 13758980237) (lf 13758980237)) (lf 3326217)) (node (node (lf 95118293049477) (lf 900814489111822380) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 137999716368420) (lf 16040452267) (lf 16040452267)) (node (lf 729173) (lf 101166211055654) (lf 729173) (lf 729173)) (lf 3211591)) (node (node (lf 99516339626117) (lf 1080962874132299828) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015911211163) (lf 1130522265135022122) (lf 105015911211163) (lf 105015911211163)) (node (lf 13134604255219359170596) (lf 7305766428382346068006) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3252619)) (node (node (lf 10671579287) (lf 8855419045659984740416) (lf 10671579287) (lf 10671579287)) (node (lf 1026930679425286276) (lf 882787999464062984) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 131957436039342) (lf 102261695397899))) (node (node (node (lf 4630585349) (lf 837755299711893532) (lf 4630585349) (lf 4630585349)) (node (lf 58827831894059) (lf 138001460928574) (lf 58827831894059) (lf 58827831894059)) (node (lf 1827023) (lf 882806691430170636) (lf 1827023) (lf 1827023)) (lf 3490077)) (node (node (lf 1433745) (lf 981879283881033772) (lf 1433745) (lf 1433745)) (node (lf 16174686383) (lf 1130500273828397082) (lf 16174686383) (lf 16174686383)) (node (lf 1558297154224209946) (lf 111063023665226) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3473749)) (node (node (lf 153937533730824) (lf 7379562422871689527354) (lf 153937533730824) (lf 153937533730824)) (node (lf 105565935583406) (lf 138003608961118) (lf 105565935583406) (lf 105565935583406)) (node (lf 13208364209916567371846) (lf 101166479114282) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3506559)) (node (node (lf 53330676293649) (lf 1008916274136907848) (lf 53330676293649) (lf 53330676293649)) (node (lf 57729259987013) (lf 828752500516749320) (lf 57729259987013) (lf 57729259987013)) (lf 811059) (lf 1080973870792310856))) (node (node (node (lf 1105927) (lf 1008892084881096732) (lf 1105927) (lf 1105927)) (node (lf 1351106279510458404) (lf 1130514566271811592) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16175079625) (lf 972859992816943124) (lf 16175079625) (lf 16175079625)) (lf 3457325)) (node (node (lf 2214731785) (lf 8486340042399976734772) (lf 2214731785) (lf 2214731785)) (node (lf 12148170915) (lf 1130507970812559392) (lf 12148170915) (lf 12148170915)) (node (lf 6376087631) (lf 108861718331462) (lf 6376087631) (lf 6376087631)) (lf 3440993)) (node (node (lf 120409073868947) (lf 1080966172667183162) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115624272032) (lf 1130522267014070342) (lf 106115624272032) (lf 106115624272032)) (node (lf 1621357445551800392) (lf 7969903271426765963326) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 981879282806915079)) (node (node (lf 6644080675) (lf 1035940071327039564) (lf 6644080675) (lf 6644080675)) (node (lf 119310502125705) (lf 855785093397463048) (lf 119310502125705) (lf 119310502125705)) (lf 2023655) (lf 1035947767908483083))) (node (node (node (lf 221195) (lf 810742496564248620) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 1130514566540247052) (lf 3288719403) (lf 3288719403)) (node (lf 119860928987282) (lf 855785094202769428) (lf 119860928987282) (lf 119860928987282)) (lf 3506487)) (node (node (lf 5570256915) (lf 8412616116499787612212) (lf 5570256915) (lf 5570256915)) (node (lf 4228276263) (lf 1130496976098770982) (lf 4228276263) (lf 4228276263)) (node (lf 15101321377) (lf 828753601639006240) (lf 15101321377) (lf 15101321377)) (lf 3441003)) (node (node (lf 720662262378037388) (lf 918839882737614912) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161633475) (lf 5903588682303826657288) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 1071978764487688286) (lf 1957999) (lf 1957999)) (lf 1026919677798285323)) (node (node (lf 12148056227) (lf 119853881704532) (lf 12148056227) (lf 12148056227)) (node (lf 120410416455883) (lf 891787499989942280) (lf 120410416455883) (lf 120410416455883)) (lf 3187075) (lf 125353654567012))))))
set_option maxRecDepth 524288 in
private def p27954 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38ce0578e3f1c2e0a842f68e33068d393e5638dbf1591390672080b69c9b025415886230e4a1992723c43b01a902be057821f0bda391c0cd8e4b86c60cfa4d8c9b30b1e26c2724c5f10b6d391e1508e249c8318bc15a860d0cd5195600383ac80130a142f582b11c16198c00480650bfe2a8c55686551b7e3902722c07f01022af2057c2a10bda02bc1a34dff810a05f470340af834a02bc54f4a8d810a05a40b580a500a62a32057c1a5154a08fc15080850ebe37fc71981dd051602040cd81a1034a06a40c480d10be209dc03585ed0bd617342e28257015e0cfc10d8349056215143318dbf0bfe1954720c2430c07159455740af810a17ac05780e30c0638ac5724e33834a2a8a713c7050c79180e14580810bd610cc2b288bf0486195c301862b016e038c55b84b715cd37fe0178e2d006617c415080850ebe09dc11f85ed0bd60d1c06881a9034a10345518aa5153e2a6c5578ab104ae159425b88be95f30a2c0408b2f15f22b945b5825701c610e4705475f8bda38ca11fc5f10bda08fc72080850ebe37fc1508e2704ee38ce0f78252809307740408427083e2d6c5b7804906d20052707c5ed1c6537fe3af823f0be217b46ff81891c1e2bac71c82771c870a741a34dff9bfe2cdc713c5ed1c4e0cfa6ffc75f161e3904042823f04aa17c42f682a904ee0a74129802f1c5a2b4403f8dff1c26038c5758e31168537fe2f6829d1c82021412980251bfe10b470280d503522dda709c28100c617b47218e0a8ebf1d7c7094e4386920cfa70ace150c95387e0bc8e369c27384c70f8e4314cd387e71280cb1c3d390e1168b429c8308fc71f82970bda39043af83429c8308fc7138e3f8be217b413c827b01120a740f582529c7b1114278469d8e461a7271dc7250c5538e60cd85ed052e0d6c1a1423f847e2d0a71bc5ed0bd638d604381629c1338240b68085150938be1a3829706c508fe11f80cb1c5d38ce1ab833e9c6317b40cd8359068508fe11f8e2f8ebe3892716c1a11bf108fe11f8e17164a17b40678297166e095c57e833f06b22bac70f822d14cd387e0998a99156a04040954e158e46186a11fc5ed0ebe08fc19f475f834a2ad2305c40f07ed08fe2f683470692385c59285eb0bda387c44888bf047e1d843af8e150102182a70fce171c3e2c92305c0bf01a60a5c59b860b15d60d645a14e298e6e1c52713c3571685385e2f680891c2d387e70c83491c3e38542f580811c522ddc71280bf018a034c13e82a1052e2c3c59b80631c4d38a60408e1906922ad470f8e150bda0d1c70285eb018a034c13e82a1052e38345878b3715a2018c70584b701ba38a45b74e2b883e1022714c409083e2a12713c60b1b3a2baa712c5ed068d388e30686509c4314242b486198c321bea70fc1a909ba2dda70ec7390dfb1cac37e4e1b8ca202dc306862e9c3317b419f4e0d8bda17ac7064e17853a093a70ace0f1c272bac5a18e118bda0d6419f4e0f831217b42f5818b15a22ad40438e0d820e059a705c2b10cd302dc321c6630e4618a2305c5ed0bd6038c15886630cd217fc30586290c8602dc7028b7709da13cc0e081691c12058c5684e0982d205ac0b68a99150a381e02980a49c0b17ac21a84311c072d946df8b6e9c0317b406480cb068d37fe2f680bd0e1f02fc1a346138c261c3a6fec7350bf137ee1068dbc9bf317b42f58df7810e059a6fac44909e10d062e685c50a8d0cfe1a080cf067d1a062f682a50b4603441a146178c2e1a026f1cde30d05328e6708ca30a6a337a6f9c30f0bc937c60da84f69bdf1cd42fd466f8e5619ba6f6c0d309dd1cd639a86198c321c9e39385ee9bd7183c36e4de98c321a3a30ac6e10c2a1a5c1a746798e6e19e235ec5db0c231af4308872d8e5a17ba6f3c4f50d761cac36e46718ce20d3c30886929bcb1cd46f1c7370cd937861768dad8bde36b43384ddf869e1ca6348860f8c1e1ca42f74ddd88ea373a38cc7190b85376e39086bc8c6f185431b4dd98d721b3e39b86ce9baf184433e83029bab1ae4362c7370d89374e2f68323064a0b8c12642cf8e4219c2160c2cf058203520e4c09d0392060a6e8c1c7013a060a6e7c4a3092537362e685f29b970a6c1264dc98bee11c62d487350e6e1c22233c467018211c26e3c331060137162ed849d08ea120a6e1c01b00620e6a0f6c1ed03d60c9a6e0c323064e02240f5829d049910161bc84049b7f022c2218379081936f618482f69b770acc6dcc64b0e46198a193c5ed064d36de06080d103a10ec603683b09b6b019c07680789b670b7417b4db1818e033401a4daf8bde1ba46d6c7210e5936ae0368443076136a603380f507ce01e26d3c44d01a93696076806707ca01e20ebc4b31b3a367a0e9c1d7017a074a6d1c4af0bd1368614c85a0880b022c22184049b3f297c25b8a629b2f022c1b98d9689d710f403683d706e20eca274c4eb01a213a26cec19d09fe10fc2764d9b80ce10f41ee83b29b33019c07883e300f1365e20d843b0809365621e83dd0761364e2f7834d0e521cac3484d918422080c01a4d8f87e212ec6c6c5ef0d9e362e39b87269b130fc42b646e78e561b9a12fc25f0bde197c388872e9b0f15ec2f94d8587e213022c3c7370e6916162c28587016d16be15585ae9acb0b6419683189ab335946ac853d1a45360e0f7829b0435360626984790975) (q (ReplayFast.packedGroup 6 0x1e6c4b5c30f06b925a60cc8a9a8f3f2b442fa8acc8f37058c56185ed1dbe058c1998ac28ebf0ccc4a641638bda0cfc15c81631cb62afc3af80af1d7a17b41a48e1715760a040318ebd0bd6389471880d1031206a455b8eb7159a038c6df8ac9010610c4705475f91a238fc0428ebd0be21d7c757821f04ed0ae60b182b91cb6058c3cd82b98f3e0ccc4b482a9147e2d346c985cd045217c4293830f0446171444e89ab058a0ae44d985511cc226ba341c34d1bd21a0a4b4c79f06662ce23cfc5ed11260b1416182b9129a25a43cf85ed12e617342e285f1044608a4293896b06622d342a8896f1cc3151c2a5844b0b3d25a62f6834303421e6a0b1c1631cb6058c3cdcebd1cc1058e3cd8ec50b9e17342f885ed02c62b0c56082291572149c4b581f911c236f476f41638bda3b2475f85ed0f3a1e842f5896506be0af4165819702c603540e5896909aa10fc59f4ec98bda3b841988ed08f373b1476c8ec90f353b7e198894c9d933b242f68edf1dc30c3c4a64edf86623b3a764c5ed06ba3afe4a6879f86622ce23cdcac1157e3b1476c8ac30bda1e8412a85eb1d7e02fc06780d30f362ae412b825d157a29b4128829f003a2b4405480a50bea2b34276845912e60aac4a681cb06c11e6e7628ed915862afc75f85ed0f42095410f822d149603847648abb01a62b0c55f82830bda1e7c3cd8abd054e078476ec2470cb2195c38f87250c9e199472e83310a5e3b6e15b85a50b353afe14185ed1d8a1e7c3d0879b04aa093c55e82571d7e2ae4525821f01c22aec56781e1048e196432b871f0e4a193c3328e5d066214bc29a82b715a216942ce4ed99d7a396c730ce6115353b5e16b82eb8bba0baa76ac4d70bf53b161998ed11d893b4e59c821f04462bd412b8b289da3396c767caf915513b3620f8b489d972d242198b4e9d87021c2f68ec29d9307ac1284ec783420d1a762c3330bda2b0c75e8347034a2a6a761c251049e00bc0678df89d830f3401f80729d7f08bc1168abf04ae2ae257cc19f15f13aee04385eb0bda040c0bd81649cb73af42f681a11d76396c1a14ebd854a0a5c0574e5b834217b472d82bd068d3aee0d085ed055202bc15283469bff039c6ff4eb9957a15945644d9f9b3e292a468c8d11d5d3ade2e685c51d6b152c2d14eb388820352758c27f05022bfa757c2a9015e0a942f68e191c2f02cc1b148d19c2e0aa446880af054a38c47308e2501a206240d081a90b46167c72285a51542089c2a18e9d15462924558827f00c219a421a84311d5e2d7251cc435086228e2703c0e51cdd2a2e05e80c31c0d29a65458eb114d205ac5364eb182e205b45444a8b95162adc0b78a6e9b77038c53748d19d62019c4688ea7054a38c410a8e170b9a17147128dbb017a034406e80e30b4629bc73ece7d0a953ac64688ea7054a38c470b8e9d1b770a94140821500c617342e28e2501a206a42d1859f0b4a06842a58e45074a36ec3348eab08622c82709c069034a04aa6ddc2a50502018c709842d0b46167c29785a51b763972468cea7054a17b44684ea7855202ba74ac2d71d4d2bbe5778e9514e93abe2f58ead9b7e2ab2755c5eb163a36fc58d4ea98bd6102420f840f0072025a74dc71f0c9d2bbe12e825915dd3a4e38f861c9d1b17ac52f8dbf14b939562b28b0894732c246df8b06815f3a4c51c8e9b1cb208fc72d80090be217342e285b70a8e2abc2f58dbf1d1a39540578e2b1c7d3a9e1758de306353a7e39b86829cab17ac6df8e8d1d3e39542d38e6d047a2c8a72ace5515453a7e04585ed0bd63a7a752c0f51d4714040ea4ea181c203747158a469d3f0a741298033081a3a66068834694733a6c72c8e5b001208fc2f885cd0b8a16dc2a38e991471107e2f5808b1b7e102420f8a7c947317ac5848b0d1b7e169c583853314713a7607180e1149926c64d7858913613a6e749823f0866020c72c8e5b001217b474d8aa301120a7412782531d2209540178a9d1c5a038c54d818b1c253a6e2b28e998be217342e285b70a8e2acc74bc5a70a6a28e274ac25714e136d60268db49d27002472c8aa09d2317b40594e8f961214f45ae46698cd20aca746c53d0a6a2d8a745c5eb15762b2429e8dbf158d362e2e185ef1b161c52744c5870dc938a62e18e290dc93a1e6d7851e9d0b03ac741c05501493a06040806303c23974121864d0e4a195a73fc547144139f60258e7b87ba01e273cc1cb06c539de0318e5c9ceb11244694e558bda395451c40af919e160c0574e73831605b405b80971ce318a439186209cdf021402580a49cdb17b42c1896e9cd701a403c8e69809601340c24e2b887638aa306c433086e2d722ffc64b0ca217fc306861b0d461952303c6071ccf18b405b4e65816e18a431685ff0c0e186c35086558caa01ca731c71f0d4139860d28e249cbf018c0328b069c232b9c7088b3e9cbb078410b4e5b954a39660d28e5780d204c2715c0850bd638aa72ac23d12e1390e2f68e429ca7387c56c4e4b8bd610cc21b8e33965e36fc5964e0d8aca0dac25b83fc95f3021c70648d38bd613c2004c5ed05420024468c189068d02be468858f11a5002611f8e33015e0a842f680090167066c1a340098bda392c71f8e17054217b410f833f068e0d240d481a501662a94535808104b2037400440b38bd602cc2198439086e2be4728cdbf16c1) (ReplayFast.packedGroup 6 0x6947488f031e223c740d285f51bd13c7621c818900c201fc0d285910a7a17d429780d1019e032406185ed168e2c5c129803307713c3e25b8b2e9e0705f40d286550bea2b0a748c17d034a06647818361087219540c480811d222aec5618ab7157e07841a58f1c9e0710e451d86550312034406180610bd63c0c0b18abb1e1e391455e8eb9016e15946df840d0c5a3a2c563836506e61c7c56286a11d9d3c3e32a818901a2033c06480c300c217b4129826700660764536807d007202dc2c886290a5e14f43918ac70e57186c3954f0382fa066406780c9018617b47488f0315ae094c017812e9e0710e451d818900c201fc05b8e910c521c8c310817d034a17d403f80cf018617b458b824f04ce09547878a789d5b151c1db4ea98bea2c5a748c43914760624030807f016e18b438f864f0d4218ac39286a90c521c8c310817d0332069406880c30bd63a446df8409081a103c1b283731c563ab47938f0314fa05b47544f2780fe2c14539803f02da025a781c0611dff14f472e4ead80c22b545718ae10a7a3b3a748c07f087217ac2f685f5147e2d2425b836d8aca25941fe831706d90bfe17f8d8a8c4f17ac2f6862715bd386e2b28964947705f40cc81a50b0a195406785eb0bda037c07080d9156e2b7c5738aeb15b229bc1338e2b15ae189e57283150aca12dc4b2417d8b0a19540c480cf018601842f68a9b15422ac403f86271d5a05f45518253006628ec55a828f1c36164407080d91dfe2a9270dc0d1019214bc29e83b9155928ee32a8a9b0b0a2ac406180d10bda033c0be8aa31542093c756862700fe062403085a30b3e14bc1b7859105020b1455245919c36085a0bec58515623ab455086270caa2a6c03f818901a2033c030828702fa2ad42d1859f0a5e085c32886d90c5e02dc1b7c0e10b662a920becaa1050e16145588ead0caa2a6c03f8a3b0312033c03085eb0bda05f455784b70aca25942fa831715523a4454e80df016e18ac39286a907fa0db61b6836f1b1505f63138655153601fc0c480d1018601842f58dbf081a2ab4018801f06ca0dcc29e8aab007e0f041d6869f0d421c9438f86010c5a005405b80fb01be03645438a9d14d605f40914585834e06a45548331034e2a843138655153601fc0d48aa9051a067454e80df0312034406780610bd6161410b852f0b22168c5528ab50a7a2ab46df8aaf086602dc314862b0e461c9431086571e4e2a8c18a8565048d16463138655153601fc54e80df1552062403082a906c21d7c6dc8ab50b223c72313c0cf018617b40ec81e104a62a8a2c2c061034e06a4554865515362a840ce8a9d01be01fc146818901a2033c328864b0db21c8c31786630c4e2a941b082b70ebe16942c2859f1569189e0d3819d153a037c32a8a9b00fe2a840d48aa9051a062403086510db218bc05b864f0e3e196431380d1019e3c9c55181e1062a091c2c98f029e4f19540d38a9b00fe067454e80df019e030c2f6824f04ce09547878a6a9e4b17d45924f238bd610cc21b8eba9e4303440678e949e3f159458b4f1d851e018407080b70c5218b4391871f0cc6193c15b82170b4a160429789b09b730a0406880cf0b46167c29785a5042e36e415b4f1b84a62b5a78cc19d03522b7a395c3b3077601ca38bc72b0e2e170a78bc25504813c56566819d156d3c4e2f585ed06662512788c5f5160537a606780c30bda07640f08de89e1f00e40b680949e1b168c59b4f0b851209fc5944f0981a2033c217843316c22ddc783c5430b453c162b28b6a947317ac51c4f0185222c925a1c34b056d1e3657e821f168519563c6814102c6065c0d181a115f206240308aa1153a2aa45588eef01be3ab45518081051202dc314862d0e461c7c30d86a11e022abc2b2865515693c0606880cf0192030c03085eb1b7e1034556803306ca0dcc10d8aab0a5e3b3e1e083ac8cab034406780610b46150c2978aad15660f1c32a4ec58872381275dcae51b7e2b8a3c6c19703422be403085ed153a2aa406f828d1d760d84552834b1d8a0ccc3c64ec595f2065c54e81a115520d2c0d18ab11d5a062406780b70c521c8c33182b70b4a3b1275dcaf903462ac475681a115520a340cb8a9d01be05040b1818901a2033c06180610bd617b478080b70c521c8c3108ebb14d600e47678a87020605940b48097012a103c12a84091d862abc55185651e073a5455a4ebb95f2065c54e8ebb02662a1a780c08100fa2a8c77fc26714d53ab62f58431086a3ab45574efd852e3b1a71dc015016e38ec3004efb8c5e090432ec6d90cb93bde77b8ad09dd707ac7754ef981a611ba77bc31516493bd62068b2e9de704047094267810a17b4133824e9ce339c405b4ef196220c545944eef81120a6a776c38f1b213bae2f6808904ca0942774c31504813b9e23c8ee589a612f2771c08104813b866fc8103030d3b66197834c9da30a4c129429b8bda0a6a342c72b0d093b3e0998a9c9d070214074826d1d050a6e0f7829b04a53b26089811910c93b1657c80d10346167c75fcab10bea2ad2757c01b0096061c0b24e958b66167a730c5dd1d2938fe39c86d18e561b424b5cecf15851e6e36586e30e7d1aee39586ba85730b5c17641638572058c3cd8af912d62aa2718cb4f0b4e2d3270bc21f167137a61298b1692d70cc44b5875f8bda1d7a3cdc2b902c6))) (q (q (ReplayFast.packedGroup 6 0x2c6c5b18431062a2d74204841f1c56365c22b825904f22d441e6888e9c2f17c40be8eef0caa034406185eb0bda10d42178f1516422dd45b58315078e10247158457150209e470b4e198f1a0a0c06880cf0b16167c2f8817d0b46150c29782b50caa3bbc7228189018617ac2f68ab715ae2ba45718315078e38142178ae5081238ac22b827914de385e12c888e9c0b0184732478d856a1e3456f81a515391e360cc819b1551162e15a817d0012162c70c817d1dde002451c82b50caa39140c480610bda1e3440f80b71c0a18b455b8ad706c21c7c18a894d0d42159470b481f8866207a702c19d056a05f40048eef147238643c686551c8a062403080b70c521c8c33185f516422cfc10f8e3115f51e3632a817d1dde39140c4806115d62c940ce8b771c0a02dc31487230cc61e34718c257056138660be82b500120cc42c54e17903e034406180610bd617d42c78e17033a2b946df840d15c60d941b983ad07822b8270bc0d1018601842f58b6b1b7e10345b0836506e63b3a40fc5eb1e4610e421b819d1ca1190e6df8b6a8b172b7c0cc8aa8856b05f406880cf056a167c00486430b160d2c718458b856a05f406880cf0b3e00240d683610c86207c7778a390caa39140c480610bd617c42f68e170b162b445928ef7102225144a682791c160fcc7158b6e8b1719540be8eef1c8a0624030858a9c2f19540be8eef1c8a06240308b4f0b17162c705481f81a2033c2cf8e3105561d7c06880cf0b3e05f47778583164a095c3c64643835a05f406880cf056a167c00483611dde17b4321881f129e26cc11e8b25162e22362fa888c903f3bbc1a58ed3162d190e0be8eef01a2033c15a859f001228e40d683610caa062403085f11c2e0d2c3218ac3011a05b40c18279103d385e72285ed1c82253c4d985931dee2d3a321c0d106962d3c3218433086e3b32321c65502fa3bbc722818900c219a215ac5f1056a16da306c60d16ca10bc5b742b58c860ad470b82571c313aee31480b69c3305f470c81a715f6087c59f4e919c562d2270cca9f043e2a9a70bc17d0c863bbc446cb210c3b069c55142b58be205f406880cf0b46150c32185a50caa3bbc722818900c2223413c8e2b056a2c8458d8b1d035210bc51c8668856b17c40be8eef111a09e471580d1019e168c2a186430b4a1954722818900c209fc30e81a91bd20ad41a58ac7159210bc720461d82fa034406785a30a8619547778e45031201845b08b6b085e19a215ac27f0be205f4777888d04f238ac06880cf0b46150c32185a5035a1954722818900c217ac2f683611bd20d2c18a8e41056a25144a686670cca0fcc38f872516da2d7430e8657078e09040028072911b190c0d685ed11a20d846f4834b066622326f4cb4b034e2aa2408c34b062a2232321c1ad02fa3bbc32a80d1019e030c2f585f10c8610e421884351c9e381475585a30a862d745b184091c56365c20f8457030609e45a8816d04b20f3440846438b4a19540be8eef1c8a06240308643147202dc39586290e46198c5a18e1694733c2c1418b168e5702dc33486290e46198c5a18b1704ae2bd2321c17d0caa3bbc722818900c238641a4872b04fe190c05b472b82fa06942c2ceef154505f632a818901a2033c030858502fa06940cc872b0b3e16947488de915762b545818b0b147201fc06f80b70c521c8c3318ebb16862c0275dc0d1019e3a543954de9819e1cac0be81990b0a030c03085ed1bd23aec57380df1e422ccc1a58db903b207841298b209d773a4406880cf0e56168c297817d033219540c480c300c217ac2f68ebb156e037c7278f2704a600cc0ec840d0b22020c5644f279c8a2af478dc1e10b21393e2f58431086a393a75dce9101a2033c39585a30a5e167c0be8199031201842f5807f1e4e3c6c7948591086210d475d4f2981c216cc56c4f1b819e030c2f681d903c23c6a793c07f1bd23a4406880cf0e56168c297859f0312030c03085eb0b9a17142f680df0a960e946df8f2703b2003c0f082531d5610c425b80b70c561c9431d8333029d3c9e2d28591042e10c432587230b66198c5a18b2e9e3b02dc1a586438c860ada6f4ce9101a2033c39585a30a5e05f40cc81a50b0a0624030896b15be37a45a5807f01be1644788c5eb086210d45a48f039b7e2d1a748c0d1019e1cac2cf817d034a030c2f68f03051a0a041438b171d222ca2781c0d1019e1cac2cf817d034a030c2f68b0305120a0c57f8b011d230b14127472b82fa06943958a3b94760a3c1488b0294772c3c1468b4e8e5728ec0be8199034a161432a8189019e030c03085ed0e562c3c5688aeb169e2ddc702807f016e18a4391861b0c8a3a445928253049e07640f5825515fa00f42c8807303fa154c5bc4e918caa2b4403f818900c2381405b862b0e4a195c31d80d1017a030c2f5831503c2090412a8e090292053400184b716de10242078e731c562a12395ca3b02fa06942c286550bd63a445858b4b159a1cac59083151e0610cc21b8e519ca22daa781c72b1642078432a8acd00fe062406880c300c217ac05b862b0c5a1c9438f86570d42091c2b28b6b1b7e10345b0836506e614f4767cecf16ad1cae32a8acd00fe062406880cf0192030c03085eb0bda094c01981d903d6103457d8b6b007a10cc2c880b70a5e14f43148b610e461caa748ca3b02fa) (ReplayFast.packedGroup 6 0x33c030804907d606640cd819d016a386405b862b0e4a18ec32b86a9155a3c1c2f58aad1b7e207c6f48ab487d7012415a865502fa3bbc722818901a2033c03085eb152606a40d380b5152e29c41f58dbf0c3a2bdc31d87250c560fe405b4af7829a0c545544a71952e2a4c0d382b501a217ac5388a8b1b7e0fe2545cae30c1a05b420f4a7195ee2a5c06780d102fa0ad454981a9016a069c02481e70caa3bbc7228189017a01842f580b70c561c9431d86570d522a2c5388dbf1bd32aa455783f507f929c65a3831514e12bde30e8a92952f033c068817d15263c1c1f54a9382fa3bbc5498e17019e034415a80b5047e0a2c0f38e0f16252a4e70b817d03ce0ad470c80490caa3bbc722818900c202dc5498e0f034a2a9a549c62b0e4a1aa432b863b1c8a06242f58a93029a052c008881f062a2d1c5a78dbf07fa2d22549c189017a030c2f58169103e2a2c54b8b4715be36fc0b5816d16922a4c53c856500a60fec20780a6952f17ac2f6831514e225946df8a958bea3c12545caeb169e382418a8255029e003c120481f962e18c67928b208c0b18c405b4049856a079c32a817d1dde39140c480d1019e01842f58049033606745a080b5111a386405b862b0e4a195c70b86051b7e207c0f28a7b8bea2daa0f2c3150aca12dc25c8247148607924accab1096e2aba40fcb77096e380a302c2231675012615a817d01a2033c2f58a970352069c05a804907d636fc78383f9956a10cc55743eb834e383205ac0b505120a2c5a38f07169d02d67778b1716363c1c767404980922a5c0d382b50caa05f47778e450312034406780610bd602dc31587250c76195c5568dbf1e0e187405a8149001e091c122c603156902d654b861d0352134418a8de880932a5c0d383f91e42012440f8aea809305f477782b514f6079c32a8e4501a202f4030816d009210cc20f8aae809305b405a8143028a17b47018e09150a0fcc1f5825504da25641228afd0092196438f860494f73aac2198b2487f32a5c0d381a902fa3bbc79083f90b0b3b3c76643f9952e069c790814502d20ad40f3865502fa3bbc7228189017a030c03085eb016e18ac392863b0cae1aa42c28a711b7e29ec5758f1915ca0fd42b283f9048a103c0498255015629ba53dc14502d2069c0f3865502fa3bbc722816b02da2a1c5358e8314f529c60b48ae302d605b454a8a7d1d062a2c5388af68b0b16140be4f21856a05f406880cf1e0e2ab254bca9715622a5c2f584b71c1a36fc5574e0d856a2ab254bc17d03ce0ad470c8eef111a1954722818900c217ac0d28b41062a0a2405b8a970c561c9431d86571c2e052400782471c1a2d845bb8dbf1e09383615a8e0c9c33034406785eb1d2a3b145b08f090c852a5e0b4817d1dde0ad444681a516820a2418a86551c8a062403085eb016e18ac39286571c2e38645b08b7715ce36fc0b5816d16d62a5c5408565151609541224e199682383625b85f51c0717ac7014b418bd62d1c5a58dbf096e2d22446ceab096e2c8215ac65502fa3bbc722818900c2385c70c82b515a22af45a0828b016d0ad6706888d03ce0ad45544ecd962e0a2c5a74e0d911a386470b865502fa3bbc722818900c206946f48b17169e0a2c05b862b0e4a1aa47668e0d16913b3632a817d1dde391470c818900c2223470b8b4f162e0a2c05b80d1018617ac2068ecd06e62d1278bc31515453c5605b86290e46186c0394b419c2e195406880c30bd63c342068ecd06e62b12546c40f081129ee5518a6b153e2a2c538c1dd1e2d22360be8eef1c2e223470b8a7b1e1a19540be8eef1c8a38640c480611d9e02dc31587250cae0c54546824104aa29c2546ce170caa05f47778e451c3206240308ecf016e18a4391861b03ce001454683c700e529c678a8e1714f63c3418a817d03ce29c41e38a8d84462d02538c65502fa3bbc7228e190312018470b8ecf016e18ac392863b0c521c8c30d81e7017a08740398003007200f40a48ad3151a29c2555c06115553c560ce81991c2e3afa786c17d1dde1954780c1631d722b4277bca7f150a12dc1fec56507f93bd62fa8b6e911b22345924ed38626362a30ec17d1dde1872767c2891e0129ee70c8e170caa05f47778e450312034406180610bd6102420d8e2b081e29ec5928b1905222aae76680b694f7386432a817d1dde39140c48061051202dc7668ac514f600e45558e7303322b82766c6290e46186c0308e65807e0f040394e199c2e10dc21a8b77034e2ad270bcf2103cd20de2068b1c8f1b383c59f42b59c1e2a9a0f3c2b503ce2ca40d28aa483cf05f477782b51622195455f80d1019e030c2f585ed062a079c7258b370b3e3c1c59a8b2d078e10d42178b33165e06742048e2b15b2115c0c18a770b1705b441b41e782fa3bbc15a8b110512195455f8315147a39140c480d1019e01842f585ed016e18ac39286570b162cb46df8b2f1e0e2cdc2b28965048e12e40f2c1e703ca362a1fac289062a0044009814f07ea091a2c5c65502fa3bbc72282b516220a240c48061016e18b438f86a101a2030c2f58b35078e162c1d6836506d63bd22c5c0d1019e14bc2998f0c856b19540be8eef1c8a062406880cf056a162c2d1859f0a5e150c3c682831c3206640ce8e17155a2acc718c3c71c09385e2f8817d1dde195406880c30bd617b470b8ac716c2)) (q (ReplayFast.packedGroup 6 0x25c26e80b11b7e2d840a183f905362d2c004818b1c2100265bb8009051610dc03f806103c214e629e859085370fe403f8191062a0a6a1fcc0d90c4d0a6e5bb828b0bd636fc5b084370116018405b86290e46188414d8b331c5610ec5468a80853717ac6df829b00920a54520429b96ee2d8402485cd0b8a17b4585854f0a7a1e5c0bec1311561050e04b84dd16ee17ac0588dbf16c210dc045807f16420a6c585828f0a7a0fe40be8b4b0322050a1fcc4dd164202c407083f905262cca0a1c1430bd636fc7028b60828717ac6df8b610782365c5ab40b1812e13745bb807f009217342e285ed16d6050c06b80df01c203645738b33150238e40428b4b03ca2c842b283150f3a02c414a80d5087a2d842a28b7509bf14cc4b740b181c22ccc06c8a8103ca2c840588b771616078412386590e3e193c26f853516e9137e05880611cb90fbe5858b770b9a17142f68b610a9e099e29e896e83cb0a4c133414389ba2dac0a181e516950026585878d0011079604b84dd015e01242f6829709be0d0a0bec0491c85050e04b84dd16ee10cc03f806103220a4405b862b0e4a195c0a18eef03ca2c820a1c09709ba2ddc219807f0322018414880b70c561c9432b8b0b02862c842b2831503c2091a0a1c4dd1616025c5bb843300fe06440308291016e12e40a18b3302fa169c5ba42ff8ac6362a0bec0890522290c2f6866904aa09440ec85910a720bfa0a1c0890c561c9430086290e46188426e807f00c217b41498267049e094c540825503b200e40be809507de050c00a4a8d84b22a340be4a41811617ac21d80f712a737a420648378a6e2de211fc23f169d19ae0308b651cca2d6a1fcc08b009217b406b80d907d6094c0128e4682fb00e404c409780fe012403085eb012e05f41fc808b1b7e111c549840d16c22c841b98b57007e0f047158a8101b2181c13e829905462ccc585825903c209040398e930cb1181e04584470bd6103401385b3906e167a1fcc17d012e01fc0308b6b08820fe413e829905460a9414f8b3316162d2c59080e103c206442d98b610c0e0fcc76e460780c202dc2c886290a5e1c8c275861b16ae3b045ba45b3885e164429b8b7487f311040be8b6b012e01fc02485ed0b3e16cc599814716ea2c841fc827f01c2168c29780610a622d847838b0b03c239742c8864f07e61c7c32c82468a6303842178e3087f306441fc44df86ae2cfa25ac0491c4905f603f819302fa09f414c82a3054a12d45a08b29160638245a644b582fa0a7c151829904fa034c06284b5096e064c04b807f0bd614c46df84091c56106c20683650cd62c1426f845908ae254c3038b51079a2d8a303c3c707822d6226fc0610b3614bc30384df160d181e03084350c0e2902582c0e101b229da520c0610d42193c1d683c11cba2c12335c4b7032601fc03083eb1d562c6406c8039086a19aa298c29f05460a6413e80d300c2290458e8b2f1612038426f859916da38245ae84eb16a600fc1e680730c361c8c3258e5d0a620bfa704c0e1086a14dc71844df83c2166c29784df0b2119ae1e08f1482fb12dc0c9807f009201842f6817d0882167c2d185a50b6614bc0a38e0916922c74597834301c209fc1a482b70cce19ac38f86d90c9e18bc72e80b7161210d47838b5c9c1317ac70449538bda13544a9417d896e025c02485eb0882167c2d185b30a5e051c0be8af71c13022c2068027106d2bde02484410b3e16cc0a38af71c120354035806d1d6d382659785f10bda38220bec4b7032601fc75583eb02fa2c8c21a80d9050638c20a3c5ed0112094c01281469c13021453f827904b21d6257bcb2f163a0cac2f885ed01ea03ac5728361152f29fc13c888d84b2204241bc5eb0116223420441478be217b4044824f04a603540f58a96812f025c0a380cb054a2bdc5a54147809217b40a383f9868e2d2a0a3c5ed062a2bdc59080250042094a04bc145028e01fc0308097106e09f414c82a5053e0fe458b8f111652036401c82591ce2025241bc441009217ac2cf883701161024206845d1bd3009c06a4837812e12dc02485ed068e2d2204bc4b70bd617b418a8097004a008401380cb019a094c41b4af7809217c42f683151642022414f824f04a607ac2208af6911b117406a4097896e01242f885ed062a025c4468089053e093c12981eb15262d7421e8af78b3e03542d98a9781d609ea549c5ed01120a7c12980330bd6111c20646558a5e164204bc315096e05140a3807f009201842f583a5086a195407a8441016a2c741f5808b0812036401c80d5081e025c13e8e708cab10d41d284b700fe01842f58441016a2c7456b83eb0116102406f8039081e39cc13e828302fa167a05ac4410b9a1714044829b053e3ad2024c0cf01a2195402480e101b202d455f8a6d1c563a547864a719dde207a15ac59f1e0e16cc59640b5816a06740cd8199056a3afc55446279c562a0230eca7b16dd0fe65a58a79096e3a421f5cb2114ea12dc1b7ce2b16390ad605a819900920344067836f0b3d079e2d98a77166638ac787417d8b662c4205ac04901c2037c56c80b51c1e2b6a05ac04901be03645378e2b02fa3bbc56b80b515d6189c57381a7153902d602480df01a2033c794859e809305f432a80d1019e17ac15a8049158e36fc7838f0c80930ad40f3865502fa3bbc722818901a2) (ReplayFast.packedGroup 6 0x96412b8aed94e63a145764e338c5a1c7c32786290e46198c22080611cba14bc29b859b0b4a0adc1988b4c947b0e9415d8441016a399458b819115b60f1c59142bb81fa0aec05784b5057703f415d8b4116b50aee07e8b29032228f477782ba947b03f42208b29032228f4004807f009201842f585ed028e02dc31587250c7638cc056814316223bc47824e3381fa2ca40c883a5016a0aee15d8b10815b17ac719400780fe018405b862b0e4a1aa431d8009006e001c001803907ee052c74a8a85081e05a412a80ac9dbb093c12a8e9580fe0184721c3311c15386e02481429c33169419882b696bf160c5104b5b96522d4659b85f516650aee03f806101fa3c2c05b862b0e4a18ec11d8009009217ac2f68ef10f26053c07c82ba95b701fc03080b70c561c9431d86290e46198c30d800915fe2c5c76680730a5e000c2cd814f0b4a2aae19682b68acf17ac512858f14450aee0968aa481fb002402485eb05520aec0358eef052a03f42168567056a2aac11f80f701aa164c3f24aab9d8a00240248a8b152b39d41e54567885a0a541d28a410532183207ec2bb052a012407e81911c8638e470c834281fb0aec14a80490bda0d1c07e82bb052a3bbc03582a90012012452282b515b62a542b38aaa95b708fc07b8a4115b603522b3c5eb0bda159a555cea91649291621f84410b0a1a843cbc5f515151a8621e8b468b0b110421e8b6481ff10f458d40fd85760a5402485ed068e0aec14a8eef001201fc024806101fa0a642c280b70c561c9435480ff0d420aec14a80fd053201ac00480490bd617b43cb8567862a1e5407b80d481fb0aec777807f00c203f42208585016e159c21f8b4a8acf18ac39286a908820aec777843f053503f615d82951dde002403f804900c211042c280b70c561c9435480fd01ff2c5c11f8a4106da2d2207ec07f00c202dc31587250c7600242f585ed0f2e0c544b28aab029e17d45ad80ff01fa29146cb8ef50ace362a3cbc5f50f2d2b6e3218b48952b3bbc00480490bd613c4545c5eb0bda2d845908b771b7e0c5470d8b6a8d4318ac39286a905763bbc02485eb07eb13c414dc00900fe2ddc590829b16d60db61b583fc868706440c98b4a8593012414b85ed06860d5c71c8ada85770aec02482971c490aee00480490bd60b2407b836d085a0a6476582bb1e050db616480490bd60db43ce8b4a86db0b2407b8a3f001201fc02480610bd617b40c983f5053228ec11f80b70c561c9435482bb168e01b46df8b490c860354149836d162d190e2f580891e3e1f9215dc23f160617ac2e685c50bda0e9429e854f0fba1f84510896301aa160c1498a23162e0aec11e88bc87eb0b24581807f00c210ec21e844116922d1c51d823f06d614f405b862d0e3e1a841d683c716990b2602485eb059210b427883f4879717ac216804909da00240a0860d011610247158d971b3a13ec22a818316a22a2c5af83cb10a10fd62f583f51d8a2ddc21b84330c863a421fac42d05310b265a08f0705323ad40c8807f00c23c1c14c8a3b016e00242f585ed05920e946df83f51d2a0c5454a89649d2b01b4024853b8bea2c8407b8edc87eb064403f8061016e18ac39286a90cae18ec00485eb0bda1e5c70180f7062a07841fa83f70f2a0534120840f012605a412a80ab15090b2600480490bd617342e285ed0a9e3a4429d853d0fba28844b183150bea160c59082c9144514ee31587250c760644004807f0bd617b45228797062a053c4b180ff01fa14ec6c5429985323a52783c44114763c1c21e8e909e0f17342e283a50a9e3ad400485eb0bda3c1c29e833312c53c1e0c8807f00c202dc31587250c7600242f585ed16ee29143cb843b1dea0c54782c965029e159c07f80fd1b151a7e34f87250d513b76044829301a93b3e045840885930a4c1644ecd80c202dc31487230c3601cc0028590859317b4044824f0592035275acb0b0bea2c3a748cb610bea2d92747caff03ca29ca741c837161d39ce53c81e5162d12d615284b49c8f17ac7234e658b9a171413e8eb49c8f367456f4e438bda062c1a38ade9c3317ac6ce4e178bd63846045840c9c03380406a49718bda39b44b84ae39cea2b8a707c5eb1b3a2b625b3c5eb1b3a2b5c0f28a6e96332c940f28a84911f17342e28b188b17022c2f58445081a0dcc02484ed08120c5411d832b0be217b45b38e2b1b3a13ec22c845504f20d842c58b5512aa223c155893e96ab0f141e08b548b1705040c185ed165629dc56c83c10b1538361518f069c0b0cac2f585ed165a367457183611bd30d2c4a64b678b9a171414c85a31cea152a5b1c5eb009210b4276842f1b3a13ec572813916cd1956030865496b33a3c78d4b1985323ad2420c08b0bd611142068373009213b420483e9065605047558b19086e0f045928e2b0c0e367422a8a7503060a6456b836102da2c441a5884096af01244694009968200225a9c0490bd637d45834645811218ac39286010c521c8c322807f00c217b4127825304aa007401781d903d62bb401e801503f603ec1748127151d2d3e0ec85908a73018429c4b41809225be2f5879d887e13c23cbcb25011201242f6829304a60094017878d82562ad2313c3f9016a2c6a1fcc3a5085e02d458e414785060a345804143853e051a04bc5eb0092025a058c5eb012f113427840098bd6)))) (q (q (q (ReplayFast.packedGroup 6 0x17142a789630b1e2c3c41b8b6482fb17b42f589650b9a171421e8a450a9e258c2c78e82815b001c070801101be02b407ece0f16b502b600380d90022037c5b38e7314e2001c06c8e8f01be2d9c0088b190092002405680fd1d2201b429d40fd8bd617342e283a50a7a153c3ee853a815b002400885cd0b8a10f42a78e910a7a02b42fa83c716e902b62f58a211396160c22885668023110414c800701c201242f685eb0012004459483150f2604c455240978a96258a003c0fd000e02bc25a8007800e03f400485eb0bda025c0568ec5053605f418a89650b262ddc6ce836115d60d061a5894482fb001c0568ec50bd63b2c11f8b4b1b7e10dc1e540ad812e001c2168049015a01ac70682a30c0e05f45a3842f169105f6216859f0092181c00485eb0bda0c5457b89650f2a0fb406a845d12ad02b6003842d009217ac0568f1109e22d2a056c341015a025c07e8009009217ac2f6831502fa36741b0894506962b8a0bec3f90bda17ac0048097062a1e4c024817c87f313840034341815a025c003842d0012050402485eb085e10d41a08b4b169213b47238d9d011638ac6cb840909f611540c18a7916aa05b44284341800e10d421780fd00120c541a0858b16c50d0611d85eb0be217b45b58e2b04f22a0415ac259112102b6003842d01fa012405682a3056a181c2178b2e815b03f45948097000e01241a08b2d015a10c473a8b3287eb0cc47894341800e03f42178435165e162c5994097800e10b402480971d8a0aec21b8433152a0d021b4c34b1e250d062f58e50857701242f58b7709da367427d8aeb02722dca14dce4b166d025e00380fd0092090c58b829b1d5610c404b8b20853710d41fc88411641090e21681428023050c588400781fa001c05784b5000f0aec07e800900fe012403085eb1c66001c7778a39016e18ac392863b0cae1aa41a0836905360fd411f8b471b7e2d24321856507fa0fec0088013081e052c121816904aa096453c80eb01550fd65228a391c6601fc2f585ed062a25943ca814f029a003c07d81690482095412c8257083e182c2fa8565151639d45ae429b86d20d04719807f00c20aec07e80071dde28e405b862b0e4a1aa431487230c4200242f5829b047e0db45a4808b1c5610ec5468a7885370da41a08e3300fe018415d80fd000e3bbc51c80b70c561c9435486570c76002402485eb0bda0c543ca814f029a004400780fb02d2090412a825904ae0a6c30585f507e9182e54c8a8515fa016451e429b8bda17ac00483150f2a01fc060843f08760a6c77b85f5014a2a6402c8afc86d3001c7778b17068203f40358009009217ac1988f1306c236740988ebe868338cc03f8061057603f40038eef147202dc31587250cae18ec151834106d211042d18e0d0a5e2d1c7188b4c86d30a8c035800900fe01242f585ed062a1e540a7800f0482096422086070b46035457b852f01d62a0c706853114f90d061518eef0882168c706852f163638c459140079c660aec004807f00c217ac3058a3b016e18a4315862d0e461c9438f86630c76195c354864f0c8a001c1a08b47160608fc6df8b491cba0ff4297836909d62d121a0c0090476291451d8e3300fe17ac2f6831512ca053c007824104b2107c1a08e55161d0d06719807f00120c540a780f90bda17ac3c9804900c23974555878c800f1914719807f00c2182c51d80b70c521c8c30d8007168e1a84036834109d62d1401f8b40800f19143058007161e2d4c57640078c8a38cc03f80610c1628ec05b86290e46198c15d80090f2e02243358b570196034c2978007155717ac2f6858f0b122aac4b24007857601fc03080b70c521c8c30d8e0316ca001c5a0c07307760eda3cbc6450c1600245928b410f2d2d5e04480b70c521c8c33185ed0b220764198825104aa0ac2335c089057617b476e46459c6601fc030860b147602dc316871f0c9e18ac39286570c7618a4391861b05760e94322866b062a2c0c77f823e8cd717142e6854f001201fc2f585ed12ca1e540a7814d12c6003c07d81690b1e090454c866b04aa096402d8a85147b03ac05246458b8a182c2e683a50a9e28ec71982bb001201fc03085eb0bda19145818b17047e022429e8a210b2207642c1825104aa19a2322c60b1c6601fc0308a3b016e28f45878aff0c8a2d5c576c5f516151916069843b0c8a0dac5844a3d8c1638cc03f8061147602dc31487230cc60aec51e8e190b8a17341d2854f001217ac576853d16be159a576c07f05762d5c5bb8e0916f128f63058e3300fe018451d80b70c561c9435482bb0bda031c069843f1dba2c94754829a8c1738cc07e807f00c228f43058f0b016e18a4391861b15da2d1c58181e10caa13ac5a28ec116992bb603f8061016e18ac39286570c76110415d80090bd617b418a8795029e053400781690482095412c825715da2b6e03080b70c521c8c331865506623b6a305c44101fa01243058143162d182e7198a3d08820aec07e807f0092018414180b70c521c8c3318e1b1d562bfc56d83bb0c16169415b8b4316460d2456b83cf01ea3a8c58f460b80fe018405b862b0e4a1aa422080090b3e166c05f865508d6004c3054e338322062c7238342947b28f407e8f0b0576002403f80610bd617b405b862b0e4a18ec32b8e3316060c543ca814f029a003c0b4824104aa) (ReplayFast.packedGroup 6 0xa6e2f6829b01120a4c1298025096a17b414d80890526093c18983fd92b20ff2298c5631da512d607b8437887e0352189c5ed05360224149831304a510360038a67081317d453143fd85860fd2189c02f004a04aa04cce7101310a6e0038e5700223c0418983fd07de17ac14d8b6f0bea37d45b5429b862a17ac2f6829b08120fe44b244098bd613c44ac429b88920a6a1fec00707fa0fbe1f78a5887fb395c557831300223c044b782c887f70cc441a42678bda2ab455a83f904cd0c4e72b8aa285ff0c4c25c82fe87df08bc59c43ed800e2922164c315059215942fa83ee859317142e6854f16ca2ddc25b82c8853710f414d861d16910a6e14d8b4b16ee0c542b283ee853717142e6854f096e2914164829b0aca08fa164c5eb0bda0c542fa8e8312c50aee15d8289050e2c0a15dc2c9162d0a66525822f1581091600383f51b3e08bc59e817d896e2cfa0a1c4b707e903fe120800f03c2053c58484b7161501260698346800f001c75e85ed00920d1c00340fd852e0d1a003c00712d6012407f80fd00d6050c2f5808b009217b40be8299000e2a6a0bec04915f2091470b80310259050e0358447054616ca07ec5eb01fe001c02480fd1c7a002207ec5eb01fe36fc003817d01fa03fc2f5808b009217b40a1829982ce00c421d840c8287051c0a183e9000e01845688abf15763a2c21b80e1048a385c1b98ac507823b342ff800b042d091622283ec828717ac6df8007009201842238a931c2e00c41b98df9158a2afc5638abb157a00fc1e080e100e6186c391864b0532397207fc14301fe3bbc1228af9155e050c07f8eef048a2be400381631dde0fe207fc3fb028603f400380490bd628ec2048af901fe00246fa8aac81ff03f40a183fb1476102457c8aaf028628ec07e83fb0812021c57c85eb0bda01240b3802f07fa03fc25a843108660aea25acec30a762be4552808300c2095472140ff95f203fc55a4409800e01245688245157e2b2456380830866102473a8008881303840038061016e18a43918663153603840448007009217b4204802f020209441298a8904aa02fc1588133026e0d2455b8ea315951026024806d02590fee0a183fb1dde102412243f987f22ad222ecb2f1622159459b43fb800e0fec004843f0b090fee07e8143147611742f585ed010e01240b3802f15f20ff42788143147603f422e8af91542050c07e8a3b08ba2be4298853b074a183425a8aa51d8609541fd453181062aba1fdc3a50b8a17342a7806107f6382c334853d065a39b225ac45d0a760e9430680610a6218c41fd808116b10ff62f680d307f911761d2860d000e17ac5688ac9157614e429e8083000e2afc0708e31159d050e00380490bd617b4220845d028601ac1518e0d158e021c71b816701aa040c2c541438882161422080490bd613c407e844102862be455080fd088211740a1808715f2012471b853b0bd617b40b38023020612d414f8031028e2a8c55683b9155e0784040865508622ac225ac0490c01050e0a38007009217ac5648abb09e2001c0248143157a07840418abf01c200245668e4f15b5117622080490bd617b425a80871c6e059c011810308ba0a8c300c0d50b1703d4075818688bb110425a8af90b0a03f429d845d053e14c45574585800e01242f584f1001114ee02480df01c2394c582453186d610bc041814715f2018405b862b0e4a18042988aa10bd617b4043804902ce040c07c8af900c2078400a803b150d14c657c8aa2896b110407e80070bd62afc5648283010612d415185a30a5e2b3c2988539831a00246ce8ab6896b03f40038abf009217ac27880071576020c1418009159a3824567445d874a3ada20fcf0b14722c4207ec00701fa25aa204caf907f62abc07fcaf9000e0fe40b140fd81fe01242f584f1002203fc00380490bd603f4045840d006237e43cf40fd802203fc003816300920fb457c80fd052618c430183fb95f22ad207ec5eb0bda03f2122c0071e0103fe00381630092034c1228eef07f6161407f8565148210f45ae43fb81a603340088eef07f617ac2f680c70092059c017821b0b9a17141d2854487f7001c0b1804915a2290475c4245800e10fc06980c7002201242f585ed07f6102457c8167005e094c5208244881310f456343fb81a6012452080070012004451d80d3018e01242f585ed07f62be40b3802f07fb094c12243fb885a034c063800702c617b45688abb15923ae404181e504a629b40ec80d90a7109160038163048a2a8a1fcc56515450fb6003879e85930a3457f42998a6e2b3a07ec0871c6e059c011810301fa03520becac715f22ab207ec0e901e6061a06bc69d0c3500462208298801306545588af91599001e024800701ae00240088b05010a02bc15284411c010046004800701be0b22004c00701c2037c00880fd001202b62e282230bc9002605680490012001c06c801101ae17ac2e685c502fa29e411f80851c562d242b287e3053610f406a82bf144a162473f429b960608fc2f585cd0b8a153c5a3853d144105f6056823b0012001c00880df0bd617b418a896505360e946df817d0bea15945458d9d15c905f62f58049000e035c2f68009015a0c543ca879301be0044070823b02fa035415f82bd12ce25142d6871307971a6c34c8354853717b42f58009015a0c5400889650b9a)) (q (ReplayFast.packedGroup 6 0x167c06784f0816b022414f80b504a60f7400e8078828715fc51f8dfc800717ac0a18d9d00050a662f683150535091e25c8d8a800705f40a18003048e2bb412385cd0b8a17c42db85470bea2dd429a833312e1099e12e80dd1c15091e55a8199000e299c033813083b3095c4484143800607640a18ef516d6069c557414383b2033c061817d06c2000c2f68143034e091c1278a9d04aa0fd40a3819100fe2a941a580e30ebe0fcc55080631c15091e1b08245153a0d2c1fc875e848b17b422e8ef11dbd050e0be800302862d420ecc17d0006051c0c8807f0bd609145848b2f15ca0d2c07182471dea2dac278842d03b1091e5978ae50696001c52f806706c20a9c58e80f9062a02140728437025509160be80030bd609143ce814283b3018c04485ed01a6093c12a8e0a828705f40018143081a091c0ec8eb4848f2bac2fa8ae683b3039402583610bd60d2c0ec8247133a160c724899e848f0d842fa834b00ce39ec25c8a430b9a17142f6854f16c214f44a58531135d07665bb84b706d1050e1b0818303b20d840a18ae683b317ac2f6834b048e17d452181d91501091e2f58b77150a12dc0b68844848b17ac59b85f50f3a2cca120c063042d07660b68845106a0bfc42640ff800e17b45338a53149a159418a8de8800705f42f885ed0006022414f824f04a600940f5827b01fe039c759800301120a7c2f6825301fe00cc01285cd0b8a03442d1824103320fb207fc17d0006022414f85ed04a6076401980250b9a171407f80d10b460914120800714a2293474e8063069636e2122c033004a001c2e685c514aa09066ca854a81ff17c4044829f0bda093c12981eb04f6009412a8243028e064403f824101fe001c5288a4d1d3a018c1a58e0a8483001c52a80ff81ca3aca001c17d000603fc584824103322aba120cb1d03c2018c5978ae50696038c6dc40ff8006034406785a3017a03242e685c501fe06640ce824502fa2a8c133848081ff000c06880cf0b4602f406485cd0b8a03fc0d38241048b39f41f6424182fa0d8400180d1019e168c07f81a707ea14bc0a3819100fe17c42f6827915460c54552824115aa2234539424180c639740f080630ca2193c36c871f0c5e1964123824107e609646dd80b6838317c413c800714a60d0452a40ff82fa0d84164831303820c5407f84b5161612dc1fe41c181fe2bfa001c0030381052e22080ed00ce01e40a581d48383001c52f806702622aba0a5c5cd0b8a0f7422f8298825717ac2f6894509ba2daa07ccb1d165e17c42f68a96800705f42f585cd0b8a17c422081c11b3a03d4001848104ce021407c8067009604ac0a582448257019c2f58d9d0262256207cc0f50bd636740be8147000e29441f68d9f03c209141fa8069010a0c540c8807f000e17342f8812b005e006c07c814f0c7a1c1432d824104aa095c0548a4f084e0c24292821284cf0c540be8147032201fc2f585f10bda09e415a826704b203744488757112612dc1f98b0b016e078477d42b5800e17ac2f68d9f056a291a240c3150bd6367400385f10bda295459984b7048a08b413b8af11122096c53b804b1bfe36646d48a9116562cc4240895a800703d42f58d9d0882051c0c880070b9a17142f88a5316222bfc590806700c610c425b824500060214025814b80f208b41ee82770a9602a422b859a8007001c52980670bd6367459080f500fe29d406e80b70c5218ac39187250c4218ec00181d10a022c7c2468aa3163604b40188d948007037403f8169029608b40018aef01290706220817d028e064403f80070bd617b41b084df14a22bfc5808ad500ce03c418a834b01c61e2c4a6894507e20fcc25b8941016e2c2c31484ed0e4613cc22a8641038205ac0b68a8f14e6014c03c44df888217ac27880fe8683001c2f68a4d111a291a07fc06302fa0d840a3819100fe17b4164831306820c5425a83fd096e2b9c1a580e3129a0fcc05b862b0e4a18ec32b80ff04ae2bec1168b3e87fb012c1b085eb0b9a17c42f68245128a0d2c6cc822d0a562b8456983fd15d112d602585eb0b9a17c42f68b33096e09146cc822d165614ac5788b3507fb146c4b04341811a0d845888ad707d60da2189c5f10bda09e40c18313062a0d041fe84b715ce223454043fd8bd617b44a288910696096453743418bd617b456c8a77166605b425b883a862717ac5888a7515ae2c840b6834b096e2112164c0070bd617b45298a55149a367c18a83408533152c2cd42678be209e42f585ed14ee2a0425b889115de08b4122c35d07e905f62f682990186033c05e80d1031205f45618ac91576020c031828d00223c045688eeb03ca093c2198ab914da095402182450132036c4b48ab6848b001c525840f08222b141f182c508d505f613382990b8a0914008817d01a203242e683ed07ba3ab214dc5651dbd091614c81a703320044206822f06be09120bec17d04cf001c1f7417d853205f455780d1111e2dbc0d38a7a82fb0a64068888f1476183472f807f0312033c06185ed02fa0a6c0ce8ab504ce079412981d915422ab454e8a6b0a7a036c2c842678b8a17342a785ed04ce2c1c57f8b0d062a159426f429b82fa0a64068888f019e030c2f682c9103e0ff4127417d853203444478199034e1034117835f02fa0fd2133cf1704cd0a6614d800705310a6e14d83131551) (ReplayFast.packedGroup 6 0x1c8431a45c38e421ba22d9c71f0de9162e38f86488b0b1c8c75d45678d361a6229dc69b0d1514e634d86768a631a6c33044f38d3618e2276c6e30dc1137e37186d6899f1b8c36544cd8dc61b02265c6e30d6d1326371863e898f1c4438044b98e221bca25ac7110d69120638886a488bb1c4437543ef8e6e0fba21bc7370df510ce3468706883f1a3437c440d8db21bda205c7250c8d102639985ee880f1cc42f743fd8e5e17ba1fcc71d0b850fce38d85c287df1c542e140158c12005215cc5dd05710fae198875e87733af471243b78112372a054c08501510ed604584068767022c205421b80d6086a129c08904a50936044824c849f0224127425181120942191c5ed06450da62f584c8868317ac26543298bd61332192c5eb098d0c8603683b280f3019c03c40a7810a029a052c085014902ae04280aa825b01a409643138bda0ca217fc5ed06490b262f6832082c3021c0b04165810e059215dc5eb099d0a6e03683b4853301b41db4267800e3a32122c5df0bc508fe1bc8daa844b01446d2421780d6360a0f3c00714c507960038a6083b3001c52f41d7800e29720e0c00714a906ae0038a5082fb001c5274167800e29320b1c0071495052e0038a58828f001c53241438aee17ca098c101025f01a4097412b8e22197a07fc4290be503e60348199026102de09b8ce2812b01b41dc40419b6e13ba004c68d0d61000e0018af9154e00240018af9155e2be42f880830022089c11680b7032e387c71b827b02d205dc76182bb015a2a845528ab3153e29ac5438aef03b6037402080950c4a188c38f87250c92193c33281fd042e154415940b7828225ac1b08af9015a020c0a08163028e0fd41f98af9153a2a9454f818d01c60d2c705825504ae3b0c551401195f20fb2004c003000e00241f780870bd617b40cb8167005e02dc0a0816315f200446ce83f90c3902de2f68ed08163001c52b4009800e0fbc00185cf010e17ac2f68009016208bc11582f7016e07941498253005e05940938186816f000c0088009045e05040b18af907f22cf2058c04d010e17ac2f68eae815b018c55040098282058c04380070bda297c0088a670aca294c1498253005e37e40d184088007001c00180091496089c56040098006001c058800900063bbc2f585f1015a02dc07c8227044209dc59e8d9d062a17ac2f68b27167e12dc448825715e503e605b8315015a00240018eef000e03e407f821f14ad03fe0038a550bd617c42f68a4f04ee076207cc00703ad02de0018eef000e294c1138b12815b02b400140b583320352004c0090006001c058ca59044e2ce2004c0b106c2000c77780070be217b40048a5f165e2b9458e80f906960c544a6812b016a2dbc2c185b7129d02d60258eef0be20a8c226859f02fa088413b400981620d840018eef0be217b405a8009016e088413b824505322bac57e8257102102de0c883611dde107c72285f116222c9456b843301c60d2c11085b71646169c3da872a8013000c0588361016a0644777841f1c8a17c415180090882167c2d280ff02860c540a5822704420fd413b81ab038205f405b81e715b2037453741e781c6036c53b41c1885e0fcc70241ab80ca2cea0bec0f10bd60214054845909d102de05b86290e4618840be8ad915e229dc0b6804304b602520becaef0cd1052e2f585f10bda01340258e6900a229a4215883b107e0fc441c414396222b5c3138b1b01c6019478e40ff854611042cf85a501e200240c883611dde107c722806b0bda0c4c046808501aa06ac1fa84b707d6079c5738b611e120c541a580e300ca253472083f104aa250473784571cd502d677780070bd617b45298a55149a0b240e0831501fe0d2c151844d001225344a2859f14ba0fc44a08a6508ae109c49f83bf14b502c60018007016a000c00380b10022000c112800714ce001c7778a5304460d7c14c40b5844a2962058c22514bd00262258e0c800717ac05a8d9d016a000c564808302fa2b0c56680090bea2b42004cac3047e2b0455d8abf08822b347278009000e292c0768067028e17342f8822d03c62ae45678527158a146c058814301ba29b4025807902960f740678eb68287076c03185910cd214bc12b81430b4502c655f84410be21694058859f055e0ab414f8277113508fe55d8abf159a393c5618009000e292c076806300ce051c1a4835d045a2ae41338a6d009636a403c8acb07ba12345634143853e2af205ac0031576018c564808302fa2b0c0a38abf02c617b41b08ab7031a0d2c07180b502863c045688089086602dc31487230cc6382c5a182550b022d3c128414395862aec0b1814307e60da20a1c0830536038c0c680631e3902d60be800315862aec0a38abf156e038c5648083031a018c5668e4f016e18a43918663168616940588ad10b4e2b3a058c0630882167c2cd829f0a5e3c9a001c17d0bd6000c5a481431b3a0d0405a819d016102d65a584b71672001c52c80ed00ce17342f885ed045a078c5a2852b016a2bd459485eb0be22c5c13b82571176146c5a641e380a236620a1c00302fa2d2456f81431d9608fc59480e303162c0c1408063147e01fc2e685c50be216dc2a38b4d05fe14d474b84b90b22158c0f18d8a86832d2c25b82ff847e2ca42e685c50be216dc2a38b4d0b4e159a15ac29f0b450a6e22685eb0b4a))) (q (q (ReplayFast.packedGroup 6 0x13543cb8a7294f7060c0c08053015129e6289852494ef024c20cc3fd096a1062539c4d5097529c62bd80a304f129be1c78395006929b6198834e94d70d7415485aa9473177451c470d8b861c32534c5090a3e1c7638e86ee94b711cc04280890586081413a47d9840a0bf2239c47314b60c3c42687a3018e03143d0859f0b06331232cc65900e51d4e2c78cc488e721343ec89af08e61d0c04580290032021c091875d08ea04544b48c4918ba134425b83410ec111ce18789af109a11cc3a9823d011232a2239c30f018e030c04384730966051427884dd19f511ce187833314d208f4045808708e61f92534c0c5018602241a38d3894cf04544b54a658a1a362a531c2d9066620e252dc30f018a030c1668a5a94c3043c2424a5f8a0e17646c54a5b868e0d723ecca5b09a21f6404580870681296e187884d018e0314061834709de296a52ec5df0bc9296e044808719f6353418a8cae8fb3137426b87d894b337ac27b4a578c221d5a52ac5870bf1294e087848894a30fcc527c4cd090529362b885f294970fc46c04a498e4e1b3c7734a478afe17e2522c45d0ce5290e1048274929b021404482c71299290616a811305d928fe16a82ec947b02140438184935f021404389ae8fab049c0c2447386520d0423984d112d21f5251dc25b04ae30f251ccdad1dad05c661c82591a1105be284851e82d702240b8816b02da05bc639416b82e202140448c1502d630d24d7c1cb030525c623b84848e971d2c08a81130eed1d2e3a281190e9525be6248c0b02da312a4b5c475093e12124b4c49f022a124c6ea848492cf08f41f88caa92c70bb429c86c292b30214043818292af11e46c2494f87fa184c2d4494d8aea09e2344c4c70d1125061fe845d0a3905c60428089010e30cc678817118d519ae217866a913718642b5489387fa224630985ac911f375c39d488d9b1a12f2428c58b0605213601480c302592116303873a90831844241483f8bba183a41dc58f1bf920e611e88378e4e3a7c18c4195851a0654733483581ba038c5bf481f83360352408c19d01a920262258298900b013c03c47fb8a1214823f1c2ab1b2502de05b87e3026e33ac2b28cac8fc731442b28c648fbf38fc25e47dd80b2049a3e9c089053a0352159c25905651f160ee825b1dc51ed60cf810702591e7e2b5832b04760b223cbc4df0e7e1e4e2c185f684e309c4074c0e901511e3616786928f17161c2fb469b86561a6a3afc5070a3d1d5e23a849b09091cde76a84f70e0b13b439f470185860d8a37bc30d05f11b5618785e88253081417b41258252006c09246b18b0617e2352c32b1da9130e35284c30d621fea352c6a50fbe01fc04184df0e09130e37b86a50fbe01fc04185e30b8a11e426e84c30daa131c38085f28def1a943ef849900fe020c3e9847509ba1a3435bc6d30c06124a35ac6dd037a13da359c29d06891a8626386a08d4b17ac2f986a50dee1ad43fd87c50bb21ada352c6b3096a10dc38086a48e67176c1fe47318bb61cbe30884848e57176c3088dc48e4b184424542ef85de16fc29043a38bba0ff21ccc399003e0e8a391c0eb01511c862f185c70a4d1c7e16a871d8a720baa35bc6190d6d189631284168e370b7419347198d761b9c28e85bd09051c0604180810ae21c04404471582b6061237bc083010215dc2b887c51012201435a86f70ad91c4e16a871186620c0a383c3fd098e15ba382c68d0fa51c06402856d8b0615b237dcddb0d0d1be60e5835e8def10dc35946f58dba13d2379c15b06d11bae28b8034897f135425f46e98da6376c24246e3859a0d8a370c1bd09f11b6628b851500691b5e31284148d97020c040856c8d93083417b46c183d6093235bc577100a1aa43fd46b5810601f420a46b18bb2101a354c08301021a62352c7fb0d4317641fe469d85860d720b9c1b702e51a6e0d6835e8d3314242b7468d88ee1302345c29d063e3b1a33ec0630d46398c7118e670016090233bc08501ce03520c8c677191206440ca8c8a8cef064c0c88ccc8cd70dac1e380d7875a035c03946658cca2ee406c8c368ccb037c06d8b868cc315ec21541618206065c0bb81608cbf034c235465b833607521bec43f09dd02de05b8c5c86f70df41bd85d68cb33854120465786ea0e6a31cc2710c7102d603480b48cab15cc2f9465186760352327c1a9054a369a325c4490531192616b83188c8710f43214647887a0ec2322c2eb0cde1a441a6464386e20ec2320c2a50b4118fe08e81ff006918f66d682ea89fb13f42f1463b87de19b231cc429015118d6017810905f2084a318c3930aee18be6e685248c5b185c1fc442781d6109c054462b8c1e19ea314c0f503a10dde2b3834e86eb0ddc1ba85d68b1719e4336427384e617ca0fdc1fb0b161962311c4ed09e9010e06e804304ba188a313c4130c4b132c203462380fa393204cc07d0131164603185908c43018c6dc461d809a049a2ffc0650bfd186e0408ee88c1b0a0c5a1436d81060db2305c5ed1b8118261438e8080e7018403945218bb214820a4c07f0291053e03f814e875b01941d6414d80fe05321fbc08307ed0bbe2ee82ee85db177417642f18bba0bc2243c5db090d122e2ed848a8913176c24444858bb61212241c5db090514762ec851c8a3f176428f46078e421c62301c7210d911806390867c8bdf) (ReplayFast.packedGroup 6 0x155c5414835853e16da400c5db070a11d442047fd8962178a3e5c5eb0be51f2624285c105d91c1e28487068c7f11d45324635841618fa080c1010c6905c651d8170832b018c0ca47978b061e5a0a7c193029d1f0623a89688c370a2430d460d81c618321b6c42f06d91e1e07088348f0715443af4639866217ea075c0eb0c71130e03f85eb01062b246df8ac701022af47778abb15262b442e685c5098505962f585ed02ca00c471a80d11c220684001477f85ba0b223bac42304d61dc62ce876501510dfe76783b500660dfc37982508ecb007400f8703849a034c1da46a182b60d0230cc43b076917fe0ad85b586d21754193459d817e030412680330769130e29e854f098515b62ce856d010601f420a84b5074515b62ee8083010216d42b885770f921f2c30c856c8b6b16d42ee87c10ae620043fe86190bfd16d62ee87030d4215ec2da4703810201f40fc82630a62177420446a18bba1a82354c11912d51a8635087648b6b1a843e4459d8b3a16d43bf46a18c321aa22cec08300fa15dc3c187710b3a1c0c26584148d2f13442fb459d8b3a1e1c2ffc083010215b22cec7830ae21dfc35487030996020c03e85730ee2167420b45b58f061a8435445b18bbe37ca2cec38d0ee9166e38585aa88670b7419140ab81d602aa002c0050bfd0f1619681b718ed0f0e1c687fa877b16242c189d484cb0c9c132860a876f190c6a341ef864e0d1a0f4c1ef076d041e0838e1283cb07a410d41d78b36034c2ce402785aa362a003c069004e001c0eb83c5078e33a20ebc06900ce2e941e18ba8800f001c1dd806900ce0fb45564007804e001c0eb83c70a0201a40998c9883af01a403383ed004e17cc1dd8ad315a9029e0bc80a681af11dc241409986d2384202fcdeb09f101162768696804f0ef41dd802700da019c0eb8ae50be5009e56180270266001a013c06700da01a45d04007877601b4033802703ca001c5558ad51595001e0f28027000e01b4033804500be14045db405f80ce017c2808bb480bf019c1df8501177901160f2802700da019c0228ac517c5011656081e5004e234c036806715ce2fc45ff806d00ce075c1dd8045170a2b7c2f9404580ce01b40eb818f0776036c02285f3019601b4033802500be16d42ba85b101ae2f641268c0117f20a045eb84390a6a10ca02fc0cd019602ec036806700be0094235840f0af610741268bf917ae10c4143809904b2096c5ec822917812b7e06680bb08522b7c2354ae980d2019c1f64ae7804e079456ac06900ce2e7c1df8ba895830794013806d00d6019c5e58bc9077e2f3a0f2cad5079a07945604ae58a022aaa56ac06d004e07940348cd2879f15c453c41e5878e0f04013806919ad009e0f283bb004e008c00b83cf15a60e7c09382f50a4e173456a43cf80ce0f3c0348b89078e318a571c589159b0cc42fc43cf87762b4c56641e58776019c0588ad4800f0eec0f28007077a0f041e383c515c50ef60f2806d00d2336c1e78cde83cb01b403383bd17f607941dd8c07077e2b545f943bd8776019c1de8ad3159a0f0c0a385f2959b01b40338acb83ae17ca469c8d3159a2b2c57241e183c21642572c3c5078e0f0400383bb15c717cc5698d68959b2b2c0368069159a336a56cc2871ced2b3646983cf158301a40368cde91a72b2c566806d00d2019c56c88d315820f0c5d04ac180d2019c5d448d381760eec066846b11a62b02570c1f70b212b06033806d17f60eec2f98c0715820efc5f94adf802e1c8c56dc5750be52b66565806d00ce2b6456d8bfb17e60efc6034adb95b20ef60368067077a2fc41e48bfe877b019c1de83c317ed2b665658acd11a62b5e21285f291a7033406488d2959b01b40338c0517fa0f0c6044acb95520eec0368067004e005c56584fb03ce2ff460483bf159a2fd256acad30be52b2e5548acb07820f3403684fb1ae52b2e5658aa895a7009c00b839f0aee0e6a565c0070776009c00b8acb159b0e7c0a1839a959701a427d8cd4958b2fa41df8be08c47144c29341bf837e16422a6c6230bed15262a685c70a912b0e036806919252a2e0ed8a8a9583009c00b85730ae20e7234fc69f07ed035e06680270ae60ed2002c013000a035a55fc5710a492ae61638362956301a45584ab78af217ca55ac4750905191616a8644956716246e44ab1955e01a40338b9a955f323c0998c54955b17cc555c0cd017611bc2b984689553033406480bb09de2aac5548aad061e0752554c0c9019a13bc0348023002e2abc0998aa918c12abe0348067174d2ab60348c969557032406684ef00d23302554c30d024d2a9e5538d331a5614cc69a4aa7954e35cc29a8d74954f14dc29e8d7e954b1e2c36d46238c461cfa550c3310bf62a7e1a68a9d8ace1d0254dc15b03012a6633782ec951f2a3c6e74a979baa120a54ac06d00d62a46289854a951f1b1436d4a8d88ea2a346ea8dce951b04643ab4a8b850216422ffc5ff04812a260ed828f04812a1e02580e500f1182606880c103a9165e06080bf0b45053e25b814e8867020c2b281e10b2209043048653055a10cc2cb4a859bb61a4a430ca85022604644304a85905a045448c4a458bda17ca177c38b05de121c2de85c10a42291417642ef8d7e1b0c22e853905dd2a0e1c58a818a12147253ec19b0fa51e5e26a87970b7a15a470e85f68f2f)) (q (ReplayFast.packedGroup 6 0x2912276c5dd02bf101c276849b02bd2c062c482ab0b591c0e28985288bff17fc381857701392b2e26b8afc949f27fc5278a0e8e531ca41aa4ac789ae37c255ec66f0d8d1b4e36986031b9d2a0e1b983b2949f135457e49f58e4e16242c38bbc9197180c36948c98aee1492459c575148922c62ee8de08ce3044c0d986709157135426448a989aa18e243ec32706460a7412648658b960c8a42dc32b05fd216628b82010a4d20762b8828a8123024440dc573148920662c78ac703f5204e48a8917123613543b247c98ae22b2c1d947c583f2191619886448ecb07ec70e84c88ddb1bb4540470787162a0c376ca4f0dd904ae2b8812a8daf176c30746a3871a0e2c4dc4699871a2102313c45902e9189639f84c88b6b1f1449644c98b1e17da20ac4a705df11dc420426383f21c7a0eec3451ba50246048817588763b3a095cacb167502460488a450ae615c42ba88b303ba0bbc4f08865116a024c50581f90bba0ff4203812b0992098c11d85b502823b240ba42ef83ba29142ba8573116602442b882ef082a170e0fc841785aa177431e44158bba15cc5a885710aea0fa430787071c4222c433d823b0afe2bc42a485d3042a0b2416a8b2685df177435141dd948a15d42b988b3012221fc4838827012615c448c85d90ae6189c483411b84761a62048ca450ae615c42ba83e91166024408d8871106220742e1885a823715cc2b88575023505ce25582ee8237176c0b9862502362d9408d88aa82e7176c4fa81dd119502461f48173082a105c048448b92c6122a048ca450ae215d42b988b30122176c351c72d059e0b5443082ec881b1034351462787d21b5a20ac173012229142ba8573116610542b88573170a216220ac09102e629142b98571157a046c2ed83e907fa101c39684c7099a0b3c0fd876482e705cc20a83e90c4d1cce2ed8b5e882b29142ba8573116602445b9881282e729142ba8573116602440b985711032176c39682cf080e133408d87c882e7176c2ba83e902e6142420a8733103607ec37f82d516511cce1c6811b0bb62c0220ac5db0ae615d45ad88a882e7176c2b885750f8a2322048ca450aea15cc459857107d2024420a841707d221f42b988250b6215cc2ed83e911ce1c1c203860f066208ec26484cd0d2216d40a081731216117c56a88f6882b24344168093121a1ccc25a841490fb2d7420b887c96bb176c2b9857116b921f62ed85710f8a24ca048ca450aea15cc4598a450aea0fa418885710ae6203c442809110f92ef626b85f691671c0c2ff46eb8a5a149c1cb86ea916322c45ad88b297730b341ae4bb78b66399a210c4a7084129f654f8acc8a5706f402f4421880e13b40afc4d709e902760af83ff02b617fc1b485d10baa182c191852b053a10841cb824d030602740128a7c976b174c3054ac995921d5a5aac5db16a92e1e1c28dc49083176c4204b8583f22dfe2ed84090a7204641784b79837a0d525bbc7270b0e1f561988ed4813b02743ea4abd83f22af25b9c11b0bb61cb41678a3e96df15fc2db82a906a30cc46c94173836e05cc12c835096d712bc2f145c383f20e342ed84070e5a13342e185210b7a141c241887316cf12641224b5783f227ce16a82ea8997172c6f94417871a176c203872d0e0e132c2e1841704b60f0a455c5db11562d5c46547c587fa131c0fd47658f9227ca313c5db0c4d0a2e565861883f714342c785688123176c048870683bb024c36b4091871a176c203872d1c42132c2e1828b082e0f0c049809103ba07ec3e247038e061d943b8815b0fa91c7e38f840896cb07e45554835906a0932312c5db0c491c0e01780310e051896444893512220e34049862496c715fc15485b696c307d415482768ce30cc43384b5f880e36b417684cd0b8212225aec90d121e2d6e2c78e208f93091424c87c896b331bc63d816d1851057e23e815f06d1189e1c6862696af0e34580c47516012d5623a872e96a70e3455a4b5186f2110c1da4b4f8baa0c8a1bbc3770e812d36104827696970b5423c8d8a969314246c54b4792422d161988b3c968714247434b418bbe153a59fc4d719812cf626e8dee967710ec7084b37836a017a599c1b514b12cc60da8848965f03441a247a5800e1e92596c02f0062094c0698e109627033c0688b1296571b4437a4b2988ea181a593c32b06012c960d6834e9643137c39f8638963f160c2d44b1d8062007c0934b1b821e05040c24b1983aa060a58bcde30c912c1e26686ec95970e045834835852620d20f8c1f115952c4e12980331c212bee48a8afb12392c461698b04961f0cac6fe4b0d9bca17e2585c39314f12c2607a846e8ce319c451f4b0786e61492582c14106452c0e2898af0960318442444aff8e1616a24eac2c313a92bf62c485f695f7247c3cb891695df2bbc5094af78b122bd62d8893895e712c42f44af18bbe1512577c589141d2bb619888e493af160c2c789d695d7160c2c78a2e95cf160c2c78a1095cb160c2c7893a95431374550468d88ee1a346ec848295bf033c0ea4ad587163712569c3bd13b12b462ed8407099a1aa252bc5db14ad2b2e0f5852695931b0c29c8a3e958f131c562c73d0bf12b0e2c485f89583065c06a4abd8bb6046c5554abb865e3982556c0070edd2aae6d682f0952708242964a3b87161fea4eac20904f525a600387b891a7) (ReplayFast.packedGroup 6 0x7dc29785df085606fa156c387108106fe2ee8727086e183c39c870b0a320e5c42d81bf0b061b2c20c83bb159a22643d587930bf2136c26c85a90b5a0cd415684b48833160c39384370c1e1ce43858acd113225e44c08d73094e106442085ad0b7a09642b541bf8bba183c39c86910cf623043f3899f05aa06fc20b485b940222b44c586978b06216a1cbc5dd080e137c30787390d2e12fc26a814107e2293c3c989e283ef2d9412f8047072e177439384370c1e1ce44c38a530b1e14342fc856b065608ec17f814103ed294e511899b13bf160c5664987897e13541f884c90c72261a3eac4bf09aa351c1f884c913bd0e5e5b2857701420e5c04381530faa0e4c655852503e2174c65782c901960d123eac0a1072e021c31f839102ae054c2bb87d50ba6149c0fa84168fab15dc05081f105920d140658c348c7f02842bb8cad1a65165602e851307360dc410f854a83ef177420384df0c1e1ce434b88a905aa1f5431f899a837f2b3431c8dc714da07dc2ca859309b606fa517c5cb0bc922a64fe898b066220ea34bc4bf1a8e13541f8863912fd097e023825f0d2e177420384df081214e430787390d22177c4548a2f02822c04527c5dd0e5a376c23b84d50bc612642428b2914b110ae2ef85130aee0284585852508de10aa3fec5df0ff91a5e12f85dd0c1e102420386910e161ce429c84df149e294c34b8141160328944ce88bf05562d6a34bc4d50d2d0e5e2bb8b7303da0e441cb4a539a8e2894510899d160222fa12fc5dd0c1e101c12f873909be0504517c8a91a8e1f544ce48a993fe22a44c94a2d864627c635980bd033629ea359c3270d660c8a312c4df0c4926c615585aa92af00740178c508d2f18e44d885f6879704645aa41fb8baa11f443e801d18a102363ee8528808f011c0468b270ff2255c2ee860f0e7207ec2c183cb0d2e17fa1e5c5dd0e4e10dc20384df0c1e1ce456883ca83f717740468b270e4e10dc3078739008e1fe44ab85b103f5255e2ee8a310c1e1ce46f985cb0bbe0c8c516832b158507ee0fd8a2f1ad217fa3fcc5710996325a046cb27008e1774046825f0c1e101c393873909be10dc3fc85ff09a21e4c2688639134d1fe612f83cb0ff2160c5c28bb518b91fe612f85dd143627c423b853189ba363a1e5c9dd14122ed44fc426187961d020fdca1b13e228bc1f881fa84bf34242ee8571192e149c16981f50c79023602385dd134a183c204872d0e7214c46ed87f9011a17fc2688638811b23144d28a310556281c68485dd143211dc4ab823b04be09840fa808d0a520e14529818492af177417f832b17ed1fe650387f70ff215c41718b73170e27421cbc0c901960d14678409d813a134455481ed8aee2dcc1c9839708de07b2023c15b02821774593840709be011c56889f912ae2772023c5dd080e137c5038a1908ee011a62ecacd132d30d666a8c348f171e2c3844bb7888a0ed22ffc15b0bfe0d024f3c38505dd1e7e2c18bc08deb05042aecd8d1a8d14465f889068a1f24bc3bd890b0efa101c39384df0b0e10dc62e8bb5028224c4171c571192e2dcc17182e514dd12d65db855c8327064c4f344838ae2188a0c9c83b0b1e14343cf404789ba12f200ac5dd0e5a0b3c4f9804705aa101c26f80270a22005207dc5710a5900566c786071b0a064c28780fb0029052623b83870292035c1f886bb18ee1bd2209c4d5165629ca0a4c3870906104c25a86be802b052471380149b07351c2428141021e21f400e8d7e9b033424305887d003a00cc1cd85289aff06040c280e7015135d623b8d849ae725e41c389809ad313442644d4788ee3b9269cc20f0a5934ce2928caf8a2e145461a442b872210aa0f6cd090aee1494293839103da30d2215ca95195e149a050c577003e02841cb842a949f293c5094d098ba6145c43e4cf186460bfc01082e318d531460938c5099c7030c5af409d8aee0274350409181222d7c639809088df02e4063846e8baf11d44204021810e008461e447f805e11fc2eb4bfd97fa0b220f8c1f118d731ac61a4cd584021baa669c087005621f2657c201186932b605d80cd08dd32ae28a8524992f21f40f8832697c7134c5f184f507e21b7c3018c8a991f3b9c2698b2a991731dc644c4791b9d31ee28685810ad531de269892698e711142774a4b922624a4525893c98df244c4948bf1127931ae065824c98cb0d7c114836098c321f40c08185003a071c0544c5d9242242c6c2892e98a32cec1918c498336060261ec32305fe02245fe4c39810e022417f4c378172030c0ea8958986b2ff401a8c3382ae21f2604c5dd1bbd301e16a88b097fb0b8c1728034967706040c280e703a910ae59d842a97ef28c446287e313492fd62c1854c97e70dcc1da4bf187e212fa2ebc5ed05c6145c2eb4be9843e17925f1c4d3165636025f0c50d0b1e1e7c2fc4bcf8b062f2626b8bc18e6a17da582cb0509792ef616982ea976b160c1f88d890d6215a411d832b0b7a0bfc0a08d84970b2b344c14b738a4a2ed42964b658ae229122a3c54b0a8e112e22583b096bf033c0d48dd290b70aac42d4b0b8aee2c2a42dcacd06622a7a2b7c583177912fe39386cf07fa131c26a84bf14e605042de856f1bde08ec42d44c1828213025aec4dd0c7119de0c281810ee20ffc33b4b5b85aa0bb41aa8b29821e06b40c04b278aee))))) (q (q (q (ReplayFast.packedGroup 6 0x1ad626b899f08db11e423646958e7216562ec860e86ff0dfc16e85cb05ca16542f1468d83021a3459d4595986e16540f6868d819e066c6e9437f8c160dfc2b7463f8a1215aa2ffc5ff05f718f42ea82fa8c7b056c379832919c631ca17dc15b064e0bec67186b28c4b247440c891a8bff104c0fb85b582b60ca437983ff19c613ba1a0c15b05ba10cc66986b316be066c1a08423030516be187835e8b5b07e453442e3855616bc171834c8b3b19bc319441385ba056c20945959d4a07b22b7c95710f9157624d85d68a6307e431e452b8aa61d7a288c8a504c6240a287c38b11ed046e1f8838d01ae1a3435f8141098e046c19344db9246242426cc38d0bad12d626784068917134c236c6d31dcd105616e84138c160dfe1868db283270074017819283e30b7418581f0811b02342f142038232258a0f6c1810306014e0298126813b0464245408d87c22afa023c09d011a056c02385ed04061dcc52681ec813b080c023809d0bda0234526877b02b607b60f68414840702340ad82dd0406104c04642fb86820dfc3b8859d01a22c6204ec08d02b617b417d8a4d013a0bec046841582b617fc67184150d661754210cc73065110562ff815b19c613bc06380d3018211146e98a7b06520d642e485e485f702340ad82dd0c160bec0878a5688270b740ad860b08660c9c6d9841308660b744f8420390fa0094101441382b60cec1ac8a7b0182167427786a085c7184c34a4211855606fe307869116f1042e085812e82bf03d40ea80d108d9028630787391599023604680470142057c49787f71432281c16e85db042206fc18582f709d2182c26e87b5198106fe4d2833117ed057e59380a102be05244ff415f808e0b8c488891d09522f8a050c0470142057c171892082bf028402382e3122a05262ed815e8257135c254854c81432c9c050808d008e0b8c48b85db08ee143a050cb270256011c0a484d7037e13a405089070f921fe41f887b519c906fe26b85ed08ee104c52681be88271e4c3cd8dce837f1b4c525414985ba0c2c17b82f90c1605dc1af832b09aa17ec39d8603037d04ae59384d5008e0b8c0a48907014214441f8812b09d22da20a4c5db0292172c2e9841318de178c55f849913cd104e26a879e8293126c2ed84d502921b7427b81ad0dea104a171c2dd0841084616e8cd3042232bc2b882e3157e105429344a1888a3b3a210c30d0d9110560ab8eec882729ec05e86b284070b742bb8c9702ae08446698caf0a4a149c1c88d9083e3182c17b414988ee1aec3688d828143241c48a891d07e22bea046c0470bda12d404680a1149a11bc31f8391029207c449788ed122e220c49885db040507c625a808d014217b4526846f0c7e0e440a4804703e221fc48e891f122a23a42c182ab09aa1e2c2d641f1896a023405085ed149a11bc31f839102920e1402385db03e2249c440892911d6080e2c182ab112507c62f68a4d082a176c023876f0dea07b20a4c57703e20b743bf83270342055c0a486eb004a104a0a4c2030825023604680470292242c4ee89e505ba176c23b8d810e4e050426e86cf0979052604684b50292276c4da897f09aa128427484b1037a2dc452c4149811a176c0a48421136d05262ed808d096a011c0a488e708ff135439385870c71052625a808d02920b746c0814108fd129e0de8a5888ff129c26a8b2b1a8d05262ed897509aa183c24d86b4811b13a4258808d0292281c4fc89bf09ba11e42528b711b1d05260a489c9070e1caa0a4c5db08ee05241c3849d1081052629889d0811b103c023808d05ba36040a085ed029211fc26c84a1191d13664e283f10f2e29344e3447f881e011c04682dd1b0205040a485db0ab9104e16e8cd3006a31ac06583450efd052602384b5011a0b740a4898b13fe26f40de84ad09f21b7436d86fd0b0e2f843fe89fc829312d423f81488423047c10882fa8293176c4bc84a90a55023604688fd125e245c490838707e2176c1778b670b69023626c840f011a24741f88511102616ec5b38412811b0524046890289b3245447d85db084112d60238b27071e12d447e890b122e24841c3849d125e0fc406b868d0d7e1ae40a084c70b0e1b3c3fc8bb5126112d625a88f71212241c48884d5094e13645fa891289b3135448889070ff210640a0890f0c4a351a25ac4b509b2052448e83f115f610644094149894e052226cc90309aa0fc43cb8765120a106448044b5922a23ec23fc387094e135c6f38dc4871f0c2c579408d87e2176c25f404785d20234593804702b617fc1c7887d18c210ae00e802f024d0e3e0ad85d505ca0ca4222825f876a007c0c9c1271afd011e17480470326177439386c509da06fc4ff41938bda29340c941fb861e1b8a0c9c5dd05d2064c3938587008e13b42b7825e83270ba40468047164e064c4f089e909aa17746f7872706561b3c6a3814110ca293a0c9cb270326177439385870b6215bc0fd4193964e1fe42b880870282055c0c98a790c4610642ef805d071e2a5423f8034883315c42ef83cf072f188c2ca85e4832717743938437072e132c0c943978bba101c26f860f0e721f5212fcbf1140107ee4f588ab13ed07de0ad81fa837f11e42698dce811b17b40df815b0bfe293468484d119c62aa40f686b30baa0b941948445076a007c1b9808d1afd06fe023825f16ca) (q (ReplayFast.packedGroup 6 0x13dc00a815b06821acc0e281ec866f176419b454f93fe22b44ed89bd03f20b541c483f2897f0e3425f44df8716154c37644db89b6245225fc38b136d12f62a8858103ed116e22d844f01a9122626e8479080e2cf426f832b160911fe0ad8322882b18e4209c79b09250fce38e87fa866f07e416a847e85f707fc105803485db176423b8b4883ef1764307872716861c2c21b85ab04ae18fa0c9c47502d314242ec802682370b541f940918b160bb2023c6b70979005608d8091008e280c00a81f702b605a40f8819283ef176c08d8091008e00545148a1508ee07dc49582d514ca16c451341f7823602440238a15002a0b7418581f105f205040bb82fa82d30244023811b0bda195451580151452056c0f8892b0b060b54023815b1ba2176c51487ed0b6a11d42e485d10baa0c8c193832b067607a43e985f907fe1ce4350871708921134286854f144d005608d8091008e280c08d8091008e0cdc4f68a290fde1fac0b483110bb61c9c36781f7142a11dc6ba8141082a24ac16a8015116107de048811b03ed0e0652a8708866f046c04880471342230c2f6865514560aac1778a2883ef104c0fb42ef8662160c53e41f7808e24ac16a847502b61fc40fb868d0de6043c24f84d105da2af42494193808e29140c9857c8237024408d88c505de170c49742ef8236024416e82ef061607c417c814102b605dc50c82fb86be0cac2b142ef823602444d2833713de0bec50c8a070bb21cb46ed860f0d2211dc1c682ef091204d453643378236024420989a50122286446285ed0caa28c41558aa082e704640b9411b866e02441c0811b0ade14242ec847909ba363c013890a82370e0408d804705ba0c2c0f882f902ee29141b182cd0af90e060488337097e17b432a856f0a121764393858708f213746c582d5070115be284892105aa17646c5847513f112fe2f68655066e046c04882dd061607c417c8141021e05dc1af832b097e158e23c84dd0fbe17ea25fc4bf13f2133e39c86bb12d5046e048811b066e14242ec84cf0ac62d1445c45638122176419b811b0a12133c2e18b4689ef00bc61944d591221cf2267c997169623b225fc6b11435046e048833705ba12fc08d85d9168a27e44f284c988ea127c34c411b8236263225fc5ed0caa0b746698337012212fc20a84c9028222e445788c70b062b3423b84dd0fbd1326048833705ba334c2f68655097e133c3bf823b0bb20ff439384c70b0e18fc2c184c8899f17b432a832b0bb21c9c2c387e309932d7450d44bf932e26344d3847709ba160c2fb87390d761b444b584bd021e0504346411b893e046a23fc63b13e5046e4cb811b130511b625283a919b51016045895287031e4c498433782b60244023833703e229140c9863d0afa17442ea8dd119a60c8c193887d06560cec19c823b03d2009406a83ff0d421344226844916822bac1c04337866e0ba40fb863c866f056c28485d901220cdc20981f70ade1bcc23a849f05a6134438b86c709250cde20a891683770b5408c82ec8123011c2f6809108da101426b847f0bba06ec2fe8a1c837717b4023809108da101423f8a450bba135c307872d1bde12fc2b6867b0e720b3c45d84c90bee0b5419a83370946164c52c82eb060a06ec57044bf897e183c39c85f70ac61a9223fc4d7099e248a108c60f0d8e373a048c21109ee02442ec872d059e11fc30384d50bb217f630786c7191111fe2ec85090bfa176439682cf0c1e1ce426b879308fe2d5c460460796ae22fa0c9c15b0c7a175443e85ed0caa064a2ffc2d50c0d13de2ec821108da024426b860f0d8e13dc2ec860f0e7217fc26485b1124917fe2ec85090bfb1a9425f44f79916249a048c21108da1764023815b0c7a17546698323064e21f419580250bfa024427b45fd86760cac522815b0bb215f46e887d307fe13de35084d11bdd133e49a84791b9e1b1c26786d10e7e29cc3c983f1126e19544864405842211b431e85c90baa11f40ad887d004a0074191833906760cac19381ed080a049c0d685e70cee126435084d10e6d11b6108830b03e211b40ad84e9167d11fe18781fb059a06b41ae85e90656126439b446d8f6a04bc01782e510f91016191887d06b200bc0f643c389362d4a1c0c63f1c3a17f2108c0470bfe08441e184e907020ece26b81bd0946296427b85bb151d0e064d5898513320fc426b8bf116d21d9476784050766111c1c08af113510f0e108846d078611fc35a46a58e4e1b3c30787391daa3b9c35282468d6b176435a86cb17e22272365c5d917e2183c204872711e61ce429c86cf03f23b54773832b02822ef419146b589aa17644c4850908f237bc5248d8b0d4b0cac58843c388da08442ff848b0bb223ac4c0899d113207e41fe845d0786262a23fc5d908fd11b6236848b8bb22dda236c46d08f213546e7848b099e050439f86a5086511b62ff82111302135c251898b08ea0e3454b8dce86ff176c5e0426183ea0bda108c37f028217b432a85ff008e1ad426b8211135a1b4c50f42118d6a011c2ff837f0282135c23682610d9608442dd8b210979098626b88bb143a0aac0de858304c217da236c4d708da2662365c4d70d961b4e5908ee68d97135c45f81bd0946160c55284f68d6b17641bf81410bfe2ddc35a46c986ee3b5235ac5ed0caa1ad426b85d90c1e1ce423687931339) (ReplayFast.packedGroup 6 0xfba05dc58919c1019e03580690046005c03387cf01760c343bd81270232313a05dc06b00d2327c033c0670ef60c340368069198632f429b8a5d0fe5019e3cd830f0f5a02ec06481d505aa032c0348067068a0cc43898b9d192219ec0998a988f3701b4035806900ce08d46618cbd03ea14dc3f985310b621eb23cbc63f03ea08ec13b478b8aea0b1c2db477f85520d723b9c06d00d61522330c0a30cc11dc62b88d388edf15e454945fd8bda17f2392c5db0e49080e35482d704051cbe08a872e8ecb0824311475f809a01e239fc52510b229ba395c05b07351c7607a8eb28e33015c02d817e8e1335ec6b783c7180903962e485cb0219008606180c5068a0082054c0e501511c1e0e586e28def04cc5cc46f59c72000a378c0c309dd1bb60e581868dd7134428146d3817e2b7a367c1971bed1b2e0c3818302061f7235bc05b024d1ad676780028d4b00d40ab8c3c8d470cbc5868ed68d43343c622825b1a7d1a365578b9a8d0305d4001433784ae0d3212ec5710a4d05c60b88d3718760974683429382b20cda127c293049d19de2f98ee1030519462cb85b680bb0174292463d83d6094231dc2dd05f118960d08df68c0f317c5d2813319290a7614e82528bfb00cc01785eb1bee38b406885d79c2e000a2c9cd3b17a60f0469e458b854a168a0a8c151030206640864563865e0d3a2a7cbb706510ed61928369076a05646d8453193e6162c389451182aa0da2287c50f0b6d113e11e844e823b047401a42df85be0b8401a442780ae109a287c44108d113f62f985b70d02000a273c2a30435139626b84e489130cbc24444e589ba27e226dc333128512fe0aa8328891313744ad444f9dae0cbc58b434189ae251a19bc47d06d10c7619988d483ef0ce432841f1893e12944bb4027804a126401380150396140c2fe844f09e2056c0c18429148905de24f84be804f005422c81f1004a009c0bb88b50912127445241778a1217640bb849f10fe2d2c4564177802a17b42f985630b962dac24f817683e3009c012849f093207c4244831d0bda17cc2b1885b066e247c0fb88f882ef129444f4027804a12640bb8015089e0b742f685f30682009c281815309e105de16e801502ee1bda25fc4a51389122622a8014888f11e41f884dd01fe232c25d44238d8e03fa202c3c1027907160ad832882ef07140bb86b287ff02fc05e8344804f00542f686b3038a009a176c3710535097e223840483bb08dc402823081ff137407f419386121b8a0b4c297068903fe23c8492804f03fc0c14025804a064c00a85ed0be615f42448027002a172c0c98b6b05a6077412f8169097e1a8c10180d682d3064c013825f03ba0b740b484da84bf0b74172825f028207b400a85cb038a3a942f1425f802a172c5b581dd0c0e153a0f8c5cb0bc5009e0c980150bda17cc2be848905ba064c013891109b22472013c0150326172c5b581dd05ba0b4c2ec8509004e136c23b8a51071a143a0eec2dd05ca175400a815b0de60ca4272825e804f064c2f685f30afa0b7416981dd004e136a0eec2dd11d20cc43bb80150ba617540ad86f30652139c1f48b5103ba18942cc8af08327005417281f10326005440d82dd0b962dac18e82dd05d90c764c98a13116a247415587c485db11d41ff4193802a0b940c981f1839607c418e85ae8327005440d82dd05a613f421182ed03261154288416988ee05a2288c5090bb224a447d84751c52234a27ec50910360b7416985d909fa216c288853108f222dc44b85ff0b061cec56645318bb2142442d83370a23247c474858308f2211456640278a12176401385d90a622d1447443378a120cda013c479004e21fa19bc479066d13f600a84238bda17cc2e585d502b61bcc194842309fa060a27bc6e715fd07de2ab858303ed0ffe2ec884107161442012c025002a17b42f9857d07fe12260e581fa87ff1764516815b07fe12244f484d913fd12fe4ff84bf0bad0ffe516815b09ee0ffc26dc5090bda17cc2be859308ea176401384da8b27005448a845f0a9d13de516815b02a6050400a85ed0be615f427b812d0b26181e2ec847909ba22322c9c59308ea210422f84be8b2717642c984af048a22a22c9c9db073226f41c485928bfb054c671404788ea011c24981410d8e060435d8a608bef0c2c1af4593861a32ea29fc33109bf0ddc56644bd8bbe2daa0f8c015039607c40f64025804a0ffe2ec84888393137423c87df0bed00962f680150caa07240128df30bbe11541ff89cd13fe2894510838b0aae0ea428385890e321bc429f43ff87fe12f451189cf08ea137a25ec4bd117a228423a85510e0d12f62c184bd03ee155c1878da313950ffe4568a01097a16c44fe402582b60c8c19c833b004907262f686550be617642b181c90bbe0ffc2c98a25144216d619887351585164e2ec860f07fa1ce42638be114a50ffe4cf899d113212f44cd41c9802a17b42f985630caa17641ff81c9117e28942b7c3310fc5072600a85ed0caa17cc2b183ff039217642b7860f08121ce429c8b57159a160c460456f802a17b432a83ff08ea17b432a85d9080e183c2668739090a043c37b89df12510ffe4cf899d1132160c0fb85570bc612bc4bc41c98bda17cc32a85d90add0096669801502b621f40e4802501aa0ffc27286a08adf158c50089ff131602862c180a08ac7))) (q (q (ReplayFast.packedGroup 6 0x290c239436d810a0224521408f861e215a004c08f00110dae06280c308e60cf2047c0b9003201e4047830d06d5023e00c80b900f2023c1b5c3e70bd1023e014808f0c3a28f2047c089045e02141168275061e089c0478019017201e41dd85a50186073c3a5801900520484061812d06d61d3c3a2874303f231321b5c085010e05ac37b870d0a6e2b642af841f0ca50c4e608851b1839064604580870b920ca2047c08b010e0dac2e4808f0652214a047c02901860dac09680c50056177c10d81d7010e02242e581ef0626172405c808b010a006415d808f0bd208bc116830f061a09d403c836d08aa0e743a6819107420fc43ed85510fd10e863ff855110190e7604580890fc21e643e3880712ce1d8a1b6c0870112031406185cb03de0c4c2ef81d7010a00a4314861d02fe1d2c1b687990fea1ec41e2875086db0db440187890b861d9a1b6c085010e05fc2a8858916b21d3a047c0b9003217840478da300f10dae2f180b900320a261f3807883231f0c2a887cc811f0f9c23740098012212c06280c3011e053429b8807032230e46f9834483230314061834700f5053e06280c70b45053606280c70b460314015821b01162f34044814d17a214cc403408f8b960314015821b0186022404381ef062601ec40387a10a6e0ccc5e3407b909a0314015821b018e02242d1807b011e053429b83330f3105365e1856517a1023e5ea856517dd01ee0458ba2801f172c0f74009801214bc42580c70186022c042802d0032021c007884d16fa2e8c42984b309de0ca42e485d10a8a01ec5cf839f08be1fe203dc36b085e0efc208869f0759003e426852f1096022c0168019010e2e445d38ba3096e10d41b5800f07ee1aac73183ad07760efc1cf8b9e801f022c5d1808516fa00b400c840f08220e845cf400990960194045808500f600b400c8089010e21345ce86f103222e445be8b97174e2e8c25b843506d600241b683f71756103c20886ff173e0f841ce4009851212dc18a86af0d5a002432e8e270c0a053c0a6808f001e186a378c5df0de213ec2f146f1818e1bc242bcc390d3a11ca38dc089010e1c6a429c0c7018613c2428cc010a6a2f2a425c0c3005204b45d046ff818e031412285a285cf02245eb808b17f230042b28b03100d00ce019803105cd17fe2ee847907e217fc37f856882df155c0b747839b5e1e0a423c0ed10092116714851c907b0ccc6fe481b86122ee240bc30f0d39147e154851e902708242bc85268937018424d47fd910e237c11e8938893701945d04413882617ea054c4751daa135c24d84128097012c054472380aa1c8a3fdc33305b20c623b2c5790ec91fe622686e68fef15dc29647f3820604141b447f18aa22aca38ec089053e1c723f7cd4b0a6e345a3f6c33312951cd606c80728b732b1426385690d6216e439a47e7887a0a62341cd65065a1a0a3efc6010c061f1618185c109291dfe54e8a6c8e9b1cf46968d6b0a7a35e239ec73d1a5214cc697473d8a6e14d46b6470d8e1a307a37bc6f718251c3663c816d18d91bde634816d18e11b9e152859e8877106c21d42b184b209fc15846a1861617a2002c53700090f5e1eb864288d702f4068846a887710ec5f9431b85b20c6a33ec1a71cad19263e286f717150dd6019803105ce0dd231fc86b037a212a314c0ed03a9166e72b812f017a006c03c437988860de404a40138a6a2a24329841f0ab5003633e83ad001a004c2c8454182322a62048c0910e251206186820d07a328bc17b42338a920f7411b42258b121f9a0b7c3890b521c3428e4067908e019c1e88481044a05bc4374225861e0b342a0416f861e21ac2c4823305520b0c40b822510ae15dc434886d0aa205bc2cd4225881e21ac11982c30b121694187857d0bca17a42e585c71bf614a441585dd0e6a17e4195833306be20f411282c9042e08d2119c30f06ba0d8c1958ac30e7a08cc43485e50bd208e42e382250a5115063718bb9047212e60cd80ed03a112062d8884682df1b9c37e816f0c7e07e411e882b1b6620f21e8c84703ea1f7c434848107a10f8e1f186e2890312e443782cd061e0d74195848110560b5442882ea897316243c187eb0aa21b9c195870b0b560c3c3bf448183262ee41f1c19b0c510ede11d8648846716242a885070972150410a823080cf211c3a6881700ce08cc43785b1061e179443585cb0b8e36f4293882b10d207e42a88d0e8467019c1198869059a1d341db83e310a60c3c2f483e704710f8e2a983d18b6221aa1dbc817061e1e5c11c8e070d4108ce16684830b6e14b422085a30b2e0a8c119805107c601e2033c74d0b621fb443782cd10d607d440b830f0bca17a42e3849900ce21a4106852510560e141f0842709d60b5442982eb075219cc1db8c41090209641e88d3d00de085c11b47ed8b6221ac0fa8589061e1f7c43485510fcf1e0c3f586e706561c2c53547df83ea083420b882a8e9b0b0c3f388690fbe07d4033c74d00ce16c4187886b06ba0d8c195819b0fd621bc2db82a50e391fae5618e890f051f7e16187de8fcf0b0c10487df84ee1e5e2d8830f042e08c228fc50908ba131c3cb851e8fab14f429a8d508fa7223c2fd47cf849600523e4c0611e291f160998c528e3f07d438f47ad911e3b523d5c15b169d1e7e16b831a892311d4248479b9552135c033477b85ae) (ReplayFast.packedGroup 6 0xa3602c805503090a1e2b5868906310a0e51782f884af044c09d859d147d09361bd829a84831cfc42c86d914de34e211fc1b31bbd08be2bd827a83fb045408c882a834b069408a8119106506964338113123d022e04584451021067e26b8a1682ff135c50d40ed858e0d7205ac07d04fe0964334407f850e05fa030c23d0ff5013e0d484ee806f0a9440f401d824a1a32000c0011815004e14a821a8003000472b400d874a1522005c01f00f100060058c17000208bc5bd400b984e00045bd800b181e004c60981890502038c00e83bb07ba307c29b800d086a018200ec0bd0026304c1408c2700022dec06781e300f22014189801d003e00dc60881db009e0904326840b03fa095412b824d1829013e29785371b36307a000cc270002037c03f4001809e004c60981890002307c29b83c7001a0a3405a400181da00046148c0b089600c409740ed87b603b2027c04f184a10d460f8431184208fc0764013802601fe60781991815004e0098189000203b406f8c0b185230640d2819f034e087c1118c1b181a30946138c11182e0a0c03f803d0522307c1e384350f910a462a183db0fcd03b66118c0b02720664607400181da000461340ed88720186612804f834e302a000c04f1826302c14781890332303c06f834b0001013e030818901da013c6058c1b033e06646068c0f00fe037c2c28c190cc60a4211fc3db047d0d2e1dd83c7079a307c3218c1c8027004c5bd42918446305c1a585a7056d03b614880b59836013e0d28c0a8017002c009c2271831002e6138013001203b402780cf0015013e22080b48027078c6138c1318523074206804f18460f241fb8012809f30a42068c27182614d40278c1106262a24329841f0ab1013e0278da8881b309c2d3840c802730441898012816b02d460543ad831a0a0c2c241e183c20eb2206cc17045f08bc60c41e1881a156a0bfc08103c1000629a800102fd0fde1168c188017395c60540018002002c32c43a185b220e21b6c331066625221b5c3310fd90cf60f28238862f0ccc4a342e7826e04e462541918322205408c880e8323044c08a887e82ff0a3c766416b90c6046441740ef878e05c2063c4770dd212ea062c0f10ebd02e623a8414811f03bc028c05100f101ee1668238805b11dc08a84848057253400a40218efe18e200cc71b08e5002600480c7005a02542d88315004200ac04780c30172075400c8029024e0214043817f0e9601ec06282d70efa1d140db816b062e319a062c76915a21e42047c76d0f52080c3c7407b818602e40ea8085010e0064014812702fe1d2c458877d14ae1dda015c009018e00b41d884bd0129008601680190041003e2ba82c50b6d00261b5800f0e360314061802b0436036419e80090f1e1e6418683310fdd002600780d906d60024037808f00f61ec206cc71b14b5023e1b580c50056086c007871b109a030c1a4833d01b20cb41738ca080f70314061871b067a00ac10d80c701160224043830d046a0ccc102808f0bca064427885a30e9a01ec6ac84b7029a1d8206cc0c50186003c38d8349067a0dac015821b001201bc186832d046a03641028763047a201a1b5c00f062b0c3452e40d9810a022461d803901b2022c0448d430cd635020b8c0390ac21cd4096c41f0c3d048611e8682801f003c004408f99fa14dc679400f811e003c4ac40b786660c0a007c00f018e0314061802d00520064015812d07ee008409085e30bbe064410d84f102e200b400c80210052049c06280c70b46022c04480b70f42201c3d9832d05cd04860618ea4811f003c06180b9039e0482007c0c5018602240438df3001e023a090c74b003200a40908315018602140148087025a25ba18ac019005204843a283150e8e024616a8090862b030c014830f025a2aba173c537199105c606380c50112021c2ef85a302e234ac6898d231a6a33dc18a85330f3105c606280c70b4605c426e87e082e3022c044807b0e7a329404385330aca33d425b87e4829b1e5411e87e480f701ec29a85331a2101ee6a285371a290026004836d0742146c1b5800902e2104406380c50b46053403d82e68a37002405c80c5074205c428d8b6505a1146e1d08089010e11cc2658326874300242bc81710822031406180850112021c4ea8813058a174c193833d029a0e843d844118822204c117846e882308ac11780c50172104416885710a4e11be2e385e488ab17746c944118112021c2398a2f064d05c606280c30112021c0b883f7099607ba1fbc0c501860d121cec71f0a4d05c60048171073a0fdc1b6814d0f610fde0048171018e03141b685a3029a0e841e2c5710b6d053606280c70b4600ac10d814d10a10e8606280c70b46202c403858306622fba1b6c0c7018a2c0c12385710b3d01ee03d8807029b14dc0a642478a26177c2a58be90c4505c61e283a1109a022c0448087065e0db416c848102e208b41fb85e5197e1e142ef8191047a1de43c08cf9162a14341234171810a02240b843f783ea14c21b6c48106da1d54568875c87430db41e28c390eb20e842b887a3055621340428089196208b464d8ca704b630b21d0cc39018a00ac1d085e50bbe0cc410d87ef0f310e8605c801907410f1661c839d0f1e0e743d982d906da1d6c11e833301122c5441b43a1845a01e439083e50a590e7604280891872)) (q (ReplayFast.packedGroup 6 0x22dc030895e84db056c359405580aa03a613680e88333395c72c819906bd147e26b866084972f7c680813318fd0576018801b0a8a147c125815d01a9067e26e819e8b330b3416fc239046e0794150835c84670b7c10581ff04650b7e17b82fd023e0b7a119c01705be0be210cc2cd17720d8c0cd83470b320864119440b85ba36cc35e840b0c151af616e8db30d820b22357c1bb11fd1ab61a381dd817e08640ee46ab83960052352c8cd00c225b234fc3911191015602a8059030d151e2898a9106e2151a34ac2c31cf10806107820100691a263ee86b70a5103b60d9863e81571e2c05580ec89fb0b1456d85750bd6189c27e431b8bda0c6a290cb070a4119ae34a85f88cc3137450a465f8386055453d445188a2118c06a43c38d760f0a32ec57f1bf9196676b878d1db10f262e188a6839b07341e4465385ba36f4184820b0c9f182c31d864d8206048a321c19b0e1e074231ac0a3030518a626e87d28c2b0cc4199893e8c2717644a04257836a128c12b4313817e197a034c0690309023e11a808f046100ce01983128b7306840cd846b0852060a2cfc1a11891001e00385b88077001c01d40ab800e02aa045c007011500de00380368a8b001c5fe4241800e09022a1c0070d4907de00381f685bf001c16f445b800e116a17dc00705f5147e0038c3c8983001c31a43f7800e193a160c0070581035600380d4806b001c01a431b95b60092013c54b004d05160518661030a0fa4260402d828a00b437d831a868b0b4c17b42258a122762093c3090586081409341c58c26147c2d541278fb208e46da8362823b1eac0e240cd871a25da035c61509f101a63678186802f001c08f811c800f001c03580690616005c17e879b07ee12bc24c810f16aa1ee2034c06b061e01ac36a862900d1005e035830f002d008e2a88224802f167c06681f500d6008c00b80690f36001c3dc8475024e17dc558832b024629743de870709021efc3f587ba824f1ee403581cb0a8a1d22066c06b0197126436a406992d201a40118017024e2ab408c8c548193127c55a40bb8bb6150a035c64300d60c345568ad112d101b616a8331111e2b32035c62900da0334035864d019602ec0648069068a0cc4665464d893e1f42036c06b000e09143de845f0f3501ae06580c9068a02ec036806b00d20cc46508cc90a6e333a1a9cd671a4e14dc6ae4337865a0cdc6b2422f814608ba022c04506a5190e05d80cb019201a41a286428c971af44b54643866232e2314c4af0f35186e28384750716211205dc7a50176167e6d1879a81771e6c05d86290c35033606680cb0b3e1dca314c5a50f4a0334065806d00d612f425787af0b4216246b88d310a6e35f205dc61b0b4a1e9406680cb00da01a425e86290f5e168424680ba8c53186c3d284bd0f5e2bf439c86bb061a1e9c354876a8c371edc3cd845f0f4918461c988c88b73021c56042f585ea24641c3890c88fb135c26e892082db340c621816d19f511e62c185b8886b10d466c843119b910d621a842f19c901ce23c898a807711f423d8034807301cc01c803b000118165758a308bcf0c24383437786ee2b0a2ddc48d199116a633d830287f70ccc1fd459d877601ca2c2c1ad0dd5157e2ed85dd11d10cf64c8858f13250ac60fa8aba854b30e46e940ab81ea02aa12fc0dd0561009e28c8026804b1464012402b935e00aa01cc0390e6905360cd80f50bd60a9412f8ae9015600245b68087159e36745ba84b70bda38e459a80850be21c7413c88d1029a2c8a023c49f008d040600d810081cf0cf411b40a781ce029a126c5c70ba61734126451d865a156a0cec54b0029008626b8020817302e449784d7033913be2c4894e838f0b2c0e3836289ab177c311821f15210b8e21f80bd09dd067605c892f094613d436e86df0c06373c2dd860e8083067402041b786660b643d64021836e008205cc4d50b0a0b8c268851d0b62178c47984990172247228ec90305c614742af893c8b0b240c171851d127a177c2afc1d71272192c2c48555075235da26ac2e309a2147449e84bd095e24e436a8b6b11e60cc42e387f10b1224d426a8813055622222adc2d9060512d625a849285c7156c24c84af123a240c23a855f05c60ab448842e391e611d42a282e310620cbc4708a45164e15ec012893485c7240c28e893d0b0a15ec2bb82e28b0b16142f942e3911224d42ab82e28b0b176c2f685eb11c2249c1978b3c8acb177c289862317d2151a26ac4d50bf1157e48e855f0dae1c2a2afc51d127a156c25789030abe155457a455f95ee16a22adc55b0daa23ca2adc51d127a156c2f185df1272162429f455b835a140a2a5c57b1489152623a85458bb61cba2a1c1150c2225aa055c441006d024e04980ab0001147622f8903094a1164488845f1206247423a82ac8a370e345a98b070a3913de1518236897715e41618b4c842f103410b82c8890b17642ed89c088e7160c27b8a80889b0e042d4439f8946127c25289be80b7016c1cf40f381e60752225c1b504ad111602d8dc3024d10460ad887c881b0a8410d440b83420d121fbc30b05ee172c2f343cd843a16da1e4c2cb06c50dee0c181a9054a1134278815b068d0d2e089811910850c661c987f686270dec1d842f591fe0b1e47b838d11f10a5617a87dc85231874081818282d705ac08a81131235) (ReplayFast.packedGroup 6 0x154c0528261020902ce1418481002e0cfc18a810f018a28bc09482f703ea02940a585f30afa17942e485c7084a02ca082c04106da0dac30a85db0c350296020836d0c2a0e2c0524079803e01e416e81290029031e0698b2e80f3007c00b80c7002e0cfc08280170bd2179424c85cb00f20be2082c031025e32e2080cae715dd0296020849f014903f629a85331a3d03ae2e485c7070503662a881c4818f30dc11940a586da01041b584750a0e14842434079821e01e204cc0bf0182168203ccb5500830cc426d40138472004c11a401f81d6368c1e8820b040a007c16e864e803f0c5407583d10506081400b833f0416048c00f81310c9a04140208463014a32e403c84e908ae153a03cc36907f617a424c81d302da0fec2a48098808308341058123020a1934102801703ea01041b484d1067e01e46f781d3020101e61b685d901fa01e4204853b093e1512020c1d70262043c19f84e901b2031c08f80790082128c093407986da0dac283855100f103f61fd836d06d6176428380790aa203f208fc36d023e0ccc1988340823f17641fd8595080e03f439c84cd0c721e4c2ad41018bb2057456e40fd8c1e152433d895f0a3a2652063c33f1a9e0db4063836a81d701ec16e863b1b66082c09481230206182a074c23703ba085a03dc07b0505026624484da80f70c540988481002e0cfc04c833f197201ec66140d99a9e01046a640c78a0e01e204cc615197101ee1b5855306d901e62ec8e8680b7033c05e82d0809f1ed477983228083047c0bf4017802e008c1848da2802f0c241418079040a008c18480170dc62ee40cd8041002a0864024c59907ce1b52020c309002e00661f18bb8802f01e41028049002a01e4102801903fe012400b80410416013c03d803b01b2058402d404f8daa0c24170804900f2081400c81ff002e0264020810f041a07d401184990bca016c206835d0b92171c0d683e507be0cac02783830c820fa407480c701fa0402063c0eb018d03a6274817f01d22964093c60519d9040628f8736818f280c50a851f018d03f639b87eb033d03ae3f58a17140a067c06340e98bb2176c50640d988420da204cc30914b9012603c820b0246040c02082f3040a0c2430584f2808301e41028041002a012203dc47b02aa100432f404981b201e402084c105960af418485e50b92012403d80eb01aa0584201832880f7070c28881a90bed012618482e100920c2403c84e9041a297403d809880930c2417083091985010603c82cb01b208341028309004603f417d8101020a040c0208049086607dc22183af08920aec04c8cc300f7047c6604049808203f41848a5d01d20252020c079040a01ec0208c650ca6012203dc079040a194c03d411f89ae067c2a88660813305fc660407b861201e406c80fd14ba0bec0818105040a083408080e91b42026415d8cc3043a330403d819e81fb01e41058031024501e618483d0809b201403c804d05f903ae02d80fd0bed03a60278db70bed00460c5801102c5015664c813318c5008e01186a1061612c40e58e790df2015431d8efd0301015601181270d420c2c258811f01d20bcc37c8e79052e01540bd82650bca17141a385b90be5015601186a100aa0c2c2588e790df20a5c4d781cb0306068422d40e986161be473c81cb1b660bdc2e785f31dfa03ac0c1405580460c2c1c78055090203a202ace7903960bf402a86ec81d3008c08f838f06161be473c81cb024e05140748183034219dc137857c828b0c2c37c8e79039636cc17b85cf0be609c477e8182824f008c35085e7096100b60168ab881671f9c20e83828157275c569407b80f614d429b8d5280f734642998d1c80b70c2c1b140238046016c03d8193061236d417e407b80b6008c184807a80b7008c02d822d108e1b8a02dc30900b60814011881b059a194c11b82a10165016e0c98022805b2534055402380460c242f28af30b96073440282f680470e3c093805b0ca60c240bb85e90bca297424085c90b960bdc17c81f5041607fc091840d0062040c28085f70656013c07e81a901320ca401680230a920512016c877142625cc0168a24803f00c400f8122881b08dc206835c89e70d8c321835c889b10fc28143458b06113202dc05b09321a8202dc30b05c20d1402d8a5d03ae0ef4662405b86160b842d884810bca172c17b82f90416048c018805b0536330c65d83bf19790d1618582e10d4a21544e38a67022a1f0435c86c318aa134426e867909e6273c09d81ad0fe617dc091832b00b20d1418146a586160b8435285b103ae1d4c43a46a58d9e299c35c8e9f0d7e117418584810bca049c2e5865305ee07d451d86a48d9f0c2c17085b103ae2b9c66240c98d621ce435d80c882ff13740bf404f81a63a62024c1a90092013a011ca0f0046282a360cd531a3a14dc6aa414590e2008c43940d792e2035c0878144819b0e24066426185a60982039c47500e5131626281a31c79100620083288d7b04bc3464405880a1252356c1150232208a202c405090d05460978e57021205420aec6ad03662cc44d040298052057234fc5dd0ef5037628a869e816b037405a4005878e00121d6c0e307591ab642481bd10d10b86098812f05c20be22adc9a50eae264a10ccbb9059a0864356424f849e08c21c2c3330ab505161c281448cbf02f432f45459426)))) (q (q (q (ReplayFast.packedGroup 6 0x370c0978c5a80af11640a3845f1b8604bc0a384590b9a174c22f85c70cae015c28a872b0a260934027812700aa01fc0008c5b171214642d280ee80ff049c027851308be093403f812d974204cc649407f8a32049c22c845f009e051c28a872b0b9a174c2e3865700ae01542d2807f02660f1c0b88c2a80ff04b4217812708b2117c02785170a26051c28a872b00aa01fc29b85331756139c5ca407f88be171c2f28017028e11642e685d30cae015c6e185150e56144c28b804f024e15c40b58a450dda2b6c38c82511bee18940c4820d0b6e088c1b58bc717aa2ecc5c180db00fd04b622f85c7028e11642e685d30cae015c6e185150e56144c1268a83009e049c28c812f19ce19942d28ba319b20f1c01c812d0ac1051e2b8862e81f7013c0a38a4c80bb0174293404f88be013c0f180fa829b15c422c84530f3a06a41bb41278ae2116414585710be6049c0a686f50b6d0f1610f8546824f15c409341eb83d620d2144c083085e0a220a8c131021605421e0cc630a6e313a1d8c04b030d0e5e543818681af11dc06b42a38bbe0e5c53c4019876226342d8830f003222bc01685e50546171c4098a028763005c48b83af8bba0d5631587128033281c1d880191412160c196898d0bba0ff46fe83af098e0cac1998c7b12ba08ec26582c880330cb44c6825506aa0054187801886ab25745038333002e245c16a85dd10710a1e286858f050d0cb61aa895d065a0f0422a83b087830aac1e0435586aa0f065048017122e0cc42ee841706a237f40fc82a90afe0f1450143558556095400b89170bba183c3488355002a06cc42f43b1802e245a151ca0514120ec415188ae8763176400b891703f21e0a151ca050b121764587881683cb079415183cc850f08f416c8286875b08dc3ea86c0821b030c0d1810d00690c7e18f829c851318341d68662846f08dc67f80f9193d08de64f83b1178a04c463e81351a3608dc097801b05110ec60998c7d0262327a11bc0f101ee08da074c33101d10ebe2d88a04871f075c6aa43838b6200b440b81d7015d0e0600b891882cf0aac32240118022059a1bdc5ed162637e215cc3f108f10ac619780a305621a44337868505722c6c3cf42b18ac63b640d682a90c6a08bc0a082b086ef1ad42f9436d8e5a0b3c520406185b201841998dd70d0d044e0898823022a23e2089c6ad0226213a133c26719950d1e26b854c835f005c05c410d8ba2174c0864043836206bc021434187761f9c66f80f90262166c6828c8702662ffa18bc9310aa224aa137c5d904dd02161fb808506f50c5625984e8842b085442a80bb138d089618187d30c0213443498b250a05085610a89d3062e009c4aa82d9062a17644e3830308ea19ec1128716818b072c187835f041616e42cf85f3018a02c218bc21513a626ec26489c6862b08544e9833112fa008c48283c906620c5a10ac315138e085424f811905aa1504319867b02760c0c38981ad06560d7c4be4215842a005c482830f12fa1c4c30b874101562b3218bc32b102e25f210ac017120a177c18b87030a8e085416a83050cf615044e34317802e24140fa89f30cda19e416a85b10e2225f218ac01712090a1e1998286805b0c3c016430d891a33a2185cabf0a2a1862184c065010610bc73342918a8216a20c3c291030d03b631f80ed036a268a17ecbe517ce12dc5d642fb802a18f2173cab70b9a204a06cc58101b10b8619f8002806700cc1d840e18bba2aaa002c0e10502001214dccb7091a32ca04cc60901322b7c2d042998c0e0b9c14c813517250a661738b8884db09b427842678b7633320bfc5ed067e000c1f4814b02fe099a09bcccb18ae04dc5ce4185830e0b840c240c18c122c22005c2990536030400542f998822e041e08c3e8387070c685424f8c7a093a109c02f0036084a17bc1a50b1205aa179c5eb1b0d0b860cb80f285bb05ec3828aca8597163c5e042c189a612d215fc50d11350af66ea89708577176c2ee88f8851b176c2ee891e85071344149847c84f306f4477426f8bb6177448c4265908216f4309426189ae017c34d8dee846b0e2c4834233870226c210ec4cd090d016602c821284332b9405c40898112021413c421787160e244bf420d819e03442d1420b9c5e0d7a102c5c50be5003610a800c83ff0c8c17281ec820f3bcc083818083ef356c29e8d2483bb18ac6e340ed869203b20e2c187020618920e1cbbf078234320d0c2c103ee0d720cfc4750d3d064e0e58a7a815f0b0c057418b8232256a0bfc61507520daa06ac1a301a905ee2518ac682ef0a346bf416d8c6e19fa0b0c0f708d10576316851c82ab1b1c24a41538bb6263a0a2c649191904a62c489b0824f17cc3e586270005048e0de86c8823f0cc418b406b837a01aa00bc30d002d041603086870c021472074ca9f158502ce36b8690814b0cc403dc1b306ed011e26e804680ab01545d440798b6e13dc073404f88ca2012026c3e50025007e2ed85b4802f005c03c801f009e22cc205845f05ba36cc15f80bf03fe0134074404f80f2007c22f807a803f01e46d18315014a0b746d981ff0c76007c02780170252182c205841102a602fc069804d09e233040598cb9052e03a2059c1d70bea3312052c0791b46007c0598233147a043c4268017067e0c5424080a5197102ce03c8da3016502961b6836b0c2a) (ReplayFast.packedGroup 6 0x1b540ea843b0882162c1738427043e14642d28c31000a33a40c783bb02e22f745dd8c0305122fea0c7c5710b6e09141068e57009e165c36a81d50bd21c8410f84410b1608b42f185c7157e10ec2758005002e053c10788590a1e0e440c785430c2a047c26b8708831f049414c416f988e2fb40b88d62800b00146b040e3959a18e421c833105aa159c29c8617069a0d3c4f98dc701c6063c0e64153861e002207ec0fd03ed024e10b899502a62644049814712ed054e10b8995012625dc0a9898f0aae005c47482d5132614242d6858302de225c4bf854b00820d120a9c0170abe23a43b282d5042e265444b89930b06054c5e088b11bfa1374087834b065608044c54093802e23a42af811d01261d944098991067a174c4c9860f107a0e8c39c8943098e2f82049c217132a005c2af811d112e264c2c1815303de0cac0498bc90031024e44b801711d212f45b589910b96171c286861112fe17fc4c5847f108604941a5809283df085c4ca89930b06005c2af8dfc82a723a416a855f1286010441c411d82a6264425e8017048a23a416a80190932095c0f781b70f5a210c4a1832b02b611fc08e82ff0baa0b943e786f303da0b8c0454153842e26544c7855102a613ba10bc235002e157c10b89910596264a11ac23509ae006211ac235042e13f211ac04f131e225c00b88e903f2085c4c88b570ce61174295845f12ed085e11a82450bbe2dac24c80171326116447482d512ee013c4c7897f042e111c4c585eb07e607e456d8896846b005c11a8259131e120c0fa824f002a094c4744259849e225c00a88e903f2094e1a580e0849f00641228499046f03ec007423591d2250c11a88970abe1c9c00785870082291a11aca3903ea07e4241898e840f089c12e41ef8abe262c03982c083d327fc2c18a0081af0ccc46b40438086035a0e8c0431c7507360218a8a832b010c0ca41bb808616420d0c0430cd105e60218e4082db010c7054165858e0e2411a409d94020e2c16a84ab013903d63b7801481ab06ec2a086750c661b1c2668404816b106c39540838e0202d404140d38b82104a05ac0b50586034c3cb827481a71b541038da8816b17942e585c501061a74161819b150e368c25c85f304e605e41358231054207ba041ca5d05860b7a037c0a105aa0dea024c43f01a9010e03780490085020615580e880fb046400c406f816a010c041807d010217b42f584c301a629d40378a7e81a7130c2fe85eb0bda028c07a831f04a6000c0698ece81eb130c57c8081154502d6041807d0102010c2618ec306de29d2021c017008501be59682f28093059426140438ada17ca015c01711a90026021800917720cec19c86e301ea0744015845109621b52004c04317720cec38381cd08a600240d04043859a0d242d28a5d0bd200b424c859903d201bc024800b150e166c12782d5198632c465e8ca9185e09fc032825f0cce3a6c2d982590a6e0eac11b816d016a08840218c9c84b30964032827f05aa2b6445188cf0ab205b41df83a707e6010c05a438381e22012127ccb1197a32a461787fd04b20ea443d404994ba01220f4c1e9049d0b862f682e086f70bac0504139827233a2004c12500121d2c642416d827e05b4182437792022b444e1437581f219f42814371817e3be212bc25703c104e65d4813919310d962a885530429054e2ec815286a304643994341802e23920bdc6d70dba05ea190c5dd16ed0c5e1c185f28553177422a8a3908120aa40fa853b076e09da12ec51304b90abe2c1806c81af183c39c86910e5a18041988351069e0abc06b411b899a046a179c5eb06f50a2e24289c10e5a0b3c00b86ae81af0b545668639082e371c21c818f1515028605080cb126200b412840cb81720944065892b01420b0c25d82090f2d032e14580cb01ae242a145c5190b4a028418b85b11259035e00c825105e6248424f84230032094435d80d714ce20aa065c0190a120284065851a814302e41438931051624ac47685d90141035e35d86d101ad093619885d904990a2e145892d0eca0942145c28b04a20d0419083170aea1f2c23e4341851623b431c873b0c06180419883030b820c1c29b849686430b9c128428b850e24c42c488ed08e22b8a143c2510aea23b400c8475093e1f2c23e841481b303641fe42338b1208ca02ec0f100b909762ef85470a5108ce198823284a302e412e892d04a2079444185b1020a23b212ec0b91106094414381e484a3006400a80bb1055093603f8dfc8403291408e815b0e2a1dd417f40c18a0203020f2c01711ba0786568801883130c841768515157d05362ef85e5048a15c41e784d507b20dc42b24147875215541a0412d86962082093c583068d03ee2bf834681df12bc36a407f8b0602e202ec1e3100a14b202bc52d0a4a145410040059abe35245f58d571a4210bc002404f8ae21f2c22f80ef0ae2015c12e814708be11640f2812715060174096839b06ca03ec03f804f029a14642d28017088a0f040c483c7171106261d2843503c1049e22f814708b204b402783ed08be051c2b8805700ba043c22c839b009e049c14c868d002e17845228374825b370c097411382260ea40b540ef88b2106203fc57108b2117c1518459024e117c02787e701de01fc0a38dc3025e04b2077c14708be116400b844480ff117c3f38459028e)) (q (ReplayFast.packedGroup 6 0x25c0218001012227ea021c0430122280415582ef13fd025e02181f9012e036406d80e502e6003c257809c81cb010c500806f13f9036e06c804303f212f4007817302ce280206cc04303f202ec06c84bd048a003c24c81730636256c22789fe81b3010c0fc80d901b612bc00781730a5627f206dc09d0085036637286ef0b0e10dc29c8ed705d60bc41698119031627f45f089fe813b03645ab4097808607e45bf832c8087039407e810d008601e62578078808702ec1748349023e010c2bd8d87004e0ac410285cd07ea0b8419f80db07d236fc0a58b391032089c04b4043823e0d240218adb02ea0b82021c00f0086027208fca1d023e15d41578a1e823f0cc452282a912c1043617380fd812222b2072c32103c1036e05d8965056202e206cc3310cda19bc2c386910c7216141a740d78716003a061c4af0af2082439040bb81761774061836d10b9030e56880bb802e20a405d891481570c3c0cc8cc081030cac2d7405d8b1e017203dca330b0628d202ec589146d003e00b805d001e16c41bb405d80ba01ec0408a45127d020603d80ab01220202055c05d148a254203dc0c301ae0cbc055828b00f6085406c808105ae0a4206cc081055e271203dc32f0102017403d81f901b20b1444f80918232024206cc0810bba017432e85b681af020416b83110c2a0a444bb40c3801e0dda03cc2d500f102ae2ef85e500ba188c1e28a78811b06cc5338a8514d9020602e8a4501ae235c16c86290f9623ea03dc65916c61a8a016c60f08121ce4071400f801e008c15d852f0102003c016881701562c3a007c08d0e72003c03d408d81b201ee10a80c3011a005c57688e500f6208a06cc0010b2a0a2a061c5dd0c1e1774297870b0e72003c10a80ab15860cac30a80c304760afc571897a8187020429780ab042a017416485d310260a2c1b2878316c216aa007c081001e15fc2fc88b30c290236040852f0186023429780810186085402e80d90516373440940d98bb20362061c02d058a003c27e84410b2e0ad45388468811b005c05c805d042a010c18b897a8103030c0008215011a0204061808d0002085400b804310f5030e14580c3011a03362ec83548187023400b85d910f616543858739018608541b281288187005c1a4805d15da2dbc2fc408d811a008c06188f9019a0a2c011805d08ea297c16c8a4511ad03360468023018623e436a849900ba37cc2e388010a49030e04685dd004601740a980c3051637cc2e3839c818708542ee836509dd023644a808d0516176400b826311c902361a08001042a162402e85dd1bfa1cb430783fd059e1ce426389f30c2a07d429385d317c225ea037c5510465017600b808d01860854000828b0bb2017403780b912022bb441d408d802e030c10a824500020a2c0468499063601bc2ec805d11ca208c576823e8187005c02e80b900ba01bc47285f101860a2c55b869710f5030e02e806f15da160c335408d80ba01bc2f8808d15b615e410a828b002e0934472408d811a0a2c2ec806f00ba005c47288d710f60cbc00b805d074202e2046c5f1149a0854037805d002e239446b887b017208f4155868280bb01bc02e8ad1012501762f8808d0516293402e408d80de02342ee85c306aa2252046c5f115b608542bd806f011a26e41578974811b17c456d806f011a0174066408d80de01741a8809280f30cc4112406f80de08542d8830f077a075c0cc8cc480df008c0a9406b95c6038a02ec215008717742da8042807707140c1401b904a04544834001802e0004027837d00ba00040d381a3018615c442c804f08ae0904274881d003600c401d84bf024a0434072808c80bb00040d480d1029a017406e85d702850176027857108d205843284057891a33aa02ac0fd06a500160cd8168800315c4000800504521c8429683e10ae20004002822902721c8201cc6b70d7900162f285c7157e17a41f081390bd100062b8800500020f9c02e4001800a00042b883db0b6e11041eb83cf0311000600280010272115c1f0830a800300142b88859048e01e41878499002e16dc220857f05ce013c28c85a502e214b4292877103ea17442828515039a0eec22b8723000229141da814f0b16015c02a803900d605bc08c828280d704ac08f40558082063a01cc017009e00e402a825100de07940cf866c80ab176c00b80e108fa129a01cc0730e61000600b8005039a15c41238079024a0b9c0b8852d08ae1c8c1dd85b7061e06340f58441009e14642d2858b041a168c72b827d0072000410b8019037a015406d8c2a800315c4123807902e214b42db8005061e06340e683bb05ce115c39184410b16083472b85a304fa005c0928039009e07ac24c857f0a32169402a80db00020d1c0fe4039802e049402782e7061e001424c85190b4a063c0a280550f0e15842d9841f0cce187c15b803900d62e3c08c8250839b04e4002418f842e01ac00c418d841a3a920b8c00507c204e602784b0800b15c42db844105ce013c2d28721048a1b542f185e9045a171c55f842709d607ac2c5820d0b2e168c21d8e5703aa09f4002839f0a320eec13381390ac216cc33380db1856183414d40db8ac216cc333817101b62ebc5d887870565036e333818d0c1a036c5ed830917b100162b882450bc6171c55f84eb0bd21c8411685b7041a395c24d804f0b2e) (ReplayFast.packedGroup 6 0x6b400a85dd0daa126404e805f0031027600a82030022072c00a85dd0daa126413081e4802302743808011038e29ea04ec363058602740ab87b514ba004400b83b10d1a046c3ee8012813b0d7c77e836280230d7c1b18297023e03bc0ce8ec7002e047c008863114ba1b540c081ed0236084c1f38012802b005c00a809d023e03bc05080fb8292241a00ac01508ea176c00b811f01de028426b8210802b005400b80b9023e03bc05086d5093224640008127123d005600b80b9023e03bc05086d50932176409084d7024e247c07d8b33104e00540db88d881f7047c00b80ef01421b5424c80fb0f15048636a849909b104760b282f4813b1b5408e8121002e03bc050819d013a04a40db88e28253005c07780a10c6209bc5e780b8802300446c341218242047c09c8393025104e600b80ef014224640bd882c825337cc2e388c88243047c22b8017023e03bc0508121123e05ec4194121823e04841878a5d002e049407780a1025220bc2a88c8505ee04aa094c017024a03bc05081b5022a31d407c8c548243047c00b8827061e005c07780a114ba0b7448d411f8daa047600184b08237005c215407d80fa0282086c02f0426004a085c3b311e902de05b8cbc820f128c24f80188117022c0678dec81fb00dc55a40f1893e0af407f40d981ae02ac13240d381462edc01140b1813e008a04bc0371081021604f83228077042c011400b8e461b2a001c0ef0b620c3c00b8003001637cc2e3804f024a1a240e380d902060212005c00b01de0c3c00b80d30396025c1cb80b10be600ec2be40d381de16c4187801700060494027cc85009e32041768c83016e2e340788050809f02d43f38c82801703bc2d8830f002e000c0278707024a11642cc8c850732002c64080b51905000e18780090006005c2d8816b061e03bc17b81a501220e3a025c0d30fa5000e08786ed039606040258e2b1cb6000a025c10f0dda072c04b85f30852012c0c087b5061e1a32072c7df0e75036e5138933064226a206ac01711e1031604f8326801f0f4c00740bb87aa003a038c071001d02de1e3800e816b0efc00740af894a003a056c3a9001d02ae2ab800e814f12cc278402386d2008a051c3290045027e0ad8022813717ac011408986e602d2042c097032500161ad80048093021c0244009802e002202bc057194614cc186405780ae328a03dc159004501a6149802280bb017403d4063864a008a01dc573135e1be473c85b9052e116a01bc387001d004601b85f1058609dc777822f002208c42f583590d01004601b85f10586004400b82770bda0d8414e83b9005e18742cf4011806e17c416182771dde09ec04f822f04aa0d240e080b102fa06ac031828103b600ec00883611d3a3a9c0b68621048500ee2f5834906b2029c00181631d9e12847508343015500de2f8803b04560224116836306ba071c0578441006d00ee058803b00060b0c2f581750bd617b40518a71165a0a54034403b8bd617b412a834906b200ec1ab821f020e004404d80a304d207040568eb11d4e3a7404281e7016e16940ba81790862076205bc0ad06921b9c055c42d02d9025e187869481031274007407383be0742029ca9b0045010e10e86748047008c039804300a6025c000800f132e12b44cf8127133901ce0398023008602044cd8097001e1f9c1ba846c80e7025c00780230086014c0008073133d0206021802300a600044cf8097001e0914039c017093223ac0498073133a0b5408c85410c661b1c385813d092a0f1c58f40538046010c4cc8053133e010c011801711d60b5404b800f0176129404985410cf60c6c05b894480a7008c02189990046010c0498097001e010c0118557071611cc4ce4023815602ec18786950102103c0e38193039607ec04b846b0416055c37c868b02a2008c1cb800f0d1a00e458e80530fba32ec32382f9070e164c0e1825b1159020604b8023017602ac0e580c51212276c16a85410cf6020418140c58176072c0fd86d50176126404b8023001e03140138b27124627ec16a84750232035206cc1430b8a37ca055c6d5012e12c204ecdf30b8a195204bc097013a1b5425786d5093202ac1a380cb8032005c56880a0818711d42ed811b0d5102ae00080ab1436160c50c40ab8daa126426b80ab0c061b7c27a40ab89ae000405580c30b12377450040c39bba27f2055c57f00022c0c1d2849103d1027604b8043012602744cb812b0002010c4cf8583133902760218097012600044cf84bd095e266c2c48375093e075c6754097813a12bc36a84bd012e0dd422f80431336267c2c4855103ae33ba04ec017012e02ec04e86d5093202ac050847d122a06dc23a88db0926009c36383c3121102ae04e809705aa1b5424c85d90156138c27084e50d52046423a85410d7218cc33d83ef027604f418183050a16141c06f8335037502ae27480aa813b010c4cb88eb09ae2a3408e40978086266436a84af142a27ec00b84ed1245010e00b8043013a003c04b8923000224a4252891508ea030c3b2888101720aac156812112122c9c46d40c3808602740078097124600044948147124902760218097124624542ed8331000224a405480cb0fc6030c4404097802e010c04b824d1251025e24580430bb20d2400b82870e5a376c22f800f15aa2452021c321008502462aa800e8087))) (q (q (ReplayFast.packedGroup 6 0x3600b8c07017200dc24f896b0d72161c33c86c50bf20c1c3e2857f001a2b9201bc64b00b9009e198811a8017169c0204009801600246038017123e046c49b803711c6023424f847510661a640138912806f301c00580171116046c08280b88017005c0058009180e09bc01b864b012621fc155804d037e0282026c87f012601bc00f403782022214155803701d2007a01bc10104de02840b18728803f12f400f811e8017002400b826f180e002c049856f10fd002e004801704de301c00581010ade2212005c08101b1002600b80090c96024a004c00b180e00241d980a1097a007e01b82ab10fe007c4434037866203a41a680b31235002e6038009001602e401b869710fd00de26789de8017301c0498161014a0024078803b008a047c0058577028e02e401b8a7714c603240a1809d06560c4c04f82a4808b14bc0188091015a33bc4048cde8013005c0048c0700060282004cc07008a013428c8009002e247c19880f1011a127c025883309a22c9c04f80b108d617540a7404d802e046a022c519180e0114004c4af16d6172400b8009007300e408d4045980e005c146891f0236238c0408475065e04fc0788415011a0b640ae803b09a220cc2828c5700d21a22019c017087a00ca020c1bd008a1b82018c0310b1e06ba01cc00301420cc4046849f08ea20cc20a84d109ba0dd4058813f199500c602680390a7a00c428382d50bba013c2fa80410e2e1b1c24b404f85aa20fc2d4404d819a00c201cc2d50bba0774018850705aa177401c83010cf61c5c020c475012500e601c858f0b1205340778adb014500e62e180318b1e0ebc0a483af0b12163c00080ee805f1cec3008712800f022c00340298106001a012c227000d00762f08006803308b40034013848a14041228013093206b4065801704de017a009c0010a26004c25e861102bd004e00080c10489002e15180dd0ac9001e2f480170016000452e8013095e006406d85e90026001c09780f9026219f42578a5d002e006400e84dd00d205ac0768c74803b00642f48013000e04bc72b80d1017a03e472c867d095e297424c8d4d1a06056c076802900490066003812f005e297472b80cf0436034401880950b460eb2009c00b14ba000400380170b36395c097810d019e0b14073400b800e04bc0848031005e395c06880cf01f2396409887b5001617942ef821b0b42025419183ad02b6092a005c0070bd20f9c2cd400788de006401c85e50b92232400b800b0026000400e85e903ea126402680f5000e043c3448b1d020603845aa80d30142000c07d80b900820ae2003c0170032000400580130412007401c88c914ba075c02680f5027e0bec0bb80070d1a05a40cb80f301cd001e03b822b04420ec41538157000d01362f48017024a04841f3868c807300640098523009d007652e801900260824000800b003a0dc401c401d8706004e00c8a5d003a013442c852d00260144047404d803a006400580010aee119a00ec01914ba000400585e9002e0c6402685790bca171c294839507ca08e4009805b04e203cc21581670039013600c8a5d0bd22164026852c807300e40734051843602fc02840198016297400b8059012602240db84ed09ae05ec054802b1982050c195831500310226050814b0272141c0614059802e002c02c801704de2dda02cc1e10141013e10285e4807303dc094400b94ba17a425787e70bd2005c0058039095e044c65e4039802e17a40058125095e013a00ac331025a0454049400b8bd20564005850109f612bc52e82ed002e1a3401c8cc30112040c03480b705f9002e52e85e9095e05640b2801702da17942e3801500161a3421580590025002e464800b0a51005656d8ab7197617a425781d7002a33120b6c5010bd105662f484af150e005c2808186821717b456b407182b201c202bc13f04ce056c02b8aa68007000c085412d800604b206dc00301b5035600180d482d3000c369416780060612015c0030055030600180c082bf000c0af40ed800603b204cc00301310596001817e82c7000c13c41618006157a079c00301e5016e001805a818f000c063415b80060daa0acc00307fd055e00186088083000c0204153800607c20a7c0030d65053600183ea8297000c4d14149800626aa049c0030125051e00188e68287000c410413f80060cfa09cc003134104a600182d0824f000c0e741218006074a08fc00311e1046e00188f48203000c47740ef800626ca052c00310f1028e001889c813b000c46a408b845a081a041c22304520972038c0030cb5019e0018331063901760018331012500ee3da867d00750086001833f018e09b2008c011104d0066171809f010607fa00ac05d01ae0402008c0030126004401080188023000c00b809300ce12f422f8011002a029448d40678006024c19881b3015e012c53684e109c61a4c34785ef0c021f7c2c3813f06060c1c0568acd00e20b6c14781ba802b000c33880928023000c0498671123d00261c08001002e247a001c30f002a1b5424c83cb0006006400485b1002200542ee806713ea218a033c003003200542ee86d509322cda004c0090006004400a86d50932019c00c844b10cd019e03380150006095a033c011002a046400183491592019a041c08b062a027c19185d501450046041809d0d56004204ec0110396) (ReplayFast.packedGroup 5 0x2c18d8381000a2432005c003027e019c0008009023a0e640a88cc68013004c003c00707660282003c00301260054040800f0016028400480a5000e040405c806100560c6c0a18125022a03c401d84590732316200ac00b0142004e22f8002801f002c05080070202024c1c68147001b1164001400b800e0404049800b01ae0e340a384570005002e2ae80928013000c0498009014212a411b40098126000c22f845902a6051c07e86b90cf222cc1c2809c800f0004001400588ea020404b4003802e000c00481190126001400387130012000c08c8093005e2b340188a110026038c36685fb08720b543eb81a5021e19ec300866f0d0a1a4c175834f069a06c409a81b9050a068419b80ff00a6257a003c0050006002408c80930222045c2ee8007001604cc0d8813503720b540178acd0e2617ec298806b0b1a10e430086a70d260d342d3800f01760194247836700e60fe2005c0090006046404980051811001e0028003001204640498007024601f2003c0030012046403c8092800b000c004811900b9000e00280070142017400180a100fe04aa003c00500120054033815100ba0cac08780270662001c5b5804501aa004c0238052800f177c2e580d5064602140188141039100160048007001a06b40058005003a00642bf84de8033043c00c401d893e024a00ccb6b0b92118425780f9002613fc00c80f90026018c0118379032e049c058813f00ae009409b4019893e137448d803119d90016003800b095e2dac2e4801f001a004c00c80c7000a190400e401f8072247a00ec4af01f233a425780f9196a169c6754019800e002c257800d01f2332a005c00d01f2004c050810700e2026400180370032002c667401981f23342006c00d01420ecc01b400d800e002408784bd095e006400683750531006600882f70dd60dfa006c00700ea009400c8b6b0b8e172c23084af097a00240878503030211340f184c5034601241ee8087014e03ac010807b006a07cc124829f00aa007c49d40078012043c057804d000e0694020804b0bbe137404d803b00a600ca003c00d015e0134004810f00961bac26e801d013600ec022803300a600440b58115025a001c43080d70156335c0858398800f043c0038765005205141558190806704fc0198c91199e332409980b5173a078c663404d8026010410c8013035a013429f80d4809b03e40224041927600c405680e50bf10036050800d037a00de0548092801b0e7c0508003014213e436d85870d6202e2004c017180e002405c8037001a247c00885830d621ce439d86fd0c020e1418188d90b7e0b4c2a585690ad6241c1f8823b0189)) (q (ReplayFast.packedGroup 2 0xb5423a85410c6619ec363813d02760c0c1828493092a037c1d581951d26167401e803f00860bc2001c003003900160578001000a001e0018092800b000416a8475015a15040aa4003806201b2000c0070006000400480af00160044006811d001e001400d400f8e4a0042005c00308b2002405780030002) (ReplayFast.packedGroup 0 0x5c00280010bba000c016400581262b4400040038002001400180070232))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27954 : (runProg 6 (evenMask 217) (s27954,get4 s27954 0) p27954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h43 h46 h54 h61 h63 h64 h76 h84 h91 h94 h104 h106 h107 h110 h116 h117 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s27954 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4683,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z894 84),(R Z5765 u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1902,Z6868,Z1902,Z1902⟩,Z3319⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5200,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z6092,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,(R Z7129 u28 28),Z2151,Z2151⟩,Z3579⟩,⟨⟨(R u65 Z415 65),Z5358,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z6408,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R u104 Z2498 104),(R Z7444 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3806⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5600,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R Z6721 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2826,Z4296⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4939,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z999 84),(R Z5828 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1957,Z6895,Z1957,Z1957⟩,Z3372⟩,⟨⟨Z291,Z5250,Z291,Z291⟩,⟨(R u71 Z1172 71),(R Z6184 u11 11),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2247 43),(R Z7218 u11 11),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3645⟩,⟨⟨(R Z487 u76 76),Z5390,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1495 u94 94),Z6484,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2585 u54 54),Z7601,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3861⟩,⟨⟨(R u71 Z745 71),Z5632,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1763 u106 106),(R Z6757 u11 11),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z2876 u127 127),(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4979,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,Z5930,Z1044,Z1044⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6994 u28 28),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3469⟩,⟨⟨(R u71 Z322 71),Z5289,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1217,(R Z6256 u28 28),Z1217,Z1217⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7254 u11 11) u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3713⟩,⟨⟨Z599,Z5510,Z599,Z599⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z6564 u28 28) u116 116),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R Z2635 u59 59),Z7653,(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3886⟩,⟨⟨Z782,(R Z5666 u106 106),Z782,Z782⟩,⟨Z1822,Z6799,Z1822,Z1822⟩,(R u57 Z2947 57),Z4531⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5015 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6016,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 Z2074 104),(R Z7050 u11 11),(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3534⟩,⟨⟨(R u7 Z340 7),(R Z5336 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),Z6320,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 (R u43 Z2418 43) 63),(R Z7277 u11 11),(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,Z3762⟩,⟨⟨Z646,Z5560,Z646,Z646⟩,⟨(R (R Z1656 u94 94) u128 128),Z6644,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2692 u20 20) u60 60),(R Z7792 u116 116),(R (R Z2692 u20 20) u60 60),(R (R Z2692 u20 20) u60 60)⟩,Z4224⟩,⟨⟨(R u1 Z823 1),(R (R Z5713 u106 106) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1855 104),(R Z6840 u28 28),(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u124 Z3107 124),Z4632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4699,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z903 84),(R Z5771 u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1921 u117 117),(R Z6881 u116 116),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3323⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5204 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),Z6108,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2161 u46 46),(R Z7179 u11 11),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3594⟩,⟨⟨(R u65 Z427 65),Z5365,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1431 84),Z6428,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2512 57),Z7513,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3826⟩,⟨⟨Z705,(R Z5604 u117 117),Z705,Z705⟩,⟨Z1724,(R Z6731 u11 11),Z1724,Z1724⟩,(R u63 Z2830 63),Z4304⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4944,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1007 84),(R Z5839 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 Z1966 104),Z6900,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3382⟩,⟨⟨Z296,Z5263,Z296,Z296⟩,⟨Z1182,(R Z6200 u11 11),Z1182,Z1182⟩,⟨(R u12 Z2255 12),(R (R Z7228 u11 11) u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3663⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z5394,(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨Z1499,Z6500,Z1499,Z1499⟩,⟨(R (R Z2610 u116 116) u122 122),Z7612,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3874⟩,⟨⟨(R u71 Z751 71),Z5638,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u43 Z1773 43),(R (R Z6762 u11 11) u116 116),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z4432 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4985,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1050,(R Z5964 u11 11),Z1050,Z1050⟩,⟨(R u71 Z2021 71),(R Z7037 u11 11),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3491⟩,⟨⟨(R u71 Z327 71),Z5298,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1224,Z6272,Z1224,Z1224⟩,⟨(R Z2344 u110 110),(R Z7258 u11 11),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3719⟩,⟨⟨Z620,Z5515,Z620,Z620⟩,⟨Z1606,Z6580,Z1606,Z1606⟩,⟨(R Z2662 u116 116),Z7701,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4074⟩,⟨⟨Z799,Z5680,Z799,Z799⟩,⟨Z1832,Z6810,Z1832,Z1832⟩,(R u121 Z2956 121),(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5036,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,Z6032,Z1108,Z1108⟩,⟨(R u104 Z2078 104),Z7055,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3548⟩,⟨⟨(R u71 Z363 71),(R Z5342 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1288,(R Z6344 u116 116),Z1288,Z1288⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z7288 u11 11) u116 116),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3778⟩,⟨⟨Z652,(R Z5568 u117 117),Z652,Z652⟩,⟨(R u1 Z1666 1),Z6661,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7813 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4260⟩,⟨⟨(R u65 Z840 65),(R Z5728 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R (R Z6846 u28 28) u116 116),Z1871,Z1871⟩,(R (R u124 (R (R Z3123 u116 116) u122 122) 124) u128 128),Z4640⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4925,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z910,(R Z5780 u106 106),Z910,Z910⟩,⟨Z1931,Z6887,Z1931,Z1931⟩,Z3333⟩,⟨⟨Z265,Z5227,Z265,Z265⟩,⟨(R u7 Z1149 7),Z6128,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u43 Z2210 43) u59 59),(R Z7193 u11 11),(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,Z3615⟩,⟨⟨(R u12 Z443 12),(R Z5369 u117 117),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1447,Z6452,Z1447,Z1447⟩,⟨(R u57 Z2525 57),Z7571,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3830⟩,⟨⟨(R u7 Z719 7),(R Z5612 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R Z6748 u11 11),Z1744,Z1744⟩,Z2837,(R Z4384 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4948 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5847 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1992 7),(R Z6913 u11 11),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3390⟩,⟨⟨(R u7 Z305 7),(R Z5271 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1203 u20 20),(R Z6224 u11 11),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z7238 u11 11) u28 28),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3670⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5400,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z6520,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2617,Z7629,Z2617,Z2617⟩,Z3878⟩,⟨⟨(R u12 Z764 12),Z5644,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R Z1813 u107 107),Z6782,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u104 Z2907 104),Z4452⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4994,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1074 u117 117),Z5980,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 Z2062 104),(R Z7041 u11 11),(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z3505⟩,⟨⟨(R u71 Z331 71),Z5304,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1232,Z6292,Z1232,Z1232⟩,⟨Z2401,(R Z7264 u11 11),Z2401,Z2401⟩,Z3735⟩,⟨⟨Z626,(R Z5522 u106 106),Z626,Z626⟩,⟨(R (R Z1630 u30 30) u64 64),Z6604,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2667,(R (R Z7752 u28 28) u116 116),Z2667,Z2667⟩,Z4104⟩,⟨⟨(R Z806 u76 76),(R Z5689 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1840 u40 40),Z6817,(R Z1840 u40 40),(R Z1840 u40 40)⟩,(R u121 Z2961 121),(R Z4570 u106 106)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5043 u117 117),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1118,Z6048,Z1118,Z1118⟩,⟨(R u104 Z2082 104),Z7069,(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z3566⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5347,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6360,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7295,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3786⟩,⟨⟨Z663,Z5578,Z663,Z663⟩,⟨(R u65 Z1689 65),Z6689,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2809 126),Z7829,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4271⟩,⟨⟨(R u65 Z856 65),Z5735,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,Z6856,Z1879,Z1879⟩,(R u126 Z3197 126),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4931,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z950 84),(R Z5819 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6891 u28 28),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z3341⟩,⟨⟨Z270,Z5239,Z270,Z270⟩,⟨(R u71 Z1165 71),Z6168,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,(R (R Z7200 u11 11) u116 116),Z2242,Z2242⟩,Z3619⟩,⟨⟨(R u12 Z456 12),(R Z5376 u106 106),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6464,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2560,(R Z7590 u28 28),Z2560,Z2560⟩,Z3837⟩,⟨⟨(R u71 Z736 71),Z5626,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1759 u106 106),(R Z6753 u11 11),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2858,Z4404⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4968,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5863 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1997 7),Z6950,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3439⟩,⟨⟨(R u71 Z318 71),Z5285,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1209 84),Z6240,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2313,(R (R Z7248 u11 11) u28 28),Z2313,Z2313⟩,Z3707⟩,⟨⟨(R u12 Z564 12),(R Z5408 u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1581,(R Z6536 u28 28),Z1581,Z1581⟩,⟨Z2626,(R Z7643 u28 28),Z2626,Z2626⟩,Z3882⟩,⟨⟨(R u12 Z775 12),(R Z5659 u117 117),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1817 u107 107),Z6787,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2935 57),(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5006,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,Z5996,Z1079,Z1079⟩,⟨(R u104 Z2070 104),(R Z7045 u11 11),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3521⟩,⟨⟨(R u7 Z335 7),(R Z5330 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6308,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u63 Z2409 63),(R Z7272 u11 11),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3756⟩,⟨⟨Z632,(R Z5538 u117 117),Z632,Z632⟩,⟨Z1638,(R Z6624 u116 116),Z1638,Z1638⟩,⟨(R (R Z2688 u20 20) u60 60),Z7779,(R (R Z2688 u20 20) u60 60),(R (R Z2688 u20 20) u60 60)⟩,Z4200⟩,⟨⟨Z811,(R Z5702 u117 117),Z811,Z811⟩,⟨Z1846,Z6832,Z1846,Z1846⟩,(R u62 (R u57 Z2970 57) 62),Z4624⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5195,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1126 u94 94),Z6068,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7075,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3572⟩,⟨⟨Z387,(R Z5353 u106 106),Z387,Z387⟩,⟨(R (R Z1337 u94 94) u122 122),Z6380,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7334,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3800⟩,⟨⟨Z680,Z5590,Z680,Z680⟩,⟨(R u65 Z1698 65),(R Z6712 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2816 126),(R Z7842 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4284⟩,⟨⟨Z882,(R Z5761 u106 106),Z882,Z882⟩,⟨Z1894,Z6863,Z1894,Z1894⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z4660 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4684,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,(R Z5768 u106 106),Z899,Z899⟩,⟨Z1908,Z6870,Z1908,Z1908⟩,Z3320⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5201,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z6096 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2157 u46 46),(R Z7130 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3589⟩,⟨⟨(R u65 Z418 65),(R Z5359 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z6416,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7450 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3808⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5601,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1706,Z6722,Z1706,Z1706⟩,(R u63 Z2827 63),(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4940,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1001 84),Z5829,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1960,Z6897,Z1960,Z1960⟩,Z3373⟩,⟨⟨Z293,Z5253,Z293,Z293⟩,⟨(R u71 Z1174 71),(R Z6188 u11 11),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7220 u11 11),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3649⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z5391,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1496 u94 94),(R Z6488 u116 116),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2605,Z7602,Z2605,Z2605⟩,Z3866⟩,⟨⟨(R u71 Z746 71),Z5633,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1764 u106 106),(R Z6758 u11 11),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R (R Z2877 u117 117) u127 127),Z4412⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4981 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,Z5942,Z1046,Z1046⟩,⟨(R u71 Z2016 71),(R Z6998 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3472⟩,⟨⟨(R u71 Z324 71),Z5292,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1219 84),Z6260,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2321 u61 61),(R (R (R Z7255 u11 11) u28 28) u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3715⟩,⟨⟨Z606,(R Z5511 u106 106),Z606,Z606⟩,⟨(R Z1603 u127 127),(R Z6568 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2658,Z7654,Z2658,Z2658⟩,Z4056⟩,⟨⟨Z787,(R Z5667 u106 106),Z787,Z787⟩,⟨Z1826,Z6806,Z1826,Z1826⟩,(R (R (R u57 Z2948 57) u59 59) u61 61),Z4532⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5016 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6020,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z2075 104),(R (R Z7051 u11 11) u116 116),(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z3545⟩,⟨⟨(R u7 Z342 7),Z5337,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),Z6324,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u63 (R u43 Z2420 43) 63),(R Z7279 u11 11),(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,Z3763⟩,⟨⟨Z649,Z5561,Z649,Z649⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6648 u116 116),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2731,(R Z7794 u116 116),Z2731,Z2731⟩,Z4236⟩,⟨⟨(R u1 Z825 1),(R Z5714 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z1857 104),(R Z6841 u28 28),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R (R u124 (R (R Z3118 u116 116) u122 122) 124) u128 128),(R Z4634 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4700,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z904 84),(R (R Z5775 u106 106) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1922 u117 117),(R Z6884 u11 11),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3324⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5205,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),Z6112,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2162 u46 46),(R Z7185 u11 11),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3596⟩,⟨⟨(R u65 Z428 65),Z5366,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u124 Z1433 124),Z6440,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u57 Z2516 57),(R Z7523 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3827⟩,⟨⟨(R u7 Z707 7),(R Z5609 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,Z6737,Z1726,Z1726⟩,(R u63 Z2833 63),Z4369⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4945,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1008 84),Z5840,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1975 u110 110),(R Z6902 u11 11),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3384⟩,⟨⟨Z297,(R Z5264 u117 117),Z297,Z297⟩,⟨Z1197,(R Z6204 u11 11),Z1197,Z1197⟩,⟨(R u12 Z2257 12),(R Z7232 u11 11),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3665⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5397,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1553,Z6504,Z1553,Z1553⟩,⟨(R Z2611 u122 122),Z7615,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3875⟩,⟨⟨Z754,(R Z5639 u117 117),Z754,Z754⟩,⟨(R u43 Z1782 43),(R Z6763 u11 11),(R u43 Z1782 43),(R u43 Z1782 43)⟩,(R (R Z2900 u54 54) u64 64),Z4437⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4986,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1051,Z5968,Z1051,Z1051⟩,⟨(R u71 Z2022 71),(R Z7038 u11 11),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3498⟩,⟨⟨(R u71 Z328 71),(R Z5299 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1225 84),Z6280,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2345 u110 110),(R Z7261 u11 11),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3722⟩,⟨⟨Z621,Z5516,Z621,Z621⟩,⟨Z1614,Z6592,Z1614,Z1614⟩,⟨(R Z2663 u116 116),(R Z7734 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4084 u106 106)⟩,⟨⟨Z800,Z5682,Z800,Z800⟩,⟨Z1833,Z6811,Z1833,Z1833⟩,(R u121 Z2957 121),Z4543⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5037,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,(R Z6036 u11 11),Z1112,Z1112⟩,⟨(R u104 Z2079 104),Z7056,(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3550⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5344,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6348,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7289 u11 11),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3780⟩,⟨⟨Z653,(R Z5573 u117 117),Z653,Z653⟩,⟨(R u1 Z1672 1),Z6664,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7821 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4262⟩,⟨⟨(R u65 Z843 65),Z5729,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1873,Z6852,Z1873,Z1873⟩,(R u126 (R u121 Z3156 121) 126),Z4649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4926,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z915,(R (R Z5783 u106 106) u117 117),Z915,Z915⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6888,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3335⟩,⟨⟨Z267,(R Z5231 u117 117),Z267,Z267⟩,⟨(R u71 Z1158 71),Z6136,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u43 (R Z2212 u11 11) 43) u59 59),(R Z7195 u11 11),(R (R u43 (R Z2212 u11 11) 43) u59 59),(R (R u43 (R Z2212 u11 11) 43) u59 59)⟩,Z3616⟩,⟨⟨(R u12 Z452 12),Z5370,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1459,(R Z6456 u28 28),Z1459,Z1459⟩,⟨(R u121 Z2535 121),Z7575,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3832⟩,⟨⟨(R u7 Z720 7),(R (R Z5613 u106 106) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1750,(R Z6749 u11 11),Z1750,Z1750⟩,(R u63 Z2839 63),Z4390⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4949,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5853 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1993 7),Z6920,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3433⟩,⟨⟨(R u7 Z313 7),(R Z5272 u106 106),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R Z1205 u20 20),(R (R Z6228 u11 11) u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2295,(R Z7241 u11 11),Z2295,Z2295⟩,Z3671⟩,⟨⟨(R u12 Z557 12),Z5403,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u63 (R u27 Z1566 27) 63),Z6524,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2619,(R Z7630 u116 116),Z2619,Z2619⟩,Z3879⟩,⟨⟨(R u12 Z770 12),(R Z5647 u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1814,Z6784,Z1814,Z1814⟩,(R u104 Z2914 104),(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4995,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u117 117),Z5984,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u104 Z2064 104),(R Z7042 u11 11),(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3506⟩,⟨⟨(R u71 Z332 71),(R Z5307 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,Z6296,Z1235,Z1235⟩,⟨(R u43 Z2402 43),(R Z7265 u11 11),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3737⟩,⟨⟨Z628,Z5525,Z628,Z628⟩,⟨(R (R Z1631 u28 28) u64 64),Z6608,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2669,(R Z7753 u28 28),Z2669,Z2669⟩,(R Z4108 u117 117)⟩,⟨⟨(R Z807 u76 76),Z5695,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1843 u40 40),(R Z6819 u28 28),(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R u121 Z2962 121),(R Z4571 u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5047 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1121,Z6052,Z1121,Z1121⟩,⟨Z2083,Z7070,Z2083,Z2083⟩,Z3568⟩,⟨⟨(R u71 Z368 71),(R Z5348 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1322,(R Z6364 u28 28),Z1322,Z1322⟩,⟨Z2454,Z7323,Z2454,Z2454⟩,Z3789⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5581 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z6700,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2812 126),(R Z7830 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4274 u106 106)⟩,⟨⟨Z859,Z5738,Z859,Z859⟩,⟨Z1885,Z6859,Z1885,Z1885⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4932,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u91 91),Z5820,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 Z1951 104),Z6892,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3351⟩,⟨⟨Z287,Z5241,Z287,Z287⟩,⟨(R u71 Z1167 71),(R Z6172 u11 11),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2243 43),(R Z7204 u11 11),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3620⟩,⟨⟨Z459,(R Z5377 u106 106),Z459,Z459⟩,⟨(R (R Z1470 u30 30) u61 61),Z6468,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2576,(R Z7593 u28 28),Z2576,Z2576⟩,Z3840⟩,⟨⟨(R u71 Z739 71),Z5627,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1760 u106 106),(R (R Z6754 u11 11) u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R (R Z2872 u117 117) u127 127),(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4971,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z5886 u11 11),Z1023,Z1023⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6973,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3443⟩,⟨⟨(R u71 Z319 71),Z5286,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1212,Z6244,Z1212,Z1212⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7249 u11 11) u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3708⟩,⟨⟨(R (R u12 (R Z569 u11 11) 12) u28 28),Z5409,(R (R u12 (R Z569 u11 11) 12) u28 28),(R (R u12 (R Z569 u11 11) 12) u28 28)⟩,⟨Z1582,(R Z6544 u28 28),Z1582,Z1582⟩,⟨Z2629,(R Z7644 u28 28),Z2629,Z2629⟩,Z3883⟩,⟨⟨(R u12 Z776 12),Z5660,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1818,Z6789,Z1818,Z1818⟩,(R u57 Z2936 57),Z4490⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5008 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z6000,Z1082,Z1082⟩,⟨(R u104 Z2071 104),(R Z7046 u11 11),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3522⟩,⟨⟨(R u7 Z336 7),Z5332,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z6312 u28 28),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u63 Z2411 63),(R Z7274 u11 11),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3758⟩,⟨⟨Z635,(R Z5543 u106 106),Z635,Z635⟩,⟨Z1640,Z6628,Z1640,Z1640⟩,⟨(R Z2689 u20 20),(R Z7780 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z4204⟩,⟨⟨(R u1 Z814 1),(R Z5709 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1849 104),Z6833,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u62 (R u57 Z2971 57) 62),Z4628⟩⟩,⟨⟨⟨Z194,Z5196,Z194,Z194⟩,⟨(R Z1128 u94 94),Z6072,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2126 121),Z7081,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3574⟩,⟨⟨(R u1 Z392 1),Z5355,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6392,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u104 Z2485 104),(R Z7359 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3801⟩,⟨⟨Z683,(R Z5594 u117 117),Z683,Z683⟩,⟨(R u65 Z1700 65),Z6713,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2818 126),(R Z7849 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4286⟩,⟨⟨(R Z885 u20 20),(R Z5762 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1895,Z6865,Z1895,Z1895⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4695 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z901 84),(R Z5769 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1919,Z6878,Z1919,Z1919⟩,Z3321⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5202,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),Z6100,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2159 u46 46),(R (R Z7135 u28 28) u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3591⟩,⟨⟨(R u65 Z422 65),Z5360,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z6420,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59)⟩,⟨Z2507,(R Z7472 u116 116),Z2507,Z2507⟩,Z3823⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5602,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1712,Z6724,Z1712,Z1712⟩,Z2828,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4941,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1002 84),(R Z5832 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z1962 104),Z6898,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3375⟩,⟨⟨Z294,(R Z5254 u117 117),Z294,Z294⟩,⟨(R u71 Z1175 71),(R Z6192 u11 11),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7226 u11 11),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3656⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z5392,(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R Z1497 u94 94),Z6492,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7603 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3868⟩,⟨⟨(R u71 Z748 71),(R Z5634 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R Z6760 u11 11),Z1765,Z1765⟩,Z2878,Z4422⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4983,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1047,Z5950,Z1047,Z1047⟩,⟨(R u71 Z2018 71),(R (R Z6999 u28 28) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3488⟩,⟨⟨(R u71 Z325 71),(R Z5294 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1221 84),Z6264,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2336,(R (R Z7256 u11 11) u28 28),Z2336,Z2336⟩,Z3716⟩,⟨⟨Z609,Z5513,Z609,Z609⟩,⟨(R (R Z1604 u91 91) u127 127),Z6572,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2660 u116 116),Z7672,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4060⟩,⟨⟨Z788,(R (R Z5668 u106 106) u117 117),Z788,Z788⟩,⟨Z1827,(R Z6808 u28 28),Z1827,Z1827⟩,(R u121 Z2954 121),Z4535⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5017 u106 106) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z6024 u116 116),Z1103,Z1103⟩,⟨(R u104 Z2076 104),(R Z7052 u11 11),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3546⟩,⟨⟨(R u71 Z361 71),Z5340,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),Z6328,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2429,(R Z7280 u11 11),Z2429,Z2429⟩,Z3775⟩,⟨⟨Z650,(R Z5562 u117 117),Z650,Z650⟩,⟨Z1659,Z6652,Z1659,Z1659⟩,⟨Z2735,Z7795,Z2735,Z2735⟩,(R Z4239 u117 117)⟩,⟨⟨(R u1 Z828 1),Z5725,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1859,(R Z6842 u28 28),Z1859,Z1859⟩,(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),(R Z4636 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4712 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z905 84),(R Z5776 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1923 u117 117),Z6885,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3326⟩,⟨⟨Z247,Z5222,Z247,Z247⟩,⟨(R u7 Z1146 7),Z6116,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2194 43),(R Z7191 u11 11),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3613⟩,⟨⟨Z436,Z5367,Z436,Z436⟩,⟨(R u124 (R u84 Z1435 84) 124),(R Z6444 u116 116),(R u124 (R u84 Z1435 84) 124),(R u124 (R u84 Z1435 84) 124)⟩,⟨(R u57 Z2518 57),(R Z7524 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3828⟩,⟨⟨(R u7 Z713 7),(R Z5610 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,(R Z6738 u28 28),Z1729,Z1729⟩,(R u63 Z2834 63),Z4371⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4946,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1010 84),(R Z5843 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1977,(R Z6906 u11 11),Z1977,Z1977⟩,Z3385⟩,⟨⟨Z298,(R Z5269 u106 106),Z298,Z298⟩,⟨Z1198,(R Z6208 u11 11),Z1198,Z1198⟩,⟨(R u12 Z2260 12),(R Z7234 u11 11),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3666⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5398,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u27 Z1554 27),Z6508,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7621 u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3876⟩,⟨⟨Z758,Z5640,Z758,Z758⟩,⟨Z1788,(R Z6769 u28 28),Z1788,Z1788⟩,(R (R (R Z2902 u40 40) u54 54) u64 64),Z4442⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4987 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),Z5972,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2023 71),(R Z7039 u11 11),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3500⟩,⟨⟨(R u71 Z329 71),Z5300,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1226 84),Z6284,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2346 u110 110),(R Z7262 u11 11),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3724⟩,⟨⟨Z623,(R Z5517 u117 117),Z623,Z623⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6596 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u116 116),(R Z7738 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4096⟩,⟨⟨Z804,(R Z5683 u117 117),Z804,Z804⟩,⟨Z1834,Z6812,Z1834,Z1834⟩,(R u121 Z2958 121),Z4544⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5038 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,Z6040,Z1114,Z1114⟩,⟨(R u104 Z2080 104),Z7061,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3563⟩,⟨⟨(R u71 Z365 71),Z5345,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6352,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2451 u127 127),(R Z7291 u11 11),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3782⟩,⟨⟨Z654,Z5574,Z654,Z654⟩,⟨(R u1 Z1677 1),(R Z6668 u116 116),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7822,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4264⟩,⟨⟨(R u65 Z845 65),Z5732,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1874,Z6853,Z1874,Z1874⟩,(R u126 (R u121 Z3157 121) 126),Z4650⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4927 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,Z5817,Z917,Z917⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6889,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,Z3337⟩,⟨⟨Z268,Z5235,Z268,Z268⟩,⟨(R u71 Z1161 71),Z6144,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u43 (R Z2213 u11 11) 43) u59 59),(R Z7198 u11 11),(R (R u43 (R Z2213 u11 11) 43) u59 59),(R (R u43 (R Z2213 u11 11) 43) u59 59)⟩,Z3617⟩,⟨⟨(R u12 Z453 12),(R Z5374 u106 106),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1461,Z6457,Z1461,Z1461⟩,⟨(R u121 Z2541 121),Z7577,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3833⟩,⟨⟨(R u7 Z725 7),(R Z5614 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1754,(R Z6751 u11 11),Z1754,Z1754⟩,(R u63 Z2840 63),Z4392⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4966,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5854,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1995 7),Z6934,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3434⟩,⟨⟨(R u7 Z316 7),(R (R Z5273 u106 106) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1206,(R Z6232 u11 11),Z1206,Z1206⟩,⟨Z2308,(R Z7244 u11 11),Z2308,Z2308⟩,Z3675⟩,⟨⟨(R u12 Z559 12),(R Z5404 u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u63 (R u27 Z1571 27) 63),(R Z6528 u116 116),(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨Z2620,Z7631,Z2620,Z2620⟩,Z3880⟩,⟨⟨(R u12 Z771 12),(R Z5653 u106 106),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1815 u107 107),Z6785,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u104 Z2920 104),Z4457⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4999,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5988,Z1076,Z1076⟩,⟨(R u104 Z2067 104),(R (R Z7043 u11 11) u28 28),(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3517⟩,⟨⟨(R u71 Z333 71),Z5327,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6300,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u63 Z2404 63),(R Z7269 u11 11),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3738⟩,⟨⟨Z629,Z5529,Z629,Z629⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6616,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2672,(R (R Z7768 u28 28) u116 116),Z2672,Z2672⟩,Z4192⟩,⟨⟨(R Z809 u76 76),(R Z5698 u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1844 u40 40),Z6820,(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u121 Z2963 121),(R (R Z4576 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5048,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1123 u94 94),Z6056,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7072 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3569⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5349,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1328,Z6368,Z1328,Z1328⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7325,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3795⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5587,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z6704 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2813 126),Z7831,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4275 u106 106)⟩,⟨⟨Z864,(R Z5739 u117 117),Z864,Z864⟩,⟨Z1888,Z6860,Z1888,Z1888⟩,(R u63 Z3231 63),Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4933 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z997 84),(R Z5824 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z1953 104),Z6893,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3353⟩,⟨⟨Z288,(R Z5243 u117 117),Z288,Z288⟩,⟨(R u71 Z1169 71),(R Z6176 u11 11),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2244 43),(R (R Z7205 u11 11) u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3642⟩,⟨⟨Z472,(R (R Z5378 u106 106) u117 117),Z472,Z472⟩,⟨Z1485,Z6472,Z1485,Z1485⟩,⟨(R Z2581 u54 54),(R Z7596 u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3841⟩,⟨⟨(R u71 Z740 71),(R Z5628 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1761,(R Z6755 u11 11),Z1761,Z1761⟩,(R (R Z2873 u117 117) u127 127),(R Z4406 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4972,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,Z5910,Z1032,Z1032⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6983,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3446⟩,⟨⟨(R u71 Z320 71),Z5287,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1213 84),Z6248,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7250 u11 11) u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3710⟩,⟨⟨(R (R u12 (R Z570 u11 11) 12) u28 28),(R Z5412 u117 117),(R (R u12 (R Z570 u11 11) 12) u28 28),(R (R u12 (R Z570 u11 11) 12) u28 28)⟩,⟨(R Z1600 u91 91),(R Z6548 u28 28),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2632,(R Z7645 u28 28),Z2632,Z2632⟩,Z3884⟩,⟨⟨(R u12 Z777 12),(R Z5664 u106 106),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1820,(R Z6791 u116 116),Z1820,Z1820⟩,(R u57 Z2945 57),Z4494⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5013 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z6004,Z1088,Z1088⟩,⟨(R u104 Z2072 104),(R Z7047 u11 11),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3524⟩,⟨⟨(R u7 Z337 7),Z5333,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),Z6313,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z7275 u11 11),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,Z3759⟩,⟨⟨Z637,(R Z5544 u106 106),Z637,Z637⟩,⟨(R (R Z1654 u94 94) u128 128),Z6632,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2690 u20 20) u60 60),Z7781,(R (R Z2690 u20 20) u60 60),(R (R Z2690 u20 20) u60 60)⟩,(R Z4216 u106 106)⟩,⟨⟨(R u1 Z817 1),(R Z5710 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1851 104),Z6835,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u62 (R u57 Z2972 57) 62),Z4630⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5197,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z6076,Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R Z7097 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3575⟩,⟨⟨(R u1 Z404 1),Z5356,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6400,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2487,Z7363,Z2487,Z2487⟩,Z3803⟩,⟨⟨Z689,Z5595,Z689,Z689⟩,⟨(R u65 Z1701 65),(R Z6714 u11 11),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2821 u117 117),(R Z7851 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4288⟩,⟨⟨(R Z887 u20 20),(R Z5763 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1897,Z6866,Z1897,Z1897⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4679 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4696 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z902 84),(R (R Z5770 u106 106) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1920 u117 117),(R Z6879 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3322⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5203,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z6104 u11 11),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2160,(R Z7156 u116 116),Z2160,Z2160⟩,Z3593⟩,⟨⟨(R u65 Z424 65),(R Z5363 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z6424,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59)⟩,⟨(R u57 Z2509 57),Z7503,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3825⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5603,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1723,Z6725,Z1723,Z1723⟩,Z2829,Z4303⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4942 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1004 84),Z5838,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z1963 104),(R Z6899 u116 116),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3378⟩,⟨⟨Z295,Z5255,Z295,Z295⟩,⟨Z1177,(R (R Z6196 u11 11) u28 28),Z1177,Z1177⟩,⟨Z2253,(R Z7227 u11 11),Z2253,Z2253⟩,Z3660⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z5393 u117 117),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R Z1498 u94 94),(R Z6496 u28 28),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7604,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3873⟩,⟨⟨(R u71 Z749 71),Z5635,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u43 Z1770 43),(R Z6761 u11 11),(R u43 Z1770 43),(R u43 Z1770 43)⟩,Z2885,(R Z4430 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4984,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1049,Z5956,Z1049,Z1049⟩,⟨(R u71 Z2019 71),Z7006,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3489⟩,⟨⟨(R u71 Z326 71),Z5295,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1223,Z6268,Z1223,Z1223⟩,⟨(R Z2342 u110 110),(R Z7257 u11 11),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3718⟩,⟨⟨Z615,Z5514,Z615,Z615⟩,⟨(R (R Z1605 u91 91) u127 127),Z6576,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2661 u116 116),(R Z7690 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4072⟩,⟨⟨Z798,(R Z5669 u106 106),Z798,Z798⟩,⟨Z1828,Z6809,Z1828,Z1828⟩,(R u121 Z2955 121),Z4536⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5018 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,Z6028,Z1105,Z1105⟩,⟨(R u104 Z2077 104),Z7053,(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z3547⟩,⟨⟨(R u71 Z362 71),Z5341,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1282 u91 91),Z6340,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2431,(R (R Z7281 u11 11) u116 116),Z2431,Z2431⟩,Z3776⟩,⟨⟨Z651,Z5563,Z651,Z651⟩,⟨(R u1 Z1663 1),Z6660,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2738,(R Z7796 u116 116),Z2738,Z2738⟩,Z4244⟩,⟨⟨(R u1 Z830 1),Z5727,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u104 Z1862 104),(R Z6845 u28 28),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R (R u124 (R Z3120 u122 122) 124) u128 128),Z4639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4921,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z906 84),(R (R Z5779 u106 106) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1924,Z6886,Z1924,Z1924⟩,Z3331⟩,⟨⟨Z261,Z5223,Z261,Z261⟩,⟨(R u7 Z1148 7),Z6120,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2200 43),(R (R Z7192 u11 11) u28 28),(R u43 Z2200 43),(R u43 Z2200 43)⟩,Z3614⟩,⟨⟨Z440,Z5368,Z440,Z440⟩,⟨(R u124 (R u84 Z1438 84) 124),Z6448,(R u124 (R u84 Z1438 84) 124),(R u124 (R u84 Z1438 84) 124)⟩,⟨(R u57 Z2524 57),(R (R Z7529 u28 28) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3829⟩,⟨⟨(R u7 Z714 7),(R Z5611 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1741,Z6739,Z1741,Z1741⟩,(R u63 Z2836 63),Z4372⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4947,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1013 84),Z5844,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1990 7),(R (R Z6907 u11 11) u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3388⟩,⟨⟨(R u7 Z303 7),(R Z5270 u106 106),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1202,(R Z6212 u11 11),Z1202,Z1202⟩,⟨(R u124 Z2285 124),(R Z7235 u11 11),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3668⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5399 u117 117),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u63 Z1557 63),Z6512,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2613,Z7622,Z2613,Z2613⟩,Z3877⟩,⟨⟨(R u12 Z759 12),(R Z5643 u117 117),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1797,Z6781,Z1797,Z1797⟩,(R (R (R Z2904 u40 40) u54 54) u64 64),Z4450⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4992 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1073 u117 117),Z5976,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 Z2058 104),(R Z7040 u11 11),(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3501⟩,⟨⟨(R u71 Z330 71),(R Z5303 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1228,(R Z6288 u116 116),Z1228,Z1228⟩,⟨Z2347,(R (R Z7263 u11 11) u116 116),Z2347,Z2347⟩,Z3733⟩,⟨⟨Z625,Z5518,Z625,Z625⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6600,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2665,(R (R Z7739 u28 28) u116 116),Z2665,Z2665⟩,Z4100⟩,⟨⟨(R Z805 u76 76),Z5684,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1838,(R Z6816 u116 116),Z1838,Z1838⟩,(R u121 Z2960 121),(R Z4562 u106 106)⟩⟩,⟨⟨⟨Z141,Z5039,Z141,Z141⟩,⟨Z1115,Z6044,Z1115,Z1115⟩,⟨(R u104 Z2081 104),Z7067,(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z3564⟩,⟨⟨(R u71 Z366 71),Z5346,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1312 u28 28),Z6356,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z7292 u11 11) u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3783⟩,⟨⟨Z657,(R Z5577 u117 117),Z657,Z657⟩,⟨(R u1 Z1678 1),Z6672,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7827,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4266⟩,⟨⟨(R u65 Z849 65),(R Z5734 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1876,Z6855,Z1876,Z1876⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z4651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4930,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),Z5818,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6890,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3339⟩,⟨⟨Z269,(R Z5237 u106 106),Z269,Z269⟩,⟨(R u71 Z1163 71),Z6160,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u43 (R Z2215 u11 11) 43) u59 59),(R Z7199 u11 11),(R (R u43 (R Z2215 u11 11) 43) u59 59),(R (R u43 (R Z2215 u11 11) 43) u59 59)⟩,Z3618⟩,⟨⟨(R u12 Z454 12),(R Z5375 u106 106),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1464,Z6460,Z1464,Z1464⟩,⟨(R u121 Z2542 121),(R Z7588 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3835⟩,⟨⟨(R u71 Z733 71),Z5625,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1757,(R Z6752 u11 11),Z1757,Z1757⟩,Z2848,Z4402⟩⟩,⟨⟨⟨Z35,Z4967,Z35,Z35⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5857 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1996 7),Z6940,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3437⟩,⟨⟨(R u7 Z317 7),(R Z5274 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u20 20),Z6236,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2310,(R Z7245 u11 11),Z2310,Z2310⟩,Z3677⟩,⟨⟨(R u12 Z561 12),Z5405,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u63 (R u27 Z1572 27) 63),Z6532,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨Z2623,Z7634,Z2623,Z2623⟩,Z3881⟩,⟨⟨Z774,Z5655,Z774,Z774⟩,⟨(R Z1816 u107 107),Z6786,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R Z2926 u116 116) u128 128),Z4458⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5005,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R Z5992 u28 28),Z1077,Z1077⟩,⟨(R u104 Z2068 104),(R Z7044 u11 11),(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z3519⟩,⟨⟨Z334,Z5328,Z334,Z334⟩,⟨(R u57 Z1242 57),Z6304,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u63 (R u43 Z2407 43) 63),(R (R Z7270 u11 11) u116 116),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,Z3739⟩,⟨⟨Z631,Z5534,Z631,Z631⟩,⟨Z1637,Z6620,Z1637,Z1637⟩,⟨Z2678,Z7778,Z2678,Z2678⟩,Z4197⟩,⟨⟨(R Z810 u76 76),Z5699,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 Z1845 104),Z6822,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R (R u121 Z2964 121) u122 122),(R Z4577 u106 106)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5051 u117 117),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1124 u94 94),Z6060,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2089 57),Z7073,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3570⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5352,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6376,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7329,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3799⟩,⟨⟨Z679,(R Z5588 u106 106),Z679,Z679⟩,⟨(R u65 Z1695 65),Z6708,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2815 126),(R Z7832 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4276 u106 106)⟩,⟨⟨Z869,Z5744,Z869,Z869⟩,⟨Z1893,(R Z6861 u116 116),Z1893,Z1893⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z4658 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4934,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z998 84),Z5825,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z1954 104),Z6894,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3359⟩,⟨⟨Z290,(R Z5248 u106 106),Z290,Z290⟩,⟨(R u71 Z1171 71),(R Z6180 u11 11),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z7217 u11 11) u28 28),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z3644⟩,⟨⟨Z483,(R Z5379 u106 106),Z483,Z483⟩,⟨Z1487,Z6480,Z1487,Z1487⟩,⟨(R Z2582 u54 54),Z7598,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3854⟩,⟨⟨(R u71 Z742 71),Z5629,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u106 106),(R Z6756 u11 11),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R Z2875 u117 117) u127 127),(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4975 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,Z5918,Z1038,Z1038⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6993 u28 28),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3456⟩,⟨⟨(R u71 Z321 71),(R Z5288 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1215 84),Z6252,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7251 u11 11) u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3712⟩,⟨⟨(R (R u12 (R Z571 u11 11) 12) u28 28),Z5509,(R (R u12 (R Z571 u11 11) 12) u28 28),(R (R u12 (R Z571 u11 11) 12) u28 28)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6560 u28 28),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2634 u59 59),(R (R Z7650 u28 28) u116 116),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3885⟩,⟨⟨Z778,(R Z5665 u106 106),Z778,Z778⟩,⟨Z1821,(R Z6796 u28 28),Z1821,Z1821⟩,(R u57 Z2946 57),Z4502⟩⟩,⟨⟨⟨Z88,(R Z5014 u106 106),Z88,Z88⟩,⟨(R (R Z1098 u30 30) u54 54),Z6008,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z2073 104),(R Z7049 u11 11),(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z3531⟩,⟨⟨(R u7 Z339 7),Z5335,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),Z6316,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 Z2415 63),(R (R Z7276 u11 11) u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3760⟩,⟨⟨Z644,(R Z5548 u106 106),Z644,Z644⟩,⟨(R (R Z1655 u94 94) u128 128),Z6640,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2691 u20 20) u60 60),Z7783,(R (R Z2691 u20 20) u60 60),(R (R Z2691 u20 20) u60 60)⟩,Z4221⟩,⟨⟨(R u1 Z821 1),(R Z5712 u106 106),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1853,(R Z6839 u28 28),Z1853,Z1853⟩,(R u124 (R u121 Z3046 121) 124),Z4631⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5198 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z6080,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7128 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3578⟩,⟨⟨(R u1 Z405 1),Z5357,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u27 Z1352 27),Z6404,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u104 Z2489 104),(R Z7413 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3805⟩,⟨⟨(R Z700 u110 110),(R Z5598 u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1703 65),Z6716,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2825,(R Z7852 u116 116),Z2825,Z2825⟩,Z4291⟩,⟨⟨(R u84 Z892 84),(R (R Z5764 u106 106) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1899,(R Z6867 u116 116),Z1899,Z1899⟩,Z3318,(R Z4680 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27954 ok27954)
